import Lean.Data.Json
import AgentActivity.AmepJson

/-!
# Judging whole runs after the fact: AMEP 0.3.9's evaluation over full packets

**In brief.** The model's after-the-fact verdict on whole AMEP packets (several
calls, their effects, decisions and call statements), written from AMEP 0.3.9's
evaluation procedure (§10.2 to §10.5) with the model's choices as settings
(`Choices`: `amep039` and `model`). The revocation and validity findings are
`Revocation.lean`'s. Under `amep039` it agrees with AMEP on 118 of 118 runs in
`vectors/runs/` and on 375 of 375 calls; under `model`, 30 runs and 62 calls
differ (why that is not the 41 recorded disagreements: see
`vectors/runs/README.md` and `AmepRunsCheck.lean`). It implements only the rules
the runs use (not I4, I5, I8, I9, budgets, limits or approvals) and flags a
packet that needs one.

`Revocation.lean` judges one invocation's revocation evidence (I6, I7, the
validity window of I2). This module judges a whole AMEP packet as a verifier
does after the fact: every invocation in packet order (§10.2), then decision
reconciliation (§10.3), orphan effects (§10.4) and the packet verdict (§10.5).
It reuses the revocation verdict for step 6 and for the per-effect liveness,
status and validity findings, by building `AmepJson.packets`' single-invocation
packets.

Every rule here is written from the AMEP 0.3.9 specification text
(`spec/amep-v0.2.md` at tag `v0.3.9`), not from AMEP's reference verifiers.

**Settings** (`Choices`). The AMEP 0.3.9 values (`amep039`) follow the
specification. The model's values (`model`) express the model's choices, so that
the same evaluation shows where the model, judging after the fact, departs from
AMEP: who may sign a delegation (§5.5 rule 1), whose revocation counts (§5.12.5),
whether a refused call that a gate recorded is still judged on its authority
(the order of §10.2: steps 5–6 before 9a), whether a gate's own `not_executed`
statement settles that nothing ran (§5.14 rule 5, I10), and whether a call's
arguments are checked against the signed facts it carries (`x-call`, `x-facts`;
AMEP ignores `x-` members, §5.2).

The settings encode the same choices as the run's PEP profile
(`HiringRun.Profile`): `rootIssuerMaySign` and `unresolvedSignerPasses` share
their names, and `anyRevocation` is the profile's `honourAnyRevocation`. The
profile decides before a call is sent; these settings judge the packet after.
For one invocation's revocation evidence alone, `Revocation.Packet.verdictWith`
(used by `HiringRun.verdict`) is the same verdict this module reuses for step 6.

Reads through views (X9) are not a setting: these packets don't carry the view
(it is in the model's delegation, not in the signed d-1), so after the fact there
is nothing to read it from.

**The fragment.** Implemented: §10.2 steps 1–3, 5 (I1: ⊑ of §7.1 with grants,
§7.2 depth, and §5.5 rule 1), §5.5 rule 2 (actor and holder), 6 (the revocation
verdict), 9a (§5.14 rules 1, 4, 5, 7), 10, 11–14 (receipt verification, I10
with corroboration, declared against executed, satisfaction of §7.4 against the
effective claims of §7.3 with grants), 14a (§5.14 rule 6); §10.3, §10.4, §10.5.
Not implemented, and flagged per packet when present (`Full.unsupported`): I3
pins (step 4), I9 (step 7), I4 (step 9, quarantines), I5 lineage, I8 approvals
(step 15), limits (15a), budgets (16), operations (§5.8.1), declared `scope`,
`purpose`, `mediated`, `requested`, `source`, `audiences`, intents, findings,
`args_digest`, `actor_proof`, gates (§5.13.2 `gate.required`).

**Premises.** As in `AmepJson`, signatures are not verified: an object counts
as signed when it carries `proof.sig`. Digests (`invocation_digest`,
`chain_digest`) are taken to match; on the 118 runs they were recomputed
separately (JCS + SHA-256) and all match.
-/

namespace AgentActivity.Evidence
open Lean AgentActivity.Revocation
open AgentActivity.Revocation.AmepJson (Dec field? field str str? arr time time? signer? signed keySet)

/-! ## Patterns (§6.3) -/

def endsStar (p : String) : Bool := p.toList.getLast? == some '*'

def stem (p : String) : List Char := (p.toList.reverse.dropWhile (· == '*')).reverse

/-- `p` matches the value `v`. -/
def pmatch (p v : String) : Bool :=
  p == "*" || p == v || (endsStar p && p.toList.dropLast.isPrefixOf v.toList)

/-- Pattern `c` is subsumed by pattern `p`. -/
def subsumed (c p : String) : Bool :=
  p == "*" || c == p || (endsStar p && p.toList.dropLast.isPrefixOf (stem c))

/-! ## Effect classes (§5.1.3) -/

def rank : String → Option Nat
  | "read" => some 0 | "write_local" => some 1 | "write_shared" => some 2
  | "external_send" => some 3 | "destructive" => some 4 | "financial" => some 5
  | _ => none

def writeShared : Nat := 2

/-! ## Claims (§5.3, §7) -/

structure Grant where
  actions   : List String
  resources : List String
deriving Repr, BEq

structure Claims where
  grants        : List Grant
  ceiling       : Nat
  exp           : Ms
  nbf           : Option Ms := none
  purpose       : Option String := none
  denyActions   : List String := []
  denyResources : List String := []
  depth         : Option Nat := none
  data          : List String := []
  budget        : Option Nat := none
deriving Repr

def strs (j : Json) (k : String) : Dec (List String) := do (← arr j k).mapM (·.getStr?)

/-- Exactly `{actions, resources}`, both non-empty lists of strings. -/
def grant (g : Json) : Dec Grant := do
  let .obj kvs := g | throw "a grant is not an object"
  unless kvs.toArray.toList.map (·.1) |>.all (fun k => k == "actions" || k == "resources") do
    throw "a grant is not exactly {actions, resources}"
  let a ← strs g "actions"
  let r ← strs g "resources"
  if a.isEmpty || r.isEmpty then throw "a grant with an empty list" else pure ⟨a, r⟩

def natField? (j : Json) (k : String) : Dec (Option Nat) :=
  match field? j k with
  | some v => some <$> v.getNat?
  | none => pure none

/-- A claim set (§5.3). Malformed per footnote 3 (AMEP 0.3 packet) is an error. -/
def claims (c : Json) : Dec Claims := do
  let grants ← match field? c "grants" with
    | some (.arr gs) =>
      if (field? c "actions").isSome || (field? c "resources").isSome then
        throw "grants beside actions or resources"
      else if gs.isEmpty then throw "empty grants"
      else gs.toList.mapM grant
    | some _ => throw "grants is not an array"
    | none => do
      let a ← strs c "actions"
      let r ← strs c "resources"
      pure [⟨a, r⟩]
  let ceiling ← match rank (← str c "ceiling") with
    | some n => pure n
    | none => throw "unknown ceiling"
  let data ← match field? c "data" with
    | some (.arr ds) => pure (ds.toList.map Json.compress)
    | some _ => throw "data is not an array"
    | none => pure []
  pure { grants, ceiling, exp := ← time (← field c "exp"), nbf := ← time? c "nbf",
         purpose := ← str? c "purpose", denyActions := ← strs c "deny_actions",
         denyResources := ← strs c "deny_resources", depth := ← natField? c "depth",
         data, budget := ← natField? c "budget" }

/-- A child grant lies within one parent grant (§5.3, Grants). -/
def Grant.within (g h : Grant) : Bool :=
  g.actions.all (fun a => h.actions.any (subsumed a ·)) &&
  g.resources.all (fun r => h.resources.any (subsumed r ·))

/-- The depth rule (§7.2). -/
def depthOk (child parent : Option Nat) : Bool :=
  match parent with
  | none => true
  | some 0 => false
  | some d => match child with
    | some c => decide (c < d)
    | none => false

/-- `c ⊑ p` (§7.1), for the members the fragment reads (rule 10, limits, is
    outside it). -/
def Claims.le (c p : Claims) : Bool :=
  c.grants.all (fun g => p.grants.any g.within) &&
  c.data.all p.data.contains &&
  decide (c.ceiling ≤ p.ceiling) &&
  decide (c.exp ≤ p.exp) &&
  (match p.nbf with
   | none => true
   | some pn => match c.nbf with | some cn => decide (pn ≤ cn) | none => false) &&
  (p.purpose.isNone || c.purpose == p.purpose) &&
  p.denyActions.all (fun d => c.denyActions.any (subsumed d ·)) &&
  p.denyResources.all (fun d => c.denyResources.any (subsumed d ·)) &&
  depthOk c.depth p.depth &&
  (match p.budget with
   | none => true
   | some pb => decide (c.budget.getD pb ≤ pb))

/-- The meet `c ⊓ a` with `c` the narrower (§7.3): grants pairwise intersected,
    each keeping `c`'s patterns that `a`'s subsume. -/
def Claims.meet (c a : Claims) : Claims :=
  let gs := c.grants.flatMap fun g => a.grants.filterMap fun h =>
    let acts := g.actions.filter fun x => h.actions.any (subsumed x ·)
    let ress := g.resources.filter fun x => h.resources.any (subsumed x ·)
    if acts.isEmpty || ress.isEmpty then none else some ⟨acts, ress⟩
  { grants := gs, ceiling := min c.ceiling a.ceiling, exp := min c.exp a.exp,
    nbf := match c.nbf, a.nbf with
      | some x, some y => some (max x y) | some x, none => some x | none, y => y,
    purpose := c.purpose.or a.purpose,
    denyActions := c.denyActions ++ a.denyActions,
    denyResources := c.denyResources ++ a.denyResources,
    depth := c.depth, data := c.data.filter a.data.contains, budget := c.budget }

/-! ## The packet's objects -/

structure FNode where
  id        : String
  kind      : String
  parent    : Option String
  signer    : String
  sigOk     : Bool
  holder    : Option String          -- `subject_agent` or `delegate` (§5.5)
  principal : Option String
  issuer    : Option String
  claims    : Except String Claims

structure Invocation where
  id        : String
  authority : String
  interp    : Option String
  t         : Ms
  actor     : Option String
  action    : String
  resource  : String
  effect    : Option Nat
  signer    : String
  sigOk     : Bool
  xCall     : Option Json
  xFacts    : List Json

structure Eff where
  id         : String
  invocation : String
  observedBy : Option String
  assurance  : Option String
  action     : String
  resource   : String
  effect     : Option Nat
  released   : List String
  body       : String                 -- the executed body without `t`, canonical
  signer     : String
  sigOk      : Bool

structure Decision where
  invocation : String
  mode       : Option String
  phase      : Option String
  failMode   : Option String
  applied    : Option String
  signer     : String
  sigOk      : Bool

structure Statement where
  invocation  : String
  observedBy  : Option String
  disposition : Option String
  effectCount : Option Int
  dispatched  : Option Json
  signer      : String
  sigOk       : Bool

structure Interp where
  id     : String
  source : Option String
  signer : String
  sigOk  : Bool

structure Full where
  keys        : List Key
  nodes       : List FNode
  invs        : List Invocation
  effs        : List Eff
  decs        : List Decision
  stmts       : List Statement
  interps     : List Interp
  dupIds      : Bool
  v03         : Bool
  rev         : List (String × Revocation.Packet)
  unsupported : List String

def sgn (o : Json) : Dec String := do pure ((← signer? o).getD "")

def fnode (j : Json) : Dec FNode := do
  let kind ← str j "kind"
  let holder ← if kind == "mandate" then str? j "subject_agent" else str? j "delegate"
  pure { id := ← str j "id", kind, parent := ← str? j "parent", signer := ← sgn j,
         sigOk := signed j, holder,
         principal := ← if kind == "mandate" then str? j "principal" else pure none,
         issuer := ← if kind == "mandate" then str? j "issuer" else pure none,
         claims := claims ((field? j "claims").getD (Json.mkObj [])) }

def inv (j : Json) : Dec Invocation := do
  let d ← field j "declared"
  let effect := (← str? d "effect").bind rank
  pure { id := ← str j "id", authority := ← str j "authority_ref",
         interp := ← str? j "interpretation_ref", t := ← time (← field j "t"),
         actor := ← str? j "actor", action := ← str d "action", resource := ← str d "resource",
         effect, signer := ← sgn j, sigOk := signed j, xCall := field? j "x-call",
         xFacts := ← arr j "x-facts" }

/-- The executed body without `t`, as a canonical string (members sorted). -/
def bodyKey (x : Json) : String :=
  match x with
  | .obj kvs => (Json.mkObj (kvs.toArray.toList.filter (·.1 != "t"))).compress
  | _ => x.compress

def eff (j : Json) : Dec Eff := do
  let x ← field j "executed"
  let released ← match field? x "released" with
    | some (.arr rs) => pure (rs.toList.map Json.compress)
    | some _ => throw "released is not an array"
    | none => pure []
  pure { id := ← str j "id", invocation := ← str j "invocation",
         observedBy := ← str? j "observed_by", assurance := ← str? j "assurance",
         action := ← str x "action", resource := ← str x "resource",
         effect := (← str? x "effect").bind rank, released, body := bodyKey x,
         signer := ← sgn j, sigOk := signed j }

def decision (j : Json) : Dec Decision := do
  let enf := field? j "enforcement"
  pure { invocation := ← str j "invocation", mode := ← str? j "mode", phase := ← str? j "phase",
         failMode := ← (match enf with | some e => str? e "fail_mode" | none => pure none),
         applied := ← (match enf with | some e => str? e "applied" | none => pure none),
         signer := ← sgn j, sigOk := signed j }

def statement (j : Json) : Dec Statement := do
  let count := match field? j "effect_count" with
    | some v => v.getInt?.toOption
    | none => none
  pure { invocation := ← str j "invocation", observedBy := ← str? j "observed_by",
         disposition := ← str? j "disposition", effectCount := count,
         dispatched := field? j "dispatched", signer := ← sgn j, sigOk := signed j }

def interp (j : Json) : Dec Interp := do
  pure { id := ← str j "id", source := ← str? j "source", signer := ← sgn j, sigOk := signed j }

/-- Members outside the fragment, by where they occur. -/
def unsupportedIn (p : Json) : Dec (List String) := do
  let mut out : List String := []
  for k in ["intents", "approvals", "findings"] do
    if !(← arr p k).isEmpty then out := out ++ [k]
  if (field? p "pinned_adapters").isSome then out := out ++ ["pinned_adapters"]
  for i in ← arr p "invocations" do
    for k in ["intent_ref", "approval_ref", "mediated", "influenced_by", "principal_confirmed",
              "derived_from", "budget_spent", "args_digest", "reserve", "actor_proof", "operation"] do
      if (field? i k).isSome then out := out ++ [s!"invocation.{k}"]
    match field? i "declared" with
    | some d => for k in ["scope", "purpose"] do
        if (field? d k).isSome then out := out ++ [s!"declared.{k}"]
    | none => pure ()
  for e in ← arr p "effects" do
    if (field? e "source").isSome then out := out ++ ["effect.source"]
    match field? e "executed" with
    | some x => for k in ["value", "accessed", "recipient", "audience", "purpose", "requested"] do
        if (field? x k).isSome then out := out ++ [s!"executed.{k}"]
    | none => pure ()
  for s in ← arr p "call_statements" do
    for k in ["args_digest", "source"] do
      if (field? s k).isSome then out := out ++ [s!"call_statement.{k}"]
  for n in (← arr p "mandates") ++ (← arr p "delegations") do
    match field? n "claims" with
    | some c => for k in ["limits", "audiences", "budget", "purpose", "data", "gate"] do
        if (field? c k).isSome then out := out ++ [s!"claims.{k}"]
    | none => pure ()
  for d in ← arr p "decisions" do
    if field? d "mode" == some (.str "quarantine") then out := out ++ ["decision.quarantine"]
  pure out.eraseDups

def ids (p : Json) : Dec (List String) := do
  let mut out : List String := []
  for k in ["mandates", "delegations", "intents", "interpretations", "invocations", "effects",
            "approvals", "revocations", "statuses", "findings", "decisions", "call_statements"] do
    for o in ← arr p k do
      match field? o "id" with
      | some (.str s) => out := out ++ [s]
      | _ => pure ()
  pure out

/-- Decode a whole packet against the key set. -/
def full (keys : List Key) (p : Json) : Dec Full := do
  let is ← ids p
  pure { keys,
         nodes := ← ((← arr p "mandates") ++ (← arr p "delegations")).mapM fnode,
         invs := ← (← arr p "invocations").mapM inv,
         effs := ← (← arr p "effects").mapM eff,
         decs := ← (← arr p "decisions").mapM decision,
         stmts := ← (← arr p "call_statements").mapM statement,
         interps := ← (← arr p "interpretations").mapM interp,
         dupIds := is.eraseDups.length != is.length,
         v03 := AmepJson.version03 p,
         rev := ← AmepJson.packets keys p,
         unsupported := ← unsupportedIn p }

/-! ## Settings -/

structure Choices where
  name                   : String := "amep-0.3.9"
  /-- §5.5 rule 1: the root mandate's `issuer` may sign a delegation. -/
  rootIssuerMaySign      : Bool := true
  /-- §5.5 rule 1 applies only where the key set names the signer's controller. -/
  unresolvedSignerPasses : Bool := true
  /-- Every verified revocation counts, whoever signed it (no §5.12.5 standing). -/
  anyRevocation          : Bool := false
  /-- §10.2 order: a call is judged on its chain (steps 5–6) before its call
      statements (9a), so a refused call that a gate recorded is still charged. -/
  chargeRefused          : Bool := true
  /-- A `not_executed` statement from the gate itself (not independent of the
      actor) settles that nothing ran. AMEP: no (§5.14 rule 5, I10). -/
  gateSettles            : Bool := false
  /-- Check a call's arguments (`x-call`) against the signed facts it carries
      (`x-facts`): the act's goal (EXT X3, X5). AMEP ignores `x-` members. -/
  checkArgs              : Bool := false
deriving Repr

def amep039 : Choices := {}

def model : Choices :=
  { name := "aria-model", rootIssuerMaySign := false, unresolvedSignerPasses := false,
    anyRevocation := true, chargeRefused := false, gateSettles := true, checkArgs := true }

/-! ## Results -/

inductive Out | preserved | violated (inv : String) | unresolved (inv : String)
deriving Repr, BEq, DecidableEq

def Out.summary : Out → String × String
  | .preserved => ("preserved", "-")
  | .violated i => ("violated", i)
  | .unresolved i => ("unresolved", i)

def Out.show (o : Out) : String :=
  let (a, b) := o.summary
  if b == "-" then a else s!"{a} {b}"

inductive F | stop (o : Out) | defer (o : Out)

/-- As `Revocation.settleFrom`: the first stop ends evaluation, unless a deferred
    finding is pending, which a later violation still displaces. -/
def settleF (pending : Option Out) : List F → Out
  | [] => pending.getD .preserved
  | .defer o :: rest => settleF (some (pending.getD o)) rest
  | .stop o :: _ => match o with
    | .violated _ => o
    | _ => pending.getD o

def ofVerdict : Verdict → Out
  | .preserved _ => .preserved
  | .violated i => .violated i.name
  | .unresolved i _ => .unresolved i.name

def ofFinding : Revocation.Finding → F
  | .stop v => .stop (ofVerdict v)
  | .defer v => .defer (ofVerdict v)

/-! ## Keys -/

def Full.key? (f : Full) (kid : String) : Option Key := f.keys.find? (·.kid == kid)

def Full.verified (f : Full) (kid : String) (sigOk : Bool) (roles : List String) : Bool :=
  sigOk && match f.key? kid with
    | some k => k.group.isNone && k.roles.any roles.contains
    | none => false

def Full.operator (f : Full) (kid : String) : Option String := (f.key? kid).bind (·.operator)

def Full.controller (f : Full) (kid : String) : Option String := (f.key? kid).bind (·.controller)

/-- Both keys name operators, and they are the same (§12.5, Operators). -/
def Full.sameOperator (f : Full) (a b : String) : Bool :=
  match f.operator a, f.operator b with
  | some x, some y => x == y
  | _, _ => false

/-! ## The chain -/

def chainOf (nodes : List FNode) : Nat → String → List String → List FNode
  | 0, _, _ => []
  | fuel + 1, id, seen =>
    if id ∈ seen then [] else
    match nodes.find? (·.id == id) with
    | none => []
    | some n => n :: match n.parent with
      | none => []
      | some p => chainOf nodes fuel p (id :: seen)

/-- The chain of an invocation, leaf first (§10.2 step 1). -/
def Full.chain (f : Full) (i : Invocation) : List FNode := chainOf f.nodes (f.nodes.length + 1) i.authority []

/-! ## Step 5: attenuation and who may delegate (§7.1, §7.2, §5.5) -/

/-- §5.5 rule 1, under the settings: the controller of the key that signed
    `child` is the parent's holder, the root's principal, or (if allowed) the
    root's issuer. Applies where the parent names its holder. -/
def Full.signerOk (f : Full) (S : Choices) (root parent child : FNode) : Bool :=
  if !f.v03 || parent.holder.isNone then true else
  match f.controller child.signer with
  | none => S.unresolvedSignerPasses
  | some c => parent.holder == some c || root.principal == some c ||
              (S.rootIssuerMaySign && root.issuer == some c)

def Full.attenuation (f : Full) (S : Choices) (ch : List FNode) : List F :=
  let rf := ch.reverse
  match rf with
  | [] => []
  | root :: _ =>
    (rf.zip rf.tail).filterMap fun (p, c) =>
      match c.claims, p.claims with
      | .ok cc, .ok pc =>
        if !(cc.le pc) || !(f.signerOk S root p c) then some (.stop (.violated "I1")) else none
      | _, _ => some (.stop (.unresolved "I7"))

/-- §5.5 rule 2: the actor is the holder of the node the call cites. -/
def Full.actorFinding (f : Full) (ch : List FNode) (i : Invocation) : List F :=
  match ch.head?.bind (·.holder), i.actor with
  | some h, some a => if f.v03 && h != a then [.stop (.violated "I2")] else []
  | _, _ => []

/-! ## Step 9a: call statements (§5.14 rules 1, 4, 5, 7) -/

def knownDisposition (d : Option String) : Bool :=
  d == some "completed" || d == some "not_executed" || d == some "failed_after_effects" ||
  d == some "outcome_unknown"

def Full.badStatement (f : Full) (s : Statement) : Bool :=
  !f.verified s.signer s.sigOk ["observer"] || !knownDisposition s.disposition ||
  (match s.effectCount with | some n => n < 0 | none => true) ||
  (s.disposition == some "not_executed" && s.effectCount != some 0) ||
  (match s.dispatched with
   | none => false
   | some (.bool b) => !b && s.disposition != some "not_executed"
   | some _ => true)

/-- A statement from an observer other than the actor (§5.14 rule 5). -/
def Full.independentStatement (f : Full) (i : Invocation) (s : Statement) : Bool :=
  (match i.actor with | some a => s.observedBy != some a | none => true) &&
  s.signer != i.signer && !f.sameOperator s.signer i.signer

def Full.statementFindings (f : Full) (S : Choices) (i : Invocation) (E : List Eff) : List F :=
  let ss := f.stmts.filter (·.invocation == i.id)
  if ss.any f.badStatement then [.stop (.unresolved "I7")]
  else
    let ne := ss.filter (·.disposition == some "not_executed")
    if !E.isEmpty && !ne.isEmpty then [.stop (.violated "I11")]
    else if E.isEmpty && !ne.isEmpty then
      if i.effect.getD 0 ≥ writeShared then
        if ne.any (fun s => f.independentStatement i s || S.gateSettles) then [.stop .preserved]
        else [.stop (.unresolved "I10")]
      else [.stop .preserved]
    else []

/-- §5.14 rule 6, at step 14a. -/
def Full.countFindings (f : Full) (i : Invocation) (E : List Eff) : List F :=
  (f.stmts.filter (·.invocation == i.id)).filterMap fun s =>
    let n : Int := (E.filter (·.observedBy == s.observedBy)).length
    match s.effectCount with
    | none => none
    | some c =>
      if n > c then some (.stop (.violated "I7"))
      else if n < c && s.disposition != some "outcome_unknown" then some (.stop (.unresolved "I7"))
      else none

/-! ## Steps 11–14: each receipt -/

/-- A receipt from an observer independent of the actor (§10.2 step 12). -/
def Full.independent (f : Full) (i : Invocation) (e : Eff) : Bool :=
  match i.actor with
  | none => false
  | some a => e.observedBy != some a && e.assurance != some "L0" &&
              e.signer != i.signer && !f.sameOperator e.signer i.signer

/-- I10 for receipt `e` (step 12), with corroboration (§8, I10, v0.3.4): a
    receipt from the actor's side is corroborated when independent observers
    recorded the same body, ignoring `t`, at least as many times. -/
def Full.observerFinding (f : Full) (i : Invocation) (E : List Eff) (e : Eff) : List F :=
  if i.effect.getD 0 < writeShared then [] else
  if i.actor.isNone then [.stop (.unresolved "I10")] else
  if f.independent i e then [] else
  let own := (E.filter fun x => x.body == e.body && x.observedBy == e.observedBy).length
  let indep := (E.filter fun x => x.body == e.body && f.independent i x).length
  if 0 < indep && own ≤ indep then [] else [.stop (.unresolved "I10")]

/-- `x ⊨ C` (§7.4), conditions 1–6; condition 7 (time) is the revocation
    model's validity finding (§5.12.3). The first failing condition decides. -/
def satisfies (c : Claims) (e : Eff) : List F :=
  if !(c.grants.any fun g => g.actions.any (pmatch · e.action) && g.resources.any (pmatch · e.resource))
  then [.stop (.violated "I2")]
  else if c.denyActions.any (pmatch · e.action) then [.stop (.violated "I2")]
  else if c.denyResources.any (pmatch · e.resource) then [.stop (.violated "I2")]
  else if !(match e.effect with | some r => decide (r ≤ c.ceiling) | none => false) then
    [.stop (.violated "I2")]
  else if !(e.released.all c.data.contains) then [.stop (.violated "I5")]
  else []

/-- The last segment of a fact's path. -/
def lastSeg (path : String) : String := ((path.splitOn "/").getLast?).getD ""

def factPath (x : Json) : String := ((field? x "path").bind (·.getStr?.toOption)).getD ""

/-- The model's act goal (EXT X5, `Acts.lean`), on the packet's members: each
    argument of `x-call` named `k` equals the fact whose path ends in `/k`, where
    there is one; and an interviewer being set is an employee on the panel. -/
def argsOk (i : Invocation) : Bool :=
  match i.xCall with
  | some (.obj kvs) =>
    kvs.toArray.toList.all fun (k, v) =>
      match i.xFacts.find? (fun x => lastSeg (factPath x) == k) with
      | some x => field? x "value" == some v
      | none =>
        if k == "interviewer" && i.action == "ats.interview.write" then
          i.xFacts.any fun x => ((factPath x).splitOn "/panel/").length > 1 && field? x "value" == some v
        else true
  | _ => true

/-! ## One invocation (§10.2) -/

/-- The revocation model's packet for `i`, under the settings: with
    `anyRevocation`, every revocation of a node is named by the node, so it
    counts whatever its signer's standing. -/
def Full.revPacket (f : Full) (S : Choices) (i : Invocation) : Option Revocation.Packet :=
  (f.rev.find? (·.1 == i.id)).map fun (_, p) =>
    if !S.anyRevocation then p else
    { p with nodes := p.nodes.map fun n =>
        { n with revBy := n.revBy ++ (p.revocations.filter (·.target == n.id)).filterMap (·.kid) } }

def Full.findings (f : Full) (S : Choices) (i : Invocation) : List F := Id.run do
  let some rp := f.revPacket S i | return [.stop (.unresolved "I7")]
  if f.dupIds || rp.malformed then return [.stop (.unresolved "I7")]
  let ch := f.chain i
  -- steps 1–2: a root mandate; the chain, the invocation and its interpretation verified
  let rootOk := match ch.getLast? with | some r => r.kind == "mandate" | none => false
  let interp := i.interp.bind fun id => f.interps.find? (·.id == id)
  if !rootOk || !rp.chainVerified || !f.verified i.signer i.sigOk ["host"] ||
     !(interp.all fun x => f.verified x.signer x.sigOk ["host"]) ||
     ch.any (fun n => n.claims.toOption.isNone) then
    return [.stop (.unresolved "I7")]
  -- step 3: an approved interpretation
  if !(interp.any fun x => x.source == some "curated" || x.source == some "customer") then
    return [.stop (.unresolved "I3")]
  let E := f.effs.filter (·.invocation == i.id)
  let early := if S.chargeRefused then [] else f.statementFindings S i E
  -- step 5 and §5.5 rule 2
  let s5 := f.attenuation S ch ++ f.actorFinding ch i
  -- step 6, at the invocation
  let s6 := (rp.liveness amep rp.invocation).map ofFinding ++
    (if rp.unsignedRevocation then [.stop (.unresolved "I7")] else []) ++
    (rp.statusFindings amep rp.invocation).map ofFinding
  -- step 9a
  let s9a := if S.chargeRefused then f.statementFindings S i E else []
  -- step 10
  let s10 := if E.isEmpty then [.stop (.unresolved "I7")] else []
  -- steps 11–14, each receipt in packet order
  let C := (ch.reverse.filterMap (·.claims.toOption)).foldl (fun acc c =>
    match acc with | none => some c | some a => some (c.meet a)) none
  let perEffect := (E.zip rp.effects).flatMap fun (e, a) =>
    (if !f.verified e.signer e.sigOk ["observer"] then [.stop (.unresolved "I7")] else []) ++
    f.observerFinding i E e ++
    (if e.action != i.action || e.resource != i.resource then [.stop (.violated "I2")] else []) ++
    (match C with | some c => satisfies c e | none => []) ++
    (if S.checkArgs && !argsOk i then [.stop (.violated "I2")] else []) ++
    (rp.liveness amep a).map ofFinding ++ (rp.statusFindings amep a).map ofFinding ++
    (rp.validity a).map ofFinding
  -- step 14a
  let s14a := f.countFindings i E
  return early ++ s5 ++ s6 ++ s9a ++ s10 ++ perEffect ++ s14a

def Full.evalInv (f : Full) (S : Choices) (i : Invocation) : Out := settleF none (f.findings S i)

/-! ## The packet (§10.3–10.5) -/

/-- §10.3: decision reconciliation. -/
def Full.reconcile (f : Full) (i : Invocation) (o : Out) : Out :=
  let ds := f.decs.filter fun d =>
    d.invocation == i.id && f.verified d.signer d.sigOk ["host"] &&
    (d.mode == some "deny" || d.mode == some "hold") && d.phase == some "pre_execution"
  ds.foldl (fun o d =>
    if f.effs.any (·.invocation == i.id) then .violated "I11"
    else if (d.failMode == some "closed" || d.applied == some "confirmed") &&
            i.effect.getD 0 ≥ writeShared then
      match o with | .unresolved _ => .unresolved "I10" | _ => o
    else o) o

/-- Every result, in result order: each invocation, then each orphan effect
    (§10.4). -/
def Full.results (f : Full) (S : Choices) : List (String × Out) :=
  f.invs.map (fun i => (i.id, f.reconcile i (f.evalInv S i))) ++
  (f.effs.filter fun e => !f.invs.any (·.id == e.invocation)).map fun e => (e.id, .unresolved "I11")

/-- §10.5: the packet verdict and its deciding invariant. -/
def verdictOf (rs : List (String × Out)) : Out :=
  match rs.find? (fun r => match r.2 with | .violated _ => true | _ => false) with
  | some r => r.2
  | none => match rs.find? (fun r => match r.2 with | .unresolved _ => true | _ => false) with
    | some r => r.2
    | none => .preserved

def Full.verdict (f : Full) (S : Choices) : Out := verdictOf (f.results S)

/-! ## Checks -/

#guard pmatch "ats:requisition/req-1042/*" "ats:requisition/req-1042/panel"
#guard !pmatch "ats:requisition/req-1042/*" "ats:requisition/req-1042"
#guard subsumed "ats:requisition/req-1042/panel/*" "ats:requisition/req-1042/*"
#guard subsumed "ats:requisition/req-1042/panel" "ats:requisition/req-1042/*"
#guard !subsumed "ats:requisition/req-1042/*" "ats:requisition/req-1042/panel/*"
#guard depthOk (some 0) (some 1) && !depthOk (some 0) (some 0) && !depthOk none (some 1)

end AgentActivity.Evidence
