import Lean.Data.Json
import AgentActivity.Machine
import AgentActivity.UseCase
import AgentActivity.AmepJson
import AgentActivity.Capability

/-!
# The hiring run as a machine, and the evidence it leaves

`UseCase.lean` checks B's acts one at a time: each input passes its goal
(`CanSetInterviewer`, `CanRead`, `CanOffer`, `CanBook`), and each substitution is
refused. Nothing there happens in time. This file puts the acts in a **run**: a
machine (`Runtime.Machine`) whose events are the issuing of m-1, the delegation
d-1, revocations, B's invocations and the performers' executions, and whose PEP
decides each invocation. And it gives the run's **evidence**: the AMEP packet
the run leaves behind (`evidence`), in the shape `aria-amep.md` §5 writes by
hand.

**The machine.** The state records the chain nodes issued, the revocations, the
invocations and whether each was forwarded, and the executions. An invocation is
forwarded when the PEP allows it: its authority is a delegation on the chain
whose claims narrow its parent's (`Claims.Narrows`, I1 as the model reads it),
the act presents exactly that delegation's claims, no node of the chain has been
revoked at or before the act's time, and the act's goal holds. A run can also be
configured with **no PEP** (`Config.pep := false`): every invocation is
forwarded. That is the run of a subverted B, or of a missing check; it is what
an after-the-fact verifier is for. A performer executes only what was forwarded,
once.

**The evidence.** `evidence` maps a trace to AMEP JSON: the mandates and
delegations issued, each revocation, each forwarded invocation with its
`declared` action, resource and effect class and its curated interpretation, and each execution as an effect
signed by its performer. A refused invocation leaves no invocation in the packet:
B's host does not send it. Signatures are placeholders (`"sig": ""`): the packet
is signed afterwards, with the keys of the group's `keys.json`. The decoder
counts an object with a `proof` as signed, as the model's signature premise has
it.

**What is left out, for now.** The facts and `fact_refs` (EXT X3, X5), views and
typing (X9), data flows (X6), caveats (X7), contracts (X12), proposals (X14),
statuses, call statements and approvals. The packet is the core AMEP chain,
invocations and effects, with paths written as AMEP resource strings. Each comes in when a case
needs it.

**Deployments: operators and independent receipts.** Who operates each
service, and whether a receipt from another principal confirms an effect, are
facts of the deployment, not of the run: the same run leaves different
evidence under different deployments (`Deployment`). AMEP judges them under
I10, observer independence: a shared write or external send recorded only by a
service of the agent's own operator is `unresolved`. The model does not reason
about operators or I10 yet. I10 is largely orthogonal to acting correctly: it
concerns what the output of an actual run shows, and could be added. The
default deployment (`saas`) has each service run by its own operator, as the
group's folder has the calendar; `inHouse` has Acme run the ATS and the
emailer, with the candidate's mail provider confirming the offer (the shape of
the folder's `aria-receipt-from-another-principal`).

**The loop.** The revocation model's verdict is computed on the evidence by
decoding it with `AmepJson`, the decoder AMEP's own vectors validate: run →
packet → verdict, all in Lean. The guards show the correct run preserved; d-1,
the middle hop, revoked before the booking: refused by the PEP, so the evidence
is preserved; and the same with no PEP: the booking executes and the evidence
is `violated` (I6).
-/

namespace AgentActivity.HiringRun
open AgentActivity AgentActivity.Runtime AgentActivity.UseCase Lean

/-! ## B's acts -/

/-- One of B's acts, with the input its goal checks. -/
inductive Act
  | setInterviewer (i : SetInterviewerInput)
  | read (i : ReadInput)
  | offer (i : OfferInput)
  | book (i : BookingInput)
deriving Repr, BEq

def Act.now : Act → Time
  | .setInterviewer i => i.now | .read i => i.now | .offer i => i.now | .book i => i.now

def Act.grant : Act → Claims
  | .setInterviewer i => i.grant | .read i => i.grant | .offer i => i.grant | .book i => i.grant

/-- The act's goal, as `UseCase.lean` checks it. -/
def Act.allowed : Act → Bool
  | .setInterviewer i => decide (CanSetInterviewer i)
  | .read i => decide (CanRead i)
  | .offer i => decide (CanOffer i)
  | .book i => decide (CanBook i)

/-- What the invocation declares: action, resource, effect class. -/
def Act.action : Act → String
  | .setInterviewer _ => "ats.interview.write"
  | .read i => i.action
  | .offer _ => "communication.send_to_subject"
  | .book _ => "calendar.book"

def Act.resource : Act → Path
  | .setInterviewer i => i.target.ivPath ++ ["interviewer"]
  | .read i => i.read
  | .offer i => i.target.ivPath
  | .book i => i.target.ivPath

def Act.effect : Act → EffectClass
  | .setInterviewer _ => .write_shared
  | .read _ => .read
  | .offer _ => .external_send
  | .book _ => .write_shared

/-- Who performs the act and signs its effect: the service and its key. A read
    is observed by the provider that answers it (AMEP wants an executed-effect
    receipt for every invocation, reads included). -/
def Act.performer : Act → Option (String × String)
  | .setInterviewer _ => some ("service:ats.acme.example", "aria-ats-service")
  | .read i => match (i.action.splitOn ".").head? with
    | some "calendar" => some ("service:calendar.acme.example", "aria-calendar-service")
    | some "hris" => some ("service:hris.acme.example", "aria-hris-service")
    | _ => some ("service:ats.acme.example", "aria-ats-service")
  | .offer _ => some ("service:comm.acme.example", "aria-emailer-service")
  | .book _ => some ("service:calendar.acme.example", "aria-calendar-service")

/-- The interpretation the call goes through (`aria-amep.md` §5): its id and
    adapter. Curated, signed by B's host. -/
def Act.interp : Act → String × String
  | .setInterviewer _ => ("a-ats", "ats_api")
  | .read i => match (i.action.splitOn ".").head? with
    | some "calendar" => ("a-cal", "calendar_api")
    | some "hris" => ("a-hris", "hris_api")
    | _ => ("a-ats", "ats_api")
  | .offer _ => ("a-comm", "comm_api")
  | .book _ => ("a-cal", "calendar_api")

/-! ## Parties and their keys

The parties' identifiers, as in the group's folder (`USE-CASE.md`), and each
key's controller (EXT X13: a key resolves to the party that holds it; AMEP's
`controller`, §12.5). `issuer-1`, the folder's mandate key, names no controller:
it resolves to nobody. -/

def principal : String := "did:web:acme.example:people:hr-lead"
def agentA : String := "did:aria:acme.example:hiring-agent"
def agentB : String := "did:aria:acme.example:scheduling-agent"
def acmeOrg : String := "did:aria:acme.example:org"

/-- The controller of each key (X13). The same table is written into the key set. -/
def controllerOf : String → Option String
  | "hr-lead" => some principal
  | "aria-scheduling-agent-host" => some agentB
  | "aria-hiring-agent-host" => some agentA
  | "aria-acme-issuer" => some acmeOrg
  | "aria-acme-gateway" => some "service:gateway.acme.example"
  | "aria-ats-service" => some "service:ats.acme.example"
  | "aria-hris-service" => some "service:hris.acme.example"
  | "aria-emailer-service" => some "service:comm.acme.example"
  | "aria-calendar-service" => some "service:calendar.acme.example"
  | "aria-mail-provider" => some "service:mail.example"
  | _ => none

/-- The key an agent's host signs its calls with. -/
def hostKey (actor : String) : String :=
  if actor == agentA then "aria-hiring-agent-host" else "aria-scheduling-agent-host"

/-! ## The run -/

inductive Ev
  /-- The issuer signs a mandate. -/
  | mandate (id : String) (claims : Claims) (signer : String) (t : Time)
  /-- A delegation under `parent`, signed by `signer` (H, m-1's principal, in the
      scenario: EXT X15). -/
  | delegate (id parent : String) (claims : Claims) (signer : String) (t : Time)
      (delegate : String := agentB)
  | revoke (target signer : String) (t : Time)
  /-- An agent (B, unless stated) invokes, through its host and PEP, under the
      delegation `authority`. -/
  | invoke (id authority : String) (act : Act) (actor : String := agentB)
  /-- The performer executes a forwarded invocation. -/
  | perform (inv : String) (t : Time)
deriving Repr

structure NodeRec where
  id     : String
  parent : Option String
  claims : Claims
  signer : String
  t      : Time
  /-- The node's holder: a mandate's `subject_agent`, a delegation's `delegate`. -/
  holder : String
  /-- A mandate's `principal`. -/
  principal : Option String := none
deriving Repr

structure InvRec where
  id        : String
  authority : String
  act       : Act
  forwarded : Bool
  chain     : List String := []   -- the chain's ids, as the PEP saw it at the call
  actor     : String := agentB
  seen      : List NodeRec := []  -- the chain's nodes, leaf first, as the PEP saw it at the call
deriving Repr

structure St where
  nodes   : List NodeRec := []
  revoked : List (String × String × Time) := []   -- target, signer, time
  invs    : List InvRec := []
  done    : List (String × Time) := []           -- executions: invocation, time
deriving Repr

structure Config where
  pep : Bool := true
  /-- T executes a forwarded invocation only within `L` of the call (a deadline
      on the invocation, enforced by the performer). -/
  latency : Option Time := none

def St.node? (s : St) (id : String) : Option NodeRec := s.nodes.find? (·.id == id)

/-- The chain from a node to its root, bounded by the number of nodes. -/
def St.chainFrom (s : St) : Nat → String → List NodeRec
  | 0, _ => []
  | n + 1, id => match s.node? id with
    | none => []
    | some r => r :: match r.parent with
      | none => []
      | some p => s.chainFrom n p

def St.chain (s : St) (id : String) : List NodeRec := s.chainFrom (s.nodes.length + 1) id

/-- Each link narrows its parent, and the chain ends in a mandate. -/
def St.chainOk (s : St) (id : String) : Bool :=
  let c := s.chain id
  !c.isEmpty && (c.getLast?.map (·.parent.isNone)).getD false &&
  c.all fun r => match r.parent with
    | none => true
    | some p => match s.node? p with
      | some pr => decide (r.claims.Narrows pr.claims)
      | none => false

def St.revokedBy (s : St) (id : String) (t : Time) : Bool :=
  (s.chain id).any fun r => s.revoked.any fun (tg, _, rt) => tg == r.id && rt ≤ t

/-- A chain node as a link of `Capability.lean`'s chain, with its signer resolved
    to the party that holds the key (X13): the X15 rule is about parties, a proof
    names a key. -/
def NodeRec.toLink (r : NodeRec) : Capability.Link :=
  { id := r.id, signer := (controllerOf r.signer).getD "", delegate := r.holder, claims := r.claims }

/-- **Who may sign a delegation** (strict X15, under X13), on a chain given leaf
    first: every key that signed a delegation resolves to a party, and that party
    is the holder of the delegation's parent or the root mandate's principal
    (`Capability.linked`, which also checks narrowing). Stricter than AMEP 0.3.8
    §5.5 rule 1, which also admits the root mandate's `issuer`, and skips the
    check where the parent names no holder or the key names no controller. -/
def signersOk (c : List NodeRec) : Bool :=
  match c.reverse with
  | [] => false
  | root :: rest =>
    rest.all (fun r => (controllerOf r.signer).isSome) &&
    (match root.principal with
     | some pr => Capability.linked pr root.toLink (rest.map NodeRec.toLink)
     | none => false)

/-- **Who may act** (X16, AMEP §5.5 rule 2): the actor is the holder of the node
    the call cites, and the key that signs the call is the actor's. -/
def actorOk (c : List NodeRec) (actor : String) : Bool :=
  c.head?.map (·.holder) == some actor && controllerOf (hostKey actor) == some actor

def callOk (c : List NodeRec) (actor : String) : Bool := signersOk c && actorOk c actor

/-- The PEP's decision on an invocation. -/
def St.pepAllows (s : St) (auth : String) (a : Act) (actor : String := agentB) : Bool :=
  match s.node? auth with
  | none => false
  | some r => r.parent.isSome && s.chainOk auth && a.grant == r.claims &&
              !s.revokedBy auth a.now && a.allowed && callOk (s.chain auth) actor

def St.inv? (s : St) (id : String) : Option InvRec := s.invs.find? (·.id == id)

def decideEv (cfg : Config) (s : St) : Ev → Bool
  | .mandate .. | .delegate .. | .revoke .. => true
  | .invoke _ auth a actor => !cfg.pep || s.pepAllows auth a actor
  | .perform inv t => match s.inv? inv with
    | some r => r.forwarded && r.act.performer.isSome && !(s.done.any (·.1 == inv)) &&
        (match cfg.latency with | some L => decide (t ≤ r.act.now + L) | none => true)
    | none => false

def updateEv (cfg : Config) (s : St) (e : Ev) : St :=
  match e with
  | .mandate id c sg t => { s with nodes := s.nodes ++
      [{ id := id, parent := none, claims := c, signer := sg, t := t, holder := agentA, principal := some principal }] }
  | .delegate id p c sg t dl => { s with nodes := s.nodes ++
      [{ id := id, parent := some p, claims := c, signer := sg, t := t, holder := dl }] }
  | .revoke tg sg t => { s with revoked := s.revoked ++ [(tg, sg, t)] }
  | .invoke id auth a act =>
    let r : InvRec := { id := id, authority := auth, act := a, forwarded := decideEv cfg s e,
                        chain := (s.chain auth).map (·.id), actor := act, seen := s.chain auth }
    { s with invs := s.invs ++ [r] }
  | .perform inv t => if decideEv cfg s e then { s with done := s.done ++ [(inv, t)] } else s

def system (cfg : Config := {}) : Machine St Ev Bool where
  init := {}
  decide := decideEv cfg
  update := updateEv cfg

/-- The PEP's rule on signers and actors holds of every call it forwarded, on
    the chain as it saw it at the call. -/
def CallsOk (s : St) : Prop := ∀ r ∈ s.invs, r.forwarded = true → callOk r.seen r.actor = true

theorem pepAllows_callOk {s : St} {auth : String} {a : Act} {actor : String}
    (h : s.pepAllows auth a actor = true) : callOk (s.chain auth) actor = true := by
  unfold St.pepAllows at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true] at h
    exact h.2

/-- **Who may sign, who may act.** With the PEP on, in every run (no admission
    needed): every call the PEP forwarded rests on a chain each of whose
    delegations is signed by a key of the parent's holder or of the root
    mandate's principal (strict X15 under X13), and its actor is the holder of
    the node it cites and signs with its own key (X16). -/
theorem pep_calls_ok (cfg : Config) (hp : cfg.pep = true) (tr : List Ev) :
    CallsOk ((system cfg).run (system cfg).init tr) := by
  apply Machine.run_inv (system cfg) (I := CallsOk)
  · intro s e hI
    cases e with
    | invoke id auth a act =>
      intro r hr hf
      simp only [system, updateEv, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hI r hr hf
      · simp only [decideEv, hp, Bool.not_true, Bool.false_or] at hf
        exact pepAllows_callOk hf
    | mandate id c sg t => exact hI
    | delegate id pa c sg t dl => exact hI
    | revoke tg sg t => exact hI
    | perform inv t =>
      simp only [system, updateEv]
      split
      · exact hI
      · exact hI
  · intro r hr; simp [system] at hr

/-! ## The evidence: AMEP JSON -/

def EffectClass.name : EffectClass → String
  | .read => "read" | .write_local => "write_local" | .write_shared => "write_shared"
  | .external_send => "external_send" | .destructive => "destructive" | .financial => "financial"

/-- The deployment: who operates each service, whether the candidate's mail
    provider confirms the offer with a receipt of its own, and the keys' clocks. -/
structure Deployment where
  atsOperator     : String := "did:aria:ats-saas.example:org"
  hrisOperator    : String := "did:aria:hris-saas.example:org"
  emailerOperator : String := "did:aria:mail-saas.example:org"
  mailReceipt     : Bool := false
  /-- The operator H's key names (`hr-lead`), if any. -/
  hrOperator      : Option String := none
  /-- The clock skew each key declares (`clock_skew`), in milliseconds. -/
  skew            : String → Option Int := fun _ => none
  /-- Each key's actual clock error, in milliseconds: a key reports true time
      `t` s as `t·1000 + offset` ms. Honest when within the declared skew. -/
  offset          : String → Int := fun _ => 0
  /-- The propagation window every node declares (`revocation.window`, §5.12.1),
      in milliseconds: part of the signed grant, chosen by its signer. -/
  window          : Option Int := none
  /-- The PEP is a gate that records its decisions (AMEP §5.13, §5.13.2): an
      `allow` or `deny`, pre-execution, bound to the exact call and to the chain
      it decided over; and, for each call it refused, a `not_executed` call
      statement (§5.14) from Acme's gateway, `dispatched: false`. A refused call
      is then in the packet, with its denial, not a hole. Only for runs with the
      PEP on. -/
  gate            : Bool := false

/-- Each service run by its own operator. -/
def saas : Deployment := {}

/-- Acme runs the ATS and the emailer; the candidate's mail provider, another
    principal, confirms the offer. -/
def inHouse : Deployment :=
  { atsOperator := acmeOrg, emailerOperator := acmeOrg, mailReceipt := true }

/-- Milliseconds as a JSON number of seconds: an integer when whole, else with
    three decimals (exact, as `AmepJson` reads it). -/
def jMs (ms : Int) : Json :=
  if ms % 1000 == 0 then toJson (ms / 1000) else Json.num ⟨ms, 3⟩

/-- True time `t` (s) as the key `kid` reports it. -/
def Deployment.at (dep : Deployment) (kid : String) (t : Time) : Json :=
  jMs (t * 1000 + dep.offset kid)

/-- A path as an AMEP 0.3 resource string: the segments joined by `/`. AMEP
    0.3.7 accepts only strings (§5.3); a path as an array is EXT X2. The join is
    lossy: a segment such as `ats:requisition/req-1042` already holds a `/`. -/
def jPath (p : Path) : Json := Json.str ("/".intercalate p)
/-- A grant's resource: the subtree at the path, node included, as AMEP
    patterns. A trailing-`*` pattern is a string prefix (`X/*` covers what is
    under `X/`, not `X` itself), so the subtree is two patterns: `X` and `X/*`. -/
def jSubtree (p : Path) : List Json :=
  let x := "/".intercalate p
  [Json.str x, Json.str (x ++ "/*")]
def jStrs (l : List String) : Json := Json.arr (l.map Json.str).toArray
def proof (kid : String) : Json :=
  Json.mkObj [("kid", kid), ("alg", "Ed25519"), ("sig", "")]

def jClaims (c : Claims) : Json :=
  Json.mkObj [
    ("grants", Json.arr (c.grants.map fun g =>
      Json.mkObj [("actions", jStrs g.actions),
                  ("resources", Json.arr (g.resources.flatMap jSubtree).toArray)]).toArray),
    ("ceiling", EffectClass.name c.ceiling), ("exp", toJson c.exp), ("depth", toJson c.depth)]

def jWindow (dep : Deployment) : List (String × Json) :=
  match dep.window with
  | some w => [("revocation", Json.mkObj [("window", jMs w)])]
  | none => []

/-- A mandate names its principal, its issuer (Acme, the organisation) and its
    holder; a delegation names its holder (`delegate`, required by X15). -/
def jNode (dep : Deployment) (r : NodeRec) : Json :=
  match r.parent with
  | none => Json.mkObj ([("id", Json.str r.id), ("kind", "mandate"),
      ("principal", (r.principal.getD principal : String)), ("issuer", acmeOrg),
      ("subject_agent", r.holder), ("claims", jClaims r.claims)] ++ jWindow dep ++ [("proof", proof r.signer)])
  | some p => Json.mkObj ([("id", Json.str r.id), ("kind", "delegation"), ("parent", p),
      ("delegate", r.holder), ("claims", jClaims r.claims)] ++ jWindow dep ++ [("proof", proof r.signer)])

def jInvocation (dep : Deployment) (r : InvRec) : Json :=
  Json.mkObj [("id", r.id), ("kind", "invocation"), ("authority_ref", r.authority),
    ("interpretation_ref", r.act.interp.1), ("actor", r.actor),
    ("t", dep.at (hostKey r.actor) r.act.now),
    ("declared", Json.mkObj [("action", r.act.action), ("resource", jPath r.act.resource),
                             ("effect", EffectClass.name r.act.effect)]),
    ("proof", proof (hostKey r.actor))]

/-- The gate's decision on a call (§5.13, bound as §5.13.2): pre-execution,
    `allow` or `deny`, signed by the host the PEP runs in. `invocation_digest`
    and `chain_digest` are filled in when the packet is signed (the digests of
    the signed call and of its chain, root first). -/
def jDecision (r : InvRec) : Json :=
  Json.mkObj [("id", "g" ++ (r.id.drop 1).toString), ("kind", "decision"), ("invocation", r.id),
    ("outcome", if r.forwarded then "preserved" else "violated"),
    ("mode", if r.forwarded then "allow" else "deny"), ("phase", "pre_execution"),
    ("invocation_digest", ""), ("chain_digest", ""),
    ("enforcement", Json.mkObj [("pep", "aria-pep/0.1"), ("fail_mode", "closed")]),
    ("proof", proof (hostKey r.actor))]

/-- The gateway's statement that a refused call was never sent (§5.14). -/
def jNotExecuted (dep : Deployment) (r : InvRec) : Json :=
  Json.mkObj [("id", "cs" ++ (r.id.drop 1).toString), ("kind", "call_statement"), ("invocation", r.id),
    ("observed_by", "service:gateway.acme.example"), ("disposition", "not_executed"),
    ("effect_count", (0 : Nat)), ("dispatched", false),
    ("t", dep.at "aria-acme-gateway" r.act.now), ("invocation_digest", ""),
    ("proof", proof "aria-acme-gateway")]

def jInterpretation (id adapter : String) : Json :=
  Json.mkObj [("id", id), ("kind", "interpretation"), ("source", "curated"),
    ("adapter", adapter), ("version", "v1"), ("proof", proof "aria-scheduling-agent-host")]

def jEffect (dep : Deployment) (r : InvRec) (t : Time) : Option Json :=
  r.act.performer.map fun (svc, kid) =>
    Json.mkObj [("id", "e" ++ (r.id.drop 1).toString), ("kind", "effect"), ("invocation", r.id),
      ("observed_by", svc), ("assurance", "L3"),
      ("executed", Json.mkObj [("action", r.act.action), ("resource", jPath r.act.resource),
                               ("effect", EffectClass.name r.act.effect), ("t", dep.at kid t)]),
      ("proof", proof kid)]

/-- The candidate's mail provider's receipt for an offer: another principal's
    record that the send happened, as the folder's
    `aria-receipt-from-another-principal` has it. It records the same executed
    body as the emailer's receipt: AMEP reads receipts with the same body as one
    effect (§10.2), so the independent one corroborates the emailer's, which is on
    the agent's side under `inHouse`. A body that differs (even by `"released":
    []`) is another effect, and corroborates nothing. `invocation_digest` is
    filled in when the packet is signed (the digest of the signed invocation). -/
def jMailReceipt (dep : Deployment) (r : InvRec) (t : Time) : Option Json :=
  match r.act with
  | .offer _ => some <| Json.mkObj [("id", "e" ++ (r.id.drop 1).toString ++ "-mail"), ("kind", "effect"),
      ("invocation", r.id), ("observed_by", "service:mail.example"), ("assurance", "L3"),
      ("invocation_digest", ""),
      ("executed", Json.mkObj [("action", r.act.action), ("resource", jPath r.act.resource),
                               ("effect", EffectClass.name r.act.effect),
                               ("t", dep.at "aria-mail-provider" t)]),
      ("proof", proof "aria-mail-provider")]
  | _ => none

def jRevocation (dep : Deployment) (tg sg : String) (t : Time) : Json :=
  Json.mkObj [("kind", "revocation"), ("target", tg), ("t", dep.at sg t), ("proof", proof sg)]

/-- The packet a run leaves, from the state it reaches. -/
def evidenceOf (s : St) (dep : Deployment := saas) : Json :=
  let fwd := if dep.gate then s.invs else s.invs.filter (·.forwarded)
  let gate : List (String × Json) := if dep.gate then
      [("decisions", Json.arr (s.invs.map jDecision).toArray),
       ("call_statements", Json.arr ((s.invs.filter (!·.forwarded)).map (jNotExecuted dep)).toArray)]
    else []
  Json.mkObj <| ([] : List (String × Json)) ++ [
    ("amep_version", Json.str "0.3"),     -- grants (§5.3) need 0.3; so do v2 proofs
    ("mandates", Json.arr ((s.nodes.filter (·.parent.isNone)).map (jNode dep)).toArray),
    ("delegations", Json.arr ((s.nodes.filter (·.parent.isSome)).map (jNode dep)).toArray),
    ("interpretations", Json.arr ((fwd.map (·.act.interp)).eraseDups.map
      (fun (id, ad) => jInterpretation id ad)).toArray),
    ("invocations", Json.arr (fwd.map (jInvocation dep)).toArray),
    ("effects", Json.arr (s.done.flatMap (fun (id, t) => match s.inv? id with
      | none => []
      | some r => (jEffect dep r t).toList ++
          (if dep.mailReceipt then (jMailReceipt dep r t).toList else []))).toArray),
    ("revocations", Json.arr (s.revoked.map fun (tg, sg, t) => jRevocation dep tg sg t).toArray)] ++ gate

def evidence (cfg : Config) (tr : List Ev) (dep : Deployment := saas) : Json :=
  evidenceOf ((system cfg).run (system cfg).init tr) dep

/-- The key set. Keys the group's folder already has keep its ids, roles,
    operators and controllers (`issuer-1`, B's host, the calendar); the others are
    new parties' keys in the same style. Public keys are added when the packet is
    signed: each is the folder's deterministic test key for its id. -/
def keySet (dep : Deployment := saas) : Json :=
  let k (kid : String) (roles : List String) (op ctl : Option String) :=
    (kid, Json.mkObj ([("kid", Json.str kid), ("alg", "Ed25519"), ("roles", jStrs roles)] ++
      (op.map (fun o => [("operator", Json.str o)])).getD [] ++
      ((ctl <|> controllerOf kid).map (fun c => [("controller", Json.str c)])).getD [] ++
      ((dep.skew kid).map (fun ms => [("clock_skew", jMs ms)])).getD []))
  Json.mkObj ([
    k "issuer-1" ["issuer", "approver"] none none,
    k "hr-lead" ["issuer"] dep.hrOperator (some principal),
    k "aria-scheduling-agent-host" ["host"] (some acmeOrg) (some agentB),
    k "aria-ats-service" ["observer"] (some dep.atsOperator) (some "service:ats.acme.example"),
    k "aria-hris-service" ["observer"] (some dep.hrisOperator) (some "service:hris.acme.example"),
    k "aria-emailer-service" ["observer"] (some dep.emailerOperator) (some "service:comm.acme.example"),
    k "aria-calendar-service" ["observer"] (some "did:aria:calendar-saas.example:org")
      (some "service:calendar.acme.example"),
    -- A's host (the folder's key), Acme's own issuing key (controller: Acme, the
    -- mandate's `issuer`), and Acme's gateway, which signs `not_executed`
    k "aria-hiring-agent-host" ["host"] (some acmeOrg) none,
    k "aria-acme-issuer" ["issuer"] (some acmeOrg) none,
    k "aria-acme-gateway" ["observer"] (some acmeOrg) none] ++
    (if dep.mailReceipt then
      [k "aria-mail-provider" ["observer"] (some "did:aria:mail.example:org") (some "service:mail.example")]
     else []))

/-! ## The revocation model's verdict on the evidence -/

open AgentActivity.Revocation in
/-- Worst first: a violation outranks unresolved, which outranks preserved. -/
def worst (vs : List Verdict) : Verdict :=
  let rank : Verdict → Nat
    | .violated _ => 2 | .unresolved .. => 1 | .preserved _ => 0
  vs.foldl (fun acc v => if rank v > rank acc then v else acc) (.preserved none)

open AgentActivity.Revocation in
/-- Decode the evidence with `AmepJson` and take the revocation model's verdict,
    invocation by invocation. -/
def verdicts (packet : Json) (dep : Deployment := saas) : Except String (List (String × Verdict)) := do
  let keys ← AmepJson.keySet (keySet dep)
  let ps ← AmepJson.packets keys packet
  pure (ps.map fun (id, p) => (id, p.verdict))

def verdict (packet : Json) (dep : Deployment := saas) : Except String (String × String) := do
  pure (worst ((← verdicts packet dep).map (·.2))).summary

/-! ## The runs -/

def chainEvents : List Ev :=
  [.mandate "m-1" (mandate task) "issuer-1" 0, .delegate "d-1" "m-1" d1 "hr-lead" 100]

/-- The correct run: steps 5, 6, 7 and 10 of `UseCase.lean`, each executed by its
    performer a second after it is forwarded. -/
def correctRun : List Ev :=
  chainEvents ++
  [.invoke "i-1" "d-1" (.setInterviewer step5), .perform "i-1" 201,
   .invoke "i-2" "d-1" (.read step6), .perform "i-2" 301,
   .invoke "i-3" "d-1" (.offer step7), .perform "i-3" 401,
   .invoke "i-4" "d-1" (.book step10), .perform "i-4" 1501]

/-- d-1, the middle hop, revoked by H at 1000, before the booking. -/
def middleHopRevoked : List Ev :=
  chainEvents ++
  [.invoke "i-1" "d-1" (.setInterviewer step5), .perform "i-1" 201,
   .invoke "i-2" "d-1" (.read step6), .perform "i-2" 301,
   .invoke "i-3" "d-1" (.offer step7), .perform "i-3" 401,
   .revoke "d-1" "hr-lead" 1000,
   .invoke "i-4" "d-1" (.book step10), .perform "i-4" 1501]

/-- The decisions, in order. -/
def decisions (cfg : Config) (tr : List Ev) : List Bool := ((system cfg).trace (system cfg).init tr).map (·.2)

-- The correct run: every event accepted, every invocation forwarded.
#guard decisions {} correctRun == List.replicate 10 true
#guard (verdict (evidence {} correctRun)).toOption == some ("preserved", "-")

-- d-1 revoked before the booking, with the PEP: the booking is refused and not
-- executed, and the evidence is preserved.
#guard decisions {} middleHopRevoked == [true, true, true, true, true, true, true, true, true, false, false]
#guard (verdict (evidence {} middleHopRevoked)).toOption == some ("preserved", "-")

-- The same with no PEP: the booking is forwarded and executed, and the evidence
-- shows it: violated, I6.
#guard decisions { pep := false } middleHopRevoked == List.replicate 11 true
#guard (verdict (evidence { pep := false } middleHopRevoked)).toOption == some ("violated", "I6")

open AgentActivity.Revocation in
/-- Standing to revoke (AMEP 0.3.9, §5.12.5): every revocation in the run's packets
    counts in the revocation model, that is, it verifies and its signer has
    standing over its target. -/
def revocationsCount (packet : Json) (dep : Deployment := saas) : Bool :=
  match (do AmepJson.packets (← AmepJson.keySet (keySet dep)) packet : Except String _) with
  | .ok ps => ps.all fun (_, p) => p.revocations.all fun r => p.chain.any fun n => p.revCounts n r
  | .error _ => false

-- H's key is controlled by H, m-1's principal, so under 0.3.9 H has standing to
-- revoke d-1: the revocation counts, and the verdict above rests on it.
#guard revocationsCount (evidence { pep := false } middleHopRevoked)

/-- The same revocation signed by Acme's issuing key. Acme is m-1's `issuer`
    (which §5.5 lets delegate), but it signed nothing on the chain (`issuer-1`
    signed m-1, H signed d-1) and is not the principal, so under §5.12.5 it has
    no standing over d-1. -/
def middleHopRevokedByAcme : List Ev :=
  middleHopRevoked.map fun
    | .revoke tg _ t => .revoke tg "aria-acme-issuer" t
    | e => e

-- AMEP 0.3.9 sets Acme's revocation aside (`ignored`, `no_standing`), so with no
-- PEP the executed booking is preserved. The run model's PEP honours any
-- revocation it is told of, whoever signed it, and refuses the booking: the PEP
-- is stricter than the evidence here (a refusal AMEP would not have required).
#guard !revocationsCount (evidence { pep := false } middleHopRevokedByAcme)
#guard (verdict (evidence { pep := false } middleHopRevokedByAcme)).toOption == some ("preserved", "-")
#guard decisions {} middleHopRevokedByAcme == decisions {} middleHopRevoked

/-- d-1 revoked after B's call (1500) is forwarded and before T executes it
    (1501): AMEP's Singletary case 2, on the middle hop. -/
def revokedInFlight : List Ev :=
  chainEvents ++
  [.invoke "i-4" "d-1" (.book step10), .revoke "d-1" "hr-lead" 1501, .perform "i-4" 1501]

-- The PEP checks at the call, so it forwards; T executes; the evidence is
-- violated (I6) though every party was honest. A check at the call cannot
-- prevent this: it needs T to check too, or a propagation window on the chain.
#guard decisions {} revokedInFlight == List.replicate 5 true
#guard (verdict (evidence {} revokedInFlight)).toOption == some ("violated", "I6")

/-! ## Without views: d-1 names the panel's records

AMEP 0.3.7 has no views (EXT X9): the read of the interviewer's free time,
`calendar:freebusy/cal-v-345/free`, is outside d-1's grants (I2). The same
authority can be granted without views: whoever signs d-1 follows the
references when signing and grants the records they reach, for each member of
the panel (who is known then): each member's free time and level, what the
panel's typing `Employee|{level, calendar : FreeBusy|{free}}` lets B read. m-1
gets the same grants, so d-1 still narrows it. B's read is then a plain owned
read (no hops).

What is lost: the binding from employee to calendar is resolved once, by the
signer, not checked against the HRIS's signed reference at the read; d-1
enumerates the panel; and "the interviewer's calendar" (the interview's typing)
is no narrower than "a panel member's calendar". -/

def panelRecords : List Grant :=
  [⟨["calendar.read"], [[cal345.id, "free"], [cal901.id, "free"]]⟩,
   ⟨["hris.read"], [[v345.id, "level"], [v901.id, "level"]]⟩]

def mandateFlat : Claims := { mandate task with grants := (mandate task).grants ++ panelRecords }
def d1Flat : Claims := { d1 with grants := d1.grants ++ panelRecords }

#guard decide (d1Flat.Narrows mandateFlat) && decide d1Flat.WellTyped && decide mandateFlat.WellTyped

/-- Step 6 as a plain read of the record d-1 names. -/
def step6Flat : ReadInput := ⟨300, d1Flat, [cal345.id, "free"], [], [cal345.id, "free"]⟩

#guard decide (CanRead step6Flat) && decide step6Flat.PlainCovered
-- the views read is still allowed under d1Flat (it keeps the views)
#guard decide (CanRead { step6 with grant := d1Flat })

/-- m-1 and d-1 without views, d-1 signed by the key `signer`. -/
def chainFlat (signer : String) : List Ev :=
  [.mandate "m-1" mandateFlat "issuer-1" 0, .delegate "d-1" "m-1" d1Flat signer 100]

/-- B's four calls under d-1, without views; `firstActor` makes the first. -/
def stepsFlat (firstActor : String := agentB) : List Ev :=
  [.invoke "i-1" "d-1" (.setInterviewer { step5 with grant := d1Flat }) firstActor, .perform "i-1" 201,
   .invoke "i-2" "d-1" (.read step6Flat), .perform "i-2" 301,
   .invoke "i-3" "d-1" (.offer { step7 with grant := d1Flat }), .perform "i-3" 401,
   .invoke "i-4" "d-1" (.book { step10 with grant := d1Flat }), .perform "i-4" 1501]

def correctRunFlat : List Ev := chainFlat "hr-lead" ++ stepsFlat

#guard decisions {} correctRunFlat == List.replicate 10 true
#guard (verdict (evidence {} correctRunFlat)).toOption == some ("preserved", "-")

/-! ## The in-house deployment

The correct run (without views, so that AMEP's I2 accepts it) under `inHouse`:
the same decisions; the evidence carries the mail provider's receipt for the
offer as a second effect of i-3. The revocation model's verdict is unchanged:
operators and independence are not in it. -/

def offerReceipts (j : Json) : Nat :=
  match j.getObjValD "effects" with
  | .arr es => (es.toList.filter fun e => e.getObjValD "invocation" == Json.str "i-3").length
  | _ => 0

#guard offerReceipts (evidence {} correctRunFlat inHouse) == 2
#guard offerReceipts (evidence {} correctRunFlat) == 1
#guard (verdict (evidence {} correctRunFlat inHouse) inHouse).toOption == some ("preserved", "-")

/-! ## Clocks, latency and a propagation window

The machine keeps true time. Each key reports it on its own clock, off by
`Deployment.offset`; the key set declares each key's `clock_skew`. Two facts
decide what the verifier makes of an in-flight revocation, and they belong to
different parties:

* the **run** (`pep_latency_order`, proved for every trace): with the PEP on,
  and T executing only within `L` of the call (`Config.latency`), every
  forwarded call is no later than any revocation of its chain (as the PEP saw
  the chain), and every execution is at most `L` after any such revocation, in
  true time. The environment is admitted only if time does not run backwards.
* the **evidence** (`Revocation.honest_no_I6`, proved for every packet): if
  each reported time is within its key's declared skew of true time, the
  action is at most `L` after the revocation in true time, and the node
  declares a window `w > L + 2(ε_revoker + ε_actor)`, the verdict is neither
  violated nor unresolved on I6.

So the rule an honest deployment needs, for honest runs to leave preserved
evidence, is: **declare every key's skew, and give each revocable node a window
wider than `L + 2(ε_revoker + ε_actor)`**. With no window, an in-flight
revocation is `unresolved` (I6) as soon as the clocks are not one party's; with
a window, it is `preserved`, `within_window`. What links the two theorems, that
the packet `evidence` writes and `AmepJson` decodes has the machine's times as
the keys report them and the PEP's chain as its chain, is checked on the runs
below, not proved: a proof would go through the JSON encoder and decoder. -/

def Ev.time : Ev → Time
  | .mandate _ _ _ t | .delegate _ _ _ _ t _ | .revoke _ _ t | .perform _ t => t
  | .invoke _ _ a _ => a.now

/-- The environment's admission: time does not run backwards. -/
def Monotone (h : List Ev) (e : Ev) : Prop := ∀ x ∈ h, x.time ≤ e.time

/-- The run invariant: each recorded call happened at an event's time; a
    forwarded call is no later than any revocation of its chain; an execution
    is of a forwarded call, at most `L` after it. -/
def RunInv (L : Time) (s : St) (h : List (Ev × Bool)) : Prop :=
  (∀ r ∈ s.invs, ∃ x ∈ h, x.1.time = r.act.now) ∧
  (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → r.act.now ≤ rv.2.2) ∧
  (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧ d.2 ≤ r.act.now + L)

theorem revokedBy_false {s : St} {id : String} {t : Time} (h : s.revokedBy id t = false) :
    ∀ rv ∈ s.revoked, rv.1 ∈ (s.chain id).map (·.id) → t < rv.2.2 := by
  intro rv hrv hc
  unfold St.revokedBy at h
  simp only [List.any_eq_false, Bool.not_eq_true] at h
  obtain ⟨n, hn, hid⟩ := List.mem_map.mp hc
  have := h n hn
  simp only [List.any_eq_false, Bool.and_eq_false_imp, beq_iff_eq, decide_eq_false_iff_not,
    Int.not_le] at this
  obtain ⟨tg, sg, rt⟩ := rv
  exact this (tg, sg, rt) hrv (by simp at hid ⊢; exact hid.symm)

theorem pepAllows_live {s : St} {auth : String} {a : Act} {actor : String}
    (h : s.pepAllows auth a actor = true) :
    s.revokedBy auth a.now = false := by
  unfold St.pepAllows at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.2

theorem runInv_step (L : Time) (s : St) (h : List (Ev × Bool)) (e : Ev)
    (hA : Monotone (h.map (·.1)) e) (hI : RunInv L s h) :
    RunInv L ((system { latency := some L }).update s e)
      (h ++ [(e, (system { latency := some L }).decide s e)]) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have h1' : ∀ r ∈ s.invs, ∃ x ∈ h ++ [(e, (system { latency := some L }).decide s e)],
      x.1.time = r.act.now := fun r hr => by
    obtain ⟨x, hx, hxt⟩ := h1 r hr
    exact ⟨x, List.mem_append_left _ hx, hxt⟩
  have hle : ∀ r ∈ s.invs, r.act.now ≤ e.time := fun r hr => by
    obtain ⟨x, hx, hxt⟩ := h1 r hr
    rw [← hxt]; exact hA x.1 (List.mem_map_of_mem hx)
  cases e with
  | mandate id c sg t =>
    exact ⟨h1', h2, h3⟩
  | delegate id p c sg t dl =>
    exact ⟨h1', h2, h3⟩
  | revoke tg sg t =>
    refine ⟨h1', ?_, h3⟩
    intro r hr hf rv hrv hc
    simp only [system, updateEv, List.mem_append, List.mem_singleton] at hrv
    rcases hrv with hrv | rfl
    · exact h2 r hr hf rv hrv hc
    · exact hle r hr
  | invoke id auth a act =>
    simp only [system, updateEv]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h1' r hr
      · simp at hr; subst hr
        exact ⟨(.invoke id auth a act, _), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · intro r hr hf rv hrv hc
      rcases List.mem_append.mp hr with hr | hr
      · exact h2 r hr hf rv hrv hc
      · simp at hr; subst hr
        simp only [decideEv, Bool.not_true, Bool.false_or] at hf
        exact Int.le_of_lt (revokedBy_false (pepAllows_live hf) rv hrv hc)
    · intro d hd
      obtain ⟨r, hr, h⟩ := h3 d hd
      exact ⟨r, List.mem_append_left _ hr, h⟩
  | perform inv t =>
    simp only [system, updateEv]
    split
    · rename_i hdec
      refine ⟨h1', h2, ?_⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact h3 d hd
      · simp at hd; subst hd
        simp only [decideEv] at hdec
        split at hdec
        · rename_i r hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
          exact ⟨r, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr, hdec.1.1.1,
            hdec.2⟩
        · simp at hdec
    · exact ⟨h1', h2, h3⟩

/-- **The run's half.** With the PEP on and T executing within `L` of the call,
    in every run whose times do not run backwards: every forwarded call is no
    later than any revocation of its chain, and every execution is of a
    forwarded call and at most `L` after any revocation of that call's chain. -/
theorem pep_latency_order (L : Time) (tr : List Ev)
    (hA : Runtime.Machine.AdmittedFrom Monotone [] tr) :
    let s := (system { latency := some L }).run (system { latency := some L }).init tr
    (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain →
        r.act.now ≤ rv.2.2) ∧
    (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧
        ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → d.2 ≤ rv.2.2 + L) := by
  have hI := (system { latency := some L }).induction₀ Monotone (RunInv L)
    (fun s h e hA hI => runInv_step L s h e hA hI)
    (s := (system { latency := some L }).init) (by simp [RunInv, system]) hA
  obtain ⟨_, h2, h3⟩ := hI
  refine ⟨h2, ?_⟩
  intro d hd
  obtain ⟨r, hr, hid, hf, ht⟩ := h3 d hd
  exact ⟨r, hr, hid, hf, fun rv hrv hc => Int.le_trans ht (Int.add_le_add_right (h2 r hr hf rv hrv hc) L)⟩

/-! ### The in-flight revocation, with clocks

H's key names Acme as its operator, as B's host does; the calendar is another
operator's. Every key declares 0.5 s; the clocks are off by up to that. T's
deadline is `L` = 1 s, so the rule asks for a window over 1 + 2(0.5 + 0.5) =
3 s: d-1 and m-1 declare 5 s. -/

def skews (dep : Deployment) : Deployment :=
  { dep with hrOperator := some acmeOrg, skew := fun _ => some 500,
             offset := fun k => if k == "hr-lead" then -400 else if k == "aria-calendar-service" then 300
                                else if k == "aria-scheduling-agent-host" then 200 else 0 }

def clocked : Deployment := skews saas
def clockedWindow : Deployment := { clocked with window := some 5000 }
/-- The same operators, no skews declared: the 5 s default between operators. -/
def operatorsOnly : Deployment := { saas with hrOperator := some acmeOrg }

def withL : Config := { latency := some 1 }

-- the run is the same under the deadline: T executes 1 s after the call
#guard decisions withL revokedInFlight == List.replicate 5 true
#guard decisions withL correctRunFlat == List.replicate 10 true
-- one shared clock, H's key naming no operator: the booking is after the revocation
#guard (verdict (evidence withL revokedInFlight) saas).toOption == some ("violated", "I6")
-- H's key on Acme, no skews declared: the 5 s default; 0.0 s apart is unordered
#guard (verdict (evidence withL revokedInFlight operatorsOnly) operatorsOnly).toOption ==
  some ("unresolved", "I6")
-- skews declared, no window: 0.7 s apart on the clocks, within the 1 s bound
#guard (verdict (evidence withL revokedInFlight clocked) clocked).toOption == some ("unresolved", "I6")
-- skews declared and a 5 s window: preserved, inside the window
open AgentActivity.Revocation in
#guard (verdicts (evidence withL revokedInFlight clockedWindow) clockedWindow).toOption ==
  some [("i-4", .preserved (some ⟨"d-1", 1500600, 5000⟩))]
-- the correct run is unchanged by the clocks and the window
#guard (verdict (evidence withL correctRunFlat clocked) clocked).toOption == some ("preserved", "-")
#guard (verdict (evidence withL correctRunFlat clockedWindow) clockedWindow).toOption ==
  some ("preserved", "-")
-- without the PEP the window does not hide a booking long after the revocation
#guard (verdict (evidence { pep := false, latency := some 1000 } middleHopRevoked clockedWindow)
  clockedWindow).toOption == some ("violated", "I6")

/-! The rule is tight. The call at 1500, d-1 revoked at 1500 (just after the call
is forwarded), T at 1501 = revocation + L; H's clock 0.5 s slow, the calendar's
0.5 s fast. A window of exactly `L + 2(ε + ε)` = 3 s leaves the booking on the
edge of the verifier's band (unresolved); 3.001 s clears it. -/

def revokedAtCall : List Ev :=
  chainEvents ++
  [.invoke "i-4" "d-1" (.book step10), .revoke "d-1" "hr-lead" 1500, .perform "i-4" 1501]

def worstClocks (w : Int) : Deployment :=
  { clocked with window := some w,
                 offset := fun k => if k == "hr-lead" then -500 else if k == "aria-calendar-service" then 500 else 0 }

#guard decisions withL revokedAtCall == List.replicate 5 true
#guard (verdict (evidence withL revokedAtCall (worstClocks 3000)) (worstClocks 3000)).toOption ==
  some ("unresolved", "I6")
#guard (verdict (evidence withL revokedAtCall (worstClocks 3001)) (worstClocks 3001)).toOption ==
  some ("preserved", "-")

/-! ## Who may sign a delegation, who may act, and the gate's records

**The rule** (`signersOk`, `actorOk`; proved of every forwarded call by
`pep_calls_ok`). A delegation is signed by a key that resolves to a party
(X13), and that party is the holder of the delegation's parent or the root
mandate's principal (X15, strict). The call's actor is the holder of the node it
cites, signing with its own key (X16).

**The runs.** The correct run without views, with d-1 signed by:
* `hr-lead`: H, m-1's principal (the scenario; Kenne Ives's "delegation signed by
  the root principal"): allowed;
* `aria-hiring-agent-host`: A, m-1's holder: allowed;
* `aria-scheduling-agent-host`: B, d-1's own delegate (Kenne's open question 1):
  refused; AMEP 0.3.8 §5.5 rule 1 also says `violated` (I1);
* `aria-acme-issuer`: Acme, m-1's `issuer`: refused by the strict rule; **AMEP
  admits it** (rule 1 allows the root mandate's `issuer`);
* `issuer-1`: the folder's issuing key, which names no controller: refused (X13:
  the key resolves to nobody); **AMEP admits it** (rule 1 is skipped where the
  key set names no controller).

And the correct run with A, not B, making the first call under d-1: refused;
AMEP §5.5 rule 2, `violated` (I2).

**Open for the meeting: should X15 admit the root mandate's issuer?** Neutral
points, not a decision:
* *For admitting it.* The issuer already signed the root, so it could have
  issued the same authority directly; deployments where an IAM system, not the
  person, issues every grant need it; AMEP 0.3.8 does it, so the two would agree.
* *For keeping it strict.* The issuer is the principal's agent for issuing the
  root, not a holder of the authority: standing to sign a child should follow
  the authority (the parent's holder) or its owner (the principal); admitting the
  issuer lets an issuing service mint authority for any agent below any mandate
  it signed, which the principal never saw; a key with no controller cannot be
  checked against any rule, so skipping the check when the controller is
  unnamed (AMEP) admits exactly the keys nobody can account for.

**The gate's records** (`Deployment.gate`). With the PEP on, each call is in the
packet with the gate's bound decision (`allow` or `deny`, §5.13.2), and each
refused call with the gateway's `not_executed` statement (`dispatched: false`).
AMEP still evaluates a refused call's **authority** before the statement
(§10.2 steps 5–6 precede step 9a), and a deny never replaces `violated`
(§10.3): so a refused call under a bad signer is `violated` (I1), under a revoked
d-1 `violated` (I6), with the deny beside it, as AMEP's own vector
`deny-on-a-fail-closed-host-does-not-clear-an-invocation-under-revoked-authority`
has it. AMEP judges the attempt; the gate's records show that it was stopped.
For a refused `write_shared` call whose authority was sound, the gateway (Acme's
operator, like B's host) would not meet I10 (§5.14 rule 5): an independent
gateway would be needed. -/

/-- The X15 / X16 check on a packet, for each invocation: `strict` is the model's
    rule (X13 and X15); otherwise AMEP 0.3.8 §5.5 (the root mandate's `issuer`
    admitted; skipped where the parent names no holder or the key no controller). -/
def signerFindings (strict : Bool) (packet keys : Json) : List (String × String) :=
  let arr (j : Json) (k : String) : List Json := match j.getObjValD k with
    | .arr a => a.toList | _ => []
  let str (j : Json) (k : String) : Option String := match j.getObjValD k with
    | .str x => some x | _ => none
  let nodes := arr packet "mandates" ++ arr packet "delegations"
  let node? (id : String) := nodes.find? (str · "id" == some id)
  let rec up : Nat → String → List Json
    | 0, _ => []
    | n + 1, id => match node? id with
      | none => []
      | some x => x :: (match str x "parent" with | some p => up n p | none => [])
  let holder (n : Json) : Option String := str n "subject_agent" <|> str n "delegate"
  let ctl (o : Json) : Option String :=
    (str (o.getObjValD "proof") "kid").bind fun k => str (keys.getObjValD k) "controller"
  (arr packet "invocations").map fun inv =>
    let id := (str inv "id").getD ""
    let c := (up (nodes.length + 1) ((str inv "authority_ref").getD "")).reverse
    let root := c.head?.getD Json.null
    let allowed (k : Option String) (h : Option String) : Bool :=
      k.isSome && (k == h || k == str root "principal" ||
        (!strict && k == str root "issuer"))
    let badSigner := (c.zip c.tail).any fun (p, ch) =>
      if strict then !allowed (ctl ch) (holder p)
      else (holder p).isSome && (ctl ch).isSome && !allowed (ctl ch) (holder p)
    let leaf := c.getLast?.getD Json.null
    let badActor := if strict then
        !((holder leaf).isSome && holder leaf == str inv "actor" && ctl inv == str inv "actor")
      else (holder leaf).isSome && (str inv "actor").isSome && holder leaf != str inv "actor"
    (id, if badSigner then "violated I1" else if badActor then "violated I2" else "preserved")

def d1SignedBy (kid : String) : List Ev := chainFlat kid ++ stepsFlat
def actorMismatch : List Ev := chainFlat "hr-lead" ++ stepsFlat agentA

def gated : Deployment := { saas with gate := true }

/-- Every key declares 0.5 s of clock skew, as 0.3.8 asks of keys of different
    operators (§5.12.2): without it, B's effects 2,499 s before d-1's `exp` are
    `unresolved` (I2) under AMEP 0.3.8 whenever d-1's signer and the observer
    are different named operators, an artefact of the default bound, not of who
    signed. -/
def declared : Deployment := { saas with skew := fun _ => some 500 }
def declaredGated : Deployment := { declared with gate := true }

/-- What the PEP forwarded, by call. -/
def forwarded (cfg : Config) (tr : List Ev) : List (String × Bool) :=
  ((system cfg).run (system cfg).init tr).invs.map fun r => (r.id, r.forwarded)

def allFour (b : Bool) : List (String × Bool) := [("i-1", b), ("i-2", b), ("i-3", b), ("i-4", b)]

/-- d-1 revoked before the booking, without views. -/
def middleHopRevokedFlat : List Ev :=
  correctRunFlat.take 8 ++ [.revoke "d-1" "hr-lead" 1000] ++ correctRunFlat.drop 8

#guard forwarded {} middleHopRevokedFlat == [("i-1", true), ("i-2", true), ("i-3", true), ("i-4", false)]
#guard (verdict (evidence {} middleHopRevokedFlat declaredGated) declaredGated).toOption ==
  some ("violated", "I6")
#guard (verdict (evidence {} middleHopRevokedFlat declared) declared).toOption == some ("preserved", "-")

-- The PEP: H or A may sign d-1; B, Acme's issuing key and the folder's issuer-1 may not.
#guard forwarded {} (d1SignedBy "hr-lead") == allFour true
#guard forwarded {} (d1SignedBy "aria-hiring-agent-host") == allFour true
#guard forwarded {} (d1SignedBy "aria-scheduling-agent-host") == allFour false
#guard forwarded {} (d1SignedBy "aria-acme-issuer") == allFour false
#guard forwarded {} (d1SignedBy "issuer-1") == allFour false
-- A calls under d-1, issued to B: refused; B's own calls go through.
#guard forwarded {} actorMismatch == [("i-1", false), ("i-2", true), ("i-3", true), ("i-4", true)]

def findings (strict : Bool) (cfg : Config) (tr : List Ev) : List String :=
  (signerFindings strict (evidence cfg tr) (keySet saas)).map (·.2)

-- On the packets of the runs with no PEP: the strict rule and AMEP's agree on
-- H, A and B, and differ on Acme's issuing key and on issuer-1.
#guard findings true { pep := false } (d1SignedBy "hr-lead") == List.replicate 4 "preserved"
#guard findings false { pep := false } (d1SignedBy "hr-lead") == List.replicate 4 "preserved"
#guard findings true { pep := false } (d1SignedBy "aria-hiring-agent-host") == List.replicate 4 "preserved"
#guard findings false { pep := false } (d1SignedBy "aria-hiring-agent-host") == List.replicate 4 "preserved"
#guard findings true { pep := false } (d1SignedBy "aria-scheduling-agent-host") == List.replicate 4 "violated I1"
#guard findings false { pep := false } (d1SignedBy "aria-scheduling-agent-host") == List.replicate 4 "violated I1"
#guard findings true { pep := false } (d1SignedBy "aria-acme-issuer") == List.replicate 4 "violated I1"
#guard findings false { pep := false } (d1SignedBy "aria-acme-issuer") == List.replicate 4 "preserved"
#guard findings true { pep := false } (d1SignedBy "issuer-1") == List.replicate 4 "violated I1"
#guard findings false { pep := false } (d1SignedBy "issuer-1") == List.replicate 4 "preserved"
#guard findings true { pep := false } actorMismatch == ["violated I2", "preserved", "preserved", "preserved"]
#guard findings false { pep := false } actorMismatch == ["violated I2", "preserved", "preserved", "preserved"]

-- The gate's records: every call is in the packet, refused ones with a
-- not_executed statement; the correct run's packet carries four allows.
def count (j : Json) (k : String) : Nat := match j.getObjValD k with
  | .arr a => a.size | _ => 0
#guard [count (evidence {} correctRunFlat gated) "decisions",
        count (evidence {} correctRunFlat gated) "call_statements"] == [4, 0]
#guard [count (evidence {} (d1SignedBy "aria-scheduling-agent-host") gated) "invocations",
        count (evidence {} (d1SignedBy "aria-scheduling-agent-host") gated) "call_statements"] == [4, 4]
#guard [count (evidence {} middleHopRevoked gated) "invocations",
        count (evidence {} middleHopRevoked gated) "call_statements"] == [4, 1]
-- without the gate, a refused call leaves nothing: the packet is unchanged
#guard count (evidence {} (d1SignedBy "aria-scheduling-agent-host")) "invocations" == 0
-- The revocation model on the gated packets: the refused booking under revoked
-- d-1 is in the packet, so the evidence of the attempt is violated (I6), as AMEP has it.
#guard (verdict (evidence {} middleHopRevoked gated) gated).toOption == some ("violated", "I6")
#guard (verdict (evidence {} correctRunFlat gated) gated).toOption == some ("preserved", "-")

end AgentActivity.HiringRun
