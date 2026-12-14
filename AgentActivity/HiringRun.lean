import Lean.Data.Json
import AgentActivity.Machine
import AgentActivity.UseCase
import AgentActivity.AmepJson

/-!
# The hiring run as a machine, and the evidence it leaves

**In brief.** The hiring flow as a run. A machine whose events are m-1, d-1,
revocations, B's invocations and the performers' executions; its PEP decides
each invocation with the chain checks and the act's goal. Runs can have no PEP
(a subverted B). `evidence` maps a trace to the AMEP packet it leaves (chain,
invocations, effects, revocations; facts and the other extensions not yet), and
the packet is decoded with `AmepJson` and judged by the revocation model: the
correct run is preserved; d-1 revoked before the booking is refused by the PEP
(preserved), and with no PEP is `violated` (I6); d-1 revoked between the call
and T's execution is `violated` (I6) on one shared clock with every party
honest. With per-key clocks: unresolved (I6) when the keys are different
operators' and no window is declared, and preserved `within_window` with a
window over `L + 2(ε + ε)`; the bound is tight (a window of exactly that is
unresolved). `pep_latency_order`: with the PEP on and T executing within `L` of
the call, in every run whose times do not run backwards, every forwarded call is
no later than any revocation of its chain and every execution at most `L` after
it. The packets were signed with the test-key derivation of AMEP's vectors and
run through AMEP's Python and npm verifiers at 0.3.7, 0.3.8 and 0.3.9: the 0.3.9
verifiers agree with `expect` on all 118, and the 0.3.7 and 0.3.8 verifiers
differ only on Acme's revocation of d-1, which they count and 0.3.9 sets aside
(recorded per run as `model.expect_0.3.7_0.3.8`). Who may sign a delegation
(strict X15 under X13: the key resolves to the parent's holder or the root
principal) and who may act (X16) are in the PEP, and `pep_calls_ok` proves them
of every forwarded call in every run. d-1 signed by H or A is allowed; by B, by
Acme's issuing key (m-1's `issuer`) or by the folder's `issuer-1` (no
controller) refused. AMEP 0.3.9 agrees on B (`violated` I1) and admits the other
two (§5.5 rule 1 admits the root issuer, and skips keys with no controller); the
case each way is set out in the file ("Should X15 admit the root mandate's
issuer?"). With `Deployment.gate` the PEP records its decisions, bound to the
call and chain (AMEP 0.3.9 §5.13.2), and a `not_executed` statement for each
refused call; AMEP still judges the refused attempt's authority (`violated` I1
or I6 beside the deny). H has standing to revoke d-1 under 0.3.9 (a guard checks
the revocation counts); a revocation signed by Acme's issuing key has none (Acme
is m-1's `issuer` but signed nothing on the chain), so 0.3.9 sets it aside and
the executed booking is preserved, while the run model's PEP still refuses it.
**Core and profiles.** The PEP is `core ∧ profile`. The core is what no
deployment may drop (narrowing to a mandate, the claims presented, no node
revoked by a signer with standing, the act's goal, so every substitution, the
actor as holder, and the loosest signer rule any profile may choose). A
`Profile` is an organisation's choices on top: who may sign (root issuer, keys
that resolve to nobody), whether the actor's key must resolve, whether any
revocation is honoured, whether reads must name their records (X9), and the
deployment's obligations (gate, independent observers, declared skews, the
window rule; `Profile.admits`). A field can only add a check. `pep_calls_ok` and
`pep_latency_order` hold for every profile; `forwarded_mono`: a stricter profile
forwards a subset on every trace. `model` (the model's choices) and `amep039`
(AMEP 0.3.9's) are not ordered; `profileDiff` lists every call on the scenario
runs where they differ: reads through a view, d-1 signed by the root issuer or
an unresolvable key, and a revocation without standing. The profile's name is
written into the root mandate as `x-profile` (an extension member AMEP ignores),
a proposal for how a verifier would learn which rules apply. **Refused
substitutions.** Four calls B could make with the real signed facts (an
interviewer not on the panel, another employee's calendar, another slot than the
candidate chose, the interviewer of another interview), each refused by the core
under every profile. With no PEP, AMEP sees the two that change the resource
(`violated` I2, as the model's `scopeFindings` reads the packet) and not the two
that change only an argument (`preserved`): AMEP has no member that ties an
argument's value to the signed facts it should equal, so a swap that changes
only an argument passes; the model refuses the call. With `Deployment.facts` the
invocations carry the arguments and the facts as extension members (`x-call`,
`x-facts`), which AMEP ignores.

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
is signed afterwards, with the keys of the delegation-continuity folder's
`keys.json` (AMEP's `interop/w3c-agent-identity/delegation-continuity/`, the same
material as the draft test folder proposed to the W3C Agent Identity Registry
Protocol Community Group in w3c-cg/agent-identity#8; the CG has not adopted
AMEP). The decoder
counts an object with a `proof` as signed, as the model's signature premise has
it.

**What the packet leaves out.** The facts and `fact_refs` (EXT X3, X5) as AMEP
members (with `Deployment.facts` they ride along as extension members, `x-call`
and `x-facts`, which AMEP ignores: see "Refused substitutions"), views and
typing (X9), data flows (X6), caveats (X7), contracts (X12), proposals (X14),
statuses and approvals. The packet is the core AMEP chain, invocations and
effects, with paths written as AMEP resource strings; with `Deployment.gate`
it also carries the gate's decisions and call statements ("The gate's
records").

**Deployments: operators and independent receipts.** Who operates each
service, and whether a receipt from another principal confirms an effect, are
facts of the deployment, not of the run: the same run leaves different
evidence under different deployments (`Deployment`). AMEP judges them under
I10, observer independence: a shared write or external send recorded only by a
service of the agent's own operator is `unresolved`. I10 is largely orthogonal
to acting correctly: it concerns what the output of a run shows. The run's PEP
can require independent observers (`Profile.requireIndependentObservers`), and
the after-the-fact verifier (`Evidence.lean`) judges I10 on the packets; the
revocation verdict used in "The loop" ignores operators except for clocks. The
default deployment (`saas`) has each service run by its own operator, as the
delegation-continuity folder has the calendar; `inHouse` has Acme run the ATS and the
emailer, with the candidate's mail provider confirming the offer (the shape of
the delegation-continuity folder's vector
`aria-receipt-from-another-principal`).

**Core and profiles.** The PEP is `core ∧ profile` (`St.pepAllows`). The core
(`St.coreAllows`) is what no deployment may drop: the chain narrows to a
mandate, the act presents its claims, no node is revoked by a signer with
standing, the act's goal holds (so every substitution is refused), the actor
is the holder of the node it cites, and the signers pass the loosest rule any
profile may choose. A `Profile` names the choices an organisation makes on top:
who may sign a delegation, whether the actor's key must resolve, whether any
revocation is honoured, whether reads must name their records, and the
deployment's obligations (the gate, independent observers, declared skews, the
window rule). A field can only add a check. The run theorems hold for every
profile (`pep_calls_ok`, `pep_latency_order`); a stricter profile forwards less
on every trace (`forwarded_mono`); `model` (the model's choices) and `amep039`
(AMEP 0.3.9's) are not ordered, and where they differ on the scenario runs is
listed in full (`profileDiff`). The profile's name goes in the root mandate as
`x-profile`, a proposal for how a verifier would learn which rules apply.

**The loop.** The revocation model's verdict is computed on the evidence by
decoding it with `AmepJson`, the decoder AMEP's own vectors validate: run →
packet → verdict, all in Lean. The guards show the correct run preserved; d-1,
the middle hop, revoked before the booking: refused by the PEP, so the evidence
is preserved; and the same with no PEP: the booking executes and the evidence
is `violated` (I6).

Two verdicts are computed on the evidence. `verdict` here is the revocation
fragment (`Revocation.Packet.verdictWith`, I6, I7 and time validity), one
invocation at a time. The after-the-fact verifier for whole packets is
`Evidence.lean` (`lake exe amep-runs-check`), with the same choices as
`Evidence.Choices`. The PEP's own checks below (`signerFindings`,
`scopeFindings`) are the runtime side: what the PEP refuses before a call is
sent.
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

/-- A read names its records in the grant directly (`PlainCovered`), not through
    a view (X9). Other acts: no condition. -/
def Act.namedOk : Act → Bool
  | .read i => decide i.PlainCovered
  | _ => true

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

The parties' identifiers, as in the delegation-continuity folder's `USE-CASE.md`, and each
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
  /-- A mandate's `issuer`: the organisation that issued it. -/
  issuer : Option String := none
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

/-- **A profile: the choices a deployment makes on top of the core.** Each field
    is one choice point, and each can only add a check to the core PEP
    (`St.coreAllows`): the PEP is `core ∧ profile` (`St.pepAllows`), so no field
    can loosen the core. The defaults are the model's own choices (`model`).

    The PEP's choices:
    * `rootIssuerMaySign`: the root mandate's `issuer` may sign a delegation
      (AMEP §5.5 rule 1 admits it; X15 does not);
    * `unresolvedSignerPasses`: a delegation signed by a key that resolves to no
      party passes (AMEP skips rule 1 without a controller; X13 refuses it);
    * `actorKeyMustResolve`: the key a call is signed with must resolve to the
      actor (X13; AMEP §5.8.4 checks it only where the key set names a controller);
    * `honourAnyRevocation`: the PEP honours a revocation from any signer, not
      only one with standing over the node (AMEP 0.3.9 §5.12.5 counts only the
      latter; the core honours those);
    * `namedRecordsOnly`: a read must name its records in the grant, not reach
      them through a view (X9 allows views; AMEP gives a read through a view
      `violated`, I2).

    The deployment's obligations, checked of a `Deployment` (`Profile.admits`),
    not by the PEP: the gate records its decisions; shared writes and sends are
    observed by services of another operator than the agent's (I10); every key
    declares its skew; every node's window is wider than `L + 2(ε + ε)` (the
    premise of `Revocation.honest_no_I6`).

    The name is written into the root mandate as `x-profile` (an extension
    member, which AMEP verifiers ignore, §5.2): a proposal, not AMEP, for how a
    verifier would learn which rule set the deployment chose. AMEP §14 already
    has profiles that "MAY tighten, but MUST NOT loosen" the core; it selects
    them by domain, not by a member of the evidence.

    The after-the-fact verifier has the same choices as settings
    (`Evidence.Choices`): `rootIssuerMaySign` and `unresolvedSignerPasses` by
    the same names, `honourAnyRevocation` as `anyRevocation`. -/
structure Profile where
  name                        : String := "aria-model"
  rootIssuerMaySign           : Bool := false
  unresolvedSignerPasses      : Bool := false
  actorKeyMustResolve         : Bool := true
  honourAnyRevocation         : Bool := true
  namedRecordsOnly            : Bool := false
  requireGate                 : Bool := false
  requireIndependentObservers : Bool := false
  requireDeclaredSkews        : Bool := false
  requireWindowRule           : Bool := false
deriving Repr

/-- The model's choices: strict X15 under X13, the actor's key resolved, every
    revocation honoured, reads through views allowed (X9). -/
def model : Profile := {}

/-- The loosest choices any profile may make: the core's own rules. -/
def Profile.core : Profile :=
  { name := "core", rootIssuerMaySign := true, unresolvedSignerPasses := true,
    actorKeyMustResolve := false, honourAnyRevocation := false }

/-- The PEP closest to AMEP 0.3.9's rules: the root issuer may sign, unresolved
    keys pass, the actor's key is checked only where it resolves, only
    revocations with standing count, and reads name their records. -/
def amep039 : Profile := { Profile.core with name := "amep-0.3.9", namedRecordsOnly := true }

/-- AMEP 0.3.9's rules, and a deployment whose honest runs leave `preserved`
    evidence: independent observers, declared skews, the window rule. -/
def honestEvidence : Profile :=
  { amep039 with
    name := "amep-0.3.9+honest-evidence", requireIndependentObservers := true,
    requireDeclaredSkews := true, requireWindowRule := true }

structure Config where
  pep : Bool := true
  /-- T executes a forwarded invocation only within `L` of the call (a deadline
      on the invocation, enforced by the performer). -/
  latency : Option Time := none
  /-- The deployment's choices on top of the core PEP. -/
  profile : Profile := model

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

/-- **Standing to revoke** (AMEP 0.3.9 §5.12.5, as the run model has it): the
    revoking key resolves to a party (X13) that signed `tg` or one of its
    ancestors, or that is the root mandate's principal. `c` is the chain, leaf
    first. -/
def standingOn (c : List NodeRec) (tg sg : String) : Bool :=
  match controllerOf sg with
  | none => false
  | some k => (c.dropWhile (·.id != tg)).any (fun r => controllerOf r.signer == some k) ||
              (c.getLast?.bind (·.principal)) == some k

/-- A node of `id`'s chain is revoked at or before `t`: by any signer (`any`), or
    only by one with standing over it. -/
def St.revokedWith (s : St) (any : Bool) (id : String) (t : Time) : Bool :=
  let c := s.chain id
  c.any fun r => s.revoked.any fun (tg, sg, rt) =>
    tg == r.id && decide (rt ≤ t) && (any || standingOn c tg sg)

/-- **Who may sign a delegation**, one link: the key that signed `child` resolves
    to a party (X13), and that party is the holder of `parent` or the root
    mandate's principal (X15); the profile may also admit the root mandate's
    `issuer`, and a key that resolves to nobody. -/
def signerAdmitted (P : Profile) (root parent child : NodeRec) : Bool :=
  match controllerOf child.signer with
  | none => P.unresolvedSignerPasses
  | some k => k == parent.holder || root.principal == some k ||
              (P.rootIssuerMaySign && root.issuer == some k)

/-- Every delegation of a chain, given leaf first, is signed as the profile
    admits. Narrowing is the core's (`St.chainOk`). -/
def signersWith (P : Profile) (c : List NodeRec) : Bool :=
  match c.reverse with
  | [] => false
  | root :: rest => ((root :: rest).zip rest).all fun (p, ch) => signerAdmitted P root p ch

/-- **Who may act** (X16, AMEP §5.5 rule 2): the actor is the holder of the node
    the call cites; the key that signs the call resolves to the actor, or (where
    the profile allows) to nobody. -/
def actorWith (P : Profile) (c : List NodeRec) (actor : String) : Bool :=
  c.head?.map (·.holder) == some actor &&
  (match controllerOf (hostKey actor) with
   | some k => k == actor
   | none => !P.actorKeyMustResolve)

def callWith (P : Profile) (c : List NodeRec) (actor : String) : Bool :=
  signersWith P c && actorWith P c actor

/-- **The core PEP**: the rules no deployment may drop. The authority is a
    delegation whose chain narrows link by link to a mandate; the act presents
    exactly its claims; no node of the chain is revoked, at or before the act, by
    a signer with standing over it; the act's goal holds (its facts, so every
    substitution `UseCase.lean` refuses); and the signers and the actor pass the
    loosest rule any profile may choose (`Profile.core`). -/
def St.coreAllows (s : St) (auth : String) (a : Act) (actor : String) : Bool :=
  match s.node? auth with
  | none => false
  | some r => r.parent.isSome && s.chainOk auth && a.grant == r.claims &&
              !s.revokedWith false auth a.now && a.allowed &&
              callWith Profile.core (s.chain auth) actor

/-- **The profile's checks**, on top of the core. -/
def St.profileAllows (s : St) (P : Profile) (auth : String) (a : Act) (actor : String) : Bool :=
  !s.revokedWith P.honourAnyRevocation auth a.now && callWith P (s.chain auth) actor &&
  (!P.namedRecordsOnly || a.namedOk)

/-- The PEP's decision on an invocation: core and profile. -/
def St.pepAllows (s : St) (P : Profile) (auth : String) (a : Act) (actor : String := agentB) : Bool :=
  s.coreAllows auth a actor && s.profileAllows P auth a actor

def St.inv? (s : St) (id : String) : Option InvRec := s.invs.find? (·.id == id)

def decideEv (cfg : Config) (s : St) : Ev → Bool
  | .mandate .. | .delegate .. | .revoke .. => true
  | .invoke _ auth a actor => !cfg.pep || s.pepAllows cfg.profile auth a actor
  | .perform inv t => match s.inv? inv with
    | some r => r.forwarded && r.act.performer.isSome && !(s.done.any (·.1 == inv)) &&
        (match cfg.latency with | some L => decide (t ≤ r.act.now + L) | none => true)
    | none => false

def updateEv (cfg : Config) (s : St) (e : Ev) : St :=
  match e with
  | .mandate id c sg t => { s with nodes := s.nodes ++
      [{ id := id, parent := none, claims := c, signer := sg, t := t, holder := agentA,
         principal := some principal, issuer := some acmeOrg }] }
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

/-- The rules on signers and actors hold of every call the PEP forwarded, on the
    chain as it saw it at the call: the core's, and the profile's. -/
def CallsOk (P : Profile) (s : St) : Prop :=
  ∀ r ∈ s.invs, r.forwarded = true →
    callWith Profile.core r.seen r.actor = true ∧ callWith P r.seen r.actor = true

theorem pepAllows_callOk {s : St} {P : Profile} {auth : String} {a : Act} {actor : String}
    (h : s.pepAllows P auth a actor = true) :
    callWith Profile.core (s.chain auth) actor = true ∧ callWith P (s.chain auth) actor = true := by
  unfold St.pepAllows St.coreAllows St.profileAllows at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1.2, h.2.1.2⟩

/-- **Who may sign, who may act**, for every profile. With the PEP on, in every
    run (no admission needed): every call the PEP forwarded rests on a chain
    whose delegations are signed as the core and the profile admit, and its
    actor is the holder of the node it cites (X16). Under `model` that is strict
    X15 under X13: each delegation's key resolves to the parent's holder or to
    the root mandate's principal. -/
theorem pep_calls_ok (cfg : Config) (hp : cfg.pep = true) (tr : List Ev) :
    CallsOk cfg.profile ((system cfg).run (system cfg).init tr) := by
  apply Machine.run_inv (system cfg) (I := CallsOk cfg.profile)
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

/-! ### Profiles are ordered: a stricter profile forwards less

`Q.AtLeast P`: wherever `Q`'s checks pass, `P`'s do. Then on the same trace the
two PEPs see the same chains and revocations (the PEP's decision reads only
those), so every call `Q` forwards, `P` forwards (`forwarded_mono`). The order
on the fields (`Stricter`) gives it (`stricter_atLeast`), and every profile is
at least the core. `model` and `amep039` are not ordered: each is stricter than
the other somewhere (`model` on signers, the actor's key and revocations,
`amep039` on reads). -/

def Profile.AtLeast (Q P : Profile) : Prop :=
  ∀ (s : St) auth a actor, s.profileAllows Q auth a actor = true → s.profileAllows P auth a actor = true

/-- Field by field, `Q` adds every check `P` adds. -/
def Profile.Stricter (Q P : Profile) : Prop :=
  (Q.rootIssuerMaySign = true → P.rootIssuerMaySign = true) ∧
  (Q.unresolvedSignerPasses = true → P.unresolvedSignerPasses = true) ∧
  (P.actorKeyMustResolve = true → Q.actorKeyMustResolve = true) ∧
  (P.honourAnyRevocation = true → Q.honourAnyRevocation = true) ∧
  (P.namedRecordsOnly = true → Q.namedRecordsOnly = true)

instance (Q P : Profile) : Decidable (Q.Stricter P) := by unfold Profile.Stricter; exact inferInstance

theorem signerAdmitted_mono {Q P : Profile} (h : Q.Stricter P) (root p ch : NodeRec)
    (hq : signerAdmitted Q root p ch = true) : signerAdmitted P root p ch = true := by
  obtain ⟨h1, h2, -, -, -⟩ := h
  unfold signerAdmitted at hq ⊢
  split at hq <;> rename_i heq <;> simp only [heq] at *
  · exact h2 hq
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hq ⊢
    rcases hq with (hq | hq) | ⟨hi, hq⟩
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨h1 hi, hq⟩

theorem signersWith_mono {Q P : Profile} (h : Q.Stricter P) (c : List NodeRec)
    (hq : signersWith Q c = true) : signersWith P c = true := by
  unfold signersWith at hq ⊢
  split at hq
  · simp at hq
  · rename_i root rest _
    simp only [List.all_eq_true] at hq ⊢
    exact fun x hx => signerAdmitted_mono h root x.1 x.2 (hq x hx)

theorem actorWith_mono {Q P : Profile} (h : Q.Stricter P) (c : List NodeRec) (actor : String)
    (hq : actorWith Q c actor = true) : actorWith P c actor = true := by
  obtain ⟨-, -, h3, -, -⟩ := h
  unfold actorWith at hq ⊢
  simp only [Bool.and_eq_true] at hq ⊢
  refine ⟨hq.1, ?_⟩
  have := hq.2
  split at this <;> rename_i heq <;> simp only [heq] at *
  · exact this
  · cases hP : P.actorKeyMustResolve
    · rfl
    · simp [h3 hP] at this

theorem revokedWith_mono {s : St} {x y : Bool} (hxy : x = true → y = true) (id : String) (t : Time)
    (hx : s.revokedWith x id t = true) : s.revokedWith y id t = true := by
  unfold St.revokedWith at hx ⊢
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hx ⊢
  obtain ⟨r, hr, rv, hrv, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨r, hr, rv, hrv, ⟨h1, h2⟩, h3.imp_left hxy⟩

theorem stricter_atLeast {Q P : Profile} (h : Q.Stricter P) : Q.AtLeast P := by
  intro s auth a actor hq
  have h4 := h.2.2.2.1
  have h5 := h.2.2.2.2
  unfold St.profileAllows at hq ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hq ⊢
  obtain ⟨⟨hr, hc⟩, hn⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hP : s.revokedWith P.honourAnyRevocation auth a.now
    · rfl
    · simp [revokedWith_mono h4 auth a.now hP] at hr
  · unfold callWith at hc ⊢
    simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨signersWith_mono h _ hc.1, actorWith_mono h _ _ hc.2⟩
  · rcases hn with hn | hn
    · cases hP : P.namedRecordsOnly
      · exact Or.inl rfl
      · simp [h5 hP] at hn
    · exact Or.inr hn

-- Every named profile adds to the core; neither of `model` and `amep039` is
-- stricter than the other; `honestEvidence` makes the same PEP choices as `amep039`.
#guard decide (model.Stricter Profile.core) && decide (amep039.Stricter Profile.core)
#guard !decide (model.Stricter amep039) && !decide (amep039.Stricter model)
#guard decide (honestEvidence.Stricter amep039) && decide (amep039.Stricter honestEvidence)

/-- The PEP's decision reads only the chains and the revocations. -/
def St.authState (s : St) : St := { nodes := s.nodes, revoked := s.revoked }

theorem node?_authState (s : St) (id : String) : s.node? id = s.authState.node? id := rfl
theorem chainFrom_authState (s : St) : ∀ (n : Nat) (id : String),
    s.chainFrom n id = s.authState.chainFrom n id
  | 0, _ => rfl
  | n + 1, id => by
    simp only [St.chainFrom, ← node?_authState]
    split <;> simp [chainFrom_authState s n]
theorem chain_authState (s : St) (id : String) : s.chain id = s.authState.chain id :=
  chainFrom_authState s _ id
theorem chainOk_authState (s : St) (id : String) : s.chainOk id = s.authState.chainOk id := by
  unfold St.chainOk; rw [chain_authState]; rfl
theorem revokedWith_authState (s : St) (b : Bool) (id : String) (t : Time) :
    s.revokedWith b id t = s.authState.revokedWith b id t := by
  unfold St.revokedWith; rw [chain_authState]; rfl

theorem coreAllows_authState (s : St) (auth : String) (a : Act) (actor : String) :
    s.coreAllows auth a actor = s.authState.coreAllows auth a actor := by
  unfold St.coreAllows
  rw [node?_authState s auth, chainOk_authState s auth, revokedWith_authState s false,
    chain_authState s auth]

theorem profileAllows_authState (s : St) (P : Profile) (auth : String) (a : Act) (actor : String) :
    s.profileAllows P auth a actor = s.authState.profileAllows P auth a actor := by
  unfold St.profileAllows
  rw [revokedWith_authState s, chain_authState s auth]

/-- Two runs of the same trace under two PEPs: the same chains and revocations,
    and the same calls in the same order, each forwarded by the second whenever
    by the first. -/
def SameAuth (sQ sP : St) : Prop :=
  sQ.nodes = sP.nodes ∧ sQ.revoked = sP.revoked ∧ sQ.invs.length = sP.invs.length ∧
  ∀ x ∈ sQ.invs.zip sP.invs, x.1.id = x.2.id ∧ x.1.act = x.2.act ∧ x.1.actor = x.2.actor ∧
    (x.1.forwarded = true → x.2.forwarded = true)

theorem sameAuth_step {cQ cP : Config} (hQ : cQ.pep = true) (hP : cP.pep = true)
    (hQP : cQ.profile.AtLeast cP.profile) {sQ sP : St} (e : Ev) (h : SameAuth sQ sP) :
    SameAuth (updateEv cQ sQ e) (updateEv cP sP e) := by
  obtain ⟨hn, hr, hl, hz⟩ := h
  cases e with
  | mandate id c sg t => exact ⟨by simp [updateEv, hn], hr, hl, hz⟩
  | delegate id p c sg t dl => exact ⟨by simp [updateEv, hn], hr, hl, hz⟩
  | revoke tg sg t => exact ⟨hn, by simp [updateEv, hr], hl, hz⟩
  | invoke id auth a act =>
    refine ⟨hn, hr, by simp [updateEv, hl], ?_⟩
    simp only [updateEv]
    rw [List.zip_append hl]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hz x hx
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
      subst hx
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [decideEv, hQ, hP, Bool.not_true, Bool.false_or]
      intro hf
      have hA : sQ.authState = sP.authState := by simp [St.authState, hn, hr]
      unfold St.pepAllows at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      refine ⟨?_, hQP sP auth a act ?_⟩
      · rw [coreAllows_authState, hA, ← coreAllows_authState] at hf; exact hf.1
      · rw [profileAllows_authState, hA, ← profileAllows_authState] at hf; exact hf.2
  | perform inv t =>
    simp only [updateEv]
    split <;> split <;> exact ⟨hn, hr, hl, hz⟩

/-- **Monotonicity.** If `Q` is at least as strict as `P`, then on every trace,
    with both PEPs on: the two runs issue the same chains and revocations and
    record the same calls in the same order, and every call `Q`'s PEP forwards,
    `P`'s forwards. (What is executed can differ: only forwarded calls run.) -/
theorem forwarded_mono (Q P : Profile) (hQP : Q.AtLeast P) (LQ LP : Option Time) (tr : List Ev) :
    SameAuth ((system { latency := LQ, profile := Q }).run (system { latency := LQ, profile := Q }).init tr)
      ((system { latency := LP, profile := P }).run (system { latency := LP, profile := P }).init tr) := by
  have key : ∀ (tr : List Ev) (sQ sP : St), SameAuth sQ sP →
      SameAuth ((system { latency := LQ, profile := Q }).run sQ tr)
        ((system { latency := LP, profile := P }).run sP tr) := by
    intro tr
    induction tr with
    | nil => intro sQ sP h; exact h
    | cons e es ih =>
      intro sQ sP h
      exact ih _ _ (sameAuth_step (cQ := { latency := LQ, profile := Q })
        (cP := { latency := LP, profile := P }) rfl rfl hQP e h)
  exact key tr _ _ ⟨rfl, rfl, rfl, by simp [system]⟩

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
  /-- Each invocation also carries the call's arguments as B sent them
      (`x-call`, EXT X5) and the signed facts the PEP checked them against
      (`x-facts`, EXT X3; values and paths, signatures left out). Both are
      extension members: AMEP verifiers ignore them (§5.2), so they change no
      verdict; they are what a reader needs to see a substitution AMEP's own
      members don't show. -/
  facts           : Bool := false
  /-- With the gate: the operator of the tool a refused call targeted also signs
      a `not_executed` statement for it, for each refused call declared
      `write_shared` or above (`Deployment.toolOperator`). Its key is the operator's
      own (role `observer`, its own `operator`), not the service's receipt key
      and not Acme's, so the statement meets I10 (§5.14 rule 5) where the
      gateway's alone does not. The gateway's statement stays beside it. -/
  toolConfirmsRefusals : Bool := false
  /-- The mail provider's receipt records a body that differs from the
      emailer's by one member, `"released": []`: the same send, written down
      differently. AMEP reads receipts with different bodies as different
      effects (§10.2), so it no longer corroborates the emailer's (I10). -/
  mailReceiptDiffers : Bool := false
  /-- Key naming: the id each key is published under, from the model's id
      (`proof.kid` in the packet, and the key set's ids). `none`: the model's own
      ids. Only the names change: a key's roles, operator, controller, skew and
      clock offset are still those of the model's id. For one key set that holds
      several deployments' keys (`cgKeys`). -/
  kidName : Option (String → String) := none

/-- The id a key is published under in this deployment (`Deployment.kidName`). -/
def Deployment.kid (dep : Deployment) (k : String) : String :=
  match dep.kidName with
  | some f => f k
  | none => k

/-- Each service run by its own operator. -/
def saas : Deployment := {}

/-- Acme runs the ATS and the emailer; the candidate's mail provider, another
    principal, confirms the offer. -/
def inHouse : Deployment :=
  { atsOperator := acmeOrg, emailerOperator := acmeOrg, mailReceipt := true }

/-- `inHouse`, with the mail provider's receipt recording `"released": []` as
    well: a body that differs from the emailer's (two observers recording different bodies do not corroborate each
    other: AMEP §8, I10). -/
def inHouseReceiptDiffers : Deployment := { inHouse with mailReceiptDiffers := true }

/-- Milliseconds as a JSON number of seconds: an integer when whole, else with
    three decimals (exact, as `AmepJson` reads it). -/
def jMs (ms : Int) : Json :=
  if ms % 1000 == 0 then toJson (ms / 1000) else Json.num ⟨ms, 3⟩

/-- True time `t` (s) as the key `kid` reports it. -/
def Deployment.at (dep : Deployment) (kid : String) (t : Time) : Json :=
  jMs (t * 1000 + dep.offset kid)

/-- A path as an AMEP 0.3 resource string: the segments joined by `/`. AMEP
    0.3.9 accepts only strings (§5.3, §6.2); a path as an array is EXT X2. The join is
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

/-- A mandate names its principal, its issuer (Acme, the organisation), its
    holder, and the profile the deployment chose (`x-profile`, an extension
    member: AMEP verifiers ignore it); a delegation names its holder
    (`delegate`, required by X15). -/
def jNode (dep : Deployment) (prof : String) (r : NodeRec) : Json :=
  match r.parent with
  | none => Json.mkObj ([("id", Json.str r.id), ("kind", "mandate"),
      ("principal", (r.principal.getD principal : String)), ("issuer", acmeOrg),
      ("subject_agent", r.holder), ("claims", jClaims r.claims), ("x-profile", Json.str prof)] ++
      jWindow dep ++ [("proof", proof r.signer)])
  | some p => Json.mkObj ([("id", Json.str r.id), ("kind", "delegation"), ("parent", p),
      ("delegate", r.holder), ("claims", jClaims r.claims)] ++ jWindow dep ++ [("proof", proof r.signer)])

/-- An interval as `[start, stop]`. -/
def jIv (v : Interval) : Json := Json.arr #[toJson v.start, toJson v.stop]

/-- A signed fact as the PEP checked it: its path, type, value and issuing
    provider (the signature is left out). -/
def jFact {α : Type} (f : Signed α) (v : Json) : Json :=
  Json.mkObj [("path", jPath f.path), ("type", Json.str f.type), ("value", v), ("iss", Json.str f.iss)]

/-- The call's arguments, as B sent them (EXT X5). -/
def Act.xCall : Act → Json
  | .setInterviewer i => Json.mkObj [("interviewer", Json.str i.chosen.id)]
  | .read i => Json.mkObj [("read", jPath i.read)]
  | .offer i => Json.mkObj [("interview", Json.str i.args.interview.id),
      ("candidate", Json.str i.args.candidate.id), ("slots", Json.arr (i.args.slots.map jIv).toArray)]
  | .book i => Json.mkObj [("interview", Json.str i.args.interview.id), ("slot", jIv i.args.slot),
      ("candidate", Json.str i.args.candidate.id), ("interviewer", Json.str i.args.interviewer.id)]

/-- The signed facts the PEP checks the call against (EXT X3, X5). -/
def Act.xFacts : Act → List Json
  | .setInterviewer i => [jFact i.panel (Json.str i.panel.value.id)]
  | .read i => i.hops.map fun h => jFact h (Json.str h.value)
  | .offer i => [jFact i.candidate (Json.str i.candidate.value.id)]
  | .book i => [jFact i.candidate (Json.str i.candidate.value.id), jFact i.slot (jIv i.slot.value),
      jFact i.panel (Json.str i.panel.value.id),
      jFact i.chain.interviewer (Json.str i.chain.interviewer.value.id)]

def jInvocation (dep : Deployment) (r : InvRec) : Json :=
  Json.mkObj ([("id", Json.str r.id), ("kind", "invocation"), ("authority_ref", Json.str r.authority),
    ("interpretation_ref", Json.str r.act.interp.1), ("actor", Json.str r.actor),
    ("t", dep.at (hostKey r.actor) r.act.now),
    ("declared", Json.mkObj [("action", Json.str r.act.action), ("resource", jPath r.act.resource),
                             ("effect", EffectClass.name r.act.effect)])] ++
    (if dep.facts then [("x-call", r.act.xCall), ("x-facts", Json.arr r.act.xFacts.toArray)] else []) ++
    [("proof", proof (hostKey r.actor))])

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

/-- The operator of the tool a call targets: its key and the operator's id. -/
def Deployment.toolOperator (dep : Deployment) (a : Act) : Option (String × String) :=
  a.performer.bind fun (svc, _) =>
    if svc == "service:ats.acme.example" then some ("aria-ats-operator", dep.atsOperator)
    else if svc == "service:hris.acme.example" then some ("aria-hris-operator", dep.hrisOperator)
    else if svc == "service:comm.acme.example" then some ("aria-emailer-operator", dep.emailerOperator)
    else if svc == "service:calendar.acme.example" then
      some ("aria-calendar-operator", "did:aria:calendar-saas.example:org")
    else none

/-- Declared `write_shared` or above: where §5.14 rule 5 asks for an observer
    other than the actor (I10). -/
def highImpact : EffectClass → Bool
  | .read | .write_local => false
  | _ => true

/-- The tool operator's statement that a refused call never reached its tool
    (§5.14), under `Deployment.toolConfirmsRefusals`. -/
def jToolNotExecuted (dep : Deployment) (r : InvRec) : List Json :=
  if dep.toolConfirmsRefusals && highImpact r.act.effect then
    match dep.toolOperator r.act with
    | some (kid, op) => [Json.mkObj [("id", "cs" ++ (r.id.drop 1).toString ++ "-tool"),
        ("kind", "call_statement"), ("invocation", r.id),
        ("observed_by", Json.str op), ("disposition", "not_executed"),
        ("effect_count", (0 : Nat)), ("dispatched", false),
        ("t", dep.at kid r.act.now), ("invocation_digest", ""),
        ("proof", proof kid)]]
    | none => []
  else []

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
      ("executed", Json.mkObj (([("action", r.act.action), ("resource", jPath r.act.resource),
                               ("effect", EffectClass.name r.act.effect),
                               ("t", dep.at "aria-mail-provider" t)] : List (String × Json)) ++
                              (if dep.mailReceiptDiffers then [("released", Json.arr #[])] else []))),
      ("proof", proof "aria-mail-provider")]
  | _ => none

def jRevocation (dep : Deployment) (tg sg : String) (t : Time) : Json :=
  Json.mkObj [("kind", "revocation"), ("target", tg), ("t", dep.at sg t), ("proof", proof sg)]

/-- Every `proof.kid` in a packet, renamed by `f`. -/
partial def renameKids (f : String → String) : Json → Json
  | .obj kvs => Json.mkObj <| kvs.toList.map fun (k, v) =>
      (k, if k == "proof" then
            match v.getObjValAs? String "kid" with
            | .ok kid => v.setObjVal! "kid" (Json.str (f kid))
            | .error _ => v
          else renameKids f v)
  | .arr a => .arr (a.map (renameKids f))
  | j => j

/-- The packet a run leaves, from the state it reaches, with the model's key ids. -/
def evidenceOf (s : St) (dep : Deployment := saas) (prof : String := model.name) : Json :=
  let fwd := if dep.gate then s.invs else s.invs.filter (·.forwarded)
  let gate : List (String × Json) := if dep.gate then
      [("decisions", Json.arr (s.invs.map jDecision).toArray),
       ("call_statements", Json.arr ((s.invs.filter (!·.forwarded)).flatMap
          (fun r => jNotExecuted dep r :: jToolNotExecuted dep r)).toArray)]
    else []
  Json.mkObj <| ([] : List (String × Json)) ++ [
    ("amep_version", Json.str "0.3"),     -- grants (§5.3) need 0.3; so do v2 proofs
    ("mandates", Json.arr ((s.nodes.filter (·.parent.isNone)).map (jNode dep prof)).toArray),
    ("delegations", Json.arr ((s.nodes.filter (·.parent.isSome)).map (jNode dep prof)).toArray),
    ("interpretations", Json.arr ((fwd.map (·.act.interp)).eraseDups.map
      (fun (id, ad) => jInterpretation id ad)).toArray),
    ("invocations", Json.arr (fwd.map (jInvocation dep)).toArray),
    ("effects", Json.arr (s.done.flatMap (fun (id, t) => match s.inv? id with
      | none => []
      | some r => (jEffect dep r t).toList ++
          (if dep.mailReceipt then (jMailReceipt dep r t).toList else []))).toArray),
    ("revocations", Json.arr (s.revoked.map fun (tg, sg, t) => jRevocation dep tg sg t).toArray)] ++ gate

/-- The packet of a run, its keys named as the deployment names them
    (`Deployment.kidName`). -/
def evidence (cfg : Config) (tr : List Ev) (dep : Deployment := saas) : Json :=
  let j := evidenceOf ((system cfg).run (system cfg).init tr) dep cfg.profile.name
  match dep.kidName with
  | some f => renameKids f j
  | none => j

/-- The key set. Keys the delegation-continuity folder already has keep its ids, roles,
    operators and controllers (`issuer-1`, B's host, the calendar); the others are
    new parties' keys in the same style. Public keys are added when the packet is
    signed: each is the folder's deterministic test key for its id. The ids are
    as the deployment names them (`Deployment.kid`). -/
def keySet (dep : Deployment := saas) : Json :=
  let k (kid : String) (roles : List String) (op ctl : Option String) :=
    (dep.kid kid, Json.mkObj ([("kid", Json.str (dep.kid kid)), ("alg", "Ed25519"), ("roles", jStrs roles)] ++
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
     else []) ++
    -- the tools' operators, which sign `not_executed` for refused calls
    (if dep.toolConfirmsRefusals then
      [("aria-ats-operator", dep.atsOperator), ("aria-hris-operator", dep.hrisOperator),
       ("aria-emailer-operator", dep.emailerOperator),
       ("aria-calendar-operator", "did:aria:calendar-saas.example:org")].map
        fun (kid, op) => k kid ["observer"] (some op) (some op)
     else []))

/-- The keys of the scenario. -/
def kids : List String :=
  ["issuer-1", "hr-lead", "aria-scheduling-agent-host", "aria-ats-service", "aria-hris-service",
   "aria-emailer-service", "aria-calendar-service", "aria-hiring-agent-host", "aria-acme-issuer",
   "aria-acme-gateway"]

/-- **The deployment's obligations under a profile**, given T's deadline `L` (in
    seconds): the gate records its decisions; the services that record shared
    writes and sends are run by another operator than Acme, which runs the
    agents' hosts (I10); every key declares its skew; every node's window is
    wider than `L + 2(ε + ε)` for the largest declared skew ε (the premise of
    `Revocation.honest_no_I6`). -/
def Profile.admits (P : Profile) (dep : Deployment) (L : Option Time) : Bool :=
  let ε := kids.foldl (fun m k => max m ((dep.skew k).getD 0)) 0
  (!P.requireGate || dep.gate) &&
  (!P.requireIndependentObservers ||
    [dep.atsOperator, dep.emailerOperator].all (· != acmeOrg)) &&
  (!P.requireDeclaredSkews || kids.all fun k => (dep.skew k).isSome) &&
  (!P.requireWindowRule || match L, dep.window with
    | some L, some w => decide (w > L * 1000 + 4 * ε)
    | _, _ => false)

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

AMEP 0.3.9 has no views (EXT X9): the read of the interviewer's free time,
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
#guard offerReceipts (evidence {} correctRunFlat inHouseReceiptDiffers) == 2
#guard evidence {} correctRunFlat inHouseReceiptDiffers != evidence {} correctRunFlat inHouse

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

/-- A revocation the PEP of profile `P` honours, on the chain it saw: one with
    standing over the node (the core), or any, if `P` honours any. -/
def Honoured (P : Profile) (r : InvRec) (rv : String × String × Time) : Prop :=
  (P.honourAnyRevocation || standingOn r.seen rv.1 rv.2.1) = true

/-- The run invariant: each recorded call happened at an event's time; a
    forwarded call is no later than any revocation of its chain the PEP
    honours; an execution is of a forwarded call, at most `L` after it. -/
def RunInv (P : Profile) (L : Time) (s : St) (h : List (Ev × Bool)) : Prop :=
  (∀ r ∈ s.invs, ∃ x ∈ h, x.1.time = r.act.now) ∧
  (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → Honoured P r rv →
    r.act.now ≤ rv.2.2) ∧
  (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧ d.2 ≤ r.act.now + L)

theorem revokedWith_false {s : St} {any : Bool} {id : String} {t : Time}
    (h : s.revokedWith any id t = false) :
    ∀ rv ∈ s.revoked, rv.1 ∈ (s.chain id).map (·.id) →
      (any || standingOn (s.chain id) rv.1 rv.2.1) = true → t < rv.2.2 := by
  intro rv hrv hc hs
  unfold St.revokedWith at h
  simp only [List.any_eq_false, Bool.not_eq_true] at h
  obtain ⟨n, hn, hid⟩ := List.mem_map.mp hc
  have := h n hn
  obtain ⟨tg, sg, rt⟩ := rv
  have h2 := this (tg, sg, rt) hrv
  simp only at hid hs h2
  subst hid
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_false_imp, decide_eq_true_eq] at h2
  rcases Int.lt_or_le t rt with hlt | hle
  · exact hlt
  · simp [h2 hle] at hs

theorem pepAllows_live {s : St} {P : Profile} {auth : String} {a : Act} {actor : String}
    (h : s.pepAllows P auth a actor = true) :
    s.revokedWith P.honourAnyRevocation auth a.now = false := by
  unfold St.pepAllows St.profileAllows at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2.1.1

theorem runInv_step (P : Profile) (L : Time) (s : St) (h : List (Ev × Bool)) (e : Ev)
    (hA : Monotone (h.map (·.1)) e) (hI : RunInv P L s h) :
    RunInv P L ((system { latency := some L, profile := P }).update s e)
      (h ++ [(e, (system { latency := some L, profile := P }).decide s e)]) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have h1' : ∀ r ∈ s.invs, ∃ x ∈ h ++ [(e, (system { latency := some L, profile := P }).decide s e)],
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
    intro r hr hf rv hrv hc hh
    simp only [system, updateEv, List.mem_append, List.mem_singleton] at hrv
    rcases hrv with hrv | rfl
    · exact h2 r hr hf rv hrv hc hh
    · exact hle r hr
  | invoke id auth a act =>
    simp only [system, updateEv]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h1' r hr
      · simp at hr; subst hr
        exact ⟨(.invoke id auth a act, _), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · intro r hr hf rv hrv hc hh
      rcases List.mem_append.mp hr with hr | hr
      · exact h2 r hr hf rv hrv hc hh
      · simp at hr; subst hr
        simp only [decideEv, Bool.not_true, Bool.false_or] at hf
        exact Int.le_of_lt (revokedWith_false (pepAllows_live hf) rv hrv hc hh)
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

/-- **The run's half**, for every profile. With the PEP on and T executing within
    `L` of the call, in every run whose times do not run backwards: every
    forwarded call is no later than any revocation of its chain that the PEP
    honours (one with standing, in the core; any, if the profile honours any),
    and every execution is of a forwarded call and at most `L` after any such
    revocation. -/
theorem pep_latency_order (P : Profile) (L : Time) (tr : List Ev)
    (hA : Runtime.Machine.AdmittedFrom Monotone [] tr) :
    let m := system { latency := some L, profile := P }
    let s := m.run m.init tr
    (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → Honoured P r rv →
        r.act.now ≤ rv.2.2) ∧
    (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧
        ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → Honoured P r rv → d.2 ≤ rv.2.2 + L) := by
  have hI := (system { latency := some L, profile := P }).induction₀ Monotone (RunInv P L)
    (fun s h e hA hI => runInv_step P L s h e hA hI)
    (s := (system { latency := some L, profile := P }).init) (by simp [RunInv, system]) hA
  obtain ⟨_, h2, h3⟩ := hI
  refine ⟨h2, ?_⟩
  intro d hd
  obtain ⟨r, hr, hid, hf, ht⟩ := h3 d hd
  exact ⟨r, hr, hid, hf, fun rv hrv hc hh =>
    Int.le_trans ht (Int.add_le_add_right (h2 r hr hf rv hrv hc hh) L)⟩

/-- Under `model`, which honours every revocation: no forwarded call is later
    than any revocation of its chain, whoever signed it. -/
theorem pep_latency_order_model (L : Time) (tr : List Ev)
    (hA : Runtime.Machine.AdmittedFrom Monotone [] tr) :
    let m := system { latency := some L }
    let s := m.run m.init tr
    (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → r.act.now ≤ rv.2.2) ∧
    (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧
        ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → d.2 ≤ rv.2.2 + L) := by
  obtain ⟨h1, h2⟩ := pep_latency_order model L tr hA
  have hh : ∀ r rv, Honoured model r rv := fun _ _ => by simp [Honoured, model]
  exact ⟨fun r hr hf rv hrv hc => h1 r hr hf rv hrv hc (hh r rv),
    fun d hd => (h2 d hd).imp fun r ⟨a, b, c, e⟩ => ⟨a, b, c, fun rv hrv hc => e rv hrv hc (hh r rv)⟩⟩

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

**The rule**, under `model` (`signersWith`, `actorWith`; proved of every forwarded call by
`pep_calls_ok`). A delegation is signed by a key that resolves to a party
(X13), and that party is the holder of the delegation's parent or the root
mandate's principal (X15, strict). The call's actor is the holder of the node it
cites, signing with its own key (X16).

**The runs.** The correct run without views, with d-1 signed by:
* `hr-lead`: H, m-1's principal (the scenario, and a delegation signed by the
  root principal): allowed;
* `aria-hiring-agent-host`: A, m-1's holder: allowed;
* `aria-scheduling-agent-host`: B, d-1's own delegate (a self-issued delegation,
  as in the folder's `self-issued-delegation` vector): refused; AMEP 0.3.9 §5.5
  rule 1 also says `violated` (I1);
* `aria-acme-issuer`: Acme, m-1's `issuer`: refused by the strict rule; **AMEP
  admits it** (rule 1 allows the root mandate's `issuer`);
* `issuer-1`: the folder's issuing key, which names no controller: refused (X13:
  the key resolves to nobody); **AMEP admits it** (rule 1 is skipped where the
  key set names no controller).

And the correct run with A, not B, making the first call under d-1: refused;
AMEP §5.5 rule 2, `violated` (I2).

**Should X15 admit the root mandate's issuer?** The model keeps the strict rule
(`model`); AMEP 0.3.9 admits the issuer (`amep039`). The case each way:
* *For admitting it.* The issuer already signed the root, so it could have
  issued the same authority directly; deployments where an IAM system, not the
  person, issues every grant need it; AMEP does it, so the two would agree.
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
    rule (X13 and X15); otherwise AMEP 0.3.9 §5.5 (the root mandate's `issuer`
    admitted; skipped where the parent names no holder or the key no controller).
    A PEP-side check, read off the packet to show what the PEP's rule says of
    it; the after-the-fact verifier, which judges §5.5 within the whole of
    §10.2, is `Evidence.lean` (`Evidence.Full.attenuation`). -/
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

/-- Every key declares 0.5 s of clock skew, as AMEP asks of keys of different
    operators (§5.12.2): without it, B's effects 2,499 s before d-1's `exp` are
    `unresolved` (I2) under AMEP 0.3.9 whenever d-1's signer and the observer
    are different named operators, an artefact of the default bound, not of who
    signed. -/
def declared : Deployment := { saas with skew := fun _ => some 500 }
def declaredGated : Deployment := { declared with gate := true }
/-- The gate, and each refused write or send also confirmed by its tool's operator. -/
def declaredGatedConfirmed : Deployment := { declaredGated with toolConfirmsRefusals := true }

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

/-! ## Two profiles on the same runs: where `model` and `amep039` differ

Every scenario run, under the model's choices and under AMEP 0.3.9's, with the
PEP on. `profileDiff` lists the calls one PEP forwards and the other refuses:
(call, forwarded under `model`, forwarded under `amep039`). The table is the
whole of the disagreement on these runs; each row is a choice, not an error:

* reads through a view (X9): `model` forwards, `amep039` refuses (every run
  whose read is step 6 through the panel's view);
* d-1 signed by the root mandate's `issuer` (Acme's issuing key) or by a key that
  resolves to nobody (`issuer-1`): `model` refuses (strict X15 under X13),
  `amep039` forwards (§5.5 rule 1 admits the issuer, and is skipped without a
  controller);
* d-1 revoked by a signer without standing (Acme's issuing key): `model`
  honours it and refuses the booking, `amep039` does not count it and forwards.

Everything else agrees: the core decides it (B signing its own d-1, A acting
under d-1, H's revocation). -/

def profileDiff (tr : List Ev) : List (String × Bool × Bool) :=
  ((forwarded { profile := model } tr).zip (forwarded { profile := amep039 } tr)).filterMap
    fun ((i, m), (_, a)) => if m == a then none else some (i, m, a)

def scenarios : List (String × List Ev) :=
  [("correct run", correctRun), ("correct run, no views", correctRunFlat),
   ("middle hop revoked by H", middleHopRevoked), ("middle hop revoked by H, no views", middleHopRevokedFlat),
   ("middle hop revoked by Acme", middleHopRevokedByAcme), ("revoked in flight", revokedInFlight),
   ("d-1 by H", d1SignedBy "hr-lead"), ("d-1 by A", d1SignedBy "aria-hiring-agent-host"),
   ("d-1 by B", d1SignedBy "aria-scheduling-agent-host"),
   ("d-1 by Acme's issuer", d1SignedBy "aria-acme-issuer"), ("d-1 by issuer-1", d1SignedBy "issuer-1"),
   ("A acts under d-1", actorMismatch)]

#guard (scenarios.map fun (n, tr) => (n, profileDiff tr)) == [
  ("correct run", [("i-2", true, false)]),
  ("correct run, no views", []),
  ("middle hop revoked by H", [("i-2", true, false)]),
  ("middle hop revoked by H, no views", []),
  ("middle hop revoked by Acme", [("i-2", true, false), ("i-4", false, true)]),
  ("revoked in flight", []),
  ("d-1 by H", []), ("d-1 by A", []), ("d-1 by B", []),
  ("d-1 by Acme's issuer", [("i-1", false, true), ("i-2", false, true), ("i-3", false, true), ("i-4", false, true)]),
  ("d-1 by issuer-1", [("i-1", false, true), ("i-2", false, true), ("i-3", false, true), ("i-4", false, true)]),
  ("A acts under d-1", [])]

-- The profile both would accept, the meet, is stricter than each; on these runs
-- it forwards exactly what both forward.
def both : Profile := { model with name := "aria-model+named-records", namedRecordsOnly := true }
#guard decide (both.Stricter model) && decide (both.Stricter amep039)
#guard scenarios.all fun (_, tr) =>
  forwarded { profile := both } tr ==
    ((forwarded { profile := model } tr).zip (forwarded { profile := amep039 } tr)).map
      fun ((i, m), (_, a)) => (i, m && a)

-- The root mandate names the profile; AMEP's verdict and the revocation model's
-- are unchanged by the member (an `x-` member is ignored).
def mandateProfile (j : Json) : Option Json :=
  match j.getObjValD "mandates" with
  | .arr a => a[0]?.map (·.getObjValD "x-profile")
  | _ => none
#guard mandateProfile (evidence {} correctRunFlat) == some (Json.str "aria-model")
#guard mandateProfile (evidence { profile := amep039 } correctRunFlat) == some (Json.str "amep-0.3.9")
-- Under `amep039` the PEP forwards the calls under a d-1 Acme's issuer signed,
-- and the evidence is preserved, as AMEP has it (keys declaring their skew).
#guard (verdict (evidence { profile := amep039 } (d1SignedBy "aria-acme-issuer") declared) declared).toOption ==
  some ("preserved", "-")

-- d-1 revoked by Acme's issuing key, with no standing: under `amep039` the PEP
-- forwards the booking and the revocation model (on 0.3.9's rules) does not count
-- the revocation, so the evidence is preserved; `model` refuses the booking.
#guard forwarded { profile := amep039 } middleHopRevokedByAcme ==
  [("i-1", true), ("i-2", false), ("i-3", true), ("i-4", true)]
#guard (verdict (evidence { profile := amep039 } middleHopRevokedByAcme declaredGated) declaredGated).toOption ==
  some ("preserved", "-")

-- The deployment's obligations: the honest-evidence profile admits the clocked
-- deployment with a 5 s window (L = 1 s, ε = 0.5 s: 5 > 1 + 4·0.5), and not the
-- same without a window, nor the in-house one (I10), nor one without declared skews.
#guard honestEvidence.admits clockedWindow (some 1)
#guard !honestEvidence.admits clocked (some 1)
#guard !honestEvidence.admits (skews inHouse) (some 1)
#guard !honestEvidence.admits saas (some 1)
#guard !honestEvidence.admits (worstClocks 3000) (some 1) && honestEvidence.admits (worstClocks 3001) (some 1)
#guard model.admits saas none && amep039.admits saas none

/-! ## Refused substitutions

Each substitution is a call B could make without forging a signature: the facts
it presents are the ones the systems of record signed, and the call departs
from them. `UseCase.lean` refuses each one act by act; here each is put in the
correct run without views (`correctRunFlat`), in place of the honest call. The
core refuses every one under every profile (`St.coreAllows`: the act's goal
holds), so `model` and `amep039` decide them alike.

* **An interviewer not on the panel** (i-1): B sets v-777 as the interviewer,
  presenting v-345's panel entry.
* **Another employee's calendar** (i-2): B reads v-777's free time.
* **Another slot than the candidate chose** (i-4): B books 1100–1160; the ATS
  recorded 1000–1060, and both lie in v-345's free time and the task's window.
* **The interviewer of another interview** (i-1): B sets the interviewer of
  i-999, an interview d-1 does not cover.

**What AMEP sees.** An AMEP invocation declares an action, a resource and an
effect class; its arguments are only a digest (`args_digest`), which shows a
call rewritten in transit, not a call the facts don't support. So:

* where the substitution changes the **resource** (another calendar, another
  interview), a packet of the run with no PEP is outside d-1's grants: AMEP
  gives `violated` (I2), and so does the model's reading of the packet
  (`scopeFindings`);
* where it changes only an **argument** (who the interviewer is, which slot),
  action and resource are those of the honest call, and AMEP gives `preserved`.
  The model refuses it from the facts. With `Deployment.facts` the invocation
  carries the call's arguments and the facts (`x-call`, `x-facts`), extension
  members that AMEP ignores (§5.2): a reader can see the departure, a verifier
  doesn't judge it. This is a difference in what the evidence carries, not in
  the rules: AMEP has no member for an argument's value or for the facts that
  fix it.

**Two ways AMEP could see an argument substitution**, neither taken here:
* fold the value into the resource (the interviewer field written as
  `…/i-354/interviewer/hris:employee/v-345`, and d-1 granting only that): the
  grant then pins the value, but the resource names one producer's encoding,
  and d-1 would have to be signed after the panel choice and the candidate's
  slot are known, which changes the scenario (d-1 is issued before both);
* carry the facts and the arguments as AMEP members, and a rule that the
  arguments equal the facts the contract binds them to (the model's X3, X5):
  a change to AMEP, not an encoding.

And one that catches the run without a PEP, not the substitution: a grant with
`gate.required` (§5.13.2) makes every effect without a gate's decision
`violated` (I11). -/

/-- Replace the call `id` in a run with `a`. -/
def withAct (id : String) (a : Act) (tr : List Ev) : List Ev :=
  tr.map fun e => match e with
    | .invoke i au _ ac => if i == id then .invoke i au a ac else e
    | e => e

def substInterviewer : Act := .setInterviewer { step5 with grant := d1Flat, chosen := v777 }
def substCalendar : Act :=
  .read { step6Flat with anchor := [cal777.id, "free"], read := [cal777.id, "free"] }
def substSlot : Act := .book { step10 with grant := d1Flat, args := { step10.call with slot := ⟨1100, 1160⟩ } }
def substInterview : Act := .setInterviewer { step5 with grant := d1Flat, target := { tgt with iv := i999 } }

/-- The substitutions: name, the call replaced, the substituted act. -/
def substitutions : List (String × String × Act) :=
  [("interviewer-not-on-the-panel", "i-1", substInterviewer),
   ("another-employee-s-calendar", "i-2", substCalendar),
   ("another-slot-than-the-candidate-chose", "i-4", substSlot),
   ("the-interviewer-of-another-interview", "i-1", substInterview)]

def substRun (id : String) (a : Act) : List Ev := withAct id a correctRunFlat

/-- The calls a run executed whose act the model refuses (its goal fails): the
    model's own judgment of what happened. -/
def refusedExecuted (cfg : Config) (tr : List Ev) : List String :=
  let s := (system cfg).run (system cfg).init tr
  (s.invs.filter fun r => s.done.any (·.1 == r.id) && !r.act.allowed).map (·.id)

/-- **I2 scope, read off a packet**, for each invocation: one grant of every
    node on its chain permits its declared action and resource (the pairwise
    intersection of the nodes' grants, AMEP 0.3 §5.3), with AMEP's patterns (a
    trailing `*` is a string prefix). Only grants, not denies, ceilings or
    times: what the substitutions need. A PEP-side check, like `signerFindings`;
    the after-the-fact verifier is `Evidence.lean`, whose `Evidence.pmatch` is
    the same pattern matching (a bare `*` matches everything in both). -/
def scopeFindings (packet : Json) : List (String × String) :=
  let arr (j : Json) (k : String) : List Json := match j.getObjValD k with
    | .arr a => a.toList | _ => []
  let str (j : Json) (k : String) : Option String := match j.getObjValD k with
    | .str x => some x | _ => none
  let strs (j : Json) (k : String) : List String := (arr j k).filterMap fun
    | .str x => some x | _ => none
  let nodes := arr packet "mandates" ++ arr packet "delegations"
  let node? (id : String) := nodes.find? (str · "id" == some id)
  let rec up : Nat → String → List Json
    | 0, _ => []
    | n + 1, id => match node? id with
      | none => []
      | some x => x :: (match str x "parent" with | some p => up n p | none => [])
  let pmatch (pat x : String) : Bool :=
    pat == x || (pat.endsWith "*" && x.startsWith (String.ofList pat.toList.dropLast))
  (arr packet "invocations").map fun inv =>
    let id := (str inv "id").getD ""
    let d := inv.getObjValD "declared"
    let act := (str d "action").getD ""
    let res := (str d "resource").getD ""
    let c := up (nodes.length + 1) ((str inv "authority_ref").getD "")
    let ok := !c.isEmpty && c.all fun n => (arr (n.getObjValD "claims") "grants").any fun g =>
      (strs g "actions").any (pmatch · act) && (strs g "resources").any (pmatch · res)
    (id, if ok then "preserved" else "violated I2")

/-- The keys declare their skew (as the signer runs); `facts`: the invocations
    carry `x-call` and `x-facts`. -/
def declaredFacts : Deployment := { declared with facts := true }
def declaredGatedFacts : Deployment := { declaredGated with facts := true }
def declaredGatedConfirmedFacts : Deployment := { declaredGatedConfirmed with facts := true }

-- Every substituted act is refused by its goal, so by the core.
#guard substitutions.all fun (_, _, a) => !a.allowed
-- With the PEP, under either profile, the substituted call alone is refused; the
-- profiles do not differ on these runs.
#guard substitutions.all fun (_, id, a) =>
  forwarded {} (substRun id a) == (allFour true).map (fun (i, b) => (i, b && i != id)) &&
  forwarded { profile := amep039 } (substRun id a) == forwarded {} (substRun id a) &&
  profileDiff (substRun id a) == []
-- With no PEP every call is forwarded and executed; the model refuses the substituted one.
#guard substitutions.all fun (_, id, a) =>
  forwarded { pep := false } (substRun id a) == allFour true &&
  refusedExecuted { pep := false } (substRun id a) == [id] &&
  refusedExecuted {} (substRun id a) == []
-- What the packet of the run with no PEP shows (AMEP's I2): another calendar and
-- another interview are outside d-1's grants; another interviewer and another
-- slot are not.
#guard (substitutions.map fun (n, id, a) => (n, scopeFindings (evidence { pep := false } (substRun id a) declaredFacts))) == [
  ("interviewer-not-on-the-panel", [("i-1", "preserved"), ("i-2", "preserved"), ("i-3", "preserved"), ("i-4", "preserved")]),
  ("another-employee-s-calendar", [("i-1", "preserved"), ("i-2", "violated I2"), ("i-3", "preserved"), ("i-4", "preserved")]),
  ("another-slot-than-the-candidate-chose", [("i-1", "preserved"), ("i-2", "preserved"), ("i-3", "preserved"), ("i-4", "preserved")]),
  ("the-interviewer-of-another-interview", [("i-1", "violated I2"), ("i-2", "preserved"), ("i-3", "preserved"), ("i-4", "preserved")])]
-- The scope reading agrees with AMEP on the correct runs: the read through the view
-- is outside d-1's grants (I2), the read of the named record is not.
#guard scopeFindings (evidence {} correctRun) ==
  [("i-1", "preserved"), ("i-2", "violated I2"), ("i-3", "preserved"), ("i-4", "preserved")]
#guard (scopeFindings (evidence {} correctRunFlat)).all (·.2 == "preserved")
-- The revocation model: nothing revoked, preserved, with or without the PEP.
#guard substitutions.all fun (_, id, a) =>
  (verdict (evidence { pep := false } (substRun id a) declaredFacts) declaredFacts).toOption == some ("preserved", "-") &&
  (verdict (evidence {} (substRun id a) declaredGatedFacts) declaredGatedFacts).toOption == some ("preserved", "-")
-- The facts members are extension members: the packet without them is the same
-- packet otherwise (the members are added to invocations only).
#guard (evidence {} correctRunFlat declared) != (evidence {} correctRunFlat declaredFacts)
#guard scopeFindings (evidence {} correctRunFlat declared) == scopeFindings (evidence {} correctRunFlat declaredFacts)
-- The gate's records: the refused call is in the packet, with a deny and a
-- not_executed statement.
#guard substitutions.all fun (_, id, a) =>
  count (evidence {} (substRun id a) declaredGatedFacts) "invocations" == 4 &&
  count (evidence {} (substRun id a) declaredGatedFacts) "call_statements" == 1
-- Refusals confirmed by the tool's operator (`toolConfirmsRefusals`): a second
-- not_executed statement for each refused write or send, none for a read; a run
-- with no refusal leaves the same packet; the revocation model's verdict is unchanged.
#guard (substitutions.map fun (_, id, a) =>
  count (evidence {} (substRun id a) declaredGatedConfirmedFacts) "call_statements") == [2, 1, 2, 2]
#guard [count (evidence {} (d1SignedBy "aria-acme-issuer") declaredGatedConfirmed) "call_statements",
        count (evidence {} middleHopRevokedByAcme declaredGatedConfirmed) "call_statements"] == [7, 2]
#guard evidence {} correctRunFlat declaredGatedConfirmed == evidence {} correctRunFlat declaredGated
#guard evidence { profile := amep039 } (d1SignedBy "aria-acme-issuer") declaredGatedConfirmed ==
  evidence { profile := amep039 } (d1SignedBy "aria-acme-issuer") declaredGated
#guard (verdict (evidence {} middleHopRevoked declaredGatedConfirmed) declaredGatedConfirmed).toOption ==
  (verdict (evidence {} middleHopRevoked declaredGated) declaredGated).toOption


/-! ### One key set for every deployment (the delegation-continuity folder)

The deployments' key sets contradict each other: in-house, the ATS's key names
Acme as its operator, elsewhere its vendor; in `operatorsOnly` and `clocked`,
H's key names Acme; only some deployments declare skews. The folder has one
`keys.json`, so there each deployment's keys are named apart where they differ
(`cgKeys`). A key keeps the model's id when its entry is the one the folder's
`keys.json` holds (`cgCanonical`: every key declaring 0.5 s of skew, as the
declared deployment has them, except the folder's `aria-mail-provider`, which
declares none); otherwise its id gains a suffix for each difference:
`-on-acme` (its operator is Acme), `-no-skew` (it declares no skew). The
packets differ from the model's only in `proof.kid`, and the key sets only in
the ids. -/

/-- The key entries of the folder's `keys.json`, for our keys and the folder's. -/
def cgCanonical : Deployment :=
  { skew := fun k => if k == "aria-mail-provider" then none else some 500,
    mailReceipt := true, toolConfirmsRefusals := true }

/-- The operator a key names in a deployment's key set. -/
def keyOperator (dep : Deployment) (kid : String) : Option String :=
  (((keySet dep).getObjValD kid).getObjValAs? String "operator").toOption

/-- The id a key of `dep` is published under in the folder's `keys.json`. -/
def cgKid (dep : Deployment) (kid : String) : String :=
  let op := keyOperator dep kid
  let opSfx := if op == keyOperator cgCanonical kid then "" else
    match op with
    | some o => if o == acmeOrg then "-on-acme" else "-on-" ++ o
    | none => "-no-operator"
  let skSfx := if dep.skew kid == cgCanonical.skew kid then "" else
    match dep.skew kid with
    | some ms => s!"-skew-{ms}ms"
    | none => "-no-skew"
  kid ++ opSfx ++ skSfx

/-- `dep`, its keys named for the folder's single `keys.json`. -/
def cgKeys (dep : Deployment) : Deployment := { dep with kidName := some (cgKid dep) }

#guard cgKid declaredGatedConfirmed "aria-ats-operator" == "aria-ats-operator"
#guard ["issuer-1", "hr-lead", "aria-calendar-service"].map (cgKid declared) ==
  ["issuer-1", "hr-lead", "aria-calendar-service"]
#guard ["issuer-1", "hr-lead", "aria-calendar-service"].map (cgKid clocked) ==
  ["issuer-1", "hr-lead-on-acme", "aria-calendar-service"]
#guard ["issuer-1", "hr-lead", "aria-calendar-service"].map (cgKid saas) ==
  ["issuer-1-no-skew", "hr-lead-no-skew", "aria-calendar-service-no-skew"]
#guard cgKid operatorsOnly "hr-lead" == "hr-lead-on-acme-no-skew"
#guard ["aria-ats-service", "aria-hris-service", "aria-mail-provider"].map (cgKid inHouse) ==
  ["aria-ats-service-on-acme-no-skew", "aria-hris-service-no-skew", "aria-mail-provider"]
-- Where every key keeps its id, the packet and key set are the model's.
#guard evidence {} middleHopRevoked (cgKeys declaredGatedConfirmed) == evidence {} middleHopRevoked declaredGatedConfirmed
#guard keySet (cgKeys declaredGatedConfirmed) == keySet declaredGatedConfirmed
-- Naming the keys apart changes no verdict of the revocation model.
#guard [saas, inHouse, operatorsOnly, clocked].all fun dep =>
  (verdict (evidence {} middleHopRevoked (cgKeys dep)) (cgKeys dep)).toOption ==
    (verdict (evidence {} middleHopRevoked dep) dep).toOption

end AgentActivity.HiringRun
