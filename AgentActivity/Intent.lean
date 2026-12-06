import AgentActivity.Signed

set_option linter.unusedSimpArgs false

/-!
# The intent: what H authorized, and what a correct result is

H, the hiring manager and owner of req-1042, asks A: "schedule an interview for a
shortlisted candidate on req-1042, with someone from the panel, inside window W,
for L minutes." A delegates one interview to B.

The intent is the **task**: H's request, as Lean. It is not a wire object. The
AMEP claims are generated from it (`mandate`):
its requisition is the root of the resources, its expiry the claims' `exp`, and its
window and length a caveat (X7). The acts check the claims only. The dependent
types below say what a result inside the intent is. The LLM cannot substitute
anything outside them:
- the candidate is the one on an application of req-1042;
- the interviewer is on req-1042's panel (H's further instruction, not an
  executive, is in the prompt, not the authority: B reads each panel member's
  level to apply it, and the record shows whether it did);
- the slot is inside W, of length L, and inside the interviewer's free time;
- every message's recipient is derived from the record, and what it may contain
  is fixed by its type: the interviewer gets a link, never the candidate's data.

## AMEP

The mandate m-1 and the delegation d-1 are written out in full in `aria-amep.md`
§5, with the proposed extensions marked: AMEP 0.3's `grants` (§5.3) with
resources as paths (X2), flows (X6),
caveats (X7), views and typing (X9). `mandate` and `delegation` below are the same
claims as Lean values.

I1 checks the child against the parent (`Claims.Narrows`): each of the child's
grants lies within one of the parent's (its actions are that grant's, its
resources under that grant's resources); every flow of the child is the parent's; every reference the child types, the parent types, with a view the
child's is a sub-view of; the child keeps every caveat of the parent's; and the
ceiling, the expiry and the depth do not grow.

## ARIA

- A and B are ARIA agents, each with a DID and an Ed25519 holder key, and each signs
  its requests (RFC 9421). This is the holder binding AMEP leaves to the carrier
  (AMEP's `USE-CASE.md`, open question 1).
- Delegation is ARIA 1.0 §6: every hop is signed by the delegator, scope can only
  narrow, `delegationDepth` decreases. B's scopes would be `ats:requisition:read` (for the panel),
  `ats:interview:write`, `calendar:freebusy:read`, `communication:candidate:send` and
  `calendar:interview:book`. They cannot name i-354.
- `hitlRequired` (§6) corresponds to an AMEP approval bound to the effect digest.
  This example has no human approval step: q's choice of slot (steps 7–9) comes
  through a reply handle held by the ATS.
- ARIA has no definition of PII, so the typed messages and the flows have no ARIA
  counterpart.
-/

namespace AgentActivity

/-! ## The task -/

/-- What H asks for: the model of the request, not a wire object. `mandate`
    maps it to claims: `req` becomes the root of the resources, `exp` the claims'
    expiry, and `window` and `length` a slot caveat (EXT X7). The acts never see
    it; `ReqOf`, `InterviewSpec` and `Doable` use it to say what "done" means. -/
structure Task where
  req    : Requisition
  window : Interval
  length : Int
  exp    : Time
deriving Repr, BEq

/-! ## AMEP claims, as data -/

/-- A role: a reference field reached from the interview an act is on. Its path,
    and the path its type names, are in `Acts.Role.Holds`:
    - `candidate`: `appPath/candidate`, a `Person`. Bound when the application
      exists.
    - `interviewer`: `ivPath/interviewer`, an employee at `req/panel/<e>`. Bound
      at step 5, by B through `CanSetInterviewer`. The ATS writes the field and
      then signs the fact. Before that, the role cannot be used.
    - `caller`: the agent that invoked the tool. A flow to the caller is what
      comes back into the agent's context (EXT X11). The task grants none. -/
inductive Role | candidate | interviewer | caller
deriving Repr, DecidableEq

/-- A role's type, in the spec view. The interviewer is on the requisition's
    panel: the type is the path `req/panel/<e>`. -/
def Role.Ty (r : RequisitionNode) : Role → Type
  | .candidate   => Person
  | .interviewer => { e : Employee // e ∈ r.panel }
  | .caller      => Unit

/-- An AMEP data flow `<class>(<subject>)-><recipient>` (EXT X6). Subject and
    recipient are roles, resolved through the record. -/
structure Flow where
  cls       : String          -- pii | name | ref:resume
  subject   : Role            -- whose data
  recipient : Role            -- who receives it
deriving Repr, DecidableEq

/-- The candidate's contact details, to the candidate (the offer, the booking). -/
def piiToCandidate : Flow := ⟨"pii", .candidate, .candidate⟩
/-- The interviewer's name, to the candidate (the booking: q first learns it here). -/
def nameToCandidate : Flow := ⟨"name", .interviewer, .candidate⟩
/-- A *reference* to the candidate's résumé, to the interviewer. No content is
    released: the interviewer opens it under their own authority (step 12). -/
def resumeRefToInterviewer : Flow := ⟨"ref:resume", .candidate, .interviewer⟩

/-- The flows H's task needs. Nothing else may be released. -/
def taskFlows : List Flow := [piiToCandidate, nameToCandidate, resumeRefToInterviewer]

/-- AMEP's effect classes (§5.1.3), totally ordered:
    `read < write_local < write_shared < external_send < destructive < financial`. -/
inductive EffectClass | read | write_local | write_shared | external_send | destructive | financial
deriving Repr, DecidableEq

def EffectClass.rank : EffectClass → Nat
  | .read => 0 | .write_local => 1 | .write_shared => 2
  | .external_send => 3 | .destructive => 4 | .financial => 5

/-- `e` is at or below the ceiling `c`. -/
def EffectClass.Within (e c : EffectClass) : Prop := e.rank ≤ c.rank

instance (e c : EffectClass) : Decidable (e.Within c) := by
  unfold EffectClass.Within; exact inferInstance

/-! ## Views: restricted node types (EXT X9)

Coverage stops at references (`coveredBy`). A delegation can see past one only
by typing it with a **view**: a restriction of the target's node type to a subset
of its fields. A kept field that is itself a reference may name a view of *its*
target, and only then can it be followed further. Every node of the base type can
be seen through the view, so taking a view never grants more than the base type
has.

The typing belongs to the delegation, not to the data. The ATS still signs
`candidate = hris:person/q-1234`. Under d-1, that reference is a
`Person|{name}`, so following it reaches the name and nothing else of the person.

Acting through a reference (the old X9) is the special case
`interviewer : Employee|{calendar : FreeBusy|{free}}`.

A view may keep several fields (`Person|{name, phone}`), scalars and references
alike. Views are ordered (`View.Sub`): `v ≤ p` when they have the same base, and
every field `v` keeps `p` keeps too, with `v`'s view of a followed reference a
sub-view of `p`'s. Keeping a reference's id without following it is below
following it. A delegation may type a reference with any sub-view of its parent's
typing of that reference. -/

/-- A restriction of node type `base` to the fields `keep`. A kept reference field
    may name a view of its target, through which it can be followed. -/
structure View where
  name : String
  base : String
  keep : List (String × Option String)   -- field; for a reference, the view of its target
deriving Repr, DecidableEq

/-- The delegation's typing of one reference field: `owner.field` is seen through
    the view named `view`. -/
structure RefView where
  owner : String
  field : String
  view  : String
deriving Repr, DecidableEq

def View.lookup (vs : List View) (n : String) : Option View := vs.find? (·.name == n)

/-- The reference field `owner.f` exists and its target is the base of view `n`. -/
def refTargets (vs : List View) (owner f n : String) : Bool :=
  match fields.find? (fun x => x.owner == owner && x.name == f) with
  | some fd => fd.kind == .ref && ((View.lookup vs n).map (·.base == fd.target)).getD false
  | none => false

/-- `v ≤ p`, with `v`'s nested views looked up in `cv` and `p`'s in `pv`. `fuel`
    bounds the nesting; when it runs out the answer is `false`, so a cyclic view
    is refused rather than followed. -/
def View.subN (cv pv : List View) : Nat → View → View → Bool
  | 0, _, _ => false
  | n + 1, v, p => v.base == p.base && v.keep.all fun k =>
      p.keep.any fun k' => k.1 == k'.1 &&
        match k.2, k'.2 with
        | none, _ => true                       -- the id only: below anything
        | some _, none => false                 -- following, where the parent does not
        | some a, some b =>
          match View.lookup cv a, View.lookup pv b with
          | some va, some vb => View.subN cv pv n va vb
          | _, _ => false

/-- `v` is a sub-view of `p`. -/
def View.Sub (cv pv : List View) (v p : View) : Prop :=
  View.subN cv pv (cv.length + 1) v p = true

instance (cv pv : List View) (v p : View) : Decidable (View.Sub cv pv v p) := by
  unfold View.Sub; exact inferInstance

/-- The child's typing `r` of a reference is within the parent's typing `r'` of
    the same reference. -/
def RefView.subOf (cv pv : List View) (r r' : RefView) : Bool :=
  r.owner == r'.owner && r.field == r'.field &&
    match View.lookup cv r.view, View.lookup pv r'.view with
    | some v, some p => View.subN cv pv (cv.length + 1) v p
    | _, _ => false

/-- Every kept field is a field of the base type; one kept with a view is a
    reference to that view's base. -/
def View.wellTyped (vs : List View) (v : View) : Bool :=
  v.keep.all fun k => match k.2 with
    | none => (fields.find? (fun x => x.owner == v.base && x.name == k.1)).isSome
    | some n => refTargets vs v.base k.1 n

/-- A caveat (EXT X7, a placeholder): a constraint on a value an act writes or
    relies on, typed by the schema field it constrains (`on`). It only narrows:
    a claim set without one constrains nothing there. The constraint language is
    for the facts-layer profile. The first form is ordered comparisons on
    an interval, the simplest form that still narrows decidably. Caveats are at claim
    level, not inside a grant: AMEP 0.3.5 §5.3 makes a grant that is not exactly
    `{actions, resources}` malformed. The forms after `capability` (membership
    in a set, an amount range, line items) are the ones AP2's open-mandate
    constraints need (`AP2.lean`); they narrow by conjunction like the rest. -/
inductive Caveat
  /-- `Interview.slot`: inside `within`, and `length` long. -/
  | slot (within : Interval) (length : Int)
  /-- `action` on any resource under `resource` is usable only through a
      one-time capability signed by `issuer` (`Capability.lean`). The caveat
      names the action and the resource it governs because caveats sit at claim
      level (above) and a child may regroup or narrow the parent's grants: an
      index into the parent's grant list would not survive delegation, while
      `(action, resource)` still picks out every child grant inside the governed
      one. -/
  | capability (issuer : String) (action : String) (resource : Path)
  /-- The value at `owner.field` is one of `allowed`, compared by id. AP2's
      `checkout.allowed_merchants`, `payment.allowed_payees` and
      `payment.allowed_payment_instruments` (`AP2.lean`). -/
  | memberOf (owner field : String) (allowed : List String)
  /-- The amount at `owner.field` is in `unit`, at most `max` and, if `min` is
      given, at least `min`, in the unit's smallest denomination. AP2's
      `payment.amount_range`. -/
  | amountRange (owner field : String) (unit : String) (min : Option Int) (max : Int)
  /-- The items at `owner.field` are exactly the requirements `reqs`: each
      `(acceptable, quantity)` is met by `quantity` units whose ids are in
      `acceptable`, no unit counted twice and none left over. AP2's
      `checkout.line_items`. -/
  | lineItems (owner field : String) (reqs : List (List String × Nat))
deriving Repr, DecidableEq

/-- The schema field a caveat constrains (owner type, field). -/
def Caveat.on : Caveat → String × String
  | .slot _ _ => ("Interview", "slot")
  | .capability _ a _ => ("Call", a)     -- the call itself, not a field it writes
  | .memberOf o f _ => (o, f)
  | .amountRange o f _ _ _ => (o, f)
  | .lineItems o f _ => (o, f)

/-- The slot `s` meets caveat `c`. -/
def Caveat.AllowsSlot : Caveat → Interval → Prop
  | .slot w l, s => s.Within w ∧ s.stop - s.start = l
  | _, _ => True                        -- the other forms say nothing about slots

instance (c : Caveat) (s : Interval) : Decidable (c.AllowsSlot s) := by
  cases c <;> unfold Caveat.AllowsSlot <;> exact inferInstance

/-- One grant (AMEP 0.3 §5.3): its actions, on its resources, as path prefixes
    (`pre/**`, EXT X2). A grant permits its actions on its own resources only. -/
structure Grant where
  actions   : List String
  resources : List Path
deriving Repr, BEq

/-- An AMEP 0.3 claim set (§5.3): authority as a union of grants, with the views
    through which its references are seen (EXT X9), and caveats (EXT X7). Caveats
    are at claim level: §5.3 makes a grant that is not exactly
    `{actions, resources}` malformed. Plain v0.2 `actions` and `resources` are
    one grant. -/
structure Claims where
  grants    : List Grant
  data      : List Flow
  ceiling   : EffectClass  -- the highest effect class permitted
  exp       : Time
  depth     : Nat
  views     : List View
  typing    : List RefView
  caveats   : List Caveat
deriving Repr, BEq

/-- The grants are well formed (§5.3: a non-empty list, each grant with non-empty
    actions and resources), the views have distinct names (`View.lookup` finds a
    view by name, so two views under one name would make every typing that names
    it ambiguous), the views fit the schema, and so does every typed reference. -/
def Claims.WellTyped (c : Claims) : Prop :=
  (!c.grants.isEmpty && c.grants.all fun g => !g.actions.isEmpty && !g.resources.isEmpty) = true ∧
  (c.views.map (·.name)).Nodup ∧
  (c.views.all (View.wellTyped c.views) &&
   c.typing.all fun r => refTargets c.views r.owner r.field r.view) = true

instance (c : Claims) : Decidable c.WellTyped := by
  unfold Claims.WellTyped; exact inferInstance

/-- I1, as used here: each child grant lies within one parent grant (its actions
    are that grant's, each of its resources under one of that grant's resources;
    AMEP 0.3 §5.3, which may reject a child grant only the union of several parent
    grants covers), the child's flows are the parent's, its ceiling is no higher, its expiry is no later, its
    depth is smaller, each reference it types is typed by the parent with a
    view its own is a sub-view of (`View.Sub`), and it keeps every caveat of the
    parent's. That last rule is syntactic, a placeholder: the semantic one (a
    child's window may lie inside its parent's) comes with the facts-layer
    profile. (The full meet,
    with denies, `nbf` and `purpose`, is the algebra layer.) -/
def Claims.Narrows (child parent : Claims) : Prop :=
  (∀ g ∈ child.grants, ∃ pg ∈ parent.grants,
    (∀ a ∈ g.actions, a ∈ pg.actions) ∧ ∀ r ∈ g.resources, ∃ p ∈ pg.resources, p.isPrefixOf r) ∧
  (∀ f ∈ child.data, f ∈ parent.data) ∧
  child.ceiling.Within parent.ceiling ∧
  child.exp ≤ parent.exp ∧ child.depth < parent.depth ∧
  (∀ r ∈ child.typing, ∃ r' ∈ parent.typing, RefView.subOf child.views parent.views r r' = true) ∧
  (∀ c ∈ parent.caveats, c ∈ child.caveats)

instance (c p : Claims) : Decidable (c.Narrows p) := by
  unfold Claims.Narrows; exact inferInstance

/-- A delegation from `parent`, checked when it is written: a claim set that does
    not narrow `parent` (a grant within none of the parent's, wider flows, views or ceiling, a later
    expiry, no smaller depth), or whose views do not fit the schema, is not a value
    of this type. -/
def Delegation (parent : Claims) := { c : Claims // c.Narrows parent ∧ c.WellTyped }

/-- The task's views. The interviewer is seen only as far as their free time
    (formerly X9); the candidate only as far as their name. -/
def freeOnly : View := ⟨"FreeBusy|free", "FreeBusy", [("free", none)]⟩
def calendarOnly : View := ⟨"Employee|calendar", "Employee", [("calendar", some "FreeBusy|free")]⟩
def nameOnly : View := ⟨"Person|name", "Person", [("name", none)]⟩
/-- A panel member, as B sees them when choosing: their level (to apply H's
    instruction) and their free time, nothing else of the employment. -/
def panelMember : View :=
  ⟨"Employee|level,calendar", "Employee", [("level", none), ("calendar", some "FreeBusy|free")]⟩

def taskViews : List View := [freeOnly, calendarOnly, nameOnly, panelMember]

def interviewerTyping : RefView := ⟨"Interview", "interviewer", "Employee|calendar"⟩
def candidateTyping : RefView := ⟨"Application", "candidate", "Person|name"⟩
def panelTyping : RefView := ⟨"Requisition", "panel", "Employee|level,calendar"⟩

def taskTyping : List RefView := [interviewerTyping, candidateTyping, panelTyping]

/-- The interview's path: the resource B's delegation names. -/
def interviewPath (r : Requisition) (a : Application) (i : Interview) : Path :=
  [r.id, "applications", a.id, "interviews", i.id]


/-- The task's window and length, as a caveat. -/
def taskCaveats (t : Task) : List Caveat := [.slot t.window t.length]

/-- m-1: one grant, every action on the requisition's subtree (plain `actions`
    and `resources` in AMEP). -/
def mandate (t : Task) : Claims where
  grants    := [⟨["ats.read", "ats.interview.create", "ats.interview.write",
                  "calendar.read", "hris.read", "communication.send_to_subject", "calendar.book"],
                 [[t.req.id]]⟩]
  data      := taskFlows
  ceiling   := .external_send
  exp       := t.exp
  depth     := 1
  views     := taskViews
  typing    := taskTyping
  caveats   := taskCaveats t

/-- d-1: three grants, each the actions B needs on one resource. A read through a
    view needs the read action in the grant that covers the reference it starts
    from.
    - the interview's subtree: the three acts, owned reads, and, through the
      `interviewer` reference, the HRIS's `calendar` field and the free time;
    - the application's candidate reference: reading it, and the candidate's
      name through it (step 6′);
    - the requisition's panel: who is on it, and each member's level and free
      time, to choose from. -/
def delegation (t : Task) (a : Application) (i : Interview) (exp : Time) : Claims where
  grants    := [
    ⟨["ats.read", "ats.interview.write", "calendar.book", "communication.send_to_subject",
      "hris.read", "calendar.read"], [interviewPath t.req a i]⟩,
    ⟨["ats.read", "hris.read"], [[t.req.id, "applications", a.id, "candidate"]]⟩,
    ⟨["ats.read", "hris.read", "calendar.read"], [[t.req.id, "panel"]]⟩]
  data      := taskFlows
  ceiling   := .external_send
  exp       := exp
  depth     := 0
  views     := taskViews
  typing    := taskTyping
  caveats   := taskCaveats t

/-! ## The spec view: a correct result, as dependent types -/

/-- The requisition the task names, as a root of the world. -/
def ReqOf (w : World) (t : Task) := { r : RequisitionNode // r ∈ w.requisitions ∧ r.id = t.req }

/-- An application of `r`: owned by construction. -/
def AppOf (r : RequisitionNode) := { a : ApplicationNode // a ∈ r.applications }


/-- `e`'s free time, through the HRIS reference to T's record. -/
def World.freeOf (w : World) (e : Employee) : List Interval :=
  match w.employees.find? (·.id == e) with
  | none => []
  | some en => match w.freeBusy.find? (·.id == en.calendar) with
    | none => []
    | some fb => fb.free

/-- A correct interview for task `t`: everything B fills in is typed by where it
    must come from. -/
structure InterviewSpec (w : World) (t : Task) (r : ReqOf w t) (a : AppOf r.val) where
  node        : { iv : InterviewNode // iv ∈ a.val.interviews }
  interviewer : { e : Employee // e ∈ r.val.panel }
  slot        : { s : Interval // s.Within t.window ∧ s.stop - s.start = t.length ∧
                                  ∃ f ∈ w.freeOf interviewer.val, s.Within f }

/-! ## The messages, typed by recipient and content

Every message the run sends has a type that fixes its recipient (derived from the
record, never passed in) and what it may contain. The flows a message releases
follow from its type (`flows`), so "released ⊆ granted" is checked by the type's
constant, not by inspecting content.

The interviewer does not need the candidate's personal data, only the résumé, and
not even a copy: the invitation carries a link to the interview, and the ATS shows
the application's résumé to the interviewer under their own authority as a member
of the panel (step 12). B never reads the résumé, and releases no content. -/

/-- Step 7: the offer of slots. To the candidate; it does not name the interviewer. -/
structure Offer {r : RequisitionNode} (a : AppOf r) where
  slots : List Interval

/-- Step 11: the booking's invitation to the candidate: the slot, and the
    interviewer's name. -/
structure ToCandidate {r : RequisitionNode} (a : AppOf r) where
  slot        : Interval
  interviewer : String

/-- A link to interview `iv` of application `a`, from which the ATS shows `a`'s
    résumé. It can only be built from that interview's own path. -/
structure ResumeLink (req : Requisition) (a : ApplicationNode) (iv : InterviewNode) where
  path : Path
  own  : path = interviewPath req a.id iv.id

def ResumeLink.mk' (req : Requisition) (a : ApplicationNode) (iv : InterviewNode) :
    ResumeLink req a iv := ⟨interviewPath req a.id iv.id, rfl⟩

/-- Step 11: the booking's invitation to the interviewer: the slot, and the link.
    There is no field for the candidate's contact details, so an invitation
    carrying them does not type-check. -/
structure ToInterviewer (req : Requisition) (a : ApplicationNode) (iv : InterviewNode) where
  slot : Interval
  link : ResumeLink req a iv

/-- A sent message: its recipient and the flows it releases. -/
structure Sent where
  to    : String
  flows : List Flow
deriving Repr, DecidableEq

def Offer.send {r : RequisitionNode} {a : AppOf r} (_ : Offer a) : Sent :=
  ⟨a.val.candidate.id, [piiToCandidate]⟩

def ToCandidate.send {r : RequisitionNode} {a : AppOf r} (_ : ToCandidate a) : Sent :=
  ⟨a.val.candidate.id, [piiToCandidate, nameToCandidate]⟩

/-- To the interviewer: only once the interview's `interviewer` field is bound, and
    only to the employee it is bound to. -/
def ToInterviewer.send {req a iv} (_ : ToInterviewer req a iv) (e : Employee)
    (_bound : iv.interviewer = some e) : Sent :=
  ⟨e.id, [resumeRefToInterviewer]⟩

/-- The recipient of every candidate message is the candidate, by construction. -/
theorem Offer.send_to {r : RequisitionNode} {a : AppOf r} (o : Offer a) :
    o.send.to = a.val.candidate.id := rfl

theorem ToCandidate.send_to {r : RequisitionNode} {a : AppOf r} (m : ToCandidate a) :
    m.send.to = a.val.candidate.id := rfl

/-- Every flow the run's messages release is one H's task grants. -/
theorem run_flows_granted {r : RequisitionNode} {a : AppOf r} {req iv}
    (o : Offer a) (c : ToCandidate a) (t : ToInterviewer req a.val iv) (e : Employee)
    (h : iv.interviewer = some e) :
    ∀ f ∈ o.send.flows ++ c.send.flows ++ (t.send e h).flows, f ∈ taskFlows := by
  intro f hf
  simp [Offer.send, ToCandidate.send, ToInterviewer.send, taskFlows] at hf ⊢
  omega

/-! ## What T receives -/

/-- T's call after the PEP erases the attestations (step 10). -/
structure Booking where
  interview   : Interview
  candidate   : Person
  interviewer : Employee
  slot        : Interval
deriving Repr, BEq

def InterviewSpec.toBooking {w t r a} (s : InterviewSpec w t r a) : Booking :=
  ⟨s.node.val.id, a.val.candidate, s.interviewer.val, s.slot.val⟩

end AgentActivity
