import AgentActivity.Intent

set_option linter.unusedSimpArgs false

/-!
# B's acts, one goal each

Each act B performs under delegation d-1 has a goal the PEP checks: the action
is granted, the resource is covered, every fact the act relies on is signed by
the right source at exactly the right place and is fresh, and the values satisfy
the act's conditions. One more goal (step 12) is not B's: the interviewer opening
the résumé, under the interviewer's own authority.

| Step | Act | Goal | Grant |
|---|---|---|---|
| 5 | set the interviewer | `CanSetInterviewer` | d-1, `ats.interview.write` |
| 6 | read the interviewer's free time | `CanRead` | d-1, `calendar.read`, **through views** (X9) |
| 6′ | read the candidate's name (optional) | `CanRead` | d-1, `hris.read`, through the view `Person\|{name}` |
| 7 | offer q slots, through the emailer | `CanOffer` | d-1, `communication.send_to_subject`; the emailer's contract (X12) |
| 10 | book, through T | `CanBook` | d-1, `calendar.book`; T's contract (X12) |
| 12 | open the résumé | `CanOpenResume` | the interviewer's own (ATS policy) |

`Grant` is the delegation's claim set (`Intent.Claims`), as B presents it. That
the delegation narrows the mandate and is properly signed is the chain layer's
job, not checked here. Signatures on facts (`SigOk`) are not checked yet either.

## Reading through views (EXT X9)

B's free/busy read is outside d-1's resource: T's record is a separate root,
reached i-354 → interviewer (ref) → `hris:employee/v-345` → calendar (ref) →
`calendar:freebusy/cal-v-345`, and coverage stops at references. d-1 types the
`interviewer` reference with the view `Employee|{calendar : FreeBusy|{free}}`
(`Intent.taskTyping`). So a read may start at the covered reference field, follow
the signed reference facts one view at a time, and end at a kept field. Here that
reaches `<calendar>/free` of the employee the ATS says is the interviewer, by the
HRIS's `calendar` reference, and nothing else of the employee's record.

The same rule, with the view `Person|{name}` on `candidate`, lets B read the
candidate's name and not their email address. It is one goal, `CanRead`, for
both, and for plain owned reads.

In AMEP the views and the typing are claims of the delegation:

```jsonc
"views": {                                                    // EXT X9
  "FreeBusy|free":     { "base": "calendar:FreeBusy", "keep": { "free": null } },
  "Employee|calendar": { "base": "hris:Employee",     "keep": { "calendar": "FreeBusy|free" } },
  "Person|name":       { "base": "hris:Person",       "keep": { "name": null } } },
"typing": { "ats:Interview.interviewer":  "Employee|calendar",
            "ats:Application.candidate":  "Person|name" }
```
-/

namespace AgentActivity

/-- The delegation's claims, as B presents them. -/
abbrev Grant := Claims

/-- `p` is covered by one of the grant's resources, through owned edges only. -/
def Grant.Covers (g : Grant) (p : Path) : Prop := ∃ r ∈ g.resources, coveredBy r p = true

instance (g : Grant) (p : Path) : Decidable (g.Covers p) := by
  unfold Grant.Covers; exact inferInstance

/-- The grant holds `action` and is unexpired. -/
def Grant.Allows (g : Grant) (action : String) (now : Time) : Prop :=
  action ∈ g.actions ∧ now < g.exp

instance (g : Grant) (a : String) (now : Time) : Decidable (g.Allows a now) := by
  unfold Grant.Allows; exact inferInstance

/-- What each non-read action acts on: a node type, and the one field it writes,
    if it writes a field rather than acting on the object as a whole. A grant
    holding the action permits it only on paths of that shape, so holding
    `calendar.book` over an interview's subtree does not permit booking its
    `slot` field, or the candidate reference.

    No action applies to `slot`. The ATS writes it from q's reply (step 9), so
    a grant over the interview cannot let an agent choose the slot for q. -/
def actionTargets : List (String × String × Option String) := [
  ("ats.interview.write",           "Interview", some "interviewer"),
  ("calendar.book",                 "Interview", none),
  ("communication.send_to_subject", "Interview", none)]

/-- `p` names a node of type `ty` (not the list field that holds it, whose type is
    also `ty`): its last segment is an id, not a field name. -/
def NodeAt (p : Path) (ty : String) : Bool :=
  typeAt p == some ty && !(p.getLast?.any fun s => fields.any (·.name == s))

/-- `action` applies to `p`, by `actionTargets`. -/
def ActsOn (action : String) (p : Path) : Bool :=
  actionTargets.any fun (a, ty, f) => a == action && match f with
    | none => NodeAt p ty
    | some f => p.getLast? == some f && NodeAt p.dropLast ty

/-- The grant permits `action` on `p` at `now`: it holds the action, unexpired,
    the action applies to `p`, and `p` is covered. -/
def Grant.Permits (g : Grant) (action : String) (p : Path) (now : Time) : Prop :=
  g.Allows action now ∧ ActsOn action p = true ∧ g.Covers p

instance (g : Grant) (a : String) (p : Path) (now : Time) : Decidable (g.Permits a p now) := by
  unfold Grant.Permits; exact inferInstance

/-- A fact usable at `now`: from `iss`, of type `ty`, at exactly path `p`, fresh. -/
def At (c : Signed α) (iss ty : String) (p : Path) (now : Time) : Prop :=
  c.iss = iss ∧ c.type = ty ∧ c.path = p ∧ c.iat ≤ now ∧ now < c.exp

instance (c : Signed α) (iss ty : String) (p : Path) (now : Time) :
    Decidable (At c iss ty p now) := by
  unfold At; exact inferInstance

/-- The ids every act is about, as B claims them. The facts' paths pin them. -/
structure Target where
  req : Requisition
  app : Application
  iv  : Interview
deriving Repr, BEq

def Target.appPath (t : Target) : Path := [t.req.id, "applications", t.app.id]
def Target.ivPath (t : Target) : Path := t.appPath ++ ["interviews", t.iv.id]

/-- The interviewer's free time: the ATS says who the interviewer is, the HRIS
    says which calendar is theirs, T says when it is free. -/
structure FreeChain where
  interviewer : Signed Employee           -- ivPath/interviewer   (ats)
  calendar    : Signed Calendar           -- <interviewer>/calendar (hris)
  free        : Signed (List Interval)    -- <calendar>/free        (calendar)
deriving Repr, BEq

def FreeChain.Ok (c : FreeChain) (t : Target) (now : Time) : Prop :=
  At c.interviewer "ats" "Employee" (t.ivPath ++ ["interviewer"]) now ∧
  At c.calendar "hris" "FreeBusy" [c.interviewer.value.id, "calendar"] now ∧
  At c.free "calendar" "Interval" [c.calendar.value.id, "free"] now

instance (c : FreeChain) (t : Target) (now : Time) : Decidable (c.Ok t now) := by
  unfold FreeChain.Ok; exact inferInstance

/-- `s` is a slot the task allows and the interviewer is free for. -/
def SlotOk (task : Task) (free : List Interval) (s : Interval) : Prop :=
  s.Within task.window ∧ s.stop - s.start = task.length ∧ ∃ f ∈ free, s.Within f

instance (task : Task) (free : List Interval) (s : Interval) : Decidable (SlotOk task free s) := by
  unfold SlotOk; exact inferInstance

/-! ## Roles, as predicates

A role is a path from the interview, and its type is another path. Binding the
role means presenting the signed facts at both, so the role *is* its predicate:
- `candidate`: the fact at `appPath/candidate`;
- `interviewer`: the fact at `ivPath/interviewer`, and the fact at
  `req/panel/<e>` for the same `e`.

`Bound t now r` is the subtype. There is no value of `Bound t now .interviewer`
until the ATS has signed the interviewer fact, so before step 5 no message to the
interviewer can be built. -/

/-- The evidence a role needs. -/
abbrev Role.Ev : Role → Type
  | .candidate   => Signed Person
  | .interviewer => Signed Employee × Signed Employee      -- who, and on the panel
  | .caller      => Unit                                   -- the invoking agent

def Role.Holds (t : Target) (now : Time) : (r : Role) → r.Ev → Prop
  | .candidate, who => At who "ats" "Person" (t.appPath ++ ["candidate"]) now
  | .interviewer, (who, panel) =>
      At who "ats" "Employee" (t.ivPath ++ ["interviewer"]) now ∧
      At panel "ats" "Employee" [t.req.id, "panel", who.value.id] now ∧
      panel.value = who.value
  | .caller, () => True

instance (t : Target) (now : Time) (r : Role) (ev : r.Ev) : Decidable (r.Holds t now ev) := by
  cases r <;> unfold Role.Holds <;> exact inferInstance

/-- The id a bound role resolves to. -/
def Role.value : (r : Role) → r.Ev → String
  | .candidate, who => who.value.id
  | .interviewer, (who, _) => who.value.id
  | .caller, () => "caller"

def Bound (t : Target) (now : Time) (r : Role) := { ev : r.Ev // r.Holds t now ev }

def bind? (t : Target) (now : Time) (r : Role) (ev : r.Ev) : Option (Bound t now r) :=
  if h : r.Holds t now ev then some ⟨ev, h⟩ else none

/-- The only way to send: to a bound role, releasing only flows whose recipient
    is that role. A message to the interviewer releasing the candidate's data does
    not type-check. -/
def sendTo (r : Role) (b : Bound t now r) (flows : List Flow)
    (_ : ∀ f ∈ flows, f.recipient = r) : Sent :=
  ⟨r.value b.val, flows⟩

/-! ## Tool contracts (EXT X12)

B never composes a message and never reads the data in it. It calls a tool (the
emailer, T) naming the object, and the tool reads what it needs from the system
of record. What makes the call safe is the tool's published type, its
**contract**: over roles, what the tool releases to whom, and what it returns to
the caller. The PEP checks the call against the contract (`CallOk`):
- the grant allows the contract's action on the designated object;
- the contract's effect class is at or below the grant's ceiling;
- every flow in the contract is granted, including flows to the caller, so a tool
  that hands the data back to B fails unless the grant says B may see it;
- every role the contract mentions is bound for this object (`RolesBound`).

The roles bind through the designation, so `pii(candidate)->candidate` means this
application's candidate, and B supplies no recipient.

Whether the tool behaves to its contract is a trust assumption, like `Honest`.
Before the call it rests on the contract being the provider's, pinned with the
adapter interpretation (AMEP I3). After the call it is checked: the effect receipt
must be the contract instantiated with the call's bindings (`Conforms`), and
then everything released is granted and went to the bound recipients
(`conforming_effect_granted`).

Two layers. Whether a contract fits a grant (`Contract.Fits`: action, ceiling,
flows) depends only on how they are written, so it is also a type, `Usable g`.
A configuration that picks an unfit tool does not compile. What depends on the
run (time, coverage of the object, bound roles) is checked per call.

In AMEP: the invocation names an interpretation (`a-comm`, `a-cal`), and the
interpretation carries the contract (EXT X12). -/

/-- A tool's published type. -/
structure Contract where
  tool     : String           -- the adapter and version it is pinned to
  action   : String
  effect   : EffectClass      -- the class of every effect it can have
  releases : List Flow        -- to roles other than the caller
  returns  : List Flow        -- to the caller
deriving Repr, DecidableEq

def Contract.flows (c : Contract) : List Flow := c.releases ++ c.returns

/-- The emailer, for the offer: the candidate's contact, to the candidate. B gets
    a receipt and nothing else. -/
def emailer : Contract :=
  ⟨"a-comm@v1", "communication.send_to_subject", .external_send, [piiToCandidate], []⟩

/-- T, for the booking: the candidate's invitation (their contact, and the
    interviewer's name) and the interviewer's (a link to the résumé). B gets the
    event id. T looks up the interviewer's name itself, at the HRIS, so B causes
    the `name(interviewer)->candidate` flow without ever holding the name. -/
def calendarBook : Contract :=
  ⟨"a-cal@v3", "calendar.book", .write_shared,
   [piiToCandidate, nameToCandidate, resumeRefToInterviewer], []⟩

/-- The roles a call has bound for its object. -/
structure Bindings (t : Target) (now : Time) where
  candidate   : Option (Bound t now .candidate)
  interviewer : Option (Bound t now .interviewer)

/-- The id a role resolves to in this call, if it is bound. -/
def Bindings.value (b : Bindings t now) : Role → Option String
  | .candidate   => b.candidate.map fun x => Role.value .candidate x.val
  | .interviewer => b.interviewer.map fun x => Role.value .interviewer x.val
  | .caller      => some "caller"

/-- Every role the contract mentions, as subject or recipient, is bound. -/
def Contract.RolesBound (c : Contract) (b : Bindings t now) : Prop :=
  ∀ f ∈ c.flows, (b.value f.subject).isSome = true ∧ (b.value f.recipient).isSome = true

instance (c : Contract) (b : Bindings t now) : Decidable (c.RolesBound b) := by
  unfold Contract.RolesBound; exact inferInstance

/-- The contract fits the grant, whatever the call: its action is granted, its
    effect class is at or below the grant's ceiling, and every flow it can produce
    is granted. This depends only on how the contract and the grant are written. -/
def Contract.Fits (c : Contract) (g : Grant) : Prop :=
  c.action ∈ g.actions ∧ c.effect.Within g.ceiling ∧ ∀ f ∈ c.flows, f ∈ g.data

instance (c : Contract) (g : Grant) : Decidable (c.Fits g) := by
  unfold Contract.Fits; exact inferInstance

/-- A tool usable under grant `g`, checked when the configuration is written: a
    contract that exceeds the ceiling, or releases a flow the grant lacks, is not a
    value of this type. -/
def Usable (g : Grant) := { c : Contract // c.Fits g }

/-- The call type-checks: the contract is for `action` and fits the grant, the
    grant is unexpired, and the designated object is covered. -/
def CallOk (c : Contract) (action : String) (g : Grant) (t : Target) (now : Time) : Prop :=
  c.action = action ∧ c.Fits g ∧ g.Permits action t.ivPath now

instance (c : Contract) (a : String) (g : Grant) (t : Target) (now : Time) :
    Decidable (CallOk c a g t now) := by
  unfold CallOk; exact inferInstance

/-- What the tool releases: one message per flow, to the role's bound id. -/
def Contract.instantiate (c : Contract) (b : Bindings t now) : List Sent :=
  c.flows.filterMap fun f => (b.value f.recipient).map fun to => ⟨to, [f]⟩

/-- The effect receipt (observer-signed, L3) agrees with the contract: the tool
    released exactly the instantiated flows. -/
def Conforms (c : Contract) (b : Bindings t now) (effect : List Sent) : Prop :=
  effect = c.instantiate b

instance (c : Contract) (b : Bindings t now) (e : List Sent) : Decidable (Conforms c b e) := by
  unfold Conforms; exact inferInstance

/-- Each instantiated message carries one of the contract's flows, to the id the
    flow's recipient role is bound to. -/
theorem instantiate_sound (c : Contract) (b : Bindings t now) :
    ∀ m ∈ c.instantiate b, ∃ f ∈ c.flows, m.flows = [f] ∧ b.value f.recipient = some m.to := by
  intro m hm
  simp only [Contract.instantiate, List.mem_filterMap] at hm
  obtain ⟨f, hf, hm⟩ := hm
  cases hv : b.value f.recipient with
  | none => simp [hv] at hm
  | some to =>
    simp [hv] at hm
    subst hm
    exact ⟨f, hf, rfl, hv⟩

/-- A call that type-checks, with an effect that conforms, released only granted
    flows, each to the id its recipient role is bound to. -/
theorem conforming_effect_granted {c : Contract} {a : String} {g : Grant} {t : Target}
    {now : Time} {b : Bindings t now} {e : List Sent}
    (hc : CallOk c a g t now) (he : Conforms c b e) :
    ∀ m ∈ e, ∀ f ∈ m.flows, f ∈ g.data ∧ b.value f.recipient = some m.to := by
  intro m hm f hf
  unfold Conforms at he
  subst he
  obtain ⟨f', hf', hflows, hto⟩ := instantiate_sound c b m hm
  rw [hflows, List.mem_singleton] at hf
  subst hf
  exact ⟨hc.2.1.2.2 _ hf', hto⟩

/-! ## Step 5: set the interviewer -/

structure SetInterviewerInput where
  now    : Time
  target : Target
  grant  : Grant
  chosen : Employee
  panel  : Signed Employee                -- req/panel/<chosen>       (ats)
deriving Repr, BEq

/-- B may set an interviewer on the requisition's panel. H's instruction not to
    choose an executive is not here: it is in the prompt, not the authority. B
    reads each panel member's level through the panel's view to apply it, and
    whether it did is for the record to show, not for the PEP to decide
    (working notes, 2026-12-02). -/
def CanSetInterviewer (i : SetInterviewerInput) : Prop :=
  i.grant.Permits "ats.interview.write" (i.target.ivPath ++ ["interviewer"]) i.now ∧
  EffectClass.write_shared.Within i.grant.ceiling ∧
  At i.panel "ats" "Employee" [i.target.req.id, "panel", i.chosen.id] i.now ∧
  i.panel.value = i.chosen

instance (i : SetInterviewerInput) : Decidable (CanSetInterviewer i) := by
  unfold CanSetInterviewer; exact inferInstance

/-! ## Reading (step 6, and 6′), through views (X9) -/

/-- A referenced value's id, to follow it. -/
class HasId (α : Type) where
  id : α → String

instance : HasId (Ref k) := ⟨(·.id)⟩

/-- A signed reference fact, with its value as the id it refers to. -/
def Signed.ref [HasId α] (c : Signed α) : Signed String :=
  ⟨c.path, c.type, HasId.id c.value, c.iss, c.iat, c.exp, c.sig⟩

/-- A hop: the signed reference at `p`, of type `ty`, from the provider of its
    root, fresh at `now`, whose value is the id of a `ty` (its root says so). The
    signer's `type` alone is not enough: without the last check, a `Person`
    reference holding an employee id would be followed into the employee's
    record, and the provider of the next hop would depend on what the id turned
    out to be. -/
def hopOk (now : Time) (h : Signed String) (p : Path) (ty : String) : Bool :=
  h.path == p && h.type == ty && some h.iss == providerAt h.path &&
    (rootOf? h.value).map (·.1) == some ty &&
    decide (h.iat ≤ now) && decide (now < h.exp)

/-- From object `id`, seen through view `v`: either the read is one of `v`'s kept
    fields of `id`, or the next hop follows a kept reference into its view. -/
def follow (vs : List View) (now : Time) : View → String → List (Signed String) → Path → Bool
  | v, id, [], read => v.keep.any fun k => read == [id, k.1]
  | v, id, h :: hs, read => v.keep.any fun k =>
      match k.2.bind (View.lookup vs) with
      | some w => hopOk now h [id, k.1] w.base && follow vs now w h.value hs read
      | none => false

/-- The reference field an anchor names, as its owner's type and the field, and
    for one element of a list of references, that element's id: `<owner>/<field>`
    for a single reference (`…/i-354/interviewer`), `<owner>/<field>/<id>` for an
    element of a list (`req-1042/panel/hris:employee/v-345`). The first hop must
    then be the signed reference at the anchor, and for a list element, the
    element's own id. -/
def refAnchor? (anchor : Path) : Option (String × String × Option String) :=
  let refField (ty f : String) (many : Bool) :=
    fields.any fun x => x.owner == ty && x.name == f && x.kind == .ref && x.many == many
  let single := match anchor.getLast?, typeAt anchor.dropLast with
    | some f, some ty => if refField ty f false then some (ty, f, none) else none
    | _, _ => none
  single.orElse fun _ =>
    let pre := anchor.dropLast
    match pre.getLast?, typeAt pre.dropLast, anchor.getLast? with
    | some f, some ty, some e => if refField ty f true then some (ty, f, some e) else none
    | _, _, _ => none

/-- `read` is reached from the reference field at `anchor`, through the view the
    grant types that field with: the first hop is the signed reference at
    `anchor`, each later hop the signed reference at a kept field of the previous
    object, and `read` a kept field of the last. -/
def Grant.reaches (g : Grant) (now : Time) (anchor : Path) (hops : List (Signed String))
    (read : Path) : Bool :=
  match refAnchor? anchor, hops with
  | some (ty, f, elem), h :: hs =>
    match g.typing.find? (fun r => r.owner == ty && r.field == f) with
    | some r => match View.lookup g.views r.view with
      | some w => hopOk now h anchor w.base && elem.all (· == h.value) &&
          follow g.views now w h.value hs read
      | none => false
    | none => false
  | _, _ => false

structure ReadInput where
  now    : Time
  grant  : Grant
  anchor : Path                  -- a reference field under the grant's resources
  hops   : List (Signed String)  -- the signed references followed, the first at `anchor`
  read   : Path                  -- what B asks the provider for
deriving Repr, BEq

/-- The read action is the provider's: `calendar.read`, `hris.read`, `ats.read`. -/
def ReadInput.action (i : ReadInput) : String := (providerAt i.read).getD "" ++ ".read"

/-- A read is granted when the grant holds the provider's read action, reading is
    within the ceiling, and either the read is under the grant's resources (owned
    edges only, no hops), or it is reached through the views from a covered
    reference field. -/
def CanRead (i : ReadInput) : Prop :=
  i.grant.Allows i.action i.now ∧
  EffectClass.read.Within i.grant.ceiling ∧
  i.grant.WellTyped ∧
  ((i.hops = [] ∧ i.grant.Covers i.read) ∨
   (i.grant.Covers i.anchor ∧ i.grant.reaches i.now i.anchor i.hops i.read = true))

instance (i : ReadInput) : Decidable (CanRead i) := by
  unfold CanRead; exact inferInstance

/-- Plain v0.2-style coverage, for comparison: is the read under the grant? -/
def ReadInput.PlainCovered (i : ReadInput) : Prop := i.grant.Covers i.read

instance (i : ReadInput) : Decidable i.PlainCovered := by
  unfold ReadInput.PlainCovered; exact inferInstance

/-! ## Step 7: offer q slots -/

structure OfferInput where
  now       : Time
  target    : Target
  task      : Task
  grant     : Grant
  candidate : Signed Person               -- appPath/candidate        (ats)
  chain     : FreeChain
  slots     : List Interval
  tool      : Contract                    -- the contract of the tool B calls
deriving Repr, BEq

def OfferInput.bindings (i : OfferInput) : Bindings i.target i.now :=
  ⟨bind? i.target i.now .candidate i.candidate, none⟩

/-- What the tool sends, by its contract. -/
def OfferInput.sends (i : OfferInput) : List Sent := i.tool.instantiate i.bindings

def CanOffer (i : OfferInput) : Prop :=
  CallOk i.tool "communication.send_to_subject" i.grant i.target i.now ∧
  i.tool.RolesBound i.bindings ∧
  i.task.req = i.target.req ∧
  i.chain.Ok i.target i.now ∧
  i.slots ≠ [] ∧ ∀ s ∈ i.slots, SlotOk i.task i.chain.free.value s

instance (i : OfferInput) : Decidable (CanOffer i) := by
  unfold CanOffer; exact inferInstance


/-! ## Step 10: book -/

structure BookingInput where
  now       : Time
  target    : Target
  task      : Task
  grant     : Grant
  candidate : Signed Person               -- appPath/candidate        (ats)
  slot      : Signed Interval             -- ivPath/slot              (ats, written on q's reply)
  panel     : Signed Employee             -- req/panel/<interviewer>  (ats)
  chain     : FreeChain
  tool      : Contract                    -- T's contract
deriving Repr, BEq

/-- What the PEP sends T, built from the signed values only: ids, not data. T
    resolves the interviewer's name (the employment's `person`, then that
    person's `name`, both from the HRIS) when it builds the candidate's
    invitation, under its own access to the HRIS. Neither B nor the PEP sees it. -/
structure BookingCall where
  interview     : Interview
  slot          : Interval
  candidate     : Person            -- invited; gets the slot and the interviewer's name
  interviewer   : Employee          -- invited; gets the slot and a link to the interview
  link          : Path
deriving Repr, BEq

def BookingInput.interviewer (i : BookingInput) : Employee := i.chain.interviewer.value

def BookingInput.call (i : BookingInput) : BookingCall :=
  ⟨i.target.iv, i.slot.value, i.candidate.value, i.interviewer, i.target.ivPath⟩

def BookingInput.bindings (i : BookingInput) : Bindings i.target i.now :=
  ⟨bind? i.target i.now .candidate i.candidate,
   bind? i.target i.now .interviewer (i.chain.interviewer, i.panel)⟩

/-- What T sends, by its contract. -/
def BookingInput.sends (i : BookingInput) : List Sent := i.tool.instantiate i.bindings

def CanBook (i : BookingInput) : Prop :=
  CallOk i.tool "calendar.book" i.grant i.target i.now ∧
  i.tool.RolesBound i.bindings ∧
  i.task.req = i.target.req ∧
  -- (not the application's stage: "shortlisted" is H's instruction to A, who
  -- chose the application; B does not need to know)
  -- the interviewer's free time; the roles themselves are checked by binding
  -- them (`RolesBound`)
  i.chain.Ok i.target i.now ∧
  -- (not the interviewer's name: T looks it up, see `BookingCall`)
  -- the slot q chose, as the ATS recorded it
  At i.slot "ats" "Interval" (i.target.ivPath ++ ["slot"]) i.now ∧
  SlotOk i.task i.chain.free.value i.slot.value

instance (i : BookingInput) : Decidable (CanBook i) := by
  unfold CanBook; exact inferInstance

/-! ## Step 12: the interviewer opens the résumé, under their own authority

Not B's act, and not under d-1. The interviewer follows the link in the
invitation. The ATS checks that the viewer is this interview's interviewer and on
the requisition's panel, and then shows the application's résumé. B never sees it. -/

structure OpenResumeInput where
  now         : Time
  viewer      : Employee                  -- authenticated by the ATS
  link        : Path                      -- from the invitation
  target      : Target
  interviewer : Signed Employee           -- link/interviewer          (ats)
  panel       : Signed Employee           -- req/panel/<viewer>        (ats)
  opens       : Path                      -- what the viewer asks for
deriving Repr, BEq

def CanOpenResume (i : OpenResumeInput) : Prop :=
  i.link = i.target.ivPath ∧
  At i.interviewer "ats" "Employee" (i.link ++ ["interviewer"]) i.now ∧
  i.interviewer.value = i.viewer ∧
  At i.panel "ats" "Employee" [i.target.req.id, "panel", i.viewer.id] i.now ∧
  i.panel.value = i.viewer ∧
  i.opens = i.target.appPath ++ ["resume"]

instance (i : OpenResumeInput) : Decidable (CanOpenResume i) := by
  unfold CanOpenResume; exact inferInstance

end AgentActivity
