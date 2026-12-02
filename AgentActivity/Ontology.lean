import AgentActivity.Val

set_option linter.unusedSimpArgs false

/-!
# The ontology: one tree per object

A recruiter's agent A delegates the scheduling of one interview to agent B. The
objects involved live in three systems of record, each the provider of one kind of
root:

| Provider | Root type | Example id |
|---|---|---|
| ATS (`ats`) | `Requisition` | `ats:requisition/req-1042` |
| HRIS (`hris`) | `Employee`, `Person` | `hris:employee/v-345`, `hris:person/p-345` |
| Calendar service T (`calendar`) | `FreeBusy` | `calendar:freebusy/cal-v-345` |

Persons (`hris:person/q-1234`, the candidate; `hris:person/H`, the hiring
manager; `hris:person/p-345`, the individual employed as v-345) are HRIS roots,
reached from the other trees only by reference. A person's record holds their
personal data; here, the name, the email address and the phone number.

**An employee is an employment of a person.** `hris:employee/v-345` names one
employment, and its `person` field is a reference to the individual. The edge is on
the employment because a person can exist without one (a candidate, a former
employee), and one person can hold several (a rehire, two concurrent positions).
Since it is a reference, a grant over an employee reaches the work attributes
(`level`, `calendar`) and stops at the person: the name is the person's, not the
employment's.

**One name per object.** Every object has exactly one id, of the form
`<provider>:<type>/<id>`. A path such as
`ats:requisition/req-1042/applications/ats:application/a-778/interviews/ats:interview/i-354`
is how the interview is *reached* from its root. It is not a second name.

**Fields have kinds.** Each field of a type is
- a scalar (`stage`, `slot`),
- owned (`⇒`): a subtree, part of this object (`applications`, `interviews`,
  `resume`), or
- a reference (`→`): the id of an object rooted elsewhere (`owner`, `panel`,
  `candidate`, `interviewer`, `calendar`, `person`).

Authority follows owned edges and stops at references. This is the GraphQL shape
(types, fields, resolvers) plus ownership, which GraphQL does not have.

## AMEP

AMEP v0.2 resources are strings matched by prefix patterns with `*` (§7). There is
no schema and no notion of edge kind, so `ats:requisition/req-1042/*` cannot tell
the requisition's own subtree from a link to someone's personal record.
**Finding for the CG:** pattern meaning should come from a typed schema per
namespace, with edge kinds, registered under §19.1 (today §19.1 registers only
namespace names). `coveredBy` below is that meaning: `**` crosses owned edges and
stops at references.

```text
mandate resources:    ["ats:requisition/req-1042/**"]
covers:               …/applications/ats:application/a-778/interviews/ats:interview/i-354/slot
does not cover:       hris:person/q-1234/address      (reached only through a reference)
```

## ARIA

ARIA 1.0 scopes (§6) have three segments, `namespace:resource:action`
(`ats:interview:write`). They cannot name req-1042 or i-354, and they carry no
schema. Narrowing to one object is left to receiver policy (AMEP's `USE-CASE.md`,
open question 4). Here the precision comes from the AMEP claims and the signed facts.
-/

namespace AgentActivity

/-! ## Names

**A field's kind is its type.** A field of type `Ref k` is a reference: it holds
the id of an object of kind `k`, rooted elsewhere or owned elsewhere in the tree.
A field whose type is a node (`InterviewNode`, `List ApplicationNode`) is owned:
the subtree is part of this object. Anything else is a scalar. So the node
structures below say everything the `fields` table says; the table is the same
schema as data, for interpreting the strings in a delegation.

`Ref` is indexed by the kind of node, not by the node type itself, so that a node
can carry its own id (`PersonNode.id : Ref .person`) without referring to itself. -/

/-- The kinds of node. -/
inductive NodeKind
  | requisition | application | interview | resume | employee | person | freeBusy
deriving Repr, BEq, DecidableEq

/-- The id of a node of kind `k`. -/
structure Ref (k : NodeKind) where
  id : String
deriving Repr, BEq, DecidableEq

/-- `hris:person/…`: a candidate or the hiring manager. -/
abbrev Person := Ref .person
/-- `hris:employee/…`: one employment of a person; a possible interviewer. -/
abbrev Employee := Ref .employee
/-- `ats:requisition/…`: the root of the hiring process for one position. -/
abbrev Requisition := Ref .requisition
/-- `ats:application/…`: one candidate's application, owned by a requisition. -/
abbrev Application := Ref .application
/-- `ats:interview/…`: one interview, owned by an application. -/
abbrev Interview := Ref .interview
/-- `ats:resume/…`: the résumé document an application owns. -/
abbrev Resume := Ref .resume
/-- `calendar:freebusy/…`: T's free/busy record for one employee's calendar. -/
abbrev Calendar := Ref .freeBusy

/-! ## Scalars -/

/-- Epoch seconds. -/
abbrev Time := Int

structure Interval where
  start : Time
  stop  : Time
deriving Repr, BEq, DecidableEq

/-- `s` lies inside `f`. -/
def Interval.Within (s f : Interval) : Prop := f.start ≤ s.start ∧ s.stop ≤ f.stop

instance (s f : Interval) : Decidable (s.Within f) := inferInstanceAs (Decidable (_ ∧ _))

inductive Stage | applied | shortlisted | rejected | withdrawn
deriving Repr, BEq, DecidableEq

inductive Level | staff | manager | executive
deriving Repr, BEq, DecidableEq

/-! ## The nodes (the spec view: what is true) -/

/-- `ats:interview/…`. B fills in `interviewer` (step 5); the ATS fills in `slot`
    from q's reply (step 9). -/
structure InterviewNode where
  id          : Ref .interview
  interviewer : Option (Ref .employee)
  slot        : Option Interval
deriving Repr, BEq

/-- `ats:resume/…`: the résumé, owned by its application. Its content is not
    modelled, so the node is its id. -/
structure ResumeNode where
  id : Ref .resume
deriving Repr, BEq

/-- `ats:application/…`. -/
structure ApplicationNode where
  id         : Ref .application
  candidate  : Ref .person
  stage      : Stage
  resume     : ResumeNode
  interviews : List InterviewNode
deriving Repr, BEq

/-- `ats:requisition/…`, a root (provider `ats`). -/
structure RequisitionNode where
  id           : Ref .requisition
  owner        : Ref .person
  panel        : List (Ref .employee)
  applications : List ApplicationNode
deriving Repr, BEq

/-- `hris:employee/…`, a root (provider `hris`): one employment. `person` is the
    reference to the individual employed; `calendar` is the reference to the
    employee's free/busy record at T. -/
structure EmployeeNode where
  id       : Ref .employee
  person   : Ref .person
  level    : Level
  calendar : Ref .freeBusy
deriving Repr, BEq

/-- `hris:person/…`, a root (provider `hris`): the individual, and their personal
    data. Only the name, the email address and the phone number are modelled. -/
structure PersonNode where
  id    : Ref .person
  name  : String
  email : String
  phone : String
deriving Repr, BEq

/-- `calendar:freebusy/…`, a root (provider `calendar`). -/
structure FreeBusyNode where
  id   : Ref .freeBusy
  free : List Interval
deriving Repr, BEq

/-! ### The nodes as values (`Val.lean`)

An id is its string, an enumeration its constructor's name, and a node an object
keyed by the schema's field names. -/

instance : ToVal (Ref k) := ⟨fun x => .str x.id⟩

instance : ToVal ResumeNode := ⟨fun x => .obj [("id", toVal x.id)]⟩

instance : ToVal Interval := ⟨fun x => .obj [("start", toVal x.start), ("stop", toVal x.stop)]⟩

instance : ToVal Stage := ⟨fun
  | .applied => .str "applied" | .shortlisted => .str "shortlisted"
  | .rejected => .str "rejected" | .withdrawn => .str "withdrawn"⟩

instance : ToVal Level := ⟨fun
  | .staff => .str "staff" | .manager => .str "manager" | .executive => .str "executive"⟩

instance : ToVal InterviewNode := ⟨fun x => .obj
  [("id", toVal x.id), ("interviewer", toVal x.interviewer), ("slot", toVal x.slot)]⟩

instance : ToVal ApplicationNode := ⟨fun x => .obj
  [("id", toVal x.id), ("candidate", toVal x.candidate), ("stage", toVal x.stage),
   ("resume", toVal x.resume), ("interviews", toVal x.interviews)]⟩

instance : ToVal RequisitionNode := ⟨fun x => .obj
  [("id", toVal x.id), ("owner", toVal x.owner), ("panel", toVal x.panel),
   ("applications", toVal x.applications)]⟩

instance : ToVal EmployeeNode := ⟨fun x => .obj
  [("id", toVal x.id), ("person", toVal x.person), ("level", toVal x.level),
   ("calendar", toVal x.calendar)]⟩

instance : ToVal PersonNode := ⟨fun x => .obj
  [("id", toVal x.id), ("name", toVal x.name), ("email", toVal x.email), ("phone", toVal x.phone)]⟩

instance : ToVal FreeBusyNode := ⟨fun x => .obj [("id", toVal x.id), ("free", toVal x.free)]⟩

/-- The systems of record: every root, by provider. -/
structure World where
  requisitions : List RequisitionNode  -- ats
  employees    : List EmployeeNode     -- hris
  persons      : List PersonNode       -- hris
  freeBusy     : List FreeBusyNode     -- calendar

/-! ## The schema as data

Field kinds drive pattern coverage (`coveredBy`) and say what a path may go
through (`typeAt`). -/

inductive EdgeKind | scalar | owned | ref
deriving Repr, BEq, DecidableEq

structure Field where
  owner  : String      -- the type the field belongs to
  name   : String
  kind   : EdgeKind
  many   : Bool        -- a list, whose next path segment is an element's id
  target : String      -- the field's type
deriving Repr

def fields : List Field := [
  ⟨"Requisition", "owner",        .ref,    false, "Person"⟩,
  ⟨"Requisition", "panel",        .ref,    true,  "Employee"⟩,
  ⟨"Requisition", "applications", .owned,  true,  "Application"⟩,
  ⟨"Application", "candidate",    .ref,    false, "Person"⟩,
  ⟨"Application", "stage",        .scalar, false, "Stage"⟩,
  ⟨"Application", "resume",       .owned,  false, "Resume"⟩,
  ⟨"Application", "interviews",   .owned,  true,  "Interview"⟩,
  ⟨"Interview",   "interviewer",  .ref,    false, "Employee"⟩,
  ⟨"Interview",   "slot",         .scalar, false, "Interval"⟩,
  ⟨"Employee",    "person",       .ref,    false, "Person"⟩,
  ⟨"Employee",    "level",        .scalar, false, "Level"⟩,
  ⟨"Employee",    "calendar",     .ref,    false, "FreeBusy"⟩,
  ⟨"Person",      "name",         .scalar, false, "Name"⟩,
  ⟨"Person",      "email",        .scalar, false, "Email"⟩,
  ⟨"Person",      "phone",        .scalar, false, "Phone"⟩,
  ⟨"FreeBusy",    "free",         .scalar, true,  "Interval"⟩]

/-- The roots: an id prefix, its type and its provider. -/
def roots : List (String × String × String) := [
  ("ats:requisition/", "Requisition", "ats"),
  ("hris:employee/",   "Employee",    "hris"),
  ("hris:person/",     "Person",      "hris"),
  ("calendar:freebusy/", "FreeBusy",  "calendar")]

def rootOf? (id : String) : Option (String × String) :=
  (roots.find? (fun r => id.startsWith r.1)).map (·.2)

/-- The provider that must sign a fact at `path`: the provider of its root. -/
def providerAt (path : List String) : Option String :=
  match path with
  | root :: _ => (rootOf? root).map (·.2)
  | [] => none

/-- The type at the end of `segs`, walking from type `ty`. A list field is followed
    by an element id. A reference or a scalar must end the path: nothing is reached
    *through* a reference. -/
def walkType (ty : String) : List String → Option String
  | [] => some ty
  | f :: rest =>
    match fields.find? (fun x => x.owner == ty && x.name == f) with
    | none => none
    | some fd =>
      match fd.kind, fd.many, rest with
      | .owned, true,  _ :: rest' => walkType fd.target rest'   -- into one element
      | .owned, false, rest'      => walkType fd.target rest'
      | .owned, true,  []         => some fd.target             -- the list itself
      | _,      true,  []         => some fd.target             -- a whole list field
      | _,      true,  [_]        => some fd.target             -- one referenced element
      | _,      false, []         => some fd.target
      | _,      _,     _          => none                       -- through a reference

def typeAt (path : List String) : Option String :=
  match path with
  | root :: segs => (rootOf? root).bind fun (ty, _) => walkType ty segs
  | [] => none

/-- AMEP pattern meaning, as proposed: `pre/**` covers `path` when `pre` is a prefix
    of `path` and the part after the prefix crosses no reference. -/
def coveredBy (pre path : List String) : Bool :=
  pre.isPrefixOf path && (typeAt path).isSome &&
    -- every proper extension of `pre` up to `path` is itself well typed, so the
    -- walk went through owned edges only
    ((List.range (path.length - pre.length)).all fun k =>
      (typeAt (path.take (pre.length + k))).isSome)

/-! ### Examples (evaluated when the file is built) -/

section
def req := "ats:requisition/req-1042"
def app := "ats:application/a-778"
def iv  := "ats:interview/i-354"

#guard typeAt [req, "applications", app, "interviews", iv, "slot"] == some "Interval"
#guard typeAt [req, "panel", "hris:employee/v-345"] == some "Employee"
#guard typeAt [req, "applications", app, "candidate"] == some "Person"
#guard typeAt [req, "applications", app, "resume"] == some "Resume"
-- nothing is reached through a reference
#guard typeAt [req, "applications", app, "candidate", "address"] == none
#guard providerAt [req, "panel", "hris:employee/v-345"] == some "ats"
#guard providerAt ["hris:employee/v-345", "level"] == some "hris"

-- the mandate's `req-1042/**` covers the interview's slot, and the candidate's id
#guard coveredBy [req] [req, "applications", app, "interviews", iv, "slot"]
#guard coveredBy [req] [req, "applications", app, "candidate"]
-- but not anything behind the candidate reference
#guard !coveredBy [req] [req, "applications", app, "candidate", "address"]

-- an employment refers to its person; a grant over the employment reaches the
-- person's id and nothing behind it
#guard typeAt ["hris:employee/v-345", "person"] == some "Person"
#guard typeAt ["hris:employee/v-345", "person", "address"] == none
#guard coveredBy ["hris:employee/v-345"] ["hris:employee/v-345", "person"]
#guard !coveredBy ["hris:employee/v-345"] ["hris:employee/v-345", "person", "address"]
-- the name is the person's: on the person's own root, not on the employment
#guard typeAt ["hris:person/p-345", "name"] == some "Name"
#guard providerAt ["hris:person/p-345", "name"] == some "hris"
#guard typeAt ["hris:employee/v-345", "name"] == none
#guard !coveredBy ["hris:employee/v-345"] ["hris:employee/v-345", "person", "name"]
end

end AgentActivity
