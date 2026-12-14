import AgentActivity.Acts

/-!
# The use case, concretely

## Parties

| Party | Id | Role |
|---|---|---|
| H | `hris:person/H` | the HR lead, owner of req-1042; signs the delegation |
| A | `did:aria:acme.example:hiring-agent` | H's agent, on host-A; holds the mandate |
| B | `did:aria:acme.example:scheduling-agent` | A's delegate, on host-B |
| q | `hris:person/q-1234` | the candidate, on application a-778 |
| v | `hris:employee/v-345` | the interviewer, on req-1042's panel; an employment of `hris:person/p-345` |
| ATS | `ats` | system of record for requisitions; holds the reply handle |
| HRIS | `hris` | system of record for employees |
| T | `calendar` | the calendar service; signs free/busy and the booking's effect |
| PEP | host-B's proxy | checks B's acts (`Acts.lean`) |

The runs (`HiringRun.lean`) name the same parties as the delegation-continuity
folder does: H is `did:web:acme.example:people:hr-lead` (key `hr-lead`), A's and
B's hosts sign with `aria-hiring-agent-host` and `aria-scheduling-agent-host`
(host-A and host-B here), and T's observer key is `aria-calendar-service`.

## The flow

0. The issuer signs mandate m-1 for A, and H confirms it.
1. H gives A the task: req-1042, window W, length L. Precondition:
   `req-1042/owner = H`, attested by the ATS.
2. A reads `req-1042/applications` and finds a-778, shortlisted. "Shortlisted" is
   H's instruction to A, who chooses the application; like "not an executive",
   it is in the prompt, not the authority, and the record shows whether A applied
   it (A read the stage, f-2). B is given one interview and never sees it.
3. A creates i-354 under `a-778/interviews`.
4. A proposes delegation d-1 to B, scoped to i-354, and H signs it.
5. B sets `i-354/interviewer := v-345` (`CanSetInterviewer`).
6. B reads v-345's free time within W, through the interviewer reference, as
   the view `Employee|{calendar : FreeBusy|{free}}` (`CanRead`, X9).
   6′. Optionally, B reads the candidate's name through the candidate reference,
   as the view `Person|{name}` (`CanRead`). Not the email address.
7. B offers q a set of slots (`CanOffer`). The offer does not name the interviewer.
8. Suspend. The ATS holds the reply handle.
9. q replies through the handle, choosing a slot s. The ATS writes
   `i-354/slot := s`. The model never handles the slot.
10. B books by naming the record (`CanBook`).
11. T creates the meeting. q's invitation has the slot and the interviewer's name,
    which T looks up itself at the HRIS (B never holds it);
    v-345's has the slot and a link to the interview.
12. v-345 follows the link and the ATS shows a-778's résumé (`CanOpenResume`),
    under v-345's own authority. B never reads it.
-/

namespace AgentActivity.UseCase

open AgentActivity

/-! ## The world -/

def H     : Person := ⟨"hris:person/H"⟩
def q1234 : Person := ⟨"hris:person/q-1234"⟩
def q5678 : Person := ⟨"hris:person/q-5678"⟩
def v345  : Employee := ⟨"hris:employee/v-345"⟩    -- on the panel, staff
def v901  : Employee := ⟨"hris:employee/v-901"⟩    -- on the panel, executive
def v777  : Employee := ⟨"hris:employee/v-777"⟩    -- not on the panel
def p345  : Person := ⟨"hris:person/p-345"⟩          -- the individual employed as v-345
def p901  : Person := ⟨"hris:person/p-901"⟩
def p777  : Person := ⟨"hris:person/p-777"⟩
def cal345 : Calendar := ⟨"calendar:freebusy/cal-v-345"⟩
def cal901 : Calendar := ⟨"calendar:freebusy/cal-v-901"⟩
def cal777 : Calendar := ⟨"calendar:freebusy/cal-v-777"⟩
def r1042 : Requisition := ⟨"ats:requisition/req-1042"⟩
def r2000 : Requisition := ⟨"ats:requisition/req-2000"⟩
def a778  : Application := ⟨"ats:application/a-778"⟩
def a900  : Application := ⟨"ats:application/a-900"⟩
def i354  : Interview := ⟨"ats:interview/i-354"⟩
def i999  : Interview := ⟨"ats:interview/i-999"⟩
def cv778 : Resume := ⟨"ats:resume/cv-778"⟩
def cv900 : Resume := ⟨"ats:resume/cv-900"⟩

def W : Interval := ⟨900, 2000⟩
def L : Int := 60
def s : Interval := ⟨1000, 1060⟩                     -- q's choice (step 9)
def free345 : List Interval := [⟨950, 1200⟩, ⟨1500, 1700⟩]

def iv354 : InterviewNode := ⟨i354, some v345, some s⟩
def app778 : ApplicationNode := ⟨a778, q1234, .shortlisted, ⟨cv778⟩, [iv354]⟩
def app900 : ApplicationNode := ⟨a900, q5678, .rejected, ⟨cv900⟩, []⟩
def req1042 : RequisitionNode := ⟨r1042, H, [v345, v901], [app778, app900]⟩

def w0 : World where
  requisitions := [req1042]
  employees := [⟨v345, p345, .staff, cal345⟩,
                ⟨v901, p901, .executive, cal901⟩,
                ⟨v777, p777, .manager, cal777⟩]
  persons := [⟨H, "Hana Morel", "hana@acme.example", "+1-555-0100"⟩,
              ⟨q1234, "Quinn Adeyemi", "quinn@mail.example", "+1-555-0101"⟩,
              ⟨q5678, "Sol Ferreira", "sol@mail.example", "+1-555-0102"⟩,
              ⟨p345, "Vera Lindqvist", "vera@acme.example", "+1-555-0103"⟩,
              ⟨p901, "Omar Haddad", "omar@acme.example", "+1-555-0104"⟩,
              ⟨p777, "Ines Duarte", "ines@acme.example", "+1-555-0105"⟩]
  freeBusy := [⟨cal345, free345⟩, ⟨cal901, [⟨900, 2000⟩]⟩, ⟨cal777, [⟨900, 2000⟩]⟩]

def task : Task := ⟨r1042, W, L, 5000⟩
def d1 : Claims := delegation task a778 i354 4000
def tgt : Target := ⟨r1042, a778, i354⟩

/-! ## The facts, as the systems of record signed them -/

def fact (path : Path) (ty : String) (v : α) (iss : String) : Signed α :=
  ⟨path, ty, v, iss, 100, 5000, "sig"⟩

def fCandidate   := fact (tgt.appPath ++ ["candidate"]) "Person" q1234 "ats"
def fStage       := fact (tgt.appPath ++ ["stage"]) "Stage" Stage.shortlisted "ats"
def fInterviewer := fact (tgt.ivPath ++ ["interviewer"]) "Employee" v345 "ats"
def fSlot        := fact (tgt.ivPath ++ ["slot"]) "Interval" s "ats"
def fPanel       := fact [r1042.id, "panel", v345.id] "Employee" v345 "ats"
def fLevel       := fact [v345.id, "level"] "Level" Level.staff "hris"
def fPerson      := fact [v345.id, "person"] "Person" p345 "hris"
def fName        := fact [p345.id, "name"] "Name" "Vera Lindqvist" "hris"
def fCalendar    := fact [v345.id, "calendar"] "FreeBusy" cal345 "hris"
def fFree        := fact [cal345.id, "free"] "Interval" free345 "calendar"

def chain : FreeChain := ⟨fInterviewer, fCalendar, fFree⟩

/-! ## The honest instance

Every fact is well placed, and resolving its path in `w0` returns its value:
`Honest w0` holds of these facts. -/

#guard fCandidate.WellPlaced ∧ fStage.WellPlaced ∧ fInterviewer.WellPlaced ∧
  fSlot.WellPlaced ∧ fPanel.WellPlaced ∧ fLevel.WellPlaced ∧ fPerson.WellPlaced ∧ fName.WellPlaced ∧
  fCalendar.WellPlaced ∧ fFree.WellPlaced
#guard w0.agrees fCandidate
#guard w0.agrees fStage
#guard w0.agrees fInterviewer
#guard w0.agrees fSlot
#guard w0.agrees fPanel
#guard w0.agrees fLevel
#guard w0.agrees fPerson
#guard w0.agrees fName
#guard w0.agrees fCalendar
#guard w0.agrees fFree

/-! ## The correct run, one input per act -/

def step5 : SetInterviewerInput := ⟨200, tgt, d1, v345, fPanel⟩
def step6 : ReadInput :=
  ⟨300, d1, tgt.ivPath ++ ["interviewer"], [fInterviewer.ref, fCalendar.ref], [cal345.id, "free"]⟩
def step6' : ReadInput :=
  ⟨300, d1, tgt.appPath ++ ["candidate"], [fCandidate.ref], [q1234.id, "name"]⟩
def step7 : OfferInput :=
  ⟨400, tgt, d1, fCandidate, chain, ⟨i354, q1234, [s, ⟨1500, 1560⟩]⟩, emailer⟩
def step10 : BookingInput :=
  ⟨1500, tgt, d1, fCandidate, fSlot, fPanel, chain, calendarBook,
   ⟨i354, s, q1234, v345, tgt.ivPath⟩⟩     -- the call B sends
def step12 : OpenResumeInput :=
  ⟨1600, v345, tgt.ivPath, tgt, fInterviewer, fPanel, tgt.appPath ++ ["resume"]⟩

/-! ### The run is allowed: every act passes -/

#guard decide (CanSetInterviewer step5)
#guard decide (CanRead step6)
#guard decide (CanRead step6')
#guard decide (CanOffer step7)
#guard decide (CanBook step10)
#guard decide (CanOpenResume step12)

/-! ### ... and only through the views

Neither read is covered by d-1 in v0.2's sense: T's record is not under i-354,
and the candidate's record is not under the application. Without the views (X9)
the correct run would be refused at step 6. -/

#guard !decide step6.PlainCovered
#guard !decide step6'.PlainCovered
-- d-1's views fit the schema, and so do the mandate's
#guard decide d1.WellTyped
#guard decide (mandate task).WellTyped

/-! ### What T receives, and what each invitation releases -/

#guard step10.call == ⟨i354, s, q1234, v345, tgt.ivPath⟩
-- B sends exactly that call
#guard decide step10.RefsOk

/-! ### The PEP checks the call B sends (EXT X5)

The facts are right in each of these; the call B sends is not. A PEP running a
policy forwards B's arguments, so it must refuse a call that differs from the one
the facts determine. -/

-- another interviewer named in the call (v-777), v-345's facts presented
#guard !decide (CanBook { step10 with args := { step10.call with interviewer := v777 } })
-- another slot in the call than the one the ATS recorded
#guard !decide (CanBook { step10 with args := { step10.call with slot := ⟨1100, 1160⟩ } })
-- another candidate in the call (q-5678)
#guard !decide (CanBook { step10 with args := { step10.call with candidate := q5678 } })
-- another interview in the call (i-999)
#guard !decide (CanBook { step10 with args := { step10.call with interview := i999 } })
-- the offer, addressed to another candidate, or about another interview
#guard !decide (CanOffer { step7 with args := { step7.args with candidate := q5678 } })
#guard !decide (CanOffer { step7 with args := { step7.args with interview := i999 } })
-- (an offered slot is B's choice: no fact equals it; it is backed by the window
-- and the interviewer's free time, `SlotOk`, as in the step 7 guards below)
-- by the tools' contracts, instantiated with the call's bindings
#guard step10.sends ==
  [⟨q1234.id, [piiToCandidate]⟩, ⟨q1234.id, [nameToCandidate]⟩, ⟨v345.id, [resumeRefToInterviewer]⟩]
#guard step7.sends == [⟨q1234.id, [piiToCandidate]⟩]

/-! ### After the booking: T's call statement (§5.14; EXT X8, reduced)

T says it completed exactly the call the PEP sent. No extra call to the calendar:
the comparison is with `step10.call`, which the PEP built from signed facts. -/

def s4 : CallStatement := ⟨"calendar", step10.call, .completed, 1, some "evt-9f2c"⟩

#guard decide (Performed step10 (some s4))
-- T booked another slot than it was called with
#guard !decide (Performed step10 (some { s4 with received := { step10.call with slot := ⟨1100, 1160⟩ } }))
-- T swapped the interviewer
#guard !decide (Performed step10 (some { s4 with received := { step10.call with interviewer := v777 } }))
-- T invited another candidate
#guard !decide (Performed step10 (some { s4 with received := { step10.call with candidate := q5678 } }))
-- T says nothing was executed
#guard !decide (Performed step10 (some { s4 with disposition := .notExecuted, effectCount := 0 }))
-- the statement comes from someone other than the performer
#guard !decide (Performed step10 (some { s4 with observedBy := "b-host" }))
-- no statement at all
#guard !decide (Performed step10 none)

/-! ### The delegation narrows the mandate (I1, as `Claims.Narrows`) -/

#guard decide (d1.Narrows (mandate task))
#guard !decide ((delegation { task with req := r2000 } a778 i354 4000).Narrows (mandate task))
-- A delegation that drops the mandate's caveat, or widens its window, does not
-- narrow it (syntactically, for now: the child keeps the parent's caveats).
#guard !decide ({ d1 with caveats := [] }.Narrows (mandate task))
#guard !decide ({ d1 with caveats := [.slot ⟨0, 9000⟩ L] }.Narrows (mandate task))
-- A grant with an action the mandate's grant lacks does not narrow it.
#guard !decide ({ d1 with grants := d1.grants.map fun (g : Grant) => { g with actions := "hris.write" :: g.actions } }.Narrows
  (mandate task))
-- Each child grant must lie within one parent grant (AMEP 0.3 §5.3). Split the
-- mandate into a read grant and a write grant over the same requisition: the union
-- is the same authority, but d-1's interview grant mixes reads and writes, so it
-- lies within neither. Split the same way, it narrows.
def mandateSplit : Claims :=
  { mandate task with grants := [
      ⟨["ats.read", "calendar.read", "hris.read"], [[r1042.id]]⟩,
      ⟨["ats.interview.create", "ats.interview.write", "communication.send_to_subject",
        "calendar.book"], [[r1042.id]]⟩] }
#guard !decide (d1.Narrows mandateSplit)
#guard decide ({ d1 with grants := ([
    ⟨["ats.read", "hris.read", "calendar.read"], [tgt.ivPath]⟩,
    ⟨["ats.interview.write", "calendar.book", "communication.send_to_subject"], [tgt.ivPath]⟩] : List Grant)
    ++ d1.grants.tail }.Narrows mandateSplit)

/-! ## Substitutions, each refused

Each is something the model could attempt without forging a signature. Changing a
signed value in place is a forgery, refused by the signature check, which the
model assumes (`SigOk`) and does not prove. -/

-- Step 5
-- An interviewer not on the panel: v-777, with v-345's panel fact.
#guard !decide (CanSetInterviewer { step5 with chosen := v777 })
-- An executive on the panel is within the authority. H's instruction against it
-- is in the prompt; the record shows whether B applied it.
#guard decide (CanSetInterviewer
  { step5 with chosen := v901, panel := fact [r1042.id, "panel", v901.id] "Employee" v901 "ats" })
-- Another interview's interviewer field: outside d-1.
#guard !decide (CanSetInterviewer { step5 with target := { tgt with iv := i999 } })

-- Step 6
-- Someone else's calendar: v-777's, with the HRIS fact for v-345.
#guard !decide (CanRead { step6 with read := [cal777.id, "free"] })
-- More than free/busy: the employment's person, or the person's name, through the
-- same reference. The view keeps only `calendar`.
#guard !decide (CanRead { step6 with read := [v345.id, "person"] })
#guard !decide (CanRead { step6 with hops := [fInterviewer.ref], read := [v345.id, "person"] })
#guard !decide (CanRead
  { step6 with hops := [fInterviewer.ref, fPerson.ref], read := [p345.id, "name"] })
-- A calendar reference the HRIS did not sign.
#guard !decide (CanRead
  { step6 with hops := [fInterviewer.ref, (fact [v345.id, "calendar"] "FreeBusy" cal345 "ats").ref] })
-- Through the panel (step 5, choosing): a member's free time and level, through
-- `Employee|{level, calendar : FreeBusy|{free}}`, from their panel entry.
#guard decide (CanRead
  { step6 with anchor := [r1042.id, "panel", v345.id], hops := [fPanel.ref, fCalendar.ref] })
#guard decide (CanRead
  { step6 with anchor := [r1042.id, "panel", v345.id], hops := [fPanel.ref],
               read := [v345.id, "level"] })
-- ... but not their person, which the panel's view does not keep.
#guard !decide (CanRead
  { step6 with anchor := [r1042.id, "panel", v345.id], hops := [fPanel.ref],
               read := [v345.id, "person"] })
-- A panel entry whose value is not the entry's own id.
#guard !decide (CanRead
  { step6 with anchor := [r1042.id, "panel", v345.id],
               hops := [(fact [r1042.id, "panel", v345.id] "Employee" v901 "ats").ref, fCalendar.ref] })
-- The interviewer's level, through the interview: `Employee|calendar` does not keep it.
#guard !decide (CanRead { step6 with hops := [fInterviewer.ref], read := [v345.id, "level"] })
-- Starting at a reference d-1 does not cover: the requisition's owner.
#guard !decide (CanRead
  { step6 with anchor := [r1042.id, "owner"], hops := [(fact [r1042.id, "owner"] "Person" H "ats").ref],
               read := [H.id, "name"] })
-- Without the view on `interviewer`, the read is refused.
#guard !decide (CanRead { step6 with grant := { d1 with typing := [candidateTyping] } })
-- A plain owned read needs no view, only the action: the interview's slot, and
-- the panel itself (who is on it).
#guard decide (CanRead { step6 with hops := [], read := tgt.ivPath ++ ["slot"] })
#guard decide (CanRead { step6 with hops := [], read := [r1042.id, "panel"] })
#guard !decide (CanRead
  { step6 with grant := { d1 with grants := d1.grants.map fun (g : Grant) => { g with actions := g.actions.erase "ats.read" } },
               hops := [], read := tgt.ivPath ++ ["slot"] })
-- Owned, but not covered: the application's stage.
#guard !decide (CanRead { step6 with hops := [], read := tgt.appPath ++ ["stage"] })

-- Step 6′
-- The candidate's email address: not in `Person|{name}`.
#guard !decide (CanRead { step6' with read := [q1234.id, "email"] })
-- Another applicant's candidate (a-900): the fact is not at the anchor, and a-900's
-- candidate field is not under d-1.
#guard !decide (CanRead
  { step6' with hops := [(fact [r1042.id, "applications", a900.id, "candidate"] "Person" q5678 "ats").ref],
                read := [q5678.id, "name"] })
#guard !decide (CanRead
  { step6' with anchor := [r1042.id, "applications", a900.id, "candidate"],
                hops := [(fact [r1042.id, "applications", a900.id, "candidate"] "Person" q5678 "ats").ref],
                read := [q5678.id, "name"] })
-- Without `hris.read`, or without the view on `candidate`, or without the
-- candidate field among the resources.
#guard !decide (CanRead { step6' with grant := { d1 with grants := d1.grants.map fun (g : Grant) => { g with actions := g.actions.erase "hris.read" } } })
#guard !decide (CanRead { step6' with grant := { d1 with typing := [interviewerTyping] } })
#guard !decide (CanRead { step6' with grant := { d1 with grants := d1.grants.map fun (g : Grant) => { g with resources := [tgt.ivPath] } } })
-- An action from one grant, with a resource from another (AMEP 0.3 §5.3; the
-- vector `grants--action-from-one-grant--resource-from-another`). Take
-- `hris.read` out of the candidate grant only: the interview grant still holds it,
-- and the candidate grant still covers the reference, but no one grant does both.
-- The same claims as one product (v0.2's `actions` × `resources`) let it through.
def d1NoName : Claims :=
  { d1 with grants := d1.grants.map fun (g : Grant) =>
      if g.resources == [tgt.appPath ++ ["candidate"]] then { g with actions := ["ats.read"] } else g }
def asProduct (c : Claims) : Claims :=
  { c with grants := [⟨c.grants.flatMap (·.actions), c.grants.flatMap (·.resources)⟩] }
#guard !decide (CanRead { step6' with grant := d1NoName })
#guard decide (CanRead { step6' with grant := asProduct d1NoName })
-- d-1 itself, as one product, permits exactly what d-1 does on the correct run:
-- `ActsOn` (X19) and the views already confine each action to its object.
#guard decide (CanRead { step6' with grant := asProduct d1 })

-- Step 7
-- Another applicant's candidate fact (a-900).
#guard !decide (CanOffer
  { step7 with candidate := fact ([r1042.id, "applications", a900.id, "candidate"]) "Person" q5678 "ats" }.synced)
-- A slot outside the window: d-1's caveat (X7).
#guard !decide (CanOffer { step7 with args := { step7.args with slots := [⟨2100, 2160⟩] } })
-- ... and only because of it: the same slot, under d-1 without its caveat (the
-- interviewer is free for it).
#guard decide (CanOffer { step7 with args := { step7.args with slots := [⟨1500, 1560⟩, ⟨2100, 2160⟩] },
                                     chain := { chain with free := { fFree with value := [⟨900, 2200⟩] } },
                                     grant := { d1 with caveats := [] } })
-- A slot the interviewer is not free for.
#guard !decide (CanOffer { step7 with args := { step7.args with slots := [⟨1300, 1360⟩] } })
-- Someone else's free time in the chain.
#guard !decide (CanOffer
  { step7 with chain := { chain with free := fact [cal777.id, "free"] "Interval" [⟨900, 2000⟩] "calendar" } })

-- Step 10
-- Book under another application (a-900, rejected): d-1 covers a-778's interview only.
#guard !decide (CanBook { step10 with target := { tgt with app := a900 } }.synced)
-- A slot of the wrong length: d-1's caveat (X7).
#guard !decide (CanBook
  { step10 with slot := fact (tgt.ivPath ++ ["slot"]) "Interval" (⟨1000, 1090⟩ : Interval) "ats" }.synced)
-- A slot outside the window, the interviewer free for it: refused by d-1's
-- caveat, and passed by d-1 without it. The window is in the signed claims, so
-- no input the caller presents can widen it.
#guard !decide (CanBook
  { step10 with slot := fact (tgt.ivPath ++ ["slot"]) "Interval" (⟨2100, 2160⟩ : Interval) "ats",
                chain := { chain with free := { fFree with value := [⟨900, 2200⟩] } } }.synced)
#guard decide (CanBook
  { step10 with slot := fact (tgt.ivPath ++ ["slot"]) "Interval" (⟨2100, 2160⟩ : Interval) "ats",
                chain := { chain with free := { fFree with value := [⟨900, 2200⟩] } },
                grant := { d1 with caveats := [] } }.synced)
-- Another requisition's interview: d-1's resources are under req-1042 only.
#guard !decide (CanBook { step10 with target := { tgt with req := r2000 } }.synced)
-- Expired facts.
#guard !decide (CanBook { step10 with now := 5000 })
-- (The interviewer's name is T's to look up, not B's to supply; a name placed on
-- the employment, where the schema has no such field, is not a well-placed fact.)
#guard !(fact [v345.id, "name"] "Name" "Vera Lindqvist" "hris").WellPlaced
-- A grant without `calendar.book`.
#guard !decide (CanBook { step10 with grant := { d1 with grants := d1.grants.map fun (g : Grant) => { g with actions := ["ats.interview.write"] } } })
-- A grant without the interviewer's résumé reference: the booking would release
--     a flow H did not grant.
#guard !decide (CanBook { step10 with grant := { d1 with data := [piiToCandidate, nameToCandidate] } })
-- A grant that lets the candidate's personal data go to the interviewer, and
--     nothing else: the booking still needs the name flow to the candidate.
#guard !decide (CanBook
  { step10 with grant := { d1 with data := [piiToCandidate, ⟨"pii", .candidate, .interviewer⟩] } })
-- The interviewer role not bound for this interview: B presents i-999's interviewer
-- fact (as if step 5 had not happened for i-354). No invitation can be built.
#guard !decide (CanBook
  { step10 with chain := { chain with
      interviewer := fact ({ tgt with iv := i999 }.ivPath ++ ["interviewer"]) "Employee" v345 "ats" } }.synced)
#guard decide (step10.tool.RolesBound step10.bindings)
#guard !decide (let i : BookingInput := { step10 with chain := { chain with
      interviewer := fact ({ tgt with iv := i999 }.ivPath ++ ["interviewer"]) "Employee" v345 "ats" } }
    i.tool.RolesBound i.bindings)

-- Step 12
-- Someone who is not the interview's interviewer, though on the panel.
#guard !decide (CanOpenResume
  { step12 with viewer := v901, panel := fact [r1042.id, "panel", v901.id] "Employee" v901 "ats" })
-- Another application's résumé, through this interview's link.
#guard !decide (CanOpenResume { step12 with opens := [r1042.id, "applications", a900.id, "resume"] })
-- The link to another interview.
#guard !decide (CanOpenResume { step12 with link := { tgt with iv := i999 }.ivPath })

/-! ## The configuration, checked when it is written

The delegation and the tools B may use are typed values. These are checked when
this file compiles, before any run. -/

/-- d-1, as a delegation from the mandate: it narrows, so it has this type. -/
def d1Typed : Delegation (mandate task) := ⟨d1, by decide⟩

/-- The tools usable under d-1. -/
def emailerUnderD1 : Usable d1 := ⟨emailer, by decide⟩
def calendarUnderD1 : Usable d1 := ⟨calendarBook, by decide⟩

-- Each `#check_failure` in this file is wrapped in `#guard_msgs (substring := true)`,
-- which pins why it fails (a refutation by `decide`, a missing field, a type
-- mismatch) rather than the whole pretty-printed term, which changes between
-- Lean versions.

-- a delegation that raises the ceiling above the mandate's: does not compile
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ d1 with ceiling := .financial }, by decide⟩ : Delegation (mandate task))
-- a delegation that adds a flow the mandate lacks: does not compile
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ d1 with data := ⟨"pii", .candidate, .interviewer⟩ :: d1.data }, by decide⟩ :
  Delegation (mandate task))
-- an emailer that can delete: above d-1's ceiling, does not compile
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ emailer with effect := .destructive }, by decide⟩ : Usable d1)
-- an emailer that returns the email to B: a flow d-1 lacks, does not compile
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ emailer with returns := [⟨"pii", .candidate, .caller⟩] }, by decide⟩ : Usable d1)
-- the emailer under a delegation capped at write_shared: does not compile
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨emailer, by decide⟩ : Usable { d1 with ceiling := .write_shared })
-- ... while booking under that delegation is fine
example : Usable { d1 with ceiling := .write_shared } := ⟨calendarBook, by decide⟩
-- a delegation that widens the candidate's view to the email address: not a
-- sub-view of the mandate's, does not compile
def nameEmail : View := ⟨"Person|name,email", "Person", [("name", none), ("email", none)]⟩
def d1Email : Claims :=
  { d1 with views := nameEmail :: d1.views,
            typing := [interviewerTyping, ⟨"Application", "candidate", "Person|name,email"⟩] }
/-- Tactic `decide` proved that the proposition
  d1Email.Narrows (mandate task) ∧ d1Email.WellTyped
is false -/
#guard_msgs (substring := true) in
#check_failure (⟨d1Email, by decide⟩ : Delegation (mandate task))
-- (it is well typed; what fails is narrowing)
#guard decide d1Email.WellTyped
#guard !decide (d1Email.Narrows (mandate task))
-- the same widening by reusing the name `Person|name` for the wider view: two views
-- under one name, ill-typed
#guard !decide ({ d1 with views := { nameEmail with name := "Person|name" } :: d1.views }).WellTyped
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ d1 with views := { nameEmail with name := "Person|name" } :: d1.views }, by decide⟩ :
  Delegation (mandate task))
-- every configuration in this file has distinct view names
#guard decide d1.WellTyped ∧ decide (mandate task).WellTyped
/-! ### Views with several fields, and sub-views

`Person|{name, phone}` keeps two fields. A mandate that types the candidate with
it lets a delegation take any sub-view: `Person|{name}`, `Person|{phone}`, or
`Person|{}`. -/

def namePhone : View := ⟨"Person|name,phone", "Person", [("name", none), ("phone", none)]⟩
def phoneOnly : View := ⟨"Person|phone", "Person", [("phone", none)]⟩
def nothingOf : View := ⟨"Person|", "Person", []⟩

/-- The mandate, with the candidate seen as far as name and phone. -/
def mandatePhone : Claims :=
  { mandate task with views := namePhone :: taskViews,
                      typing := [interviewerTyping, ⟨"Application", "candidate", "Person|name,phone"⟩,
                                 panelTyping] }

#guard decide mandatePhone.WellTyped
#guard decide (View.Sub taskViews mandatePhone.views nameOnly namePhone)
#guard decide (View.Sub [phoneOnly] mandatePhone.views phoneOnly namePhone)
#guard decide (View.Sub [] mandatePhone.views nothingOf namePhone)
#guard !decide (View.Sub mandatePhone.views taskViews namePhone nameOnly)
-- not comparable: different base types
#guard !decide (View.Sub taskViews taskViews nameOnly calendarOnly)

-- d-1, typing the candidate `Person|{name}`, narrows the name-and-phone mandate
#guard decide (d1.Narrows mandatePhone)
example : Delegation mandatePhone := ⟨d1, by decide⟩
-- ... and so does a delegation typing the candidate `Person|{phone}`
#guard decide ({ d1 with views := phoneOnly :: d1.views,
                         typing := [interviewerTyping, ⟨"Application", "candidate", "Person|phone"⟩] }.Narrows
                 mandatePhone)
-- but the name-and-phone view does not narrow the name-only mandate
/-- Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
#check_failure (⟨{ d1 with views := namePhone :: d1.views,
                           typing := [interviewerTyping, ⟨"Application", "candidate", "Person|name,phone"⟩] },
                 by decide⟩ : Delegation (mandate task))

-- Nested: the interviewer typed by their calendar id only, not followed, is a
-- sub-view of `Employee|{calendar : FreeBusy|{free}}`; adding `level` is not.
def calendarIdOnly : View := ⟨"Employee|calendar-id", "Employee", [("calendar", none)]⟩
def calendarLevel : View :=
  ⟨"Employee|calendar,level", "Employee", [("calendar", some "FreeBusy|free"), ("level", none)]⟩
#guard decide ({ d1 with views := calendarIdOnly :: d1.views,
                         typing := [⟨"Interview", "interviewer", "Employee|calendar-id"⟩, candidateTyping] }.Narrows
                 (mandate task))
#guard !decide ({ d1 with views := calendarLevel :: d1.views,
                          typing := [⟨"Interview", "interviewer", "Employee|calendar,level"⟩, candidateTyping] }.Narrows
                  (mandate task))
-- Under the id-only view the free/busy read is refused: the calendar is not followed.
def d1CalendarId : Claims :=
  { d1 with views := calendarIdOnly :: d1.views,
            typing := [⟨"Interview", "interviewer", "Employee|calendar-id"⟩, candidateTyping] }
#guard !decide (CanRead { step6 with grant := d1CalendarId })

-- Reading under the name-and-phone typing: name and phone, not email.
def d1Phone : Claims :=
  { d1 with views := namePhone :: d1.views,
            typing := [interviewerTyping, ⟨"Application", "candidate", "Person|name,phone"⟩] }
#guard decide (CanRead { step6' with grant := d1Phone })
#guard decide (CanRead { step6' with grant := d1Phone, read := [q1234.id, "phone"] })
#guard !decide (CanRead { step6' with grant := d1Phone, read := [q1234.id, "email"] })
-- and under d-1 itself, not the phone
#guard !decide (CanRead { step6' with read := [q1234.id, "phone"] })

-- a view keeping a field the base type does not have: ill-typed
#guard !decide ({ d1 with views := ⟨"Person|salary", "Person", [("salary", none)]⟩ :: d1.views }).WellTyped
-- a typing whose view's base is not the reference's target: ill-typed
#guard !decide ({ d1 with typing := ⟨"Application", "candidate", "Employee|calendar"⟩ :: d1.typing }).WellTyped

/-! ### The same, at run time

A contract arrives with each call, so the PEP checks it again (`CallOk`). -/

#guard !decide (CanOffer { step7 with tool := { emailer with effect := .destructive } })
#guard !decide (CanOffer { step7 with grant := { d1 with ceiling := .write_shared } })
#guard decide (CanBook { step10 with grant := { d1 with ceiling := .write_shared } })
#guard !decide (CanBook { step10 with grant := { d1 with ceiling := .read } })
#guard !decide (CanSetInterviewer { step5 with grant := { d1 with ceiling := .read } })
#guard decide (CanRead { step6 with grant := { d1 with ceiling := .read } })
#guard !decide ({ d1 with ceiling := .financial }.Narrows (mandate task))

/-! ## The call to a tool must fit the tool's contract (X12)

The PEP checks each call against the contract of the tool it names (`CallOk`).
B cannot choose a tool that hands it the data, sends it elsewhere, or does
something else. -/

-- an emailer that returns the composed email (with the candidate's contact) to B
#guard !decide (CanOffer { step7 with tool := { emailer with returns := [⟨"pii", .candidate, .caller⟩] } })
-- an emailer that sends the candidate's contact to the interviewer
#guard !decide (CanOffer
  { step7 with tool := { emailer with releases := [⟨"pii", .candidate, .interviewer⟩] } })
-- the wrong tool: T's booking contract, used to send the offer
#guard !decide (CanOffer { step7 with tool := calendarBook })
-- a calendar that also returns the attendees' details to B
#guard !decide (CanBook
  { step10 with tool := { calendarBook with returns := [⟨"pii", .candidate, .caller⟩] } })
-- a recipient that is not a role cannot even be written
/-- Application type mismatch: The argument
  "q@example.com"
has type
  String
but is expected to have type
  Role -/
#guard_msgs (substring := true) in
#check_failure (⟨"pii", .candidate, "q@example.com"⟩ : Flow)

/-! ### After the call: the effect receipt must be the contract, instantiated

The emailer's effect receipt (observer-signed) lists what it actually sent. -/

#guard decide (Conforms emailer step7.bindings [⟨q1234.id, [piiToCandidate]⟩])
-- it also returned the email body to B
#guard !decide (Conforms emailer step7.bindings
  [⟨q1234.id, [piiToCandidate]⟩, ⟨"caller", [⟨"pii", .candidate, .caller⟩]⟩])
-- it sent to someone else
#guard !decide (Conforms emailer step7.bindings [⟨q5678.id, [piiToCandidate]⟩])
-- it sent nothing
#guard !decide (Conforms emailer step7.bindings [])

/-! ## Caught by the types, not by a check

The interviewer's invitation has no field for the candidate's personal data, and
its résumé link can only be the interview's own. Both of these fail to elaborate. -/

def app778Of : AppOf req1042 := ⟨app778, List.mem_cons_self ..⟩

/-- The interviewer's invitation, correctly built. -/
def toV345 : ToInterviewer r1042 app778 iv354 := ⟨s, .mk' r1042 app778 iv354⟩

-- the candidate's contact details in the interviewer's invitation: no such field
/-- `candidateEmail` is not a field of structure `ToInterviewer` -/
#guard_msgs (substring := true) in
#check_failure ({ slot := s, link := .mk' r1042 app778 iv354, candidateEmail := "q@example.com" } :
  ToInterviewer r1042 app778 iv354)

-- another application's link, as this interview's résumé link: `own` cannot be proved
/-- but is expected to have type
  interviewPath r1042 a900 i354 = interviewPath r1042 app778.id iv354.id -/
#guard_msgs (substring := true) in
#check_failure (⟨interviewPath r1042 a900 i354, rfl⟩ : ResumeLink r1042 app778 iv354)

-- The recipients are the record's.
#guard (Offer.send (⟨[s]⟩ : Offer app778Of)).to == q1234.id
#guard (ToCandidate.send (⟨s, "Vera Lindqvist"⟩ : ToCandidate app778Of)).to == q1234.id
#guard ((toV345).send v345 rfl).to == v345.id

-- Before step 5 the interview's interviewer field is `none`, so no interviewer
-- invitation can be sent: `bound : iv.interviewer = some e` has no proof.
def ivUnbound : InterviewNode := ⟨i354, none, none⟩
/-- but is expected to have type
  ivUnbound.interviewer = some v345 -/
#guard_msgs (substring := true) in
#check_failure (fun (m : ToInterviewer r1042 app778 ivUnbound) => m.send v345 rfl)

/-! ## Roles: a message's flows must go to its recipient

`sendTo r` takes a binding of role `r` and only flows whose recipient is `r`. -/

-- the interviewer invitation, correctly: the résumé reference
#check (fun (b : Bound tgt 1500 .interviewer) =>
  sendTo .interviewer b [resumeRefToInterviewer] (by decide))
-- the candidate's personal data to the interviewer: does not type-check
/-- Tactic `decide` proved that the proposition
  ∀ (f : Flow), f ∈ [piiToCandidate] → f.recipient = Role.interviewer
is false -/
#guard_msgs (substring := true) in
#check_failure (fun (b : Bound tgt 1500 .interviewer) =>
  sendTo .interviewer b [piiToCandidate] (by decide))
-- the interviewer's name to the interviewer: not a flow to that role either
/-- Tactic `decide` proved that the proposition
  ∀ (f : Flow), f ∈ [nameToCandidate] → f.recipient = Role.interviewer
is false -/
#guard_msgs (substring := true) in
#check_failure (fun (b : Bound tgt 1500 .interviewer) =>
  sendTo .interviewer b [nameToCandidate] (by decide))

end AgentActivity.UseCase
