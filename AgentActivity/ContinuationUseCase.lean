import AgentActivity.Continuation
import AgentActivity.UseCase

/-!
# Continuations, in the hiring scenario

**In brief.** B's booking at T as the upstream, sending the résumé link (reads)
and booking a room (consumes) as continuations. The honest run; a lost response
holds the downstream; a retry with the same nonce gets the original outcome with
no second execution; a new capability while the first is unknown is refused; a
forged outcome fact from B is refused; two room bookings race and one wins; a
hold released by T's `notExecuted` allows a fresh attempt; read-back establishes
the outcome; T's call statement `s4` is the outcome fact (`failedAfterEffects`
maps to `unknown`). `cont_after_booking`, `booked_once_per_capability`,
`one_room`.

The upstream action is B's booking at T, the calendar (`step10` of
`UseCase.lean`): task `book:iv-1`, performed by `calendar`, under a capability
with nonce `cap-1` and window end 2000. Its outcome statement is the fact the
calendar warrants (X17); in AMEP it is T's call statement (`s4`), whose
disposition maps to an outcome (`outcomeOf`): `completed` and `notExecuted`
as they are, and `failedAfterEffects` to `unknown`, which neither establishes
a success nor releases a fresh attempt (some effect happened; what remains is
for reconciliation).

Identifiers here are abbreviated: `iv-1` stands for the interview (i-354 in
`UseCase.lean`), and the parties are named by letter (`"A"`, `"B"`, `"H"`)
rather than by the DIDs of `UseCase.lean` and `HiringRun.lean`.

The downstream actions:
* `sendResume`: send the interviewer the link to the résumé, once the booking
  is established; it reads the success and does not consume it;
* `bookRoom`, `bookRoom'`: book a room for the interview (two agents, or a
  retried agent, racing). Each consumes the booking's success: one room per
  interview.

The target is `Continuation.target`, which meets the attempt contract
(`target_meets`). The guards, in order:
1. the honest run: the booking is taken up once, completed; the résumé is
   sent; one room is booked;
2. the response is lost: the downstream is held (refused);
3. a retry with the same nonce: the original outcome, no second execution;
   the downstream then proceeds;
4. a retry under a new capability while the first is unknown: refused;
5. a forged outcome fact (from B, not the calendar): refused by the store, and
   the downstream stays held;
6. two continuations racing for one linear success: only one; a replayed
   `completed` is the same token, not a second;
7. a hold released by the calendar's `notExecuted` (an execution reported
   unknown, then reconciled): a fresh attempt is then allowed;
8. read-back through the handle establishes the outcome;
9. an unknown execution that did happen, reconciled as completed: the
   downstream proceeds and a fresh attempt stays refused;
10. a nonce belongs to one task; a retry after the window is refused;
11. the outcome statement is AMEP's call statement: `Performed` holds of `s4`,
    and its outcome is the calendar's answer in the honest run.
-/

namespace AgentActivity.Continuation.UseCase

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Continuation
open AgentActivity.UseCase (step10 s4)

/-- The performer: T, the calendar. -/
def T : String := "calendar"

def W := world T target

def u : TaskId := "book:iv-1"

def sendResume : Cont := ⟨"send the interviewer the résumé link", false⟩
def bookRoom   : Cont := ⟨"book a room for the interview", true⟩
def bookRoom'  : Cont := ⟨"book a room for the interview (a second agent)", true⟩

/-- B's call to T under capability `n`, at 1500, window end 2000. -/
def book (n : Nonce) (effect := true) (known := true) (delivered := true) (t : Time := 1500) : Ev :=
  .attempt u n 2000 t effect known delivered

def oks (tr : List Ev) : List Bool := (W.trace W.init tr).map (·.2.ok)
def answers (tr : List Ev) : List TOut := (W.trace W.init tr).filterMap (·.2.answer)
def final (tr : List Ev) : WState (List Rec) := W.run W.init tr
/-- How many times T took up a call (consumed and executed). -/
def takeUps (tr : List Ev) : Nat :=
  (answers tr).countP (fun o => match o with | .fresh .. => true | _ => false)

/-! ### 1. The honest run -/

def honest : List Ev := [book "cap-1", .cont sendResume u, .cont bookRoom u]

#guard oks honest == [true, true, true]
#guard answers honest == [.fresh true .completed]
#guard takeUps honest == 1
#guard (final honest).store.spent == [(T, ⟨"cap-1", .completed⟩)]

/-! ### 2. The response is lost: the downstream is held -/

def lost : List Ev := [book "cap-1" (delivered := false), .cont sendResume u, .cont bookRoom u]

#guard oks lost == [true, false, false]
-- T did take it up: the effect happened, nobody downstream knows
#guard answers lost == [.fresh true .completed]
#guard (final lost).store.facts == []

/-! ### 3. A retry with the same nonce: the original outcome, no second execution -/

def retried : List Ev :=
  [book "cap-1" (delivered := false), book "cap-1" (t := 1600), .cont sendResume u, .cont bookRoom u]

#guard oks retried == [true, true, true, true]
#guard answers retried == [.fresh true .completed, .replay .completed]
#guard takeUps retried == 1
#guard (final retried).tgt.length == 1

/-! ### 4. A retry under a new capability while the first is unknown: refused -/

def newCap : List Ev := [book "cap-1" (delivered := false), book "cap-2", .cont sendResume u]

#guard oks newCap == [true, false, false]
#guard takeUps newCap == 1

/-! ### 5. A forged outcome fact, from B, not the calendar -/

def forged : OFact := ⟨("agent-b", ⟨"cap-1", .completed⟩), "agent-b", .linear, ⟨"cap-1", .completed⟩⟩

def forgery : List Ev :=
  [book "cap-1" (delivered := false), .post forged, .cont sendResume u, .cont bookRoom u]

#guard oks forgery == [true, false, false, false]
#guard (final forgery).store.facts == []

/-! ### 6. Two continuations racing for one linear success -/

def race : List Ev := [book "cap-1", .cont bookRoom u, .cont bookRoom' u, .cont sendResume u]

#guard oks race == [true, true, false, true]
#guard ((W.trace W.init race).filterMap (·.2.consumed)).length == 1

-- a retry replays `completed`; the replayed statement is the same token
def raceRetry : List Ev :=
  [book "cap-1", book "cap-1" (t := 1600), .cont bookRoom u, .cont bookRoom' u]

#guard oks raceRetry == [true, true, true, false]
#guard (final raceRetry).store.facts.length == 1
#guard (final raceRetry).store.linear.length ==
  (final raceRetry).store.available.length + (final raceRetry).store.spent.length

/-! ### 7. A hold released by the calendar's `notExecuted` -/

-- T crashed between consuming and executing: no effect, and T does not know
def released : List Ev :=
  [book "cap-1" (effect := false) (known := false), .cont sendResume u, book "cap-2",
   .reconcile "cap-1" true, book "cap-2", .cont sendResume u, .cont bookRoom u]

#guard oks released == [true, false, false, true, true, true, true]
#guard answers released ==
  [.fresh false .unknown, .replay .notExecuted, .fresh true .completed]
#guard takeUps released == 2

/-! ### 8. Read-back through the handle -/

def readBack : List Ev :=
  [book "cap-1" (delivered := false), .cont sendResume u, .readBack "cap-1" true, .cont sendResume u]

#guard oks readBack == [true, false, true, true]
#guard answers readBack == [.fresh true .completed, .replay .completed]
#guard takeUps readBack == 1

-- read-back of an execution T reported unknown: still unknown, still held
def readBackUnknown : List Ev :=
  [book "cap-1" (known := false), .readBack "cap-1" true, .cont sendResume u]

#guard oks readBackUnknown == [true, true, false]

/-! ### 9. An unknown execution that did happen -/

def happened : List Ev :=
  [book "cap-1" (known := false), .cont sendResume u, .reconcile "cap-1" true, .cont sendResume u,
   book "cap-2"]

#guard oks happened == [true, false, true, true, false]
#guard takeUps happened == 1

/-! ### 10. A nonce belongs to one task; the window -/

#guard oks [book "cap-1", .attempt "book:iv-2" "cap-1" 2000 1500 true true true] == [true, false]
#guard answers [book "cap-1" (delivered := false), book "cap-1" (t := 2000)] ==
  [.fresh true .completed, .refused]

/-! ### 11. The outcome statement is AMEP's call statement -/

/-- The outcome a call statement reports. -/
def outcomeOf : Disposition → Outcome
  | .completed => .completed
  | .notExecuted => .notExecuted
  | .failedAfterEffects => .unknown

/-- The outcome fact a call statement is, for the attempt under nonce `n`. -/
def factOf (n : Nonce) (cs : CallStatement) : Stmt := ⟨n, outcomeOf cs.disposition⟩

#guard decide (Performed step10 (some s4))
#guard s4.observedBy == T
#guard (final honest).store.facts.map (·.payload) == [factOf "cap-1" s4]

/-! ### The general theorems, for this calendar -/

/-- Whatever the environment does, provided nobody signs as the calendar: the
    room is booked, or the résumé sent, only after the calendar took up a
    booking attempt for the interview and the booking happened. -/
theorem cont_after_booking (tr : List Ev) (hA : ∀ e ∈ tr, NoForgery T e)
    {pre post : List (Ev × WOut)} {k : Cont} {o : WOut}
    (htr : W.trace W.init tr = pre ++ (.cont k u, o) :: post) (hok : o.ok = true) :
    ∃ n, (u, n) ∈ (W.run W.init (pre.map (·.1))).attempts ∧
      ∃ y ∈ target.trace target.init ((pre.filterMap toT).map (·.1)), ∃ exp, IsTakeUp y n exp true :=
  cont_after_execution T target target_meets tr hA htr hok

/-- No booking is executed twice under one capability, in any run. -/
theorem booked_once_per_capability (tr : List Ev) {pre mid post : List (TEv × TOut)} {x y : TEv × TOut}
    {n : Nonce} {exp : Time} {eff eff' : Bool}
    (hL : (W.trace W.init tr).filterMap toT = pre ++ x :: (mid ++ y :: post))
    (hx : IsTakeUp x n exp eff) (hy : IsTakeUp y n exp eff') : False :=
  world_take_up_once T target target_meets tr hL hx hy

/-- No two rooms are booked on one booking's success, in any run. -/
theorem one_room (tr : List Ev) : (consumedW (W.trace W.init tr)).Nodup :=
  consume_once_world T target tr

end AgentActivity.Continuation.UseCase
