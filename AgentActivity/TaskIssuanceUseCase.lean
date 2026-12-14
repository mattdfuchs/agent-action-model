import AgentActivity.TaskIssuance
import AgentActivity.ContinuationUseCase
import AgentActivity.CapabilityUseCase

/-!
# H as the gate, in the hiring scenario

**In brief.** B's booking under H's capabilities. The honest run, then the task
refused; a lost response: c2 refused, the retry replayed; an unused capability
closed by H, then c2 allowed; a close after a lost take-up replays `completed`;
B's forged `notExecuted` refused; the occurrence index bounded, two occurrences
with `maxRepeat = 2`; a close signed by B or A refused, c1 still usable.

B's booking at T, the calendar (`ContinuationUseCase.lean`), now under a
capability H issues. H's mandate m-1 to A grants booking the interview slot
`calendar:iv-1`, with the caveat that a booking needs H's capability; A's d-1
passes it to B, dependable until 5000 (so H needs no confirmation of it here).
B asks H for a capability to book the slot; H assigns the task from the content
(m-1, the action, the slot, the pinned body) and the occurrence index. The
target is `Continuation.target`, which meets the extended attempt contract.

(The pin's body type is the bank's `Transfer`; for the booking it stands for
who, what and when: the interviewer, a slot, at 1500.)

Identifiers here are abbreviated: `iv-1` stands for the interview (i-354 in
`UseCase.lean`), and the parties are named by letter (`"A"`, `"B"`, `"H"`)
rather than by the DIDs of `UseCase.lean` and `HiringRun.lean`.

The guards, in order:
1. the honest run: c1 issued, taken up, completed; a request for the same task
   is then refused (the task is done);
2. the response is lost: H refuses c2; B retries c1 and gets the replay; the
   task is done, one effect;
3. an unused capability: H closes n1 at T and gets `notExecuted`; H issues c2;
   c2 is taken up; one effect; a late call under n1 is answered `notExecuted`
   (fenced);
4. a close after a take-up whose answer was lost: the close replays
   `completed`; the task is done and c2 refused;
5. B posts a forged `notExecuted` for n1: refused by standing; H still
   refuses c2;
6. the occurrence index: at or above `maxRepeat`, refused; with `maxRepeat = 2`,
   two occurrences, one effect each, and no third;
7. a close not signed by H (B's, or A's self-signed): refused before the
   target, no tombstone, and c1 stays usable; H's close of a nonce it did not
   issue is refused too;
8. the theorems, for this calendar.
-/

namespace AgentActivity.TaskIssuance.UseCase

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Continuation
open AgentActivity.Capability
open AgentActivity.Issuance
open AgentActivity.TaskIssuance
open AgentActivity.Continuation.UseCase (T)

def bookAct : String := "calendar.book"
def slotRes : Path := ["calendar:iv-1"]

/-- m-1's booking grant: H's capability needed. -/
def mB : Claims :=
  { AgentActivity.Capability.UseCase.m1 with
    grants := [⟨[bookAct], [slotRes]⟩], caveats := [.capability "H" bookAct slotRes] }

def dB : Claims := { mB with exp := 4000, depth := 0 }

def mBL : Link := { id := "m-1", signer := "H", delegate := "A", claims := mB }
def dBL : Link := { id := "d-1", signer := "A", delegate := "B", claims := dB, deadline := some 5000 }

/-- The booking's body: the interviewer, a slot, at 1500. -/
def slot : Transfer := ⟨"interviewer", "slot", 1500⟩

/-- B's request to book the slot, occurrence `index`. -/
def ask (index : Nat := 0) (nonce : String := "r-1") : TRequest :=
  { req := { requester := "B", action := bookAct, resource := slotRes, pin := .exact slot,
             chain := [dBL], nonce },
    index }

/-- H: m-1, ten-minute capabilities, the content alone is the task. -/
def cfg1 : Config := { iss := { root := mBL, maxLife := 600 }, maxRepeat := 1 }
/-- H allowing two occurrences of the booking. -/
def cfg2 : Config := { cfg1 with maxRepeat := 2 }

/-- H decides at 1100, signing nonce `fresh`. -/
def req (fresh : String) (index : Nat := 0) (now : Time := 1100) : HEv := .request ⟨now, fresh⟩ (ask index)
/-- B's call to the calendar under the capability with nonce `n`. -/
def callT (n : Nonce) (t : Time := 1200) (effect := true) (known := true) (delivered := true) : HEv :=
  .toT (.call n t effect known) delivered
/-- A close of `n`, signed by `signer` (H's, by default). -/
def closeT (n : Nonce) (signer := "H") (delivered := true) : HEv := .toT (.close n signer) delivered

def W (cfg : Config := cfg1) := hworld T cfg target

def oks (tr : List HEv) (cfg := cfg1) : List Bool := ((W cfg).trace (W cfg).init tr).map (·.2.ok)
def answers (tr : List HEv) (cfg := cfg1) : List TOut :=
  (tgtPart ((W cfg).trace (W cfg).init tr)).map (·.2)
/-- How many take-ups had the effect. -/
def effects (tr : List HEv) (cfg := cfg1) : Nat :=
  (answers tr cfg).countP (fun o => match o with | .fresh true _ => true | _ => false)

-- the capability H signs: m-1, to B, from 1100 to 1700
#guard (issueT T cfg1 {} ⟨1100, "n-1"⟩ (ask)).map (fun c => (c.signer, c.delegate, c.exp, c.nonce))
  == some ("H", "B", 1700, "n-1")

/-! ### 1. The honest run -/

def honest : List HEv := [req "n-1", callT "n-1", req "n-2" (now := 1300)]

#guard oks honest == [true, true, false]
#guard answers honest == [.fresh true .completed]
#guard effects honest == 1

/-! ### 2. The response is lost -/

def lost : List HEv :=
  [req "n-1", callT "n-1" (delivered := false), req "n-2", callT "n-1" (t := 1300), req "n-3"]

#guard oks lost == [true, true, false, true, false]
#guard answers lost == [.fresh true .completed, .replay .completed]
#guard effects lost == 1

/-! ### 3. An unused capability: H closes it -/

def unused : List HEv := [req "n-1", closeT "n-1", req "n-2", callT "n-2", callT "n-1"]

#guard oks unused == [true, true, true, true, true]
#guard answers unused == [.replay .notExecuted, .fresh true .completed, .replay .notExecuted]
#guard effects unused == 1

/-! ### 4. A close after a take-up whose answer was lost -/

def closeAfter : List HEv := [req "n-1", callT "n-1" (delivered := false), closeT "n-1", req "n-2"]

#guard oks closeAfter == [true, true, true, false]
#guard answers closeAfter == [.fresh true .completed, .replay .completed]
#guard effects closeAfter == 1

/-! ### 5. B posts a forged `notExecuted` -/

def forgedNE : OFact :=
  ⟨("agent-b", ⟨"n-1", .notExecuted⟩), "agent-b", .persistent, ⟨"n-1", .notExecuted⟩⟩

def forgery : List HEv := [req "n-1", .post forgedNE, req "n-2"]

#guard oks forgery == [true, false, false]
#guard ((W).run (W).init forgery).h.facts.facts.length == 0

/-! ### 6. The occurrence index -/

#guard oks [req "n-1" (index := 1)] == [false]
#guard oks [req "n-1" (index := 7)] == [false]

def twice : List HEv :=
  [req "n-1", callT "n-1", req "n-2" (index := 1), callT "n-2",
   req "n-3", req "n-4" (index := 1), req "n-5" (index := 2)]

#guard oks twice cfg2 == [true, true, true, true, false, false, false]
#guard effects twice cfg2 == 2

/-! ### 7. A close not signed by H -/

def relayClose : List HEv := [req "n-1", closeT "n-1" (signer := "B"), closeT "n-1" (signer := "A"),
  req "n-2", callT "n-1"]

#guard oks relayClose == [true, false, false, false, true]
-- no tombstone: the close never reached the calendar; c1 is taken up
#guard answers relayClose == [.fresh true .completed]
#guard effects relayClose == 1
-- H's close of a nonce H did not issue: refused
#guard oks [req "n-1", closeT "n-9"] == [true, false]

/-! ### 8. The theorems, for this calendar -/

/-- No booking task is performed twice, in any run without forged calendar
    facts, whatever capabilities H issued for it. -/
theorem booked_once_per_task (tr : List HEv) (hA : ∀ e ∈ tr, NoForgeryH T e)
    {pre mid post : List (TEv × TOut)} {x y : TEv × TOut} {u : Task} {c₁ c₂ : Capability}
    {exp₁ exp₂ : Time}
    (hL : tgtPart ((W).trace (W).init tr) = pre ++ x :: (mid ++ y :: post))
    (hc₁ : (u, c₁) ∈ ((W).run (W).init tr).h.issued) (hc₂ : (u, c₂) ∈ ((W).run (W).init tr).h.issued)
    (hx : IsTakeUp x c₁.nonce exp₁ true) (hy : IsTakeUp y c₂.nonce exp₂ true) : False :=
  task_effect_once T cfg1 target target_meets tr hA hL hc₁ hc₂ hx hy

/-- With two occurrences allowed, the slot is booked at most twice. -/
example (tr : List HEv) (hA : ∀ e ∈ tr, NoForgeryH T e) (κ : Content) :
    ((tgtPart ((W cfg2).trace (W cfg2).init tr)).filter
      (effectOf ((W cfg2).run (W cfg2).init tr).h.issued κ)).length ≤ 2 :=
  content_effects_bounded T cfg2 target target_meets tr hA κ

/-- B and A cannot fence H's nonces: without a close signed as H, the calendar
    receives no close. -/
example (tr : List HEv) (hA : ∀ e ∈ tr, ∀ n d, e ≠ .toT (.close n "H") d) :
    let L := tgtPart ((W).trace (W).init tr)
    (∀ x ∈ L, ∀ n, x.1 ≠ .close n) ∧ ∀ n, ¬ Fenced L n :=
  relay_cannot_fence T cfg1 target tr hA

end AgentActivity.TaskIssuance.UseCase
