import AgentActivity.ReplicatedVerifier
import AgentActivity.IssuanceUseCase

/-!
# The bank with replicated verifiers

The bank of `IssuanceUseCase.lean` (its account mapping, a ten-minute bound)
runs replicas 0, 1 and 2 over one shared store; H's capability for B's
payment (`capB`, nonce n-1, from 1100 to 1700) is presented to them in turns
the environment chooses.

The guards, in order:
1. the same capability presented to two replicas: one accepts;
2. a replay to the same replica: refused;
3. with each replica keeping its own used set: both accept (the double spend
   the shared store prevents);
4. nonce reuse after the window: a later capability with the same nonce and a
   later expiry is a different use, and accepted;
5. on these traces the replicas allow what the single verifier allows;
6. the theorems, for this bank.
-/

namespace AgentActivity.Replicated.UseCase

open AgentActivity.Runtime
open AgentActivity.Facts
open AgentActivity.Protocol
open AgentActivity.Capability
open AgentActivity.Capability.UseCase (body)
open AgentActivity.Issuance.UseCase (bankP capB callB)
open AgentActivity.Replicated

def R := replicated bankP "bank" (store (useStd "bank"))

def at_ (replica : Nat) (t : Time) (cap : Capability := capB) : RAttempt := ⟨replica, ⟨callB, cap, t⟩⟩

def oks (tr : List RAttempt) : List Bool := ((R).trace (R).init tr).map (·.2)
def oksLocal (tr : List RAttempt) : List Bool :=
  ((perReplica bankP).trace (perReplica bankP).init tr).map (·.2)

/-! ### 1. Two replicas, one capability -/

#guard oks [at_ 0 1200, at_ 1 1201] == [true, false]
#guard oks [at_ 1 1200, at_ 0 1200, at_ 2 1300] == [true, false, false]

/-! ### 2. A replay to the same replica -/

#guard oks [at_ 0 1200, at_ 0 1250] == [true, false]

/-! ### 3. Each replica with its own used set -/

#guard oksLocal [at_ 0 1200, at_ 1 1201] == [true, true]
#guard oksLocal [at_ 0 1200, at_ 1 1201, at_ 2 1202] == [true, true, true]
-- each replica alone still refuses a replay to itself
#guard oksLocal [at_ 0 1200, at_ 0 1250] == [true, false]

/-! ### 4. Nonce reuse after the window -/

/-- A later capability of H's reusing nonce n-1, from 1800 to 2400. -/
def capLater : Capability := { capB with nbf := 1800, exp := 2400 }

#guard oks [at_ 0 1200, at_ 1 1900 capLater, at_ 2 1950 capLater] == [true, true, false]
-- the first capability after its window: refused by the window
#guard oks [at_ 0 1200, at_ 1 1700] == [true, false]

/-! ### 5. The same allowed set as the single verifier -/

def mixed : List RAttempt := [at_ 0 1200, at_ 1 1201, at_ 2 1700, at_ 1 1900 capLater, at_ 0 1950 capLater]

#guard ((R).accepted (R).init mixed).map (·.att.cap) == (bankP.allowed [] (mixed.map (·.att))).map (·.cap)
#guard ((R).accepted (R).init mixed).length == 2

/-! ### 6. The theorems, for this bank -/

/-- Over any trace, any routing, for any store meeting the store contract, no
    capability is accepted twice. -/
example {S : Type} (M : Machine S (StoreEv UseId Capability) Bool)
    (hm : M.Meets (StoreContract (useStd "bank"))) (tr : List RAttempt) :=
  accepted_caps_once bankP "bank" M hm tr

/-- With the sequential store, the replicas allow what the bank's single
    verifier allows. -/
example (tr : List RAttempt) (hc : Chronological (tr.map (·.att))) (hf : NonceFresh (tr.map (·.att))) :=
  replicated_refines bankP "bank" tr hc hf

end AgentActivity.Replicated.UseCase
