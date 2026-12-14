import AgentActivity.Issuance
import AgentActivity.CapabilityUseCase

/-!
# The bank account: H issues, the bank verifies

**In brief.** The bank scenario through issuance, with a bank configured only
with H's key. The honest B → A → H → A → B run is allowed once. H revokes m-1 at
1100 while d-1 is unrevoked: requests from 1100 get nothing; a capability from
1099 works to 1699 and not after. The relay altering the payee gets a capability
B refuses and the bank denies under B's body; dropping yields nothing; a
substituted answer is refused by B or the bank. The relay asking for itself
outside m-1, an outsider naming itself, d-1s signed by B or an outsider or
naming A as delegate, a confirmation from B, an act outside the leaf's grants
(which the bank, checking no grant, would have allowed), and a d-1 past its
deadline without A's confirmation are refused by H; with the confirmation, H
issues. The relay copying B's capability and calling with it first is refused
(holder binding), and B's call still goes through. A used nonce is dropped at
its capability's `exp`, and a replay after that is refused by the window. The
protocol's and H's theorems are applied to an adversarial trace.

The scenario of `CapabilityUseCase.lean`: H's mandate m-1 to A, with the caveat
that every transfer from `bank:acct-h` needs H's capability; A's d-1 to B,
keeping it. Now B asks H for the capability through A, attaching d-1 and A's
confirmation of it; H checks the chain and issues a capability hanging from
m-1; the bank is a verifier holding only its account mapping (`bank:acct-h`
to H's key, and another customer's, `bank:acct-g` to G's) and a lifetime
bound: no m-1, no caveat, no chain.

The guards, in order:
1. the honest run B → A → H → A → B → bank, with a bank configured only with
   its account mapping: H issues, B accepts, the bank allows, a replay is
   refused;
2. H revokes m-1 at 1100 while A's d-1 is still unrevoked: B's request from
   1100 on gets nothing; a capability issued at 1099 is allowed up to its end,
   1699, and not after (`revoked_at_issuance`: nothing from 1100 + 600 on);
3. the relay alters the payee: H issues for the altered body, B refuses it, and
   B's call with its own body under it is denied, as is the relay's own call;
4. the relay drops the request or the answer: nothing happens;
5. the relay substitutes the answer: an H capability for another body is
   refused by B; one signed by A, matching B's ask, is used by B and denied by
   the bank; a second H capability for the same ask is B's ask, and allowed;
6. the relay asks for itself: outside m-1, refused; inside m-1 with no chain,
   issued, to A (A holds m-1; H sees it is A's request); an outsider naming
   itself, refused;
7. forged d-1s: one B signed itself, one an outsider signed, one naming A as
   delegate presented for B, and A's d-1 confirmed by B: all refused;
8. a linked chain, the act outside the leaf: d-1 for the payroll sub-account
   only, a transfer from the whole account refused by H (the bank, which
   checks no grant, would not have caught it: H alone enforces the leaf); an
   action d-1 doesn't grant; a caveat in d-1 naming A as an issuer as well;
9. deadlines: d-1 with a deadline at 1050: before it H issues without A's
   confirmation; from it on, not without, and with it, yes; an expired
   confirmation, one over the lifetime bound, and one bound to another request
   are refused;
10. holder binding: the relay copies B's capability on the way back and calls
   with its own identity, before B: refused, and B's call still goes through;
11. pruning: a used nonce is kept while its capability is live and dropped at
   its `exp`; a replay after that is refused by the window; a later capability
   reusing the nonce is a different capability, and allowed;
12. the account mapping: H's capability on G's account, and on an account the
   bank does not hold, refused; G's capability on G's account allowed, and on
   H's account refused; H's revocation bounds H's account only;
13. the theorems, protocol and H's policy, on an adversarial trace.
-/

namespace AgentActivity.Issuance.UseCase

open AgentActivity.Capability
open AgentActivity.Capability.UseCase
open AgentActivity.Protocol
open AgentActivity.Issuance

/-- H, deciding requests: m-1, capabilities of at most ten minutes. -/
def hIss : Issuer := { root := m1L, maxLife := 600 }

/-- Another customer's account: G's. -/
def acctG : Path := ["bank:acct-g"]

/-- The bank: its account mapping, H's account (the scenario's) to H's key and
    G's to G's, and a ten-minute bound. That is all it holds besides its used
    nonces: no m-1, no caveat, no keys of A or B beyond authenticating its
    callers. -/
def bankP : Verifier := { accounts := [(acct, "H"), (acctG, "G")], maxLife := 600 }

/-- A's confirmation of d-1, for request `nonce`. -/
def aConf (asOf till : Time) (nonce : String) (signer := "A") : Confirmation :=
  { signer, subject := "d-1", asOf, till, nonce }

/-- B's request for the payment, through d-1, with A's confirmation. -/
def ask (nonce : String := "r-1") (pin : Pin := .exact body) (chain : List Link := [d1L])
    (confs : List Confirmation := [aConf 1000 1200 nonce]) (requester := "B")
    (resource := acct) (action := transfer) : Request :=
  { requester, action, resource, pin, chain, confs, nonce }

def st0 : IssuerState := ⟨1100, "n-1"⟩

/-- The bank's decision on an attempt, if there is one. -/
def allowsA (o : Option BankAttempt) (st : Used := []) : Bool :=
  match o with
  | some x => (bankP.step st x.call x.cap x.t).1
  | none => false

/-! ### 1. The honest run -/

def capB : Capability := hIss.draft st0 (ask)

/-- B's call to the bank. -/
def callB : BankCall := (ask).call body

#guard issue hIss st0 (ask) ==
  some { signer := "H", delegate := "B", parent := "m-1", action := transfer, resource := acct,
         pin := .exact body, nbf := 1100, exp := 1700, depth := 0, nonce := "n-1",
         checked := ["m-1", "d-1"] }
#guard (round hIss st0 Relay.honest (ask) body 1105).isSome
#guard (round hIss st0 Relay.honest (ask) body 1105).map (·.call) == some callB
-- the bank, configured only with its account mapping, allows it
#guard bankP.owner acct == some "H"
#guard allowsA (round hIss st0 Relay.honest (ask) body 1105)
-- replayed: refused
#guard (bankP.allowed [] ((round hIss st0 Relay.honest (ask) body 1105).toList ++
                          (round hIss st0 Relay.honest (ask) body 1110).toList)).length == 1

/-! ### 2. H revokes m-1 at 1100, A's d-1 still unrevoked -/

def hRev : Issuer := { hIss with revokedAt := some 1100 }

-- A confirms d-1 at 1100 and 1150: d-1 is unrevoked; H issues nothing
#guard (issue hIss ⟨1100, "n-2"⟩ (ask "r-2" (confs := [aConf 1100 1300 "r-2"]))).isSome
#guard (issue hRev ⟨1100, "n-2"⟩ (ask "r-2" (confs := [aConf 1100 1300 "r-2"]))).isNone
#guard (issue hRev ⟨1150, "n-2"⟩ (ask "r-2" (confs := [aConf 1150 1300 "r-2"]))).isNone
-- A asking for itself under m-1, no chain: refused too
#guard (issue hRev ⟨1150, "n-2"⟩ (ask "r-2" (chain := []) (confs := []) (requester := "A"))).isNone

/-- B's request at 1099, before the revocation. -/
def askPre : Request := ask "r-3" (confs := [aConf 1000 1200 "r-3"])
def stPre : IssuerState := ⟨1099, "n-3"⟩
def capPre : Capability := hRev.draft stPre askPre

theorem capPre_issued : issue hRev stPre askPre = some capPre := by decide

#guard capPre.exp == 1699
#guard (bankP.step [] (askPre.call body) capPre 1500).1
#guard (bankP.step [] (askPre.call body) capPre 1698).1
#guard !(bankP.step [] (askPre.call body) capPre 1699).1
#guard !(bankP.step [] (askPre.call body) capPre 1700).1

/-- After the revocation: the capability from before it, its replay, a later
    request answered by nobody, and A presenting a capability of its own. -/
def revTrace : List BankAttempt :=
  [ ⟨askPre.call body, capPre, 1500⟩,
    ⟨askPre.call body, capPre, 1600⟩,
    ⟨{ askPre.call body with actor := "A" },
      { capPre with signer := "A", delegate := "A", nonce := "n-9" }, 1650⟩ ]

#guard (bankP.allowed [] revTrace).map (·.t) == [1500]

example : ∀ x ∈ bankP.allowed [] revTrace, bankP.owner x.call.resource = some "H" →
    x.t < 1100 + 600 :=
  revoked_at_issuance hRev bankP rfl revTrace []
    (by
      intro x hx hs _
      simp only [revTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, _, capPre_issued⟩
      · exact ⟨_, _, capPre_issued⟩
      · exact absurd hs (by decide))

/-! ### 3. The relay alters the payee -/

def mallory : Transfer := { body with payee := "mallory" }

def relayAlter : Relay := { forward := fun r => some { r with pin := .exact mallory }, answer := id }

def capAltered : Capability := hIss.draft st0 (ask (pin := .exact mallory))

-- H issues for what it sees: the altered body
#guard issue hIss st0 (ask (pin := .exact mallory)) == some capAltered
-- B refuses it
#guard (round hIss st0 relayAlter (ask) body 1105).isNone
-- B's call with its own body under it: denied
#guard !(bankP.step [] ((ask).call body) capAltered 1105).1
-- the relay's own call with it: denied (B's capability)
#guard !(bankP.step [] { (ask).call mallory with actor := "A" } capAltered 1105).1

/-! ### 4. The relay drops -/

#guard (round hIss st0 { forward := fun _ => none, answer := id } (ask) body 1105).isNone
#guard (round hIss st0 { forward := some, answer := fun _ => none } (ask) body 1105).isNone

/-! ### 5. The relay substitutes the answer -/

-- an H capability for another body (here, the altered one)
#guard (round hIss st0 { forward := some, answer := fun _ => some capAltered } (ask) body 1105).isNone
-- one A signed, matching B's ask: B uses it (B doesn't check signers), the bank denies
#guard (round hIss st0 { forward := some, answer := fun _ => some { capB with signer := "A" } }
          (ask) body 1105).isSome
#guard !allowsA (round hIss st0 { forward := some, answer := fun _ => some { capB with signer := "A" } }
          (ask) body 1105)
-- another H capability for the same ask (an earlier answer, replayed to B): B's ask
/-- The relay returns an earlier answer of H's for the same ask. -/
def relayReplay : Relay :=
  { forward := some,
    answer := fun _ => issue hIss ⟨1090, "n-0"⟩ (ask "r-0" (confs := [aConf 1000 1200 "r-0"])) }

#guard allowsA (round hIss st0 relayReplay (ask) body 1105)

/-! ### 6. The relay asks for itself -/

-- the control: B's own request, otherwise the same, is granted
#guard (issue hIss st0 (ask "r-4")).isSome

-- outside m-1: another account
#guard (issue hIss st0 (ask "r-4" (chain := []) (confs := []) (requester := "A")
          (resource := ["bank:acct-x"]))).isNone
-- inside m-1, no chain: A holds m-1, so H issues, to A; B's request is untouched
#guard (issue hIss st0 (ask "r-4" (chain := []) (confs := []) (requester := "A"))).map (·.delegate)
  == some "A"
-- an outsider naming itself under B's d-1
#guard (issue hIss st0 (ask "r-4" (requester := "R"))).isNone

/-! ### 7. Forged d-1s -/

-- the control: B's own request, otherwise the same, is granted
#guard (issue hIss st0 (ask "r-5")).isSome

-- B signs its own d-1 (and confirms it)
#guard (issue hIss st0 (ask "r-5" (chain := [{ d1L with signer := "B" }])
          (confs := [aConf 1000 1200 "r-5" (signer := "B")]))).isNone
-- an outsider signs one
#guard (issue hIss st0 (ask "r-5" (chain := [{ d1L with signer := "R" }])
          (confs := [aConf 1000 1200 "r-5" (signer := "R")]))).isNone
-- a d-1 naming A as its delegate, presented for B
#guard (issue hIss st0 (ask "r-5" (chain := [{ d1L with delegate := "A" }])
          (confs := [aConf 1000 1200 "r-5"]))).isNone
-- A's d-1, confirmed by B
#guard (issue hIss st0 (ask "r-5" (confs := [aConf 1000 1200 "r-5" (signer := "B")]))).isNone

/-! ### 8. Linked, but the act outside the leaf -/

-- the control: B's own request, otherwise the same, is granted
#guard (issue hIss st0 (ask "r-6")).isSome

def payroll : Path := acct ++ ["payroll"]

/-- d-1 for the payroll sub-account only. -/
def dPayL : Link := { d1L with claims := { d1 with grants := [⟨[transfer], [payroll]⟩] } }

#guard linked "H" m1L [dPayL]
#guard (issue hIss st0 (ask "r-6" (chain := [dPayL]) (confs := [aConf 1000 1200 "r-6"])
          (resource := payroll))).isSome
#guard (issue hIss st0 (ask "r-6" (chain := [dPayL]) (confs := [aConf 1000 1200 "r-6"]))).isNone
-- the bank checks no grant at all (no m-1, no d-1): it would allow H's
-- capability for the whole account. H alone enforces the leaf, by what it signs.
#guard (bankP.step [] ((ask "r-6").call body)
          (hIss.draft st0 (ask "r-6" (chain := [dPayL]) (confs := [aConf 1000 1200 "r-6"]))) 1105).1
-- an action d-1 doesn't grant
#guard (issue hIss st0 (ask "r-6" (action := "bank.close"))).isNone
-- a caveat in d-1 naming A as an issuer too: H no longer has standing alone
#guard (issue hIss st0 (ask "r-6" (chain := [{ d1L with claims := { d1 with
          caveats := [hOnly, .capability "A" transfer acct] } }]) (confs := [aConf 1000 1200 "r-6"]))).isNone

/-! ### 9. Deadlines and confirmations at issuance -/

def d1Dl : Link := { d1L with deadline := some 1050 }

-- before the deadline, no confirmation needed
#guard (issue hIss ⟨1040, "n-7"⟩ (ask "r-7" (chain := [d1Dl]) (confs := []))).isSome
-- from it on, needed
#guard (issue hIss st0 (ask "r-7" (chain := [d1Dl]) (confs := []))).isNone
#guard (issue hIss st0 (ask "r-7" (chain := [d1Dl]) (confs := [aConf 1090 1200 "r-7"]))).isSome
-- expired, over the bound (600), bound to another request
#guard (issue hIss st0 (ask "r-7" (chain := [d1Dl]) (confs := [aConf 1000 1100 "r-7"]))).isNone
#guard (issue hIss st0 (ask "r-7" (chain := [d1Dl]) (confs := [aConf 1000 1601 "r-7"]))).isNone
#guard (issue hIss st0 (ask "r-7" (chain := [d1Dl]) (confs := [aConf 1090 1200 "r-8"]))).isNone

/-! ### 10. Holder binding

The relay sees H's answer on its way back to B. It copies `capB` and calls the
bank first, with its own identity. Without holder binding `capB` would be a
bearer token and A's call would spend it; the bank refuses it, because the
caller is not the capability's delegate. -/

-- A's call with the copy: refused
#guard !(bankP.step [] { callB with actor := "A" } capB 1104).1
-- the caller is all that is wrong with it: to A, the same capability would pass
#guard decide (bankP.Valid { callB with actor := "A" } { capB with delegate := "A" } 1104)
-- the race: A first, then B; B's call goes through, A's attempt burnt nothing
#guard (bankP.allowed [] [⟨{ callB with actor := "A" }, capB, 1104⟩, ⟨callB, capB, 1105⟩]).map
    (·.call.actor) == ["B"]

example : (bankP.step [] { callB with actor := "A" } capB 1104).1 = false :=
  bankP.relay_refused [] (by decide)

/-! ### 11. Single use, pruned at expiry -/

-- used at 1105: recorded with its exp
#guard bankP.step [] callB capB 1105 == (true, [("n-1", 1700)])
-- replayed before its exp: the entry is kept, and the replay refused
#guard bankP.step [("n-1", 1700)] callB capB 1650 == (false, [("n-1", 1700)])
-- at its exp: the entry is dropped, and the replay is refused by the window
#guard bankP.step [("n-1", 1700)] callB capB 1700 == (false, [])
#guard bankP.step [] callB capB 1800 == (false, [])

def pruneTrace : List BankAttempt :=
  [⟨callB, capB, 1105⟩, ⟨callB, capB, 1650⟩, ⟨callB, capB, 1700⟩, ⟨callB, capB, 1800⟩]

#guard (bankP.allowed [] pruneTrace).map (·.t) == [1105]
#guard bankP.run [] pruneTrace == []

-- only live entries are kept: a capability used at 1105 (exp 1700) and one at
-- 1500 (exp 2100); at 1750 only the second remains
def capLater : Capability := hIss.draft ⟨1500, "n-2"⟩ (ask "r-2" (confs := [aConf 1450 1600 "r-2"]))

#guard bankP.run [] [⟨callB, capB, 1105⟩, ⟨callB, capLater, 1500⟩, ⟨callB, capB, 1750⟩]
  == [("n-2", 2100)]

/-- The state after a run is live at its last time, and holds only H's
    capabilities allowed within the last `maxLife`. -/
example := bankP.used_bounded [] [⟨callB, capB, 1105⟩, ⟨callB, capLater, 1500⟩]
  ⟨callB, capB, 1750⟩

-- a later capability reusing the nonce n-1 after capB has expired is a
-- different capability (another window): allowed. H's nonces need be fresh
-- only within `maxLife`.
def capReuse : Capability := hIss.draft ⟨1800, "n-1"⟩ (ask "r-3" (confs := [aConf 1750 1900 "r-3"]))

#guard bankP.step [("n-1", 1700)] callB capReuse 1805 == (true, [("n-1", 2400)])

/-! ### 12. The account mapping

The bank checks the capability's signer against the owner of the account the
call is on. G is another customer, with its own key and account, and its own
agent K. -/

#guard bankP.owner acctG == some "G"

/-- An account the bank does not hold. -/
def acctX : Path := ["bank:acct-x"]

#guard bankP.owner acctX == none

-- the control: H's capability on H's account, allowed
#guard (bankP.step [] callB capB 1105).1
-- H's capability on G's account: refused (G's account is G's to authorize)
#guard !(bankP.step [] { callB with resource := acctG } { capB with resource := acctG } 1105).1
-- H's capability on an account the bank does not hold: refused
#guard !(bankP.step [] { callB with resource := acctX } { capB with resource := acctX } 1105).1

/-- G's capability to its agent K, for a transfer from G's account. -/
def capG : Capability :=
  { signer := "G", delegate := "K", parent := "m-g", action := transfer, resource := acctG,
    pin := .exact body, nbf := 1100, exp := 1700, depth := 0, nonce := "g-1", checked := ["m-g"] }

/-- K's call on G's account. -/
def callG : BankCall := { actor := "K", action := transfer, resource := acctG, body }

-- G's capability on G's account: allowed
#guard (bankP.step [] callG capG 1105).1
-- G's capability on H's account: refused
#guard !(bankP.step [] { callG with resource := acct } { capG with resource := acct } 1105).1

/-- After H revokes m-1 at 1100: H's capability from 1099, G's on G's account
    after H's bound, and G's on H's account. -/
def mixTrace : List BankAttempt :=
  [ ⟨askPre.call body, capPre, 1500⟩,
    ⟨callG, { capG with nbf := 1750, exp := 2300, nonce := "g-2" }, 1800⟩,
    ⟨{ callG with resource := acct }, { capG with resource := acct, nonce := "g-3" }, 1810⟩ ]

-- G's transfer at 1800 is allowed: H's revocation bounds H's account, not G's
#guard (bankP.allowed [] mixTrace).map (fun x => (x.cap.signer, x.t)) == [("H", 1500), ("G", 1800)]

example : ∀ x ∈ bankP.allowed [] mixTrace, bankP.owner x.call.resource = some "H" →
    x.t < 1100 + 600 :=
  revoked_at_issuance hRev bankP rfl mixTrace []
    (by
      intro x hx hs _
      simp only [mixTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, _, capPre_issued⟩
      · exact absurd hs (by decide)
      · exact absurd hs (by decide))

/-! ### 13. The theorems on an adversarial trace

The relay and B together try what the sections above show, against the bank,
in the bank's time order. -/

theorem capB_issued : issue hIss st0 (ask) = some capB := by decide
theorem capAltered_issued : issue hIss st0 (ask (pin := .exact mallory)) = some capAltered := by
  decide

def advTrace : List BankAttempt :=
  [ ⟨{ callB with actor := "A" }, capB, 1104⟩,                     -- A's copy, A calling
    ⟨callB, capB, 1105⟩,
    ⟨callB, capB, 1110⟩,                                            -- replay
    ⟨callB, capAltered, 1120⟩,                                      -- altered pin
    ⟨{ (ask).call mallory with actor := "A" },
      { capB with signer := "A", delegate := "A", pin := .exact mallory, nonce := "n-8" }, 1125⟩,
    ⟨callB, { capB with nonce := "n-9", signer := "A" }, 1130⟩,      -- signed by A
    ⟨callB, capB, 1700⟩ ]                                           -- after its exp

#guard (bankP.allowed [] advTrace).map (fun x => (x.cap.nonce, x.call.body.payee, x.t))
  == [("n-1", "acme-supplies", 1105)]

theorem advTrace_signed : ∀ x ∈ advTrace, x.cap.signer = hIss.root.signer →
    bankP.owner x.call.resource = some hIss.root.signer → Issued hIss x.cap := by
  intro x hx hs _
  simp only [advTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, capB_issued⟩
  · exact ⟨_, _, capB_issued⟩
  · exact ⟨_, _, capB_issued⟩
  · exact ⟨_, _, capAltered_issued⟩
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact ⟨_, _, capB_issued⟩

/-! The protocol, for `issued := Issued hIss`. -/

example := bankP.only_issued "H" (Issued hIss) advTrace [] advTrace_signed
example := bankP.owner_signed [] advTrace
example : ((bankP.allowed [] advTrace).map (·.cap)).Nodup :=
  bankP.allowed_once [] advTrace (by decide)
example := bankP.holder_bound [] advTrace

/-! H's policy. -/

example := traced_authority hIss bankP advTrace [] advTrace_signed
example := relay_cannot_escalate hIss bankP advTrace [] advTrace_signed

/-- B, whatever the relay returns, uses only what matches its ask. -/
example (relay : Relay) (x : BankAttempt) (hu : round hIss st0 relay (ask) body 1105 = some x) :
    x.call.body = body ∧ x.cap.pin = .exact body :=
  let h := honest_gets_asked hIss bankP st0 relay hu
  ⟨h.2.1, h.2.2.1⟩

end AgentActivity.Issuance.UseCase
