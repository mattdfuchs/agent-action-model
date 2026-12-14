import AgentActivity.Capability

/-!
# The bank account: approval as a one-time capability, in a scenario

**In brief.** H, A, B and the bank. d-1 dropping the caveat, or naming A, fails
`Narrows`; the honest payment is allowed; a replay, a changed payee, amount or
unit, a capability signed by A (whose key is an `approver` key) or by B, an
expired or not-yet-valid one, one presented by A, and one on a revoked chain are
refused; a capped capability allows a smaller debit once; on an adversarial
trace only the honest calls get through. With the capability under d-1 (depth
0): H's confirmation of m-1 and A's of d-1 allow; an expired one, one from the
wrong party, one over the lifetime bound, or one bound to another use is
refused; a deadline on d-1 waives its confirmation before it; a d-1 B signed
itself is not linked. After H revokes m-1 at 1100, a capability issued just
before is allowed up to its end and nothing from 1700 on (the exposure window);
likewise for d-1.

H, the principal, gives A a mandate m-1 that includes paying from H's account
`bank:acct-h`, under the caveat that every transfer needs a one-time capability
from H. A delegates the payment to B with d-1, which keeps the caveat. To pay a
supplier, B asks H; H issues capability `n-1` for that exact body (or, capped,
for at most an amount to that payee); B presents it to the bank with the call.

Here the bank runs the chain-checking PEP of `Capability.lean`: the
check-at-both alternative, in which the resource holds m-1 and checks the
chain. The adopted design, a bank that only verifies H's token, is in
`IssuanceUseCase.lean`; this file's definitions (m-1, d-1, the keys, the body)
are shared with it.

A and B may be subverted: they hold `approver` and `host` keys of their own and
can sign anything with them. A's key even has the role `approver`, which is all
AMEP's role check asks of an approval's signer.

The guards, in order:
1. the rule: d-1 narrows m-1; a d-1 that drops the caveat, or names A in place
   of H, does not, and a chain through it is refused;
2. the honest run is allowed;
3. replaying the capability is refused;
4. a changed body (payee, amount, unit) is refused;
5. a capability signed by A or B is refused, though A's key is an `approver`
   key;
6. outside its window (expired, not yet valid), or with too long a window,
   refused; presented by someone other than its delegate, refused; on a
   revoked chain, refused;
7. a capped capability allows a smaller debit, and the maximum, but not more,
   and not in another unit;
8. an adversarial trace: only the honest attempts are allowed, and
   `allowed_inject` applies;
9. confirmations, with the capability hanging from d-1 (which it may, though
   d-1 has depth 0: a capability doesn't count against depth): H's for m-1
   and A's for d-1, each within its lifetime, allow; an expired one, one signed by the wrong party (A for m-1, B for d-1),
   one with a lifetime over the bound, and one bound to another use deny; a
   deadline on d-1 makes its confirmation unnecessary before it; a d-1 of B's
   own, or one whose delegate is not the capability's, is not linked (X15);
10. the exposure window: H revokes m-1 at 1100; a capability issued before
   that is still allowed after 1100, and nothing is allowed from 1100 + 600 on
   (`revoked_root_bound`); the same for d-1 revoked by A
   (`revoked_link_bound`).

The bank's PEP decides revocation from confirmations (`Pep.confirming`); with
the capability hanging from m-1, the capability itself is H's confirmation of
m-1, so sections 2 to 8 need no other.
-/

namespace AgentActivity.Capability.UseCase
open AgentActivity.Capability
open AgentActivity.Revocation (Key)

def acct : Path := ["bank:acct-h"]
def transfer : String := "bank.transfer"

/-- The caveat on m-1's bank grant: transfers only through H's capability. -/
def hOnly : Caveat := .capability "H" transfer acct

/-- m-1: H's mandate to A. Paying from H's account, up to `financial`, and A may
    delegate one level. -/
def m1 : Claims where
  grants  := [⟨[transfer], [acct]⟩]
  data    := []
  ceiling := .financial
  exp     := 5000
  depth   := 1
  views   := []
  typing  := []
  caveats := [hOnly]

/-- d-1: A's delegation of the payment to B, keeping the caveat. -/
def d1 : Claims := { m1 with exp := 4000, depth := 0 }

/-- m-1 as a chain element: signed by H, to A. No deadline: a grant that moves
    money is never dependable without a check. -/
def m1L : Link := { id := "m-1", signer := "H", delegate := "A", claims := m1 }

/-- d-1 as a chain element: signed by A, to B. -/
def d1L : Link := { id := "d-1", signer := "A", delegate := "B", claims := d1 }

/-- The key set. Each party's key is named after it. -/
def keys : List Key :=
  [ { kid := "H", roles := ["issuer", "approver"], operator := some "op:h" },
    { kid := "A", roles := ["host", "approver"], operator := some "op:agents" },
    { kid := "B", roles := ["host"], operator := some "op:agents" } ]

/-- The bank's PEP: revocation decided from confirmations, lifetimes up to ten
    minutes. -/
def pep : Pep := Pep.confirming m1L keys 600

/-- The same bank, told by other means that m-1 is revoked: any `unrevoked`
    check will do for the theorems. -/
def pepRevoked : Pep := { pep with unrevoked := fun _ _ _ => false }

def body : Transfer := ⟨"acme-supplies", "USD", 12000⟩

/-- H's capability for the exact body, valid for five minutes. -/
def cap : Capability :=
  { signer := "H", delegate := "B", parent := "m-1", action := transfer, resource := acct,
    pin := .exact body, nbf := 1000, exp := 1300, depth := 0, nonce := "n-1" }

/-- B's call, hanging the capability from m-1 directly. -/
def call (b : Transfer := body) (actor := "B") (chain : List Link := [])
    (confs : List Confirmation := []) : Call :=
  { actor, action := transfer, resource := acct, body := b, chain, confs }

def allows (c : Call) (k : Capability) (t : Time) (p := pep) (st : Consumed := []) : Bool :=
  (p.step st c k t).1

/-! ### 1. The rule, kept by `Narrows` -/

#guard decide (d1.Narrows m1)
-- dropping the caveat
#guard !decide ({ d1 with caveats := [] }.Narrows m1)
-- naming A as the issuer in place of H
#guard !decide ({ d1 with caveats := [.capability "A" transfer acct] }.Narrows m1)
-- a chain through either is refused, whatever it carries
#guard linked "H" m1L [d1L]
#guard !linked "H" m1L [{ d1L with claims := { d1 with caveats := [] } }]
#guard !allows (call (chain := [{ d1L with claims := { d1 with caveats := [] } }]))
          { cap with signer := "A", parent := "d-1" } 1100

/-! ### 2. The honest run -/

#guard decide (pep.Valid (call) cap 1100)
#guard allows (call) cap 1100
#guard pep.step [] (call) cap 1100 == (true, ["n-1"])

/-! ### 3. Replay -/

#guard !allows (call) cap 1150 (st := ["n-1"])
#guard (pep.allowed [] [⟨call, cap, 1100⟩, ⟨call, cap, 1150⟩]).length == 1

/-! ### 4. The body changed -/

#guard !allows (call { body with payee := "mallory" }) cap 1100
#guard !allows (call { body with amount := 12001 }) cap 1100
#guard !allows (call { body with amount := 11999 }) cap 1100   -- exact means exact
#guard !allows (call { body with unit := "EUR" }) cap 1100

/-! ### 5. Signed by a subverted agent

A's key has the role `approver`, so AMEP's role check passes; standing does not. -/

#guard pep.approverKey "A"
#guard !decide (Standing m1 { cap with signer := "A" })
#guard !allows (call) { cap with signer := "A" } 1100
#guard !allows (call) { cap with signer := "B" } 1100
-- A issuing to itself and calling the bank itself
#guard !allows (call (actor := "A")) { cap with signer := "A", delegate := "A" } 1100

/-! ### 6. Window, holder, revocation -/

#guard !allows (call) cap 1300                          -- expired (exp is exclusive)
#guard !allows (call) cap 999                           -- not yet valid
#guard !allows (call) { cap with exp := 1000 + 3600 } 1100   -- window longer than the bank accepts
#guard !allows (call (actor := "A")) cap 1100           -- A presents B's capability
#guard !allows (call) cap 1100 (p := pepRevoked)        -- m-1 revoked

-- the capability, hanging from m-1 and signed by H, is H's confirmation of m-1
#guard unrevokedBy m1L 600 (call) cap 1100
example : unrevokedBy m1L 600 (call) cap 1100 = true :=
  capability_confirms_root rfl rfl rfl (by decide) (by decide) (by decide)

/-! ### 7. A capped capability -/

def capped : Capability := { cap with pin := .capped "acme-supplies" "USD" 15000, nonce := "n-2" }

#guard allows (call { body with amount := 9000 }) capped 1100
#guard allows (call { body with amount := 15000 }) capped 1100
#guard !allows (call { body with amount := 15001 }) capped 1100
#guard !allows (call { body with unit := "EUR" }) capped 1100
#guard !allows (call { body with payee := "mallory", amount := 9000 }) capped 1100
-- one debit spends it, whatever the amount
#guard (pep.allowed [] [⟨call { body with amount := 9000 }, capped, 1100⟩,
                        ⟨call { body with amount := 5000 }, capped, 1110⟩]).length == 1

/-! ### 8. An adversarial trace

The subverted agents try everything above in one run, interleaved with B's two
honest calls. Only the honest calls get through, and the theorem applies: H
issued `cap` and `capped`, and nothing else signed by H appears. -/

def trace : List Attempt :=
  [ ⟨call, { cap with signer := "A" }, 1050⟩,
    ⟨call { body with payee := "mallory" }, cap, 1060⟩,
    ⟨call, cap, 1100⟩,
    ⟨call, cap, 1110⟩,
    ⟨call (actor := "A"), { cap with signer := "A", delegate := "A", nonce := "n-9" }, 1120⟩,
    ⟨call { body with amount := 20000 }, capped, 1130⟩,
    ⟨call { body with amount := 9000 }, capped, 1140⟩,
    ⟨call { body with amount := 9000 }, capped, 1150⟩ ]

#guard (pep.allowed [] trace).map (fun x => (x.cap.nonce, x.call.body.amount, x.t))
  == [("n-1", 12000, 1100), ("n-2", 9000, 1140)]

example :
    (∀ x ∈ pep.allowed [] trace, x.call.action = transfer → acct.isPrefixOf x.call.resource = true →
      x.cap ∈ [cap, capped] ∧ x.cap.signer = "H" ∧
      x.cap.action = x.call.action ∧ x.cap.resource = x.call.resource ∧
      x.cap.pin.Meets x.call.body) ∧
    ((pep.allowed [] trace).map (·.cap)).Nodup :=
  allowed_inject pep (H := "H") (by decide) [cap, capped] trace [] (by decide)

/-- The converse, on the honest capability: allowed once, refused after. -/
example : pep.step [] (call) cap 1100 = (true, ["n-1"]) ∧
    ∀ c' t', (pep.step ["n-1"] c' cap t').1 = false :=
  valid_used_once pep (by decide) (by decide)

/-! ### 9. Confirmations, with the capability under d-1

H issues the capability under d-1. A capability does not count against depth
(it travels with the grant it hangs from), so it may hang from d-1 though d-1
has depth 0. It is no confirmation of d-1 (A signed d-1) and none of m-1 (it
names only d-1), so the call needs H's confirmation of m-1 and A's of d-1, each
bound to the capability's nonce. -/

def capD : Capability := { cap with parent := "d-1", nonce := "n-3" }

/-- H confirms m-1, for the use `n-3`. -/
def confH (asOf till : Time) (signer := "H") (nonce := "n-3") : Confirmation :=
  { signer, subject := "m-1", asOf, till, nonce }

/-- A confirms d-1, for the use `n-3`. -/
def confA (asOf till : Time) (signer := "A") (nonce := "n-3") : Confirmation :=
  { signer, subject := "d-1", asOf, till, nonce }

def callD (confs : List Confirmation) (chain := [d1L]) : Call := call (chain := chain) (confs := confs)

def allowsD (confs : List Confirmation) (t : Time) (chain := [d1L]) (k := capD) : Bool :=
  allows (callD confs chain) k t

-- the chain is linked, and the capability lies within d-1
#guard linked "H" m1L [d1L]
#guard decide (capD.Within d1)
-- d-1 may not delegate further (depth 0); the capability does not count against that
#guard d1.depth == 0
-- each within its lifetime: allowed
#guard allowsD [confH 1000 1200, confA 1000 1200] 1100
#guard allowsD [confH 1000 1200, confA 1000 1200] 1199
-- the capability alone confirms neither; one confirmation is not enough
#guard !allowsD [] 1100
#guard !allowsD [confH 1000 1200] 1100
#guard !allowsD [confA 1000 1200] 1100
-- expired (`till` is exclusive), or not yet started
#guard !allowsD [confH 1000 1200, confA 1000 1200] 1200
#guard !allowsD [confH 1000 1200, confA 1050 1200] 1040
-- the wrong party: A confirming m-1, B confirming d-1 (B's key is a `host` key
-- like A's; standing is what refuses it)
#guard !allowsD [confH 1000 1200 (signer := "A"), confA 1000 1200] 1100
#guard !allowsD [confH 1000 1200, confA 1000 1200 (signer := "B")] 1100
#guard !allowsD [confH 1000 1200, confA 1000 1200 (signer := "H")] 1100
-- a lifetime over the bound (600)
#guard !allowsD [confH 1000 1601, confA 1000 1200] 1100
#guard !allowsD [confH 1000 1200, confA 1000 1601] 1100
#guard allowsD [confH 1000 1600, confA 1000 1600] 1100
-- bound to another use: confirmations for n-3 with a capability n-4
#guard !allowsD [confH 1000 1200, confA 1000 1200] 1100 (k := { capD with nonce := "n-4" })
#guard allowsD [confH 1000 1200 (nonce := "n-4"), confA 1000 1200 (nonce := "n-4")] 1100
          (k := { capD with nonce := "n-4" })
-- replayed: the use is single, so its confirmations are spent with it
#guard (pep.allowed [] [⟨callD [confH 1000 1200, confA 1000 1200], capD, 1100⟩,
                            ⟨callD [confH 1000 1200, confA 1000 1200], capD, 1110⟩]).length == 1
-- a deadline on d-1: before it, d-1 needs no confirmation; from it on, it does
#guard allowsD [confH 1000 1200] 1100 (chain := [{ d1L with deadline := some 1150 }])
#guard !allowsD [confH 1000 1200] 1150 (chain := [{ d1L with deadline := some 1150 }])
#guard allowsD [confH 1000 1200, confA 1000 1200] 1150 (chain := [{ d1L with deadline := some 1150 }])
-- no deadline on m-1: it always needs H's confirmation
#guard !allowsD [confA 1000 1200] 1100 (chain := [{ d1L with deadline := some 1150 }])
-- X15: a d-1 of B's own, under m-1 whose delegate is A, is not linked, even
-- with B confirming it; one signed by H, the principal, is
#guard !linked "H" m1L [{ d1L with signer := "B" }]
#guard !allowsD [confH 1000 1200, confA 1000 1200 (signer := "B")] 1100
          (chain := [{ d1L with signer := "B" }])
#guard linked "H" m1L [{ d1L with signer := "H" }]
-- the capability must go to d-1's delegate
#guard !allowsD [confH 1000 1200, confA 1000 1200] 1100 (chain := [{ d1L with delegate := "C" }])

/-! ### 10. The exposure window

H revokes m-1 at `d = 1100`. Before that, at 1099, H issued `capLate` with the
longest window the bank accepts (600 s). H issues nothing more under m-1. The
capability is still allowed after the revocation, up to its end at 1699: that
is the exposure, bounded by `d + maxLife = 1700`. A subverted A confirming m-1
itself, later, changes nothing. -/

def capLate : Capability := { cap with nbf := 1099, exp := 1699, nonce := "n-5" }

#guard allows (call) capLate 1500        -- after the revocation, inside the window
#guard allows (call) capLate 1698
#guard !allows (call) capLate 1699       -- its end
#guard !allows (call) capLate 1700       -- d + L
-- A's later confirmation of m-1 does not count (A has no standing for m-1)
#guard !allows (call (confs := [confH 1600 1800 (signer := "A") (nonce := "n-5")])) capLate 1750

def revTrace : List Attempt :=
  [ ⟨call, capLate, 1500⟩,
    ⟨call (confs := [confH 1600 1800 (signer := "A") (nonce := "n-6")]),
      { capLate with signer := "A", nonce := "n-6" }, 1650⟩,
    ⟨call (confs := [confH 1650 2200 (signer := "A") (nonce := "n-5")]), capLate, 1720⟩,
    ⟨call, cap, 1290⟩ ]

#guard (pep.allowed [] revTrace).map (·.t) == [1500, 1290]

/-- Whatever A and B send, nothing is allowed from 1700 on: H's confirmations of
    m-1 in the trace (`capLate`, `cap`) all start before 1100. -/
example : ∀ x ∈ pep.allowed [] revTrace, x.t < 1100 + 600 :=
  revoked_root_bound m1L keys 600 (by decide) 1100 (by simp [m1L]) revTrace [] (by decide)

/-- A revokes d-1 at 1100: its last confirmation of d-1 started at 1099. A
    subverted B can present it, or confirm d-1 itself, but from 1700 on nothing
    through A's d-1 is allowed. (H keeps confirming m-1.) -/
def capDLate : Capability := { capD with nbf := 1600, exp := 1900, nonce := "n-7" }

def revTraceD : List Attempt :=
  [ ⟨callD [confH 1000 1200, confA 1000 1200], capD, 1100⟩,
    ⟨callD [confH 1600 1900 (nonce := "n-7"), confA 1099 1699 (nonce := "n-7")], capDLate, 1650⟩,
    ⟨callD [confH 1600 1900 (nonce := "n-7"), confA 1099 1699 (nonce := "n-7")], capDLate, 1700⟩,
    ⟨callD [confH 1600 1900 (nonce := "n-7"), confA 1650 1900 (signer := "B") (nonce := "n-7")],
      capDLate, 1750⟩ ]

#guard (pep.allowed [] revTraceD).map (·.t) == [1100, 1650]

example : ∀ x ∈ pep.allowed [] revTraceD,
    (∃ l ∈ x.call.chain, l.id = "d-1" ∧ l.signer = "A") → x.t < 1100 + 600 :=
  revoked_link_bound m1L keys 600 (by decide) "A" "d-1" 1100 [d1L]
    (by simp [d1L, d1L]) revTraceD []
    (by
      intro x hx l hl _
      simp only [revTraceD, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simpa [callD, call] using hl)
    (by decide)

end AgentActivity.Capability.UseCase
