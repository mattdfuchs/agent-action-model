import AgentActivity.Capability

/-!
# The bank account: approval as a one-time capability, in a scenario

H, the principal, gives A a mandate m-1 that includes paying from H's account
`bank:acct-h`, under the caveat that every transfer needs a one-time capability
from H. A delegates the payment to B with d-1, which keeps the caveat. To pay a
supplier, B asks H; H issues capability `n-1` for that exact body (or, capped,
for at most an amount to that payee); B presents it to the bank with the call.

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
   `allowed_inject` applies.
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

/-- The key set. Each party's key is named after it. -/
def keys : List Key :=
  [ { kid := "H", roles := ["issuer", "approver"], operator := some "op:h" },
    { kid := "A", roles := ["host", "approver"], operator := some "op:agents" },
    { kid := "B", roles := ["host"], operator := some "op:agents" } ]

def pep : Pep :=
  { rootId := "m-1", root := m1, keys, maxLife := 600, live := fun _ _ => true }

/-- The same bank, after m-1 is revoked. -/
def pepRevoked : Pep := { pep with live := fun _ _ => false }

def body : Transfer := ⟨"acme-supplies", "USD", 12000⟩

/-- H's capability for the exact body, valid for five minutes. -/
def cap : Capability :=
  { signer := "H", delegate := "B", parent := "m-1", action := transfer, resource := acct,
    pin := .exact body, nbf := 1000, exp := 1300, depth := 0, nonce := "n-1" }

/-- B's call, hanging the capability from m-1 directly. -/
def call (b : Transfer := body) (actor := "B") (chain : List (String × Claims) := []) : Call :=
  { actor, action := transfer, resource := acct, body := b, chain }

def allows (c : Call) (k : Capability) (t : Time) (p := pep) (st : Consumed := []) : Bool :=
  (p.step st c k t).1

/-! ### 1. The rule, kept by `Narrows` -/

#guard decide (d1.Narrows m1)
-- dropping the caveat
#guard !decide ({ d1 with caveats := [] }.Narrows m1)
-- naming A as the issuer in place of H
#guard !decide ({ d1 with caveats := [.capability "A" transfer acct] }.Narrows m1)
-- a chain through either is refused, whatever it carries
#guard linked m1 [("d-1", d1)]
#guard !linked m1 [("d-1", { d1 with caveats := [] })]
#guard !allows (call (chain := [("d-1", { d1 with caveats := [] })]))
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

/-! ### 6. Window, holder, liveness -/

#guard !allows (call) cap 1300                          -- expired (exp is exclusive)
#guard !allows (call) cap 999                           -- not yet valid
#guard !allows (call) { cap with exp := 1000 + 3600 } 1100   -- window longer than the bank accepts
#guard !allows (call (actor := "A")) cap 1100           -- A presents B's capability
#guard !allows (call) cap 1100 (p := pepRevoked)        -- m-1 revoked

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

end AgentActivity.Capability.UseCase
