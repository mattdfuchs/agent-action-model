import AgentActivity.AP2

/-!
# AP2, in a scenario

**In brief.** U, SA and `merchant_1`. Human present: paid once; a replay, a
changed cart, another agent, an agent-signed Payment Mandate and an expired one
refused; without `cnf` the closed mandate is a bearer token. The spec's
line-items example. Human not present: within the open mandates paid; over the
cap, wrong merchant, unacceptable or extra item, after `exp`, an unknown
constraint, a malformed or mismatched open mandate and another agent refused; a
checkout the agent signed refused, and a Payment Mandate under the cap for a
cart over it paid without the join and refused with it. Two checkouts under one
open mandate are both paid; the agent's signer releases the second only after a
rejection receipt. Receipts: within, not established (merchant only, merchant as
processor, Error, another checkout), outside (another payee or amount).

User U (key `U`) has one card, `card-1`, with a Credential Provider; U's
shopping agent SA (key `SA`) buys a pair of shoes from `merchant_1` (key `M`),
whose processor is `MPP`. Another agent, SA2, and a second merchant,
`merchant_2` (key `M2`), are there to be refused. Amounts are in cents.

The guards, in order:
1. human present: the honest purchase is paid once; a replay is refused; a
   changed cart (the merchant's latest checkout is no longer the one approved,
   or the two closed mandates name different checkouts) is refused; another
   agent presenting is refused; a Payment Mandate the agent signed itself, and
   one after its `exp`, are refused. Without `cnf` the closed mandate is a
   bearer token: another agent's presentation is paid;
2. `checkout.line_items` on the spec's own example;
3. human not present: a purchase within the open mandates is paid; over the
   cap, the wrong merchant, an item not acceptable, an extra item, after the
   open mandates' `exp`, an unknown constraint, and a closed mandate signed by
   another agent are refused;
4. the cart's figures from someone other than the merchant: a checkout the
   agent signed is refused; a Payment Mandate below the cap for a cart over it
   is paid under AP2 as we read it, and refused with the join;
5. the rejection-receipt rule: two checkouts under one open mandate are both
   paid (no verifier tracks the open mandate); the agent's signer releases the
   second only after a rejection receipt for the first, and never after a
   Success;
6. receipts after the fact: the processor's receipt gives "within"; the
   merchant's alone, the merchant's own key in the processor's role, an Error
   receipt, and a receipt for another checkout give "not established"; a
   processor's receipt binding to another payee or amount gives "outside";
   with the payee's role required, AP2 never reaches "within".
-/

namespace AgentActivity.AP2.UseCase

open AgentActivity.Capability
open AgentActivity.Protocol
open AgentActivity.AP2

def cfg : Config :=
  { instruments := [("card-1", "U")], merchants := [("merchant_1", "M"), ("merchant_2", "M2")],
    maxLife := 3600 }

def usd (n : Int) : Amount := ⟨n, "USD"⟩

def redShoe : LineItem := ⟨"shoe-red", 1, 19900⟩

def co (id : String) (items : List LineItem := [redShoe]) (total : Int := 19900)
    (merchant : MerchantId := "merchant_1") : Checkout :=
  { id, merchant, line_items := items, total := usd total }

/-- The merchant's signed checkout. -/
def jwt (c : Checkout) (signer := "M") (sig := "s-" ++ c.id) : CheckoutJwt := { signer, checkout := c, sig }

def jwt1 : CheckoutJwt := jwt (co "co-1")

/-! ### 1. Human present -/

/-- The closed mandates U approves on the Trusted Surface, naming SA in `cnf`
    (as the spec's OpenID4VP example does). -/
def cm (j : CheckoutJwt) (signer := "U") (cnf : Option String := some "SA") (iat := 1000)
    (exp := 1300) : CheckoutMandate :=
  { signer, checkout_jwt := j, checkout_hash := j, cnf, iat, exp }

def pm (j : CheckoutJwt) (signer := "U") (cnf : Option String := some "SA")
    (amount : Int := j.checkout.total.amount) (payee := j.checkout.merchant) (iat := 1000)
    (exp := 1300) : PaymentMandate :=
  { signer, transaction_id := j, payee, payment_amount := usd amount,
    payment_instrument := "card-1", cnf, iat, exp }

def hp : Attempt := { agent := "SA", checkout := cm jwt1, payment := pm jwt1, latest := jwt1, t := 1100 }

def paid (tr : List Attempt) (c : Config := cfg) : Nat := (c.allowed [] tr).length

#guard paid [hp] == 1
#guard (cfg.allowed [] [hp]).map (·.call.body) == [{ payee := "merchant_1", unit := "USD", amount := 19900 }]
-- replay
#guard paid [hp, { hp with t := 1150 }] == 1
-- the cart changed after approval: the merchant's latest is another checkout
def jwt1b : CheckoutJwt := jwt (co "co-1" (total := 24900)) (sig := "s-co-1b")
#guard paid [{ hp with latest := jwt1b }] == 0
-- the closed mandates name different checkouts
#guard paid [{ hp with checkout := cm jwt1b, latest := jwt1b }] == 0
-- another agent presents
#guard paid [{ hp with agent := "SA2" }] == 0
-- a Payment Mandate the agent signed (for a larger amount), direct mode
#guard paid [{ hp with payment := pm jwt1 (signer := "SA") }] == 0
-- after the closed mandates' exp
#guard paid [{ hp with t := 1300 }] == 0
-- no cnf: a bearer token inside the checkout session
#guard paid [{ hp with agent := "SA2", checkout := cm jwt1 (cnf := none),
                       payment := pm jwt1 (cnf := none) }] == 1

/-! ### 2. `checkout.line_items`: the spec's example

Shoes (Red Style or Blue Style) and socks, one each. -/

def lineEx : Caveat := .lineItems "Checkout" "line_items" [(["red", "blue"], 1), (["socks"], 1)]
def items (ids : List String) : Checkout := co "x" (ids.map fun i => ⟨i, 1, 0⟩)

#guard lineEx.onCheckout (items ["red", "socks"])
#guard lineEx.onCheckout (items ["socks", "blue"])
#guard !lineEx.onCheckout (items ["red", "blue"])
#guard !lineEx.onCheckout (items ["red"])
#guard !lineEx.onCheckout (items ["blue"])
#guard !lineEx.onCheckout (items ["socks"])
#guard !lineEx.onCheckout (items ["red", "socks", "socks"])
-- quantities: two of the requirement, from a line of quantity 2
#guard (Caveat.lineItems "Checkout" "line_items" [(["red"], 2)]).onCheckout
  (co "x" [⟨"red", 2, 0⟩])

/-! ### 3. Human not present

U signs open mandates for SA: one pair of shoes, red or blue, from
`merchant_1`, at most $250, until 2000. -/

def ocmC : List Caveat :=
  [.memberOf "Checkout" "merchant" ["merchant_1"],
   .lineItems "Checkout" "line_items" [(["shoe-red", "shoe-blue"], 1)]]
def opmC : List Caveat :=
  [.amountRange "PaymentMandate" "payment_amount" "USD" none 25000,
   .memberOf "PaymentMandate" "payee" ["merchant_1"]]

def ocm (constraints := ocmC) : OpenCheckoutMandate :=
  { signer := "U", constraints, cnf := "SA", iat := 900, exp := 2000 }
def opm (constraints := opmC) (oc := ocm) : OpenPaymentMandate :=
  { signer := "U", constraints, reference := oc, cnf := "SA", iat := 900, exp := 2000 }

/-- SA closes them for checkout `j`, signing with its own key. -/
def hnp (j : CheckoutJwt) (agent := "SA") (op := opm) (oc := ocm) (amount := j.checkout.total.amount)
    (iat := 1000) (exp := 1300) (t := 1100) : Attempt :=
  { agent,
    checkout := { cm j (signer := agent) (cnf := none) (iat := iat) (exp := exp) with sd_hash := some oc },
    payment := { pm j (signer := agent) (cnf := none) (amount := amount) (iat := iat) (exp := exp) with
                 sd_hash := some op },
    openCheckout := some oc, openPayment := some op, latest := j, t }

#guard paid [hnp jwt1] == 1
-- over the cap: the same shoe at $300
def jwtOver : CheckoutJwt := jwt (co "co-3" [⟨"shoe-red", 1, 30000⟩] 30000)
#guard paid [hnp jwtOver] == 0
-- the wrong merchant (signed by its own key)
def jwtM2 : CheckoutJwt := jwt (co "co-4" (merchant := "merchant_2")) (signer := "M2")
#guard paid [hnp jwtM2] == 0
-- an item not acceptable, and an extra item
#guard paid [hnp (jwt (co "co-5" [⟨"hat", 1, 19900⟩]))] == 0
#guard paid [hnp (jwt (co "co-6" [redShoe, ⟨"socks", 1, 0⟩]))] == 0
-- after the open mandates' exp (the closed ones still in their window)
#guard paid [hnp jwt1 (iat := 1900) (exp := 2300) (t := 2000)] == 0
#guard paid [hnp jwt1 (iat := 1900) (exp := 2300) (t := 1999)] == 1
-- an unknown constraint (here AMEP's slot caveat) fails evaluation
def opmUnknown : OpenPaymentMandate := opm (opmC ++ [.slot ⟨0, 10⟩ 10])
#guard paid [hnp jwt1 (op := opmUnknown)] == 0
-- an open Checkout Mandate without `checkout.line_items` is malformed
def ocmNoLines : OpenCheckoutMandate := ocm [.memberOf "Checkout" "merchant" ["merchant_1"]]
#guard paid [hnp jwt1 (oc := ocmNoLines) (op := opm (oc := ocmNoLines))] == 0
-- the open Payment Mandate references another open Checkout Mandate
#guard paid [{ hnp jwt1 with openPayment := some (opm (oc := ocmNoLines)),
                             payment := { (hnp jwt1).payment with sd_hash := some (opm (oc := ocmNoLines)) } }] == 0
-- SA2 closes U's open mandates for SA
#guard paid [hnp jwt1 (agent := "SA2")] == 0
-- open mandates the agent signed itself
#guard paid [hnp jwt1 (op := { opm with signer := "SA" }) (oc := { ocm with signer := "SA" })] == 0

/-! ### 4. The cart's figures from someone other than the merchant -/

-- SA presents a checkout it signed itself, under merchant_1's id, at a lower price
def jwtForged : CheckoutJwt := jwt (co "co-3" [⟨"shoe-red", 1, 19900⟩]) (signer := "SA")
#guard paid [hnp jwtForged] == 0
-- the merchant's cart is over the cap, the Payment Mandate SA writes is under it:
-- every constraint holds of the Payment Mandate, none of the cart
#guard (opm).constraints.all (·.onPayment (hnp jwtOver (amount := 19900)).payment)
#guard !(opm).constraints.all (·.onPayment ((hnp jwtOver).payment.withCart jwtOver.checkout))
-- paid under AP2 as we read it (no join), refused with the join
#guard paid [hnp jwtOver (amount := 19900)] (c := { cfg with join := false }) == 1
#guard paid [hnp jwtOver (amount := 19900)] == 0

/-! ### 5. The rejection-receipt rule -/

-- two checkouts, the same shoe, under one open mandate: each verifier sees one,
-- and both are paid
#guard paid [hnp jwt1, hnp (jwt (co "co-2")) (t := 1200)] == 2

-- the agent's signer: a second presentation under "opm-1" waits for a receipt
#guard (SignerState.released {} [.present "opm-1" "c-1", .present "opm-1" "c-2"]) == [("opm-1", "c-1")]
-- a rejection receipt for the first frees the open mandate
#guard (SignerState.released {} [.present "opm-1" "c-1", .receipt "c-1" .Error,
                                 .present "opm-1" "c-2"]) == [("opm-1", "c-1"), ("opm-1", "c-2")]
-- a Success receipt spends it
#guard (SignerState.released {} [.present "opm-1" "c-1", .receipt "c-1" .Success,
                                 .present "opm-1" "c-2"]) == [("opm-1", "c-1")]
-- a receipt for another mandate frees nothing; other open mandates are independent
#guard (SignerState.released {} [.present "opm-1" "c-1", .receipt "c-9" .Error,
                                 .present "opm-1" "c-2", .present "opm-2" "c-3"]) ==
  [("opm-1", "c-1"), ("opm-2", "c-3")]

example : ((SignerState.run {} [.present "opm-1" "c-1", .present "opm-1" "c-2",
    .receipt "c-1" .Error, .present "opm-1" "c-2"]).outstanding.map (·.1)).Nodup :=
  signer_at_most_one {} _ List.nodup_nil

/-! ### 6. Receipts after the fact -/

def au : Audit := { user := "U", merchantKey := "M", processors := ["MPP"] }

def cr (ref : CheckoutMandate) : CheckoutReceipt :=
  { status := .Success, iss := "M", iat := 1101, reference := ref, order_id := some "o-1" }
def pr (ref : PaymentMandate) (iss := "MPP") (status := ReceiptStatus.Success) : PaymentReceipt :=
  { status, iss, iat := 1101, reference := ref, payment_id := "p-1",
    psp_confirmation_id := some "psp-1", network_confirmation_id := some "net-1" }

/-- Direct: the user's closed mandates, both receipts. -/
def recHP : Record :=
  { checkout := cm jwt1, payment := pm jwt1, checkoutReceipt := some (cr (cm jwt1)),
    paymentReceipt := some (pr (pm jwt1)) }

#guard afterwards au recHP == .within
-- the merchant's receipt alone
#guard afterwards au { recHP with paymentReceipt := none } ==
  .notEstablished ["the payment processor's receipt"]
-- the merchant in the processor's role, signing the payment receipt itself
#guard afterwards { au with processors := ["MPP", "M"] } { recHP with paymentReceipt := some (pr (pm jwt1) "M") } ==
  .notEstablished ["the payment processor's receipt for this checkout"]
-- an Error receipt is no figure
#guard afterwards au { recHP with paymentReceipt := some (pr (pm jwt1) (status := .Error)) } ==
  .notEstablished ["the payment processor's receipt for this checkout"]
-- a processor's receipt for another checkout
#guard afterwards au { recHP with paymentReceipt := some (pr (pm jwt1b)) } ==
  .notEstablished ["the payment processor's receipt for this checkout"]
-- the processor paid another payee, or another amount, for this checkout
#guard afterwards au { recHP with paymentReceipt := some (pr (pm jwt1 (payee := "merchant_2"))) } == .outside
#guard afterwards au { recHP with paymentReceipt := some (pr (pm jwt1 (amount := 21900))) } == .outside
-- the stricter reading of case 7: "within" needs the payee's role, which AP2 does not record
#guard afterwards { au with needRole := true } recHP == .notEstablished ["the payee's role"]
#guard afterwards { au with needRole := true }
  { recHP with paymentReceipt := some (pr (pm jwt1 (amount := 21900))) } == .outside

/-- Autonomous: the user's open Payment Mandate, SA's closed one, the receipts. -/
def recHNP : Record :=
  { checkout := (hnp jwt1).checkout, payment := (hnp jwt1).payment, openPayment := some opm,
    checkoutReceipt := some (cr (hnp jwt1).checkout), paymentReceipt := some (pr (hnp jwt1).payment) }

#guard afterwards au recHNP == .within
#guard afterwards au { recHNP with paymentReceipt := none } ==
  .notEstablished ["the payment processor's receipt"]
-- the processor's figure over the cap, or to a payee outside the set
#guard afterwards au { recHNP with paymentReceipt := some (pr { (hnp jwt1).payment with payment_amount := usd 30000 }) } == .outside
#guard afterwards au { recHNP with paymentReceipt := some (pr { (hnp jwt1).payment with payee := "merchant_2" }) } == .outside

end AgentActivity.AP2.UseCase
