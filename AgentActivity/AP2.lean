import AgentActivity.Verifier

set_option linter.unusedSimpArgs false

/-!
# AP2: mandates as capabilities, checked by the payment's verifiers

**In brief.** Google's Agent Payments Protocol (AP2) v0.2, our reading of
`google-agentic-commerce/AP2` at `e1ea56d` (not endorsed by its authors). v0.2
has Checkout and Payment Mandates, each open (user-signed constraints plus the
agent's key in `cnf`) or closed (bound to the merchant-signed `checkout_jwt` by
`checkout_hash` / `transaction_id`); v0.1's Intent and Cart Mandates are gone.
The Merchant checks the Checkout Mandate, the Credential Provider and the
Merchant Payment Processor the Payment Mandate; the MPP's token check is the
bank of `Verifier.lean`, unchanged, on a translation (instrument as account, the
closed mandate's body as an exact pin, the checkout id as nonce). AP2's
constraints are new caveat forms in `Intent.lean` (`memberOf`, `amountRange`,
`lineItems`, the last a perfect matching, AP2's max-flow rule); unknown ones
fail. `paid_only_with_mandate`: every payment on the user's instrument is bound
to the merchant's own signed checkout and was signed by the user (direct) or
lies within the user's open mandates, exercised by the agent their `cnf` names,
before their `exp` (autonomous); with the cart join (ours: AP2 states no rule
that the Payment Mandate's payee and amount are the checkout's) every payment
constraint holds of the merchant's cart. `paid_once`, `stop_signing_bound` (AP2
has no revocation: once the user stops signing at `d`, nothing is paid from `d +
maxLife` on). The rejection-receipt rule is the agent's, not a verifier's:
`signer_at_most_one` for the agent's deterministic signer. Receipts after the
fact (OpenID AIIM case 7): `afterwards` gives "within" only with a Success
Payment Receipt from a processor other than the merchant, for this checkout
(`within_needs_processor`); the merchant's alone is "not established"
(`merchant_only_not_established`); and, since neither receipt nor mandate names
the payee's role, "within" is unreachable when the role is required
(`role_required_never_within`). A closing note maps AP2 to the model and AMEP
and lists what AP2 leaves out (revocation and the `d + L` bound, delegation
chains, standing).

Our reading of Google's Agent Payments Protocol (AP2) **v0.2**, as published in
`google-agentic-commerce/AP2` at commit `e1ea56d` (2026-04-29; release v0.2.0,
2026-04-28): `docs/ap2/specification.md`, `agent_authorization.md`,
`checkout_mandate.md`, `payment_mandate.md`, `flows.md`,
`implementation_considerations.md`, `security_and_privacy_considerations.md`,
and the JSON schemas in `code/sdk/schemas/ap2/`. The site ap2-protocol.org
announces that v0.2 was donated to the FIDO Alliance and that standardization
continues in FIDO working groups; we found no FIDO-hosted text to compare. The
model is our reading of that version, not AP2's, and nothing here is endorsed
by its authors. Field names below are AP2's.

**Two mandate types, each open or closed.** v0.2 defines a Checkout Mandate
(`vct` `mandate.checkout.1`, open `mandate.checkout.open.1`) and a Payment
Mandate (`mandate.payment.1`, open `mandate.payment.open.1`), as SD-JWTs. v0.1
(2025-09) had an Intent Mandate, a Cart Mandate and a Payment Mandate; roughly,
the Cart Mandate became the closed Checkout Mandate, the Intent Mandate the open
mandates (its natural-language "prompt playback" and product categories are
gone: v0.2's constraints are typed, and items are named by id), and the Payment
Mandate stayed, now bound to the checkout by `transaction_id`.

* closed Checkout Mandate: `checkout_jwt` ("the merchant-signed JWT containing
  the details of the checkout") and `checkout_hash`, its hash; `iat`, `exp`.
* closed Payment Mandate: `transaction_id` (the hash of `checkout_jwt`),
  `payee` (a Merchant), `payment_amount` (`amount` in minor units,
  `currency`), `payment_instrument`; optional `pisp`, `execution_date`,
  `risk_data`, `iat`, `exp`.
* open mandates: `constraints` and `cnf`, "the agent's public key", required:
  "it is not yet bound to a particular transaction, and so it needs to be
  constrained for use by the Agent"; `iat`, `exp`. The open Checkout Mandate
  must contain a `checkout.line_items` constraint, the open Payment Mandate a
  `payment.reference` one (the schemas' `contains`).

**Verifiers** (§Verification). "The Checkout Mandate is provided by the
Shopping Agent and verified by the Merchant"; "The Payment Mandate is provided
by the Shopping Agent and verified by the Credential Provider, Network, and
Merchant Payment Processor". The Merchant checks "that the hash of the Checkout
JWT sent for approval matches the value included for the `checkout_hash`
claim" and, with open mandates, "that the closed Checkout conforms to all of
the Constraints"; the Credential Provider "that the closed Payment Mandate
matches all the Constraints"; the Merchant Payment Processor (MPP) that "the
Payment Credential is appropriately scoped to the Checkout", and (flows) "the
binding with the `checkout_jwt` hash". The MPP and Credential Provider "MUST
verify the User's signature on the Payment Mandate".

**The model.** One `Attempt` is one purchase completed through all three
verifiers: the agent's closed mandates (and, autonomous, the open ones), the
merchant's own latest `checkout_jwt` for the session, and the time.
`Config.pre` is the stateless part (the Merchant's and Credential Provider's
checks and the MPP's binding); the MPP's stateful check is the bank of
`Verifier.lean`, unchanged, on a translation of the attempt (`Attempt.toBank`):
the payment instrument is the account, its owner's key the user's, the closed
Payment Mandate's body (`payee`, `currency`, `amount`) an exact pin, and the
checkout's id the nonce. So the protocol theorems of `Verifier.lean` carry
over: `Config.allowed` is `Verifier.allowed` on the attempts that pass `pre`.

Adaptations, and why:
* *The user.* AP2 trusts "a User Credential or a trust list of Agent
  Providers"; the model has one anchor, the instrument's owner key as the
  Credential Provider knows it (`Config.instruments`), used by every verifier.
* *A window and single use.* AP2 makes `iat` and `exp` optional on closed
  mandates and says nothing of recording use beyond binding to "a particular
  Checkout". The MPP here requires a window of at most `maxLife` and records
  the checkout ids it has paid (the bank's pruned nonces). This is ours.
* *Holder binding.* Open mandates are sender-constrained by `cnf`, and the
  closed mandate under one is a key-binding JWT the agent signs, so the agent
  is its signer. A closed mandate the user signs directly need not carry a
  `cnf` (the schema does not list one; the OpenID4VP example in
  `agent_authorization.md` includes one); without it it is a bearer token
  inside its checkout session, and the model reads it so.
* *The cart join* (`Config.join`, ours). AP2 evaluates the payment
  constraints (`payment.amount_range`, `payment.allowed_payees`) on the closed
  Payment Mandate, which the agent writes in the autonomous mode, and the
  checkout ones on the merchant's `checkout_jwt`. We found no rule, in the spec
  text or in the SDK's `constraints.py`, that the Payment Mandate's `payee` and
  `payment_amount` equal the checkout's merchant and total. With `join` the
  merchant, seeing both, refuses an attempt where they differ, and the
  constraints then hold of the merchant-warranted cart (`paid_only_with_mandate`).

Not modelled: `payment.agent_recurrence`, `payment.budget` (both need the use
history; whose, the spec does not say), `payment.allowed_pisps`,
`payment.execution_date`, pre-set claims of open mandates ("verify the closed
Mandate Content has these values unchanged"), selective disclosure (the
verifier sees every constraint; hidden elements of `allowed` would only make a
constraint fail), and `vct` (the Lean types tell the mandates apart). A hash
is modelled by the value it hashes (a collision-free hash), so `checkout_hash`
is a `CheckoutJwt`, and a receipt's `reference` the mandate itself.

The theorems:
* `paid_only_with_mandate`: every payment on the user's instrument comes from
  an attempt whose closed mandates are bound to the merchant's own signed
  checkout; direct, both closed mandates are ones the user signed, and the
  presenter is the one `cnf` names if there is one; autonomous, the user signed
  both open mandates, the agent is the one their `cnf` names, the payment is
  before their `exp`, every constraint holds (the payment ones on the Payment
  Mandate, the checkout ones on the merchant's checkout) and, with the join,
  every payment constraint holds of the merchant's cart.
* `paid_once`: no capability (closed mandate, as translated) paid twice.
* `stop_signing_bound`: AP2 has no revocation; if the user signs nothing
  dated from `d` on, nothing is paid from `d + maxLife` on.
* `signer_at_most_one`: the agent-side rule, at most one outstanding
  presentation per open mandate.
* `within_needs_processor`, `merchant_only_not_established`,
  `role_required_never_within`: the check after the fact.
-/

namespace AgentActivity.AP2

open AgentActivity.Capability
open AgentActivity.Protocol

/-! ## The objects -/

/-- A Merchant (`types/merchant.json`), by its `id` (the SDK's
    `merchant_matches` prefers the id; `name` and `website` are not
    modelled). -/
abbrev MerchantId := String

/-- `types/amount.json`: `amount` in the currency's minor unit, and the
    ISO 4217 `currency`. -/
structure Amount where
  amount   : Int
  currency : String
deriving Repr, DecidableEq

/-- A line of the checkout: the product's `id` (often the SKU), `quantity`,
    unit `price`. -/
structure LineItem where
  id       : String
  quantity : Nat
  price    : Int
deriving Repr, DecidableEq

/-- The Checkout object inside `checkout_jwt` (UCP's Checkout; AP2 itself is
    "agnostic to the contents"): its id, the merchant, the line items and the
    total. -/
structure Checkout where
  id         : String
  merchant   : MerchantId
  line_items : List LineItem
  total      : Amount
deriving Repr, DecidableEq

/-- The merchant-signed `checkout_jwt`. `sig` stands for the signature's
    randomness: AP2 requires "a digital signature scheme (e.g., ECDSA) and not a
    deterministic signature" so that its hash cannot be guessed. -/
structure CheckoutJwt where
  signer   : String
  checkout : Checkout
  sig      : String
deriving Repr, DecidableEq

/-- An open Checkout Mandate (`mandate.checkout.open.1`), signed by the user
    through the Trusted Surface (`signer`). -/
structure OpenCheckoutMandate where
  signer      : String
  constraints : List Caveat
  cnf         : String
  iat         : Time
  exp         : Time
deriving Repr, DecidableEq

/-- An open Payment Mandate (`mandate.payment.open.1`). `reference` is its
    `payment.reference` constraint, required by the schema: the
    `conditional_transaction_id`, the hash of the open Checkout Mandate it goes
    with. It is a binding between mandates, not a condition on a value, so it is
    a field rather than a `Caveat`. -/
structure OpenPaymentMandate where
  signer      : String
  constraints : List Caveat
  reference   : OpenCheckoutMandate
  cnf         : String
  iat         : Time
  exp         : Time
deriving Repr, DecidableEq

/-- A closed Checkout Mandate (`mandate.checkout.1`). `signer`: the user
    (direct) or the agent's key-binding signature (autonomous); `sd_hash`: the
    open mandate it is bound to (autonomous). -/
structure CheckoutMandate where
  signer        : String
  checkout_jwt  : CheckoutJwt
  checkout_hash : CheckoutJwt
  sd_hash       : Option OpenCheckoutMandate := none
  cnf           : Option String := none
  iat           : Time
  exp           : Time
deriving Repr, DecidableEq

/-- A closed Payment Mandate (`mandate.payment.1`). -/
structure PaymentMandate where
  signer             : String
  transaction_id     : CheckoutJwt
  payee              : MerchantId
  payment_amount     : Amount
  payment_instrument : String
  sd_hash            : Option OpenPaymentMandate := none
  cnf                : Option String := none
  iat                : Time
  exp                : Time
deriving Repr, DecidableEq

/-- What the payment moves: the bank's `Transfer`. -/
def PaymentMandate.body (pm : PaymentMandate) : Transfer :=
  { payee := pm.payee, unit := pm.payment_amount.currency, amount := pm.payment_amount.amount }

/-- The Payment Mandate with the merchant's figures: payee the checkout's
    merchant, amount its total. -/
def PaymentMandate.withCart (pm : PaymentMandate) (co : Checkout) : PaymentMandate :=
  { pm with payee := co.merchant, payment_amount := co.total }

/-! ## Constraints, evaluated

AP2's constraint types are the caveat forms `memberOf`, `amountRange` and
`lineItems` (`Intent.lean`), on these fields:

| AP2 `type` | caveat |
|---|---|
| `checkout.allowed_merchants` | `memberOf "Checkout" "merchant"` |
| `checkout.line_items` | `lineItems "Checkout" "line_items"` |
| `payment.allowed_payees` | `memberOf "PaymentMandate" "payee"` |
| `payment.allowed_payment_instruments` | `memberOf "PaymentMandate" "payment_instrument"` |
| `payment.amount_range` | `amountRange "PaymentMandate" "payment_amount"` |

"Any unknown Constraints MUST be treated as failing evaluation": every other
caveat, on a field the evaluator does not know, evaluates to `false`. -/

/-- The checkout's units: each line's product id, `quantity` times. -/
def units (ls : List LineItem) : List String := ls.flatMap fun l => List.replicate l.quantity l.id

/-- The requirements' slots: each `acceptable` set, `quantity` times. -/
def slots (reqs : List (List String × Nat)) : List (List String) :=
  reqs.flatMap fun r => List.replicate r.2 r.1

/-- A perfect matching of slots to units: each slot takes one unit it accepts,
    no unit is taken twice, none is left. AP2 states `checkout.line_items` as a
    maximal flow equal to both totals; with the quantities expanded into unit
    slots and unit items, that is a perfect bipartite matching. -/
def matchUnits : List (List String) → List String → Bool
  | [], us => us.isEmpty
  | s :: ss, us => (List.range us.length).any fun i =>
      s.contains (us.getD i "") && matchUnits ss (us.eraseIdx i)

/-- A constraint on the checkout, evaluated on the merchant's Checkout. -/
def _root_.AgentActivity.Caveat.onCheckout (co : Checkout) : Caveat → Bool
  | .memberOf "Checkout" "merchant" allowed => allowed.contains co.merchant
  | .lineItems "Checkout" "line_items" reqs => matchUnits (slots reqs) (units co.line_items)
  | _ => false

/-- A constraint on the payment, evaluated on a closed Payment Mandate.
    `amount_range`: `payment_amount` in `currency`, at most `max`, at least
    `min` if given (we read "within the range" as inclusive). -/
def _root_.AgentActivity.Caveat.onPayment (pm : PaymentMandate) : Caveat → Bool
  | .memberOf "PaymentMandate" "payee" allowed => allowed.contains pm.payee
  | .memberOf "PaymentMandate" "payment_instrument" allowed =>
      allowed.contains pm.payment_instrument
  | .amountRange "PaymentMandate" "payment_amount" u mn mx =>
      pm.payment_amount.currency == u && decide (pm.payment_amount.amount ≤ mx) &&
      mn.all (fun m => decide (m ≤ pm.payment_amount.amount))
  | _ => false

/-- A `checkout.line_items` constraint (an open Checkout Mandate must have one). -/
def _root_.AgentActivity.Caveat.isLineItems : Caveat → Bool
  | .lineItems "Checkout" "line_items" _ => true
  | _ => false

/-! ## The verifiers -/

/-- The parties' configuration. `instruments`: each payment instrument with its
    owner's key (the user), as the Credential Provider knows it, and the MPP's
    account mapping. `merchants`: each merchant id with its signing key.
    `maxLife`: the longest window the MPP accepts. `join`: the merchant refuses
    a Payment Mandate whose payee or amount is not its checkout's (ours). -/
structure Config where
  instruments : List (String × String)
  merchants   : List (MerchantId × String)
  maxLife     : Time
  join        : Bool := true

/-- The MPP as the bank of `Verifier.lean`: each instrument an account. -/
def Config.mpp (c : Config) : Verifier :=
  { accounts := c.instruments.map fun p => ([p.1], p.2), maxLife := c.maxLife }

/-- The user behind an instrument. -/
def Config.userOf (c : Config) (instr : String) : Option String := c.mpp.owner [instr]

/-- One purchase completion: the presenting agent (authenticated by its key),
    the closed mandates, the open ones (autonomous), the merchant's own latest
    `checkout_jwt` for the session, and the time. -/
structure Attempt where
  agent        : String
  checkout     : CheckoutMandate
  payment      : PaymentMandate
  openCheckout : Option OpenCheckoutMandate := none
  openPayment  : Option OpenPaymentMandate := none
  latest       : CheckoutJwt
  t            : Time
deriving Repr

/-- The Merchant's check of the Checkout Mandate: the checkout is its own
    latest and signed by it; the hash matches; the mandate is in its window;
    direct, the user signed it (and `cnf`, if any, names the presenter);
    autonomous, the user signed the open mandate, the closed one is bound to it
    by `sd_hash` and signed by its `cnf`, it is in its window, it has a
    `checkout.line_items` constraint, and every constraint holds of the
    merchant's checkout. -/
def Config.merchantOk (c : Config) (a : Attempt) : Bool :=
  c.merchants.lookup a.latest.checkout.merchant == some a.latest.signer &&
  a.checkout.checkout_jwt == a.latest && a.checkout.checkout_hash == a.checkout.checkout_jwt &&
  decide (a.checkout.iat ≤ a.t) && decide (a.t < a.checkout.exp) &&
  match a.openCheckout with
  | none => c.userOf a.payment.payment_instrument == some a.checkout.signer &&
      a.checkout.cnf.all (· == a.agent)
  | some o => c.userOf a.payment.payment_instrument == some o.signer &&
      a.checkout.sd_hash == some o && a.checkout.signer == o.cnf &&
      decide (o.iat ≤ a.t) && decide (a.t < o.exp) &&
      o.constraints.any Caveat.isLineItems && o.constraints.all (·.onCheckout a.latest.checkout)

/-- The Credential Provider's check of the Payment Mandate, beyond the user's
    signature and the window (the MPP's `Verifier.Valid`): direct, no open
    mandates; autonomous, the closed mandate is bound to the open one by
    `sd_hash` and signed by the presenter, the open Payment Mandate's
    `payment.reference` is the open Checkout Mandate presented, and every
    constraint holds of the closed Payment Mandate. -/
def Config.cpOk (_c : Config) (a : Attempt) : Bool :=
  match a.openPayment with
  | none => a.openCheckout.isNone
  | some o => a.payment.sd_hash == some o && a.payment.signer == a.agent &&
      some o.reference == a.openCheckout && o.constraints.all (·.onPayment a.payment)

/-- Everything but the MPP's token check: the Merchant's, the Credential
    Provider's, the MPP's binding of the Payment Mandate to the checkout
    (`transaction_id` = `checkout_hash`), and, with `join`, payee and amount the
    checkout's. -/
def Config.pre (c : Config) (a : Attempt) : Bool :=
  c.merchantOk a && c.cpOk a && a.payment.transaction_id == a.checkout.checkout_hash &&
  (!c.join || (a.payment.payee == a.latest.checkout.merchant &&
               a.payment.payment_amount == a.latest.checkout.total))

/-- The closed mandate(s) as a capability: direct, the user's closed Payment
    Mandate, its delegate its `cnf` (none: a bearer token); autonomous, the
    user's open Payment Mandate exercised by the agent's closed one, its
    delegate the open mandate's `cnf`, its window the open mandate's (ending no
    later than the closed one's). The pin is the closed mandate's body; the
    nonce the checkout's id. -/
def Attempt.cap (a : Attempt) : Capability :=
  match a.openPayment with
  | none =>
    { signer := a.payment.signer, delegate := a.payment.cnf.getD "",
      parent := "mandate.payment.1", action := "pay", resource := [a.payment.payment_instrument],
      pin := .exact a.payment.body, nbf := a.payment.iat, exp := a.payment.exp, depth := 0,
      nonce := a.payment.transaction_id.checkout.id }
  | some o =>
    { signer := o.signer, delegate := o.cnf,
      parent := "mandate.payment.open.1", action := "pay", resource := [a.payment.payment_instrument],
      pin := .exact a.payment.body, nbf := o.iat, exp := min o.exp a.payment.exp, depth := 0,
      nonce := a.payment.transaction_id.checkout.id }

/-- Who exercises it: the presenter, if the mandate names one; the key-binding
    signer, autonomous; for an unbound closed mandate, whoever holds it (its
    delegate). -/
def Attempt.actor (a : Attempt) : String :=
  match a.openPayment with
  | none => if a.payment.cnf.isSome then a.agent else a.cap.delegate
  | some _ => a.payment.signer

/-- The attempt as the MPP's token check sees it. -/
def Attempt.toBank (a : Attempt) : BankAttempt :=
  { call := { actor := a.actor, action := "pay", resource := [a.payment.payment_instrument],
              body := a.payment.body },
    cap := a.cap, t := a.t }

/-- The payments made, in order, from MPP state `st`: the bank's `allowed` on
    the attempts that pass the stateless checks. -/
def Config.allowed (c : Config) (st : Used) (tr : List Attempt) : List BankAttempt :=
  c.mpp.allowed st ((tr.filter c.pre).map Attempt.toBank)

/-! ## The theorems -/

theorem Config.allowed_from (c : Config) (st : Used) (tr : List Attempt) :
    ∀ x ∈ c.allowed st tr, ∃ a ∈ tr, c.pre a = true ∧ a.toBank = x ∧
      c.mpp.Valid x.call x.cap x.t := by
  intro x hx
  have hv := c.mpp.allowed_valid st _ x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (c.mpp.allowed_sub st _ x hx)
  obtain ⟨ha, hp⟩ := List.mem_filter.mp ha
  exact ⟨a, ha, hp, rfl, hv⟩

/-- **Nothing paid without the user's mandate.** Let the user's key `U` sign
    only what the user approved on the Trusted Surface (`signedP`, `signedC`,
    `signedOP`, `signedOC`: any predicates; no one else can sign as `U`). Then
    every payment on an instrument the MPP maps to `U` comes from an attempt
    whose closed Payment Mandate gives the paid body, bound (as is the closed
    Checkout Mandate) to the merchant's own latest checkout, signed by the
    merchant; and
    * direct: the user signed both closed mandates, and a `cnf` names the
      presenter;
    * autonomous: the user signed the open Payment Mandate and the open
      Checkout Mandate it references, the presenter is their `cnf`, the payment
      is before both open mandates' `exp`, every payment constraint holds of the
      closed Payment Mandate and every checkout constraint of the merchant's
      checkout, and, with the join, every payment constraint holds of the
      merchant's cart. -/
theorem paid_only_with_mandate (c : Config) (U : String)
    (signedP : PaymentMandate → Prop) (signedC : CheckoutMandate → Prop)
    (signedOP : OpenPaymentMandate → Prop) (signedOC : OpenCheckoutMandate → Prop)
    (tr : List Attempt) (st : Used)
    (hP : ∀ a ∈ tr, a.payment.signer = U → signedP a.payment)
    (hC : ∀ a ∈ tr, a.checkout.signer = U → signedC a.checkout)
    (hOP : ∀ a ∈ tr, ∀ o, a.openPayment = some o → o.signer = U → signedOP o)
    (hOC : ∀ a ∈ tr, ∀ o, a.openCheckout = some o → o.signer = U → signedOC o) :
    ∀ x ∈ c.allowed st tr, c.mpp.owner x.call.resource = some U →
      ∃ a ∈ tr, a.toBank = x ∧ x.call.body = a.payment.body ∧
        a.payment.transaction_id = a.latest ∧ a.checkout.checkout_jwt = a.latest ∧
        c.merchants.lookup a.latest.checkout.merchant = some a.latest.signer ∧
        (a.openPayment = none → a.openCheckout = none ∧ signedP a.payment ∧
          signedC a.checkout ∧ ∀ k, a.payment.cnf = some k → a.agent = k) ∧
        (∀ o, a.openPayment = some o → ∃ oc, a.openCheckout = some oc ∧ o.reference = oc ∧
          signedOP o ∧ signedOC oc ∧ a.agent = o.cnf ∧ a.checkout.signer = oc.cnf ∧
          x.t < o.exp ∧ x.t < oc.exp ∧
          (∀ k ∈ o.constraints, k.onPayment a.payment = true) ∧
          (∀ k ∈ oc.constraints, k.onCheckout a.latest.checkout = true) ∧
          (c.join = true → ∀ k ∈ o.constraints,
            k.onPayment (a.payment.withCart a.latest.checkout) = true)) := by
  intro x hx hown
  obtain ⟨a, ha, hpre, rfl, hv⟩ := c.allowed_from st tr x hx
  obtain ⟨hs, -, -, hlt, -, hdel, -, -⟩ := hv
  have hU : c.userOf a.payment.payment_instrument = some U := hown
  simp only [Config.pre, Config.merchantOk, Config.cpOk, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hjwt⟩, hhash⟩, -⟩, -⟩, hmode⟩, hcp⟩, htx⟩, hjoin⟩ := hpre
  refine ⟨a, ha, rfl, rfl, by rw [htx, hhash, hjwt], hjwt, hm, ?_, ?_⟩
  · intro hn
    simp only [Attempt.toBank, Attempt.cap, Attempt.actor, hn] at hs hdel
    rw [hn] at hcp
    have hoc : a.openCheckout = none := by simpa using hcp
    rw [hoc] at hmode
    simp only [Bool.and_eq_true, beq_iff_eq, Option.all_eq_true] at hmode
    obtain ⟨hcs, hcnf⟩ := hmode
    have hpU : a.payment.signer = U := Option.some.inj (hs.symm.trans hown)
    have hcU : a.checkout.signer = U := Option.some.inj (hcs.symm.trans hU)
    refine ⟨hoc, hP a ha hpU, hC a ha hcU, ?_⟩
    intro k hk
    simp only [hk, Option.isSome_some, if_true, Option.getD_some] at hdel
    exact hdel.symm
  · intro o ho
    simp only [Attempt.toBank, Attempt.cap, Attempt.actor, ho] at hs hdel hlt
    rw [ho] at hcp
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcp
    obtain ⟨⟨⟨-, hsig⟩, href⟩, hcons⟩ := hcp
    cases hoc : a.openCheckout with
    | none => rw [hoc] at href; cases href
    | some oc =>
      rw [hoc] at hmode href
      have href' : o.reference = oc := Option.some.inj href
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hmode
      obtain ⟨⟨⟨⟨⟨⟨hocs, -⟩, hcsig⟩, -⟩, hocexp⟩, -⟩, hccons⟩ := hmode
      have hoU : o.signer = U := Option.some.inj (hs.symm.trans hown)
      have hocU : oc.signer = U := Option.some.inj (hocs.symm.trans hU)
      refine ⟨oc, rfl, href', hOP a ha o ho hoU, hOC a ha oc hoc hocU,
        hsig.symm.trans hdel.symm, hcsig, Int.lt_of_lt_of_le hlt (Int.min_le_left _ _),
        hocexp, hcons, hccons, ?_⟩
      intro hj k hk
      obtain ⟨hpay, hamt⟩ := hjoin.resolve_left (by simp [hj])
      have : a.payment.withCart a.latest.checkout = a.payment := by
        simp only [PaymentMandate.withCart, ← hpay, ← hamt]
      rw [this]; exact hcons k hk

/-- **Each used once.** Over attempts whose times do not go backwards, no
    capability (a closed Payment Mandate, or an open one with the agent's closed
    one, as translated: pin, instrument, checkout id) is paid twice. -/
theorem paid_once (c : Config) (st : Used) (tr : List Attempt)
    (hc : tr.Pairwise (fun a b => a.t ≤ b.t)) : ((c.allowed st tr).map (·.cap)).Nodup := by
  apply c.mpp.allowed_once
  unfold Chronological
  rw [List.pairwise_map]
  exact hc.sublist List.filter_sublist

/-- **No revocation, only expiry.** AP2 has no way to revoke a mandate. If the
    user signs nothing dated from `d` on (every capability signed by `U` in the
    trace has `nbf < d`: for an open mandate, its `iat`), nothing is paid on the
    user's instrument from `d + maxLife` on. With open mandates, `maxLife` has to
    cover their lifetime, so the bound is as long as the longest open mandate
    the MPP accepts. -/
theorem stop_signing_bound (c : Config) (U : String) {d : Time} (tr : List Attempt) (st : Used)
    (hstop : ∀ a ∈ tr, a.cap.signer = U → a.cap.nbf < d) :
    ∀ x ∈ c.allowed st tr, c.mpp.owner x.call.resource = some U → x.t < d + c.maxLife :=
  c.mpp.revoked_bound U (fun k => k.nbf < d) (fun _ h => h) _ st (by
    intro x hx hs _
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hstop a (List.mem_filter.mp ha).1 hs)

/-! ## The agent-side rule: one outstanding presentation per open mandate

"Shopping Agents MUST NOT present any subsequent open Payment or Checkout
Mandates without receiving a rejection receipt from the previous one. This is to
prevent an Agent approving multiple different Checkouts using the same open
Mandate." No verifier enforces it: each sees one presentation, and none tracks
an open mandate's uses (`AP2UseCase.lean`, section 5, has two checkouts under
one open mandate both paid). The spec puts it on the agent's key: it is "used to
prevent double spend by preventing the release of overlapping closed Mandates.
One way to implement this is through tool calling, where deterministic code
verifies the closed Mandate being created before being signed." That
deterministic signer is modelled here. On a Success receipt the open mandate is
spent ("The agent reduces the scope of the open mandate based on the receipt,
often preventing future presentations entirely"); recurrence is not modelled. -/

/-- A receipt's `status` (`types/receipt_status.json`). -/
inductive ReceiptStatus | Success | Error
deriving Repr, DecidableEq

/-- What the agent's signer sees: a request to sign and release a closed
    mandate `closed` under open mandate `open_`, or a receipt for one. Mandates by
    their hashes. -/
inductive SignerEvent
  | present (open_ closed : String)
  | receipt (closed : String) (status : ReceiptStatus)
deriving Repr, DecidableEq

/-- The signer's state: the presentations awaiting a receipt, and the open
    mandates spent. -/
structure SignerState where
  outstanding : List (String × String) := []
  spent       : List String := []
deriving Repr, DecidableEq

/-- One event: sign only if the open mandate has no outstanding presentation
    and is not spent; an Error receipt (a rejection) frees it, a Success receipt
    spends it. -/
def SignerState.step (s : SignerState) : SignerEvent → Bool × SignerState
  | .present o k =>
    if s.outstanding.any (fun p => decide (p.1 = o)) || s.spent.contains o then (false, s)
    else (true, { s with outstanding := (o, k) :: s.outstanding })
  | .receipt k .Error => (true, { s with outstanding := s.outstanding.filter (·.2 != k) })
  | .receipt k .Success =>
    match s.outstanding.find? (·.2 == k) with
    | some (o, _) => (true, { outstanding := s.outstanding.filter (·.2 != k), spent := o :: s.spent })
    | none => (true, s)

/-- The state after a run. -/
def SignerState.run : SignerState → List SignerEvent → SignerState
  | s, [] => s
  | s, e :: es => (s.step e).2.run es

/-- The presentations the signer releases, in order. -/
def SignerState.released : SignerState → List SignerEvent → List (String × String)
  | _, [] => []
  | s, e :: es =>
    match e, (s.step e).1 with
    | .present o k, true => (o, k) :: (s.step e).2.released es
    | _, _ => (s.step e).2.released es

theorem SignerState.step_nodup (s : SignerState) (e : SignerEvent)
    (h : (s.outstanding.map (·.1)).Nodup) : ((s.step e).2.outstanding.map (·.1)).Nodup := by
  cases e with
  | present o k =>
    by_cases hc : (s.outstanding.any (fun p => decide (p.1 = o)) || s.spent.contains o) = true
    · simp only [SignerState.step, hc, if_true]; exact h
    · simp only [SignerState.step, hc, Bool.false_eq_true, if_false]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, decide_eq_true_eq] at hc
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun p hp he => hc.1 p hp he, h⟩
  | receipt k st =>
    cases st with
    | Error => exact (List.filter_sublist.map _).nodup h
    | Success =>
      simp only [SignerState.step]
      split
      · exact (List.filter_sublist.map _).nodup h
      · exact h

/-- **At most one outstanding presentation per open mandate**, after any run
    from a state where that held (the empty state, say). -/
theorem signer_at_most_one (s : SignerState) (es : List SignerEvent)
    (h : (s.outstanding.map (·.1)).Nodup) : ((s.run es).outstanding.map (·.1)).Nodup := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (s.step_nodup e h)

/-- A presentation under an open mandate that already has one outstanding is
    refused. -/
theorem signer_refuses_second (s : SignerState) (o k : String)
    (h : ∃ p ∈ s.outstanding, p.1 = o) : (s.step (.present o k)).1 = false := by
  obtain ⟨p, hp, rfl⟩ := h
  have : s.outstanding.any (fun q => decide (q.1 = p.1)) = true :=
    List.any_eq_true.mpr ⟨p, hp, decide_eq_true rfl⟩
  show (if (s.outstanding.any (fun q => decide (q.1 = p.1)) || s.spent.contains p.1) = true then (false, s)
    else (true, { s with outstanding := (p.1, k) :: s.outstanding })).1 = false
  rw [this, Bool.true_or, if_pos rfl]

/-! ## Receipts, and the check after the fact

"Once the Merchant has accepted or rejected the Checkout Mandate, it MUST return
a Checkout Receipt"; "Once the Merchant Payment Processor has accepted or
rejected the Payment Mandate, a signed Payment Receipt MUST be returned". Each
receipt's `reference` is "The hash of the closed Mandate that this receipt is
binding to": the Checkout Receipt's the closed Checkout Mandate, the Payment
Receipt's the closed Payment Mandate. A Payment Receipt carries no payee and no
amount: `status`, `iss`, `iat`, `reference`, `payment_id`, and on Success
`psp_confirmation_id` and `network_confirmation_id`. So the processor's figure
is the payee and amount of the Payment Mandate it binds to: our reading of a
Success receipt as the MPP's statement that it paid that mandate. A Checkout
Receipt has `order_id` and no figure either; the merchant's figure is its
checkout.

The check after the fact (the OpenID AIIM agentic-commerce use case, case 7):
"Where only the merchant's figure for the charge exists, the result afterwards
is 'not established'". We also check a stricter reading of case 7 (ours, not
the use case's text), under which "within the mandate" needs "the payment
provider's receipt, naming who was paid and in which role". The outcomes are
the use case's: within the mandate, outside it, not established. -/

/-- `checkout_receipt.json`. -/
structure CheckoutReceipt where
  status    : ReceiptStatus
  iss       : String
  iat       : Time
  reference : CheckoutMandate
  order_id  : Option String := none
  error     : Option String := none
deriving Repr, DecidableEq

/-- `payment_receipt.json`. -/
structure PaymentReceipt where
  status                  : ReceiptStatus
  iss                     : String
  iat                     : Time
  reference               : PaymentMandate
  payment_id              : String
  psp_confirmation_id     : Option String := none
  network_confirmation_id : Option String := none
  error                   : Option String := none
deriving Repr, DecidableEq

/-- What is brought to the check: the purchase's closed mandates, the user's
    open Payment Mandate (autonomous), and the receipts held. -/
structure Record where
  checkout        : CheckoutMandate
  payment         : PaymentMandate
  openPayment     : Option OpenPaymentMandate := none
  checkoutReceipt : Option CheckoutReceipt := none
  paymentReceipt  : Option PaymentReceipt := none
deriving Repr

/-- Who checks, and against what: the user's key, the merchant's, the keys of
    payment processors (parties that move money), and whether "within" needs
    the payee's role (the stricter reading of case 7). -/
structure Audit where
  user        : String
  merchantKey : String
  processors  : List String
  needRole    : Bool := false

inductive Outcome
  | within
  | outside
  | notEstablished (missing : List String)
deriving Repr, DecidableEq

/-- The user's mandate covers Payment Mandate `pm`: direct, `pm` has the payee,
    amount and instrument of the closed Payment Mandate the user signed;
    autonomous, the user signed the open one and every constraint holds of
    `pm`. -/
def Record.covers (r : Record) (u : String) (pm : PaymentMandate) : Bool :=
  match r.openPayment with
  | none => r.payment.signer == u && pm.payee == r.payment.payee &&
      pm.payment_amount == r.payment.payment_amount &&
      pm.payment_instrument == r.payment.payment_instrument
  | some o => o.signer == u && o.constraints.all (·.onPayment pm)

/-- The processor's receipt counts: Success, from a payment processor that is
    not the merchant (a merchant playing the MPP role signs its own figure),
    for this checkout. -/
def Audit.counts (au : Audit) (r : Record) (pr : PaymentReceipt) : Bool :=
  pr.status == .Success && au.processors.contains pr.iss && pr.iss != au.merchantKey &&
  pr.reference.transaction_id == r.checkout.checkout_hash

/-- **The check after the fact.** Without a counting processor's receipt: not
    established, whatever the merchant's receipt says. With one: outside if the
    Payment Mandate it binds to is not covered by the user's mandate; else
    within, unless the role is required, which AP2 does not record. -/
def afterwards (au : Audit) (r : Record) : Outcome :=
  match r.paymentReceipt with
  | none => .notEstablished ["the payment processor's receipt"]
  | some pr =>
    if au.counts r pr then
      if !r.covers au.user pr.reference then .outside
      else if au.needRole then .notEstablished ["the payee's role"]
      else .within
    else .notEstablished ["the payment processor's receipt for this checkout"]

/-- **The merchant's figure alone is not enough.** -/
theorem merchant_only_not_established (au : Audit) (r : Record) (h : r.paymentReceipt = none) :
    ∃ m, afterwards au r = .notEstablished m := by
  simp [afterwards, h]

/-- **Within needs the processor's receipt**: Success, from a processor other
    than the merchant, for this checkout, binding to a Payment Mandate the
    user's mandate covers. -/
theorem within_needs_processor (au : Audit) (r : Record) (h : afterwards au r = .within) :
    ∃ pr, r.paymentReceipt = some pr ∧ pr.status = .Success ∧ pr.iss ∈ au.processors ∧
      pr.iss ≠ au.merchantKey ∧ pr.reference.transaction_id = r.checkout.checkout_hash ∧
      r.covers au.user pr.reference = true := by
  unfold afterwards at h
  split at h
  · cases h
  · rename_i pr hpr
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i hcov
        split at h
        · cases h
        · simp only [Audit.counts, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
            bne_iff_ne, ne_eq] at hc
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hcov
          exact ⟨pr, hpr, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, by simpa using hcov⟩
    · cases h

/-- **AP2 cannot reach "within" under the stricter reading of case 7**: with
    the payee's role required, the result is never "within", since neither
    receipt nor mandate names a role. True by construction: `afterwards` has no
    role to find, so this records what AP2's objects lack rather than a property
    of a check. -/
theorem role_required_never_within (au : Audit) (r : Record) (h : au.needRole = true) :
    afterwards au r ≠ .within := by
  unfold afterwards
  split
  · simp
  · split
    · split
      · simp
      · simp [h]
    · simp

/-!
## How AP2 maps to the model and to AMEP

| AP2 v0.2 | here | AMEP / the model |
|---|---|---|
| closed Checkout + Payment Mandate, user-signed (direct) | `Attempt.cap`, exact pin | a one-time `Capability` from the principal, read as AMEP's `ApprovalBinding` (§5.10, `Capability.lean`) |
| open Checkout + Payment Mandate, user-signed, `cnf` | the user's authority with caveats | a mandate (`Claims`) with caveats (X7): `memberOf`, `amountRange`, `lineItems`; narrowing by conjunction |
| agent-signed closed mandate (KB-JWT, `sd_hash`) | exercised by the `cnf` key | the delegate's act under the grant; holder binding (`Verifier.holder_bound`) |
| `checkout_jwt` (merchant-signed) | the merchant's warranted cart | a fact signed by its source (`Signed`, X5) |
| `transaction_id` = `checkout_hash` | binding to the exact cart; the nonce | the pin plus single use |
| Merchant, Credential Provider, MPP | `merchantOk`, `cpOk`, the bank | the token verifier of `Verifier.lean` |
| rejection receipt before a second presentation | `SignerState` | the agent's own discipline; no verifier enforces it |
| Checkout Receipt (merchant), Payment Receipt (MPP) | `afterwards` | receipts, and X17: the performer's record |

**What AP2 leaves out that the model has.**
* *Revocation.* None beyond `exp`; `Mandate Management` is a SHOULD on the
  agent, and managing delegated mandates on external Trusted Surfaces "is
  outside the scope". The model's bound, `d + L` once the issuer revokes or
  stops at `d` (`Verifier.revoked_bound`, `Issuance.revoked_at_issuance`),
  holds here only as `stop_signing_bound`, with `L` the open mandates' lifetime.
* *Delegation chains.* "Agent-to-Agent Delegation ... is outside the scope of
  the current specification": one hop, user to shopping agent. No depth, no
  narrowing check between agents (`Claims.Narrows`), no X15 signer rule.
* *Standing.* AP2 trusts the user's key through a User Credential or a trust
  list of Agent Providers; nothing ties the signer to the party a caveat names
  (`Capability.Standing`). The model ties it to the instrument's owner.
* *Single use at the verifier.* AP2 binds a closed mandate to one checkout but
  states no consumption record, and the open-mandate double-spend rule is on the
  agent. The model's MPP records the checkout ids it has paid.
* *The role of the payee* (case 7): neither receipt nor mandate names one.
-/

end AgentActivity.AP2
