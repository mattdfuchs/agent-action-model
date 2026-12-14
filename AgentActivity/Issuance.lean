import AgentActivity.Verifier

set_option linter.unusedSimpArgs false

/-!
# Issuance at the principal: H's policy

**In brief.** H's policy, one example. H's decision is a function, `issue :
Issuer → IssuerState → Request → Option Capability`. A `Request` carries the
requester, the exact act and pin, the chain below m-1 down to the requester, the
confirmations of its elements, and a nonce they are bound to. H issues only if
m-1 is unrevoked, the chain is linked from m-1 (X15), the leaf's delegate is the
requester, the leaf permits the act (a grant covers it, H has standing under its
caveats, the window ends within its expiry; no depth condition), and each
element is dependable or confirmed by its signer. The capability always hangs
from m-1, goes to the requester, lasts at most `maxLife`, and records the chain
checked (`Capability.checked`) for the auditor. The bank sees no chain: A's
delegation never reaches a third organization, and only H enforces the leaf. A
is an untrusted relay (`Relay`, `round`): it may drop, alter or substitute
requests and answers, but not sign as H; B checks the answer matches its ask
(`Request.Matches`) and calls with its own body. The theorems, over the
verifier: `traced_authority` (every allowed transfer was issued by H for a
request whose chain is linked from m-1 to the caller, whose leaf permits the act
and whose pin the body meets), `honest_gets_asked` (whatever the relay does,
honest B's transfer carries B's body under a capability H issued for B's act and
pin), `issue_none_of_revoked` and `revoked_at_issuance` (once H revokes m-1 at
`d`, `issue` returns nothing from `d` on, so nothing is allowed from `d +
maxLife` on, whether or not A revokes d-1 and whatever A does as relay),
`relay_cannot_escalate` (every allowed transfer is exactly what an honest relay
would have produced from a request H grants). Authenticating the requester and
recording request nonces are recommendations for H, not protocol. Delegated
issuing (C) would be another policy with its own theorems; not built.

H is the decision point; the bank is a token verifier (`Verifier.lean`). This
file is one policy for H: how H decides to issue a capability. The protocol's
theorems (`Verifier.lean`) hold for any policy; the theorems here are about
this one.

**The split.**
* *The protocol* is what the capability carries and what the bank checks:
  signed by the key of the account's owner (H's, for H's account), the body
  meets the pin, inside a short window, presented by its delegate, for
  exactly its act, nonce unused (pruned at expiry). Its theorems
  (`Verifier.only_issued`, `allowed_once`, `holder_bound`, `relay_refused`,
  `revoked_bound`, `used_bounded`) take only the premise that capabilities
  signed by H and used on H's accounts are ones H issued, for an arbitrary
  `issued`.
* *H's policy* is `issue` below. Its theorems (`traced_authority`,
  `issue_none_of_revoked`, `revoked_at_issuance`, `relay_cannot_escalate`,
  `honest_gets_asked`) instantiate `issued` with what `issue` produces.

**Where the chain is checked: at H.** B asks H for a capability; the request
carries the exact act (action, resource, pin), the chain from m-1 down to B
(A's d-1, naming B), and the confirmations of the elements below m-1 (A's of
d-1). H (`issue`) signs only if m-1 is not revoked, the chain is linked from
m-1 with the X15 signer rule, its leaf's delegate is the requester, the leaf
permits the act (a grant covers it, H has standing under the leaf's caveats,
the window is within the leaf's expiry; no depth condition: a capability
travels with the grant it hangs from and does not count against depth), and
every element below m-1 is dependable (before its deadline) or confirmed by
its signer now. The capability always hangs from m-1 and goes to the
requester, with `nbf` now, `exp` at most `now + maxLife`, depth 0, a fresh
nonce, the requested pin, and the record of the chain H checked
(`Capability.checked`), for the auditor's join.

**The bank sees no chain, no mandate, no caveat.** It holds its account
mapping, each account with its owner's key (`bank:acct-h` with H's), and
checks the token. A's delegation and
confirmations go only to H, whose mandate it is, never to the bank, possibly a
third organization. So the bank cannot enforce a d-1 narrower than m-1, or
indeed m-1 itself: H alone enforces the leaf, by what it signs. The
chain-checking PEP of `Capability.lean` is kept as the alternative in which the
resource checks the chain too.

**A is an untrusted relay.** B's request goes B → A → H, H's answer H → A → B
(`Relay`, `round`). A subverted relay may drop, alter or substitute requests and
answers, and send requests of its own; it cannot sign as H. B checks that what
comes back is what it asked for (`Request.Matches`: delegate B, the act, the
pin) before using it, and calls the bank with its own intended body. A relay
that copies B's capability on the way back cannot spend it: the bank checks
that the caller is the capability's delegate (holder binding,
`Verifier.relay_refused`).

**Recommendations for H, not protocol.** The requester's name in a request is
not authenticated, and H keeps no record of request nonces. H should do both
(so that H issues only on requests their requester made, and once per
request), but neither is needed for any theorem here: a capability issued on
someone else's say-so still goes only to the named requester, and only the
requester can present it. The bank sees neither.

**The theorems on H's policy**, over any trace the bank receives and any
relay, with the protocol's signature premise instantiated for H, the signer
of m-1 (`h.root.signer`): every capability in the trace signed by H and used
on an account the bank maps to H is one `issue` produced. They speak of the
calls on accounts the bank maps to H's key, which ties the bank's mapping to
the issuer: a bank mapping the account to another key is not H's to answer
for.
* `traced_authority`: every transfer the bank allows on H's account was
  issued by H for a request whose chain is linked from m-1 to the caller,
  whose leaf permits the act, whose elements below m-1 were confirmed, and
  whose pin the body meets, and the capability records that chain. Delegation tracing is proved, not
  assumed, though the bank checks no chain.
* `honest_gets_asked`: if honest B uses what the relay returned, the transfer's
  body is the one B intended, and, if B asked for an account of H's and the
  bank finds the call valid, H issued the capability for a request with B as
  requester, B's act and B's pin.
* `issue_none_of_revoked`, `revoked_at_issuance`: once H revokes m-1 at `d`,
  `issue` returns nothing at or after `d`, so (by the protocol's
  `revoked_bound`) every allowed transfer on H's account is before
  `d + maxLife`: whether or not A revokes d-1, and whatever A does as a relay.
* `relay_cannot_escalate`: every allowed transfer on H's account is exactly
  what an honest relay would have produced, forwarding unchanged a request H
  grants: the same capability, caller, act, body and time. A subverted relay only drops or
  redirects within what H signs.

Safety only: nothing about progress (H answering, a relay delivering). Clocks
are shared.

**Other policies.** Delegated issuing, H handing issuing to C (possibly code),
would be another policy with its own theorems (C must learn of H's revocation;
the bound becomes `d + (C's lag) + maxLife`); not built.
-/

namespace AgentActivity.Issuance

open AgentActivity.Capability
open AgentActivity.Protocol

/-! # H's policy: one example

Everything from here on is about `issue`, one issuing policy for H. The
theorems hold for this policy; another policy has its own. -/

/-! ## H, the request, and the decision -/

/-- H's configuration: the mandate it issued (m-1 as a link: id, signer H,
    delegate A, claims, deadline), the window it gives a capability (also the
    longest confirmation lifetime it accepts), and when it revoked m-1, if it
    has. A revocation at `d` is known to H from `d` on: H's own revocation needs
    no propagation to reach H. -/
structure Issuer where
  root      : Link
  maxLife   : Time
  revokedAt : Option Time := none

/-- H's state when it decides: the time, and a nonce it has not used. Freshness
    is H's bookkeeping; the theorems don't rely on it (the bank consumes nonces,
    so a nonce reused within `maxLife` only costs service; after the earlier
    capability has expired the bank has dropped it). -/
structure IssuerState where
  now   : Time
  fresh : String

/-- A request for a capability, as H receives it: who asks (unauthenticated:
    H issues to whoever is named, and only they can present it, by holder
    binding at the bank), the exact act and pin, the chain below m-1 from its
    first element down to the requester, the confirmations of the chain's
    elements, and the requester's nonce for this request, to which the
    confirmations are bound. H keeps no record of request nonces.

    Authenticating the requester and recording request nonces are
    recommendations for H, not protocol: neither is needed for the theorems
    below, and the bank sees neither. -/
structure Request where
  requester : String
  action    : String
  resource  : Path
  pin       : Pin
  chain     : List Link := []
  confs     : List Confirmation := []
  nonce     : String
deriving Repr

/-- m-1 is unrevoked at `t`, as H knows. -/
def Issuer.unrevokedAt (h : Issuer) (t : Time) : Bool :=
  match h.revokedAt with
  | none => true
  | some d => decide (t < d)

/-- The capability H would sign for `r` at `s`: from H, to the requester, under
    m-1, for the requested act and pin, from now for at most `maxLife` and not
    past the leaf's expiry, depth 0, H's fresh nonce, and the record of the
    chain checked (m-1's id, then each element's). -/
def Issuer.draft (h : Issuer) (s : IssuerState) (r : Request) : Capability :=
  { signer := h.root.signer, delegate := r.requester, parent := h.root.id,
    action := r.action, resource := r.resource, pin := r.pin,
    nbf := s.now, exp := min (s.now + h.maxLife) (leaf h.root r.chain).claims.exp,
    depth := 0, nonce := s.fresh, checked := h.root.id :: r.chain.map (·.id) }

/-- The leaf's claims permit capability `c`: one of its grants covers the act,
    its ceiling admits a financial effect, the capability ends within its
    expiry, and `c`'s signer has standing under its caveats (the party every
    governing caveat names). The capability is checked against the leaf's
    grants and caveats, not its depth: a capability does not count against
    depth, since it travels with the grant it hangs from (the leaf's holder's
    means of exercising it once, not a further delegation), so a leaf of depth
    0 (B, who may not delegate) can still ask. -/
def Permits (g : Claims) (c : Capability) : Prop :=
  (∃ pg ∈ g.grants, c.action ∈ pg.actions ∧ ∃ p ∈ pg.resources, p.isPrefixOf c.resource = true) ∧
  EffectClass.financial.Within g.ceiling ∧ c.exp ≤ g.exp ∧ Standing g c

instance (g : Claims) (c : Capability) : Decidable (Permits g c) := by
  unfold Permits; exact inferInstance

/-- H's checks on request `r` at `s`: m-1 unrevoked; the chain linked from m-1
    (each element narrowing the one before, signed by its delegate or by H);
    the leaf's delegate is the requester; the leaf permits the capability; each
    element below m-1 is dependable or confirmed by its signer now, for this
    request; and the window is not empty. -/
def Issuer.Grants (h : Issuer) (s : IssuerState) (r : Request) : Prop :=
  h.unrevokedAt s.now = true ∧
  linked h.root.signer h.root r.chain = true ∧
  (leaf h.root r.chain).delegate = r.requester ∧
  Permits (leaf h.root r.chain).claims (h.draft s r) ∧
  (∀ l ∈ r.chain, l.Confirmed h.maxLife r.confs r.nonce s.now) ∧
  s.now < (h.draft s r).exp

instance (h : Issuer) (s : IssuerState) (r : Request) : Decidable (h.Grants s r) := by
  unfold Issuer.Grants; exact inferInstance

/-- **H's decision.** The capability, if H grants the request; nothing otherwise. -/
def issue (h : Issuer) (s : IssuerState) (r : Request) : Option Capability :=
  if h.Grants s r then some (h.draft s r) else none

/-- Signed by H: produced by `issue` for some state and some request. -/
def Issued (h : Issuer) (c : Capability) : Prop := ∃ s r, issue h s r = some c

theorem issue_spec {h : Issuer} {s : IssuerState} {r : Request} {c : Capability}
    (he : issue h s r = some c) : h.Grants s r ∧ c = h.draft s r := by
  unfold issue at he
  split at he
  · exact ⟨‹_›, (Option.some.inj he).symm⟩
  · cases he

/-- **Revocation cascades at issuance.** Once H has revoked m-1 at `d`, it
    issues nothing at or after `d`, whatever the request (A's d-1 unrevoked or
    not). -/
theorem issue_none_of_revoked {h : Issuer} {d : Time} (hd : h.revokedAt = some d)
    {s : IssuerState} (hs : d ≤ s.now) (r : Request) : issue h s r = none := by
  unfold issue
  rw [if_neg]
  intro ⟨hu, _⟩
  simp only [Issuer.unrevokedAt, hd, decide_eq_true_eq] at hu
  unfold Time at *; omega

/-! ## Traced authority -/

/-- **Traced authority.** Let every capability in the trace signed by H and
    used on an account the bank maps to H be one `issue` produced. Then, over
    any trace (any relay, any subverted A and B), every allowed call on an
    account the bank maps to H presented a capability H issued for a request
    whose chain is linked from m-1 to the caller, whose leaf permits the
    capability, whose elements below m-1 were each dependable or confirmed
    when H decided, with the caller as requester, the call's act, and a pin
    the body meets; the capability records that chain. (No capability is
    used twice: that is the protocol's `Verifier.allowed_once`.) -/
theorem traced_authority (h : Issuer) (v : Verifier) (tr : List BankAttempt) (st : Used)
    (hsig : ∀ x ∈ tr, x.cap.signer = h.root.signer →
      v.owner x.call.resource = some h.root.signer → Issued h x.cap) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some h.root.signer →
      ∃ s r, issue h s r = some x.cap ∧
        linked h.root.signer h.root r.chain = true ∧
        (leaf h.root r.chain).delegate = x.call.actor ∧
        Permits (leaf h.root r.chain).claims x.cap ∧
        (∀ l ∈ r.chain, l.Confirmed h.maxLife r.confs r.nonce s.now) ∧
        r.requester = x.call.actor ∧ r.action = x.call.action ∧
        r.resource = x.call.resource ∧ r.pin.Meets x.call.body ∧
        x.cap.checked = h.root.id :: r.chain.map (·.id) := by
  intro x hx hown
  obtain ⟨⟨s, r, he⟩, -, hca, hcr, hpin, hd⟩ :=
    v.only_issued h.root.signer (Issued h) tr st hsig x hx hown
  obtain ⟨⟨-, hl, hdel, hperm, hconf, -⟩, hc⟩ := issue_spec he
  rw [hc] at hd hca hcr hpin
  rw [← hc] at hperm
  exact ⟨s, r, he, hl, hdel.trans hd, hperm, hconf, hd, hca, hcr, hpin, by rw [hc]; rfl⟩

/-! ## The relay and honest B -/

/-- B's check on what came back: it is B's (delegate the requester), for the
    act and the pin B asked for. B does not check the signer: the bank does. -/
def Request.Matches (r : Request) (c : Capability) : Bool :=
  decide (c.delegate = r.requester ∧ c.action = r.action ∧ c.resource = r.resource ∧
    c.pin = r.pin)

/-- The requester's call to the bank, with its intended body. -/
def Request.call (r : Request) (body : Transfer) : BankCall :=
  { actor := r.requester, action := r.action, resource := r.resource, body }

/-- What honest B does with an answer: if it is a capability matching the
    request, B calls the bank with its intended `body` at `t`; otherwise B does
    nothing. -/
def useAnswer (r : Request) (body : Transfer) (t : Time) : Option Capability → Option BankAttempt
  | some c => if r.Matches c then some ⟨r.call body, c, t⟩ else none
  | none => none

/-- A relay between B and H: what it forwards to H for a request (nothing,
    the request, or another), and what it hands back for H's answer (nothing,
    the answer, or another capability, e.g. one from an earlier round or one
    signed by itself). A subverted relay is any such pair; its own requests to
    H, and its own calls to the bank (with copies of what it relayed), are in
    the traces the theorems quantify over. It cannot sign as H: the premise
    that every capability signed by H was produced by `issue`. -/
structure Relay where
  forward : Request → Option Request
  answer  : Option Capability → Option Capability

/-- The honest relay forwards and returns unchanged. -/
def Relay.honest : Relay := { forward := some, answer := id }

/-- One round: B sends `r` through the relay, H decides at `s` on whatever
    arrives, the relay hands something back, and B uses it, or not, for `body`
    at `t`. -/
def round (h : Issuer) (s : IssuerState) (relay : Relay) (r : Request) (body : Transfer)
    (t : Time) : Option BankAttempt :=
  useAnswer r body t (relay.answer ((relay.forward r).bind (issue h s)))

theorem useAnswer_spec {r : Request} {body : Transfer} {t : Time} {ans : Option Capability}
    {x : BankAttempt} (hu : useAnswer r body t ans = some x) :
    x.call = r.call body ∧ x.t = t ∧ ans = some x.cap ∧
    x.cap.delegate = r.requester ∧ x.cap.action = r.action ∧
    x.cap.resource = r.resource ∧ x.cap.pin = r.pin := by
  cases ans with
  | none => cases hu
  | some c =>
    simp only [useAnswer] at hu
    split at hu
    · rename_i hm
      cases hu
      simp only [Request.Matches, decide_eq_true_eq] at hm
      exact ⟨rfl, rfl, rfl, hm⟩
    · cases hu

/-- **B gets what it asked for.** Whatever the relay does (any `relay`), if
    honest B uses the answer, its call carries the body B intended, as B's own,
    for the act it asked; and if B asked for an account the bank maps to H and
    the bank finds the call valid, H issued the capability for a request
    naming B as requester, with B's act and B's pin (possibly not B's request
    itself: a relay may replay an earlier answer for the same ask). -/
theorem honest_gets_asked (h : Issuer) (v : Verifier) (s : IssuerState)
    (relay : Relay) {r : Request} {body : Transfer} {t : Time} {x : BankAttempt}
    (hu : round h s relay r body t = some x) :
    x.call = r.call body ∧ x.call.body = body ∧ x.cap.pin = r.pin ∧
    ((hsig : x.cap.signer = h.root.signer →
        v.owner x.call.resource = some h.root.signer → Issued h x.cap) →
     v.owner r.resource = some h.root.signer →
     v.Valid x.call x.cap x.t →
     ∃ s' r', issue h s' r' = some x.cap ∧ r'.requester = r.requester ∧
       r'.action = r.action ∧ r'.resource = r.resource ∧ r'.pin = r.pin) := by
  obtain ⟨hc, -, -, hdel, hact, hres, hpin⟩ := useAnswer_spec hu
  refine ⟨hc, by rw [hc]; rfl, hpin, ?_⟩
  intro hsig hown hv
  have hown' : v.owner x.call.resource = some h.root.signer := by rw [hc]; exact hown
  obtain ⟨s', r', he⟩ := hsig (Option.some.inj (hv.1.symm.trans hown')) hown'
  obtain ⟨-, hc'⟩ := issue_spec he
  rw [hc'] at hdel hact hres hpin
  exact ⟨s', r', he, hdel, hact, hres, hpin⟩

/-! ## Revocation at issuance -/

/-- Everything `issue` produced while m-1 was unrevoked is dated before the
    revocation. -/
theorem issued_before {h : Issuer} {d : Time} (hd : h.revokedAt = some d) :
    ∀ c, Issued h c → c.nbf < d := by
  intro c ⟨s, r, he⟩
  obtain ⟨⟨hu, -⟩, hc⟩ := issue_spec he
  simp only [Issuer.unrevokedAt, hd, decide_eq_true_eq] at hu
  rw [hc]; exact hu

/-- **The bound.** H revokes m-1 at `d`. Every allowed call on an account
    the bank maps to H is before `d + maxLife`, the bank's lifetime bound: with no premise on A (d-1 revoked
    or not) and none on the relay. The protocol's `Verifier.revoked_bound`,
    with `issue`'s refusal after revocation (`issued_before`). -/
theorem revoked_at_issuance (h : Issuer) (v : Verifier) {d : Time}
    (hd : h.revokedAt = some d) (tr : List BankAttempt) (st : Used)
    (hsig : ∀ x ∈ tr, x.cap.signer = h.root.signer →
      v.owner x.call.resource = some h.root.signer → Issued h x.cap) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some h.root.signer →
      x.t < d + v.maxLife :=
  v.revoked_bound h.root.signer (Issued h) (issued_before hd) tr st hsig

/-! ## The relay cannot escalate -/

/-- **The relay cannot escalate.** Every allowed call on an account the bank
    maps to H, over any trace, is exactly one an honest relay would have
    produced: there is a request, naming the caller, that H grants, which
    forwarded unchanged and answered unchanged gives honest B the same call
    (caller, act, body) with the same capability at the same time. So a
    subverted relay (and anyone else) adds no authority to what `issue`
    grants; it can only drop, or redirect within what H signs. -/
theorem relay_cannot_escalate (h : Issuer) (v : Verifier) (tr : List BankAttempt) (st : Used)
    (hsig : ∀ x ∈ tr, x.cap.signer = h.root.signer →
      v.owner x.call.resource = some h.root.signer → Issued h x.cap) :
    ∀ x ∈ v.allowed st tr, v.owner x.call.resource = some h.root.signer →
      ∃ s r, r.requester = x.call.actor ∧ h.Grants s r ∧
        r.call x.call.body = x.call ∧
        round h s Relay.honest r x.call.body x.t = some x := by
  intro x hx hown
  obtain ⟨⟨s, r, he⟩, -, hca, hcr, -, hd⟩ :=
    v.only_issued h.root.signer (Issued h) tr st hsig x hx hown
  obtain ⟨hg, hc⟩ := issue_spec he
  have hd' : r.requester = x.call.actor := by rw [← hd, hc]; rfl
  have hca' : r.action = x.call.action := by rw [← hca, hc]; rfl
  have hcr' : r.resource = x.call.resource := by rw [← hcr, hc]; rfl
  have hcall : r.call x.call.body = x.call := by
    simp only [Request.call, hd', hca', hcr']
  refine ⟨s, r, hd', hg, hcall, ?_⟩
  have hm : r.Matches x.cap = true := by
    rw [hc]; simp [Request.Matches, Issuer.draft]
  simp only [round, Relay.honest, Option.bind_some, he, id, useAnswer, hm, if_true, hcall]

end AgentActivity.Issuance
