# Agent action model: delegation continuity, worked in Lean

The HR lead H's agent A delegates the scheduling of one interview to agent
B. B chooses an interviewer from the requisition's panel, offers the candidate
slots, and books the meeting.

This builds on the delegation-continuity use case in AMEP
(`interop/w3c-agent-identity/delegation-continuity/USE-CASE.md` in
[stafordtituss/amep](https://github.com/stafordtituss/amep)). The aim is a model
that maps onto AMEP, with 19 proposed extensions (X1–X19), and ARIA, and that constrains the agents so they
cannot substitute anything outside the intent:
- the wrong candidate;
- an interviewer not on the panel;
- a slot outside the window, or one the interviewer is not free for;
- a message to anyone but the intended recipient, or carrying data they may not
  have.

It is a minimal example, not a hiring application.

This is an independent project. It is not the official AMEP repository, is
not endorsed by AMEP's author, and is not a work product of the W3C AI Agent
Identity Community Group, which has not adopted AMEP. The extensions (X1–X19) are proposals; they are
not part of AMEP. AMEP™ is a trademark of Staford Titus Selvaraj.

## Relation to the delegation-continuity use case

The scenario is the one in AMEP's `USE-CASE.md`: the HR lead H authorizes the
hiring agent A, A hands interview scheduling to the scheduling agent B, and B
writes to the company calendar T, for req-1042. The mandate is valid until
t=100 and the delegation until t=90. H's exclusion of executives (in the use
case, a deny on executive calendars) is treated here as H's instruction in the
prompt, not as authority: B reads each panel member's level to apply it, and the
record shows whether it did (`aria-amep.md` §5, step 5). This example extends the
use case: B chooses an interviewer from the panel,
offers the candidate slots through an emailer, and books the meeting; and the
candidate's and interviewer's personal data enter the picture.

The use case's five questions, and where each is answered here:

| Question | Here |
|---|---|
| 1. Whose authority is B exercising? | The chain m-1 → d-1, which names B as its `delegate` (`aria-amep.md` §5). Who may sign a delegation (X15) is modelled for the capability chain (`Capability.lean`: each element signed by the previous element's delegate or by the root principal), and H's issuing traces every allowed transfer back through that chain (`Issuance.lean`, `traced_authority`). The actor's own signature (X16) is written out. |
| 2. Which of H's constraints survived the hand-off? | `Claims.Narrows` and `Delegation parent` (`Intent.lean`): each grant within one of the parent's (actions and resources, AMEP 0.3 §5.3), flows, views, ceiling, expiry, depth. H's exclusion of executives is treated as an instruction in the prompt, not authority: whether it was passed on is what an intent on the chain (X18) and AMEP's `purpose` would make checkable, and whether B applied it is for the record to show (B reads the levels). Denies that are authority, as paths to a condition, are proposed as X10 (not modelled). |
| 3. Was A allowed to delegate at all? | Depth (`Narrows`: the child's depth is smaller; a one-time capability does not count against it). Who may sign is X15 (above). |
| 4. Did the effective scope grow along the chain? | `Narrows`, checked when the configuration is written: a widening delegation does not compile (`UseCase.lean`). `Doable.lean` adds the converse: a delegation can narrow correctly and still permit nothing, or permit the acts while leaving the delegate unable to read the facts they rely on. |
| 5. Had anything upstream been revoked when B acted? | Grants: `Revocation.lean`, after AMEP §5.12, checked against AMEP's revocation vectors, mechanically (`lake exe amep-vectors`) and by hand (`RevocationVectors.lean`) and in the scenario (`RevocationUseCase.lean`). At decision time: confirmations with lifetimes from each element's signer, and the bound that nothing is allowed from `d + maxLife` on once an issuer revokes at `d` (`Capability.lean`, `Verifier.lean`, `Issuance.lean`). Facts are still trusted until they expire; their revocation is not modelled. |

The use case's open questions:

| Open question | Here |
|---|---|
| 1. Binding a delegation to the delegate's DID | d-1 names its `delegate` (required by X15), and the invocation carries the actor's own signature (X16). The ARIA sub-agent credential points at d-1's claims (`aria-amep.md` §4.2). |
| 2. Status freshness: verification time or action time? | Facts are checked fresh at the time of each act (`At`). Revocation status must be fresh for each action, the effects included (AMEP rule 3): a status fetched at the call is stale for the booking that follows it, and since AMEP 0.3.8 a status from another party must be dated after the action by more than the two keys' skews (`RevocationUseCase.lean`). Since 0.3.9 a revocation or status counts only from a signer with standing over its target (`Revocation.lean`). At decision time, a confirmation whose lifetime the issuer promises covers the action instead (`Capability.lean`). |
| 4. Scope granularity below ARIA's three segments | Resources are full paths (X2) covering one interview, and reaching other people's records only through declared views (X9). |

The code is pinned to AMEP 0.3.9 (tag v0.3.9, 17d9a6a): the revocation verdict,
the vector loader, the after-the-fact verifier (`Evidence.lean`) and the signed
runs. The write-up `aria-amep.md` is a mapping onto AMEP 0.3.5 (@9c4f4a3) and
says where 0.3.9 differs for this use case. AMEP's specification labels sections
with conformance-suite revisions (v0.3.10 to v0.3.24), all inside release 0.3.9.
`aria-amep.md` gives the state of each extension (X1–X19).

## Two layers

- **The configuration is a type.** A delegation is a value of
  `Delegation parent` only if it narrows its parent, and a tool is `Usable` under
  a grant only if its contract fits. A delegation that widens the ceiling, adds a
  flow or widens a view, and a tool that can delete or that hands data back to
  the agent, do not compile.
- **Each act is a decidable goal.** At run time each of B's acts is checked
  against the signed facts it cites: from the right source, at exactly the right
  path, and fresh.

The correct run, and every substitution (each refused), are decided when the
library builds.

The type checks safety only: that a delegation permits nothing outside its
mandate. A delegation that permits nothing at all passes it too. So doability is
checked separately: there must be a run, in the world, whose every act passes
(`Doable.lean`).

## Layout

- `AgentActivity/`
  - `Val.lean`: the world as a JSON-like tree, and the encoding of nodes.
  - `Ontology.lean`: ids, the node types, `World`, the schema as data
    (`fields`, `typeAt`, `providerAt`, `coveredBy`).
  - `Signed.lean`: `Signed α` (a fact, as its warrantor signs it),
    `WellPlaced`, `World.resolve`, `Honest`.
  - `Intent.lean`: `Task` (H's request, not a wire object); AMEP `Claims` as a list of
    grants (AMEP 0.3 §5.3), with views and caveats (X7); `Narrows` and `Delegation`;
    `mandate` and `delegation`; the flows; `InterviewSpec`; the typed messages.
  - `Acts.lean`: roles as predicates (`Role.Holds`, `Bound`); tool contracts
    (`Contract`, `CallOk`, `Conforms`); one goal per act: `CanSetInterviewer`,
    `CanRead` (owned, or through views), `CanOffer`, `CanBook`, and the
    interviewer's `CanOpenResume`. The slot is checked against the grant's
    caveats (`SlotOk`); `slot_meets_task` shows that under any delegation from
    `mandate t` an accepted slot meets the task's window and length.
    The PEP checks the call B sends (`args`) rather than building it:
    `RefsOk` requires each argument to equal the fact the contract binds it to
    (X5), and `checked_call_is_built` shows an allowed booking is exactly the
    call the facts determine.
    After the booking, `Performed` checks T's call statement (AMEP §5.14):
    completed, from T, with exactly the arguments the PEP sent (X8).
  - `UseCase.lean`: parties, the flow, a concrete world, the correct run, and the
    substitutions.
  - `Doable.lean`: safe is not enough. A delegation that narrows the mandate and
    covers nothing (`dPaths`) is refused every act, in every world. The real d-1
    is `Doable` in the concrete world, with the correct run as the witness: every
    act passes, and every fact an act relies on is one B could read under d-1
    (`Run.Obtained`). d-1 without `ats.read` passes every act and fails the
    second half.
  - `Revocation.lean`: liveness of the chain, after AMEP 0.3.9 §5.12 (I6, I7):
    signed revocations and statuses, effect times as well as the call's, the
    propagation window, the clocks of different operators (an order resting on
    the default bound is held open within what the keys could still declare),
    status dating against the skews, the root grantor's standing (§5.12.4), and,
    new in 0.3.9, standing to revoke (§5.12.5: a revocation or status counts only
    from a key the target or the key set names, or one controlled by a grantor
    on the chain or by the root principal), standing required by the key set, a
    body's record signed by a group against its threshold (§12.5.2), and lookup
    records that never satisfy rule 3 (§5.12.6). Must-staple and revocation logs
    are not modelled. The chain itself is checked (`chainVerified`, §10.2 steps
    1–2: it leads to a root, and each node is signed by a known key with a role
    that may sign it), unresolved (I7) otherwise.
    The verdict follows the verifier's step order, with deferred findings
    (`findings`, `settle`). Two extensions, off in AMEP's verdict: a status counts
    only if signed by the service the node names (`statusService`), and a stale,
    an unfetched and a failed-fetch status are told apart (`statusReasons`).
    `pep_prevents`: if the PEP verified the chain, and the packet's only
    revocation evidence is the PEP's statuses, none revoked, each from a signer with standing and fresh for every
    action, the verdict is neither violated (I6) nor unresolved (I7). `honest_no_I6`: if every reported
    time is within its key's declared skew, each action is at most `L` after a
    revocation in true time, and the node's window exceeds `L + 2(ε_revoker +
    ε_actor)`, the verdict is neither violated nor unresolved on I6.
  - `RevocationVectors.lean`: 40 of AMEP's conformance vectors at 9c4f4a3
    (all 14 I6 vectors, and the I7, I2-on-the-same-clocks and positive ones that
    bear on liveness), hand-translated; each `#guard` checks the expected
    outcome. The 16 excluded, and why, are listed in the file.
  - `AmepJson.lean` and `lake exe amep-vectors <amep-checkout>`: the
    mechanical check. Decodes AMEP's vector files into the revocation model,
    runs the verdict on each vector `vectors/scope.tsv` puts in scope (96 at
    v0.3.9: the 40 above, five validity-window vectors, 25 new in 0.3.8 on the
    default bound's reach, status dating and the root grantor's standing, 21 new
    in 0.3.9 on standing to revoke, groups, standing required by the key set and
    lookup records, the unversioned standing vector now that `amep_version`
    is read, and four decided by the chain check: a forged mandate, no mandate,
    a mandate minted by a host key, a missing parent), compares it with the
    vector's own `expect`, and checks each hand translation against the decoded
    packet: 96 of 96 agree. An optional third argument names the key set, for
    suites that carry their own. Signatures are not
    verified (an object with a `proof` counts as signed); times may be numbers or
    RFC 3339. To get the vectors at the pin: `git -C <amep> archive v0.3.9 vectors
    | tar -x -C <dir>`.
  - `HiringRun.lean`: the hiring flow as a run. A machine whose events are
    m-1, d-1, revocations, B's invocations and the performers' executions; its
    PEP decides each invocation with the chain checks and the act's goal. Runs
    can have no PEP (a subverted B). `evidence` maps a trace to the AMEP packet it
    leaves (chain, invocations, effects, revocations; facts and the other
    extensions not yet), and the packet is decoded with `AmepJson` and judged by
    the revocation model: the correct run is preserved; d-1 revoked before the
    booking is refused by the PEP (preserved), and with no PEP is `violated`
    (I6); d-1 revoked between the call and T's execution is `violated` (I6) on one
    shared clock with every party honest. With per-key clocks: unresolved (I6)
    when the keys are different operators' and no window is declared, and
    preserved `within_window` with a window over `L + 2(ε + ε)`; the bound is
    tight (a window of exactly that is unresolved). `pep_latency_order`: with the
    PEP on and T executing within `L` of the call, in every run whose times do
    not run backwards, every forwarded call is no later than any revocation of
    its chain and every execution at most `L` after it. The packets were signed
    with the test-key derivation of AMEP's vectors and run through AMEP's Python
    and npm verifiers at 0.3.7, 0.3.8 and 0.3.9: the 0.3.9 verifiers agree with
    `expect` on all 118, and the 0.3.7 and 0.3.8 verifiers differ only on Acme's
    revocation of d-1, which they count and 0.3.9 sets aside (recorded per run
    as `model.expect_0.3.7_0.3.8`). Who may sign a delegation (strict X15 under X13: the key
    resolves to the parent's holder or the root principal) and who may act
    (X16) are in the PEP, and `pep_calls_ok` proves them of every forwarded call
    in every run. d-1 signed by H or A is allowed; by B, by Acme's issuing key
    (m-1's `issuer`) or by the folder's `issuer-1` (no controller) refused. AMEP
    0.3.9 agrees on B (`violated` I1) and admits the other two (§5.5 rule 1
    admits the root issuer, and skips keys with no controller); the case each
    way is set out in the file ("Should X15 admit the root mandate's issuer?"). With `Deployment.gate` the PEP records
    its decisions, bound to the call and chain (AMEP 0.3.9 §5.13.2), and a
    `not_executed` statement for each refused call; AMEP still judges the
    refused attempt's authority (`violated` I1 or I6 beside the deny). H has
    standing to revoke d-1 under 0.3.9 (a guard checks the revocation counts); a
    revocation signed by Acme's issuing key has none (Acme is m-1's `issuer` but
    signed nothing on the chain), so 0.3.9 sets it aside and the executed booking
    is preserved, while the run model's PEP still refuses it.
    **Core and profiles.** The PEP is `core ∧ profile`. The core is what no
    deployment may drop (narrowing to a mandate, the claims presented, no node
    revoked by a signer with standing, the act's goal, so every substitution,
    the actor as holder, and the loosest signer rule any profile may choose). A
    `Profile` is an organisation's choices on top: who may sign (root issuer,
    keys that resolve to nobody), whether the actor's key must resolve, whether
    any revocation is honoured, whether reads must name their records (X9), and
    the deployment's obligations (gate, independent observers, declared skews,
    the window rule; `Profile.admits`). A field can only add a check.
    `pep_calls_ok` and `pep_latency_order` hold for every profile;
    `forwarded_mono`: a stricter profile forwards a subset on every trace.
    `model` (the model's choices) and `amep039` (AMEP 0.3.9's) are not ordered;
    `profileDiff` lists every call on the scenario runs where they differ:
    reads through a view, d-1 signed by the root issuer or an unresolvable key,
    and a revocation without standing. The profile's name is written into the
    root mandate as `x-profile` (an extension member AMEP ignores), a proposal
    for how a verifier would learn which rules apply.
    **Refused substitutions.** Four calls B could make with the real signed
    facts (an interviewer not on the panel, another employee's calendar,
    another slot than the candidate chose, the interviewer of another
    interview), each refused by the core under every profile. With no PEP,
    AMEP sees the two that change the resource (`violated` I2, as the model's
    `scopeFindings` reads the packet) and not the two that change only an
    argument (`preserved`): AMEP has no member that ties an argument's value to
    the signed facts it should equal, so a swap that changes only an argument
    passes; the model refuses the call. With `Deployment.facts`
    the invocations carry the arguments and the facts as extension members
    (`x-call`, `x-facts`), which AMEP ignores.
  - `vectors/scope.tsv`: all 496 of AMEP's vectors at v0.3.9, sorted against
    the model with a reason each: 154 in scope, 165 partly (the verdict turns on
    a detail the model abstracts), 177 out. The 96 run are the revocation
    fragment; the other 58 in scope wait on an AMEP-shaped check for their
    fragment (attenuation next).
  - `vectors/scope-dc.tsv`: AMEP 0.3.9's 23 delegation-continuity vectors (the
    same files, apart from the README, as the draft test folder in the open PR
    w3c-cg/agent-identity#8), sorted the same way:
    7 in, 11 partly, 5 out. Run `lake exe amep-vectors <amep-checkout>
    vectors/scope-dc.tsv interop/w3c-agent-identity/delegation-continuity/keys.json`:
    7 of 7 agree. The other 16 turn on attenuation (I1), scope (I2), approval
    (I8) or independence (I10), which the loader does not read (`Evidence.lean`
    judges I1, I2 and I10 on whole packets, but is run only on `vectors/runs/`).
  - `Evidence.lean` and `lake exe amep-runs-check [vectors/runs]`: the model's
    after-the-fact verdict on whole AMEP packets (several calls, their effects,
    decisions and call statements), written from AMEP 0.3.9's evaluation
    procedure (§10.2 to §10.5) with the model's choices as settings (`Choices`:
    `amep039` and `model`). The revocation and validity findings are
    `Revocation.lean`'s. Under `amep039` it agrees with AMEP on 118 of 118 runs
    in `vectors/runs/` and on 375 of 375 calls; under `model`, 30 runs and 62
    calls differ (why that is not the 41 recorded disagreements: see
    `vectors/runs/README.md` and `AmepRunsCheck.lean`). It implements only the rules the runs use (not I4, I5, I8, I9,
    budgets, limits or approvals) and flags a packet that needs one.
  - `AmepRuns.lean` and `lake exe amep-runs <outdir>`: every run of the
    comparison with AMEP, as unsigned AMEP packets: the correct run (outside
    providers, views, in-house, declared skews, facts supplied), revocation (by
    H with and without views, by Acme without standing, in flight on one clock,
    across operators, with skews and with and without a window, at the call with
    worst-case clocks and windows of 3 s and 3.001 s), who signs d-1 and who
    acts, and the four swapped arguments; each with no PEP and with the PEP
    under `model` and `amep039`, refusals left out or recorded by the gate, and
    confirmed by the tool's operator. One directory per key set (`saas`,
    `in-house`, `separate-operators`, `clocked`, `declared`) with its
    `keys-model.json`, and `manifest.json`: each packet's Lean expression and
    the PEP's decision on each call, with the checks a refused call failed.
  - `tools/sign_runs.py`: signs those packets with the test-key derivation of
    AMEP's vectors (Ed25519, seed SHA-256 of the kid; deterministic), using
    AMEP's SDK (`amep-protocol==0.3.9`), filling in the digests that bind
    records to the call and chain (§5.13.2).
  - `tools/runs_folder.py`: assembles the signed packets into `vectors/runs/`.
  - `tools/cg_folder.py`: writes a selection of 31 runs prepared for the draft
    PR w3c-cg/agent-identity#8 (open, not merged; its `from-the-model/` holds 2
    vectors), emitted by `lake exe amep-runs --cg` with deployment-specific key
    ids (`cgKeys`) so that they share the folder's one `keys.json`. The W3C AI
    Agent Identity CG has not adopted AMEP.
  - `vectors/runs/`: the 118 runs as vectors in the format of the
    delegation-continuity test folder (`name`, `question`, `aria`, `model`,
    `expect`, `packet`), one folder per key set with `keys.json`, `positive/`,
    `must-reject/` and `expected-results.json`; `README.md` is the index.
    `expect` is AMEP 0.3.9's verdict, written from the comparison tables;
    `check-suite` agrees on 118 of 118 at 0.3.9 (Python and npm); at 0.3.7 and
    0.3.8 it differs only on Acme's revocation, as recorded. `model.disagreement`
    marks the 41 recorded disagreements; `model.setting` the 8 runs that differ
    from AMEP only in the model's profile settings (views, who may revoke).
  - `window-bound.md`: the window bound `w > L + 2(ε₁ + ε₂)`, the
    statements of `pep_latency_order` and `Revocation.honest_no_I6`, what is
    proved and what is checked on runs, and the tightness test.
  - `RevocationUseCase.lean`: the scenario's m-1 and d-1 with status services.
    A status as of the call is stale for T's later booking; revoking m-1 between
    the call and the booking is violated, or unresolved on silent clocks, or
    preserved inside a 60 s window; and the three cases AMEP's vectors miss:
    revoking d-1, a status from a key with no standing, and stale vs unfetched
    vs failed.
  - `Capability.lean`: approval as a one-time capability from the principal.
    A grant carries `Caveat.capability H action resource`: that act is usable
    only through a capability signed by H, the root principal (`Narrows` keeps
    the caveat, so no delegation drops it or changes H). The `Capability` is a
    single-use delegation from the root: one action, one resource, a pin on the
    body (exact, or capped: payee and unit, amount at most a maximum), a short
    `nbf`-`exp` window, depth 0, a nonce; it does not count against the depth
    of the grant it hangs from (it travels with that grant). The PEP here
    (`Pep.step`) is the check-at-both alternative, not the adopted bank (that
    is `Verifier.lean`): it holds the mandate and allows a call only if the
    chain is linked from the mandate (each element narrowing the one before
    and signed by its delegate or the principal, X15),
    the signer has standing (is the party the caveat names, not merely an
    `approver` key), the body meets the pin, the call is inside the window,
    the chain is unrevoked, and the nonce is unused; allowing consumes it.
    `allowed_inject`: whatever calls, delegations and capabilities subverted
    agents send, every allowed transfer presented its own capability issued by
    H, whose pin the body meets. `valid_used_once` is the converse. Both hold
    for any `unrevoked` check. `Pep.confirming` makes that check from
    confirmations: an element's signer states it is unrevoked from `asOf` until
    `till` (exclusive), for one use, with a lifetime within the PEP's bound; a
    chain element may carry a deadline before which it needs none; a
    capability is its signer's confirmation of its parent.
    `revoked_root_bound` and `revoked_link_bound`: once H revokes m-1 (or an
    honest A revokes d-1) at `d`, nothing relying on it is allowed from
    `d + maxLife` on, whatever the subverted agents send. Safety only; clocks
    are shared. A closing note maps the capability to AMEP 0.3.5's
    ApprovalBinding (§5.10).
  - `CapabilityUseCase.lean`: H, A, B and the bank. d-1 dropping the caveat, or
    naming A, fails `Narrows`; the honest payment is allowed; a replay, a
    changed payee, amount or unit, a capability signed by A (whose key is an
    `approver` key) or by B, an expired or not-yet-valid one, one presented by
    A, and one on a revoked chain are refused; a capped capability allows a
    smaller debit once; on an adversarial trace only the honest calls get
    through. With the capability under d-1 (depth 0): H's confirmation of m-1 and A's of
    d-1 allow; an expired one, one from the wrong party, one over the lifetime
    bound, or one bound to another use is refused; a deadline on d-1 waives its
    confirmation before it; a d-1 B signed itself is not linked. After H
    revokes m-1 at 1100, a capability issued just before is allowed up to its
    end and nothing from 1700 on (the exposure window); likewise for d-1.
  - `Verifier.lean`: the protocol. The bank is a token verifier, not a
    policy point: a `Verifier` holds only its account mapping (each account
    with its owner's key: H for H's account), `maxLife`, and the used nonces
    with their capability's `exp`. It checks the capability is signed by the
    owner of the account it is used on (`owner_signed`), the body meets the
    pin, `nbf ≤ t < exp` and `exp − nbf ≤ maxLife`, the caller is the
    capability's delegate (holder binding: without it the capability is a
    bearer token a relay could spend), the act is the capability's, and the
    nonce is unused. No mandate, caveat, chain, depth or revocation at the bank.
    Each step prunes entries whose `exp ≤ t`. The theorems hold for any issuing
    policy (premise: capabilities signed by H are ones H issued, an arbitrary
    `issued`): `only_issued` (nothing allowed without H's capability for that
    act and body), `allowed_once` (no capability allowed twice over a trace
    whose times don't go backwards, with pruning; `used_once` the converse at a
    step), `holder_bound` and `relay_refused` (only the delegate can exercise
    it), `revoked_bound` (if H issues nothing dated from `d` on, every allowed
    call is before `d + maxLife`), `step_live` and `used_bounded` (the state
    holds only live entries, of capabilities allowed in the last `maxLife`).
  - `Issuance.lean`: H's policy, one example. H's decision is a function,
    `issue : Issuer → IssuerState → Request → Option Capability`. A `Request`
    carries the requester, the exact act and pin, the chain below m-1 down to
    the requester, the confirmations of its elements, and a nonce they are
    bound to. H issues only if m-1 is unrevoked, the chain is linked from m-1
    (X15), the leaf's delegate is the requester, the leaf permits the act (a
    grant covers it, H has standing under its caveats, the window ends within
    its expiry; no depth condition), and each element is dependable or
    confirmed by its signer. The capability always hangs from m-1, goes to the
    requester, lasts at most `maxLife`, and records the chain checked
    (`Capability.checked`) for the auditor. The bank sees no chain: A's
    delegation never reaches a third organization, and only H enforces the
    leaf. A is an untrusted relay (`Relay`, `round`): it may drop, alter or
    substitute requests and answers, but not sign as H; B checks the answer
    matches its ask (`Request.Matches`) and calls with its own body. The
    theorems, over the verifier: `traced_authority` (every allowed transfer
    was issued by H for a request whose chain is linked from m-1 to the caller,
    whose leaf permits the act and whose pin the body meets),
    `honest_gets_asked` (whatever the relay does, honest B's transfer carries
    B's body under a capability H issued for B's act and pin),
    `issue_none_of_revoked` and `revoked_at_issuance` (once H revokes m-1 at
    `d`, `issue` returns nothing from `d` on, so nothing is allowed from
    `d + maxLife` on, whether or not A revokes d-1 and whatever A does as
    relay), `relay_cannot_escalate` (every allowed transfer is exactly what an
    honest relay would have produced from a request H grants). Authenticating
    the requester and recording request nonces are recommendations for H, not
    protocol. Delegated issuing (C) would be another policy with its own
    theorems; not built.
  - `IssuanceUseCase.lean`: the bank scenario through issuance, with a bank
    configured only with H's key. The honest B → A → H → A → B run is allowed
    once. H revokes m-1 at 1100 while d-1 is unrevoked: requests from 1100 get
    nothing; a capability from 1099 works to 1699 and not after. The relay
    altering the payee gets a capability B refuses and the bank denies under
    B's body; dropping yields nothing; a substituted answer is refused by B or
    the bank. The relay asking for itself outside m-1, an outsider naming
    itself, d-1s signed by B or an outsider or naming A as delegate, a
    confirmation from B, an act outside the leaf's grants (which the bank,
    checking no grant, would have allowed), and a d-1 past its deadline
    without A's confirmation are refused by H; with the confirmation, H
    issues. The relay copying B's capability and calling with it first is
    refused (holder binding), and B's call still goes through. A used nonce is
    dropped at its capability's `exp`, and a replay after that is refused by
    the window. The protocol's and H's theorems are applied to an adversarial
    trace.
  - `AP2.lean`: Google's Agent Payments Protocol (AP2) v0.2, our reading of
    `google-agentic-commerce/AP2` at `e1ea56d` (not endorsed by its authors).
    v0.2 has Checkout and Payment Mandates, each open (user-signed constraints
    plus the agent's key in `cnf`) or closed (bound to the merchant-signed
    `checkout_jwt` by `checkout_hash` / `transaction_id`); v0.1's Intent and
    Cart Mandates are gone. The Merchant checks the Checkout Mandate, the
    Credential Provider and the Merchant Payment Processor the Payment
    Mandate; the MPP's token check is the bank of `Verifier.lean`, unchanged,
    on a translation (instrument as account, the closed mandate's body as an
    exact pin, the checkout id as nonce). AP2's constraints are new caveat
    forms in `Intent.lean` (`memberOf`, `amountRange`, `lineItems`, the last a
    perfect matching, AP2's max-flow rule); unknown ones fail.
    `paid_only_with_mandate`: every payment on the user's instrument is bound
    to the merchant's own signed checkout and was signed by the user (direct)
    or lies within the user's open mandates, exercised by the agent their
    `cnf` names, before their `exp` (autonomous); with the cart join (ours: AP2
    states no rule that the Payment Mandate's payee and amount are the
    checkout's) every payment constraint holds of the merchant's cart.
    `paid_once`, `stop_signing_bound` (AP2 has no revocation: once the user
    stops signing at `d`, nothing is paid from `d + maxLife` on). The
    rejection-receipt rule is the agent's, not a verifier's:
    `signer_at_most_one` for the agent's deterministic signer. Receipts after
    the fact (OpenID AIIM case 7): `afterwards` gives "within" only with a
    Success Payment Receipt from a processor other than the merchant, for this
    checkout (`within_needs_processor`); the merchant's alone is "not
    established" (`merchant_only_not_established`); and, since neither receipt
    nor mandate names the payee's role, "within" is unreachable when the role
    is required (`role_required_never_within`). A closing note maps AP2 to the
    model and AMEP and lists what AP2 leaves out (revocation and the `d + L`
    bound, delegation chains, standing).
  - `AP2UseCase.lean`: U, SA and `merchant_1`. Human present: paid once; a
    replay, a changed cart, another agent, an agent-signed Payment Mandate and
    an expired one refused; without `cnf` the closed mandate is a bearer
    token. The spec's line-items example. Human not present: within the open
    mandates paid; over the cap, wrong merchant, unacceptable or extra item,
    after `exp`, an unknown constraint, a malformed or mismatched open mandate
    and another agent refused; a checkout the agent signed refused, and a
    Payment Mandate under the cap for a cart over it paid without the join and
    refused with it. Two checkouts under one open mandate are both paid; the
    agent's signer releases the second only after a rejection receipt.
    Receipts: within, not established (merchant only, merchant as processor,
    Error, another checkout), outside (another payee or amount).
  - `Machine.lean`: the runtime contract. A `Machine` has an initial state, a
    pure `decide : S → E → O` and an `update : S → E → S`, kept apart: the
    decision over a snapshot is what a policy can express; the update, and its
    happening in the same step as the decision (atomicity), is the runtime's
    contract. `run` and `trace` over a list of events: environment
    nondeterminism (a lost response, an unknown outcome, an adversary) is the
    trace, and an environment assumption is an admission predicate
    (`AdmittedFrom`). One induction lemma (`induction`, `induction₀`): an
    invariant over the state and the history of decisions, preserved by every
    admitted step, holds after every admitted run (`run_inv`, `reachable_inv`
    for state invariants). A runtime element's guarantee is a `Contract` (for
    each event and the history before it, the acceptable outputs); `Meets`
    says a machine meets it on every trace, `meets_of_inv` proves it by an
    invariant, and theorems are stated for any machine meeting the contract.
    `prod`: two machines on shared events, with run, trace, invariants and
    contracts carried through the projections.
  - `VerifierMachine.lean`: the bank's verifier as a machine
    (`Verifier.machine`); its runs and accepted attempts are `Verifier.run` and
    `Verifier.allowed` (`machine_run`, `machine_accepted`), so every theorem of
    `Verifier.lean` holds of the machine, statements unchanged.
    `allowed_once_by_induction` re-derives `allowed_once`, same statement,
    through the induction lemma, with `Chronological` as an admission.
  - `Facts.lean`: facts as tokens: id, issuer, kind (persistent or linear),
    payload; `Standing` says who may issue what. The linear store (`store`) is
    a machine: issue with standing and a fresh id, read, atomic
    test-and-consume. `conservation` (and `conservation_run`): issued linear =
    available + consumed. `read_any_times`, `consume_refused_after`,
    `consume_once` (no id consumed twice over any trace),
    `persistent_not_consumable`, `issued_with_standing`. The premise: the store
    is one machine whose steps are atomic; a real store shared by verifiers
    must be linearizable with respect to it. Stated observably as
    `StoreContract`: `store_meets`, and `consume_once_of_meets` for any store
    meeting it.
  - `Continuation.lean`: attempts and continuations. The target's attempt
    contract (`AttemptContract`), for any target: a take-up only in the
    capability's window and with no live earlier take-up of the nonce; a retry
    in the window answered with a replay, not refused; a replay a true
    statement about the earlier take-up; a take-up reports its effect
    truthfully, or `unknown` (consume and execute not atomic). The fencing
    close (`TEv.close`): with a record, it replays it; with none, the target
    keeps a tombstone and answers `notExecuted`, and the nonce is never taken
    up afterwards (records and tombstones kept while a call under the nonce
    could still be taken up). `target` meets it (`target_meets`).
    `take_up_once` (the effect executes at most once per capability),
    `retry_same_attempt` (a retry is a replay of the original outcome, or
    refused), `fence_holds` (a fenced nonce is never taken up) and
    `notExecuted_no_effect` (a `notExecuted` about a nonce means no take-up of
    it with the effect, before or after). The world (`world`): target, fact store and gate. The
    target's answer becomes the performer's outcome fact (X17; standing: the
    performer only), linear when `completed`. A new attempt for a task is
    allowed only once every earlier one is closed by the performer's
    `notExecuted` (a hold); a continuation needs the performer's `completed`
    for an attempt of its task, and consumes it if it is a consuming one.
    Theorems over arbitrary traces: `cont_after_success` and (with the target
    meeting its contract and no post signed as the performer)
    `cont_after_execution`; `held_blocks`, `fresh_attempt_held`,
    `release_by_performer`; `consume_once_world`; `world_target_trace` and
    `world_take_up_once`; `world_conservation`.
  - `ContinuationUseCase.lean`: B's booking at T as the upstream, sending the
    résumé link (reads) and booking a room (consumes) as continuations. The
    honest run; a lost response holds the downstream; a retry with the same
    nonce gets the original outcome with no second execution; a new
    capability while the first is unknown is refused; a forged outcome fact
    from B is refused; two room bookings race and one wins; a hold released by
    T's `notExecuted` allows a fresh attempt; read-back establishes the
    outcome; T's call statement `s4` is the outcome fact (`failedAfterEffects`
    maps to `unknown`). `cont_after_booking`, `booked_once_per_capability`, `one_room`.
  - `TaskIssuance.lean`: the gate is H, at issuance. A task is the pinned
    content (mandate, action, resource, pin) and an occurrence index below
    `maxRepeat`, assigned by H. H issues (`issueT`: `issue`'s decision and the
    task rule) only if every capability it issued for the task is closed by
    the performer's `notExecuted` in its view (standing: the performer only).
    H closes an unused capability with a close it signs; the target is reached
    only by the issuer's close. The world (`hworld`): H and the target.
    Theorems over arbitrary traces (target meeting its contract, nobody
    signing as the performer): `h_gate_held`, `index_refused`,
    `task_effect_once` (one effect per task across all its capabilities),
    `content_effects_bounded` (at most `maxRepeat` per content),
    `closed_by_performer`, `relay_cannot_open`, `close_only_by_issuer`,
    `relay_cannot_fence`, `close_refused`; `issueT_issue` and `world_issued`
    (`issueT` only narrows `issue`, so `Issuance`'s theorems carry over).
  - `TaskIssuanceUseCase.lean`: B's booking under H's capabilities. The honest
    run, then the task refused; a lost response: c2 refused, the retry
    replayed; an unused capability closed by H, then c2 allowed; a close after
    a lost take-up replays `completed`; B's forged `notExecuted` refused; the
    occurrence index bounded, two occurrences with `maxRepeat = 2`; a close
    signed by B or A refused, c1 still usable.
  - `Budget.lean`: budgets. A per-action maximum does not bound an aggregate;
    a linear caveat ("at most $500 in total") narrows by splitting, not by
    conjunction: the children's shares sum to at most the parent's, recorded
    by the issuer at delegation time (escrow, demarcation). Kept separate from
    `Caveat`. (a) Static splitting: a budget tree of split nodes and spending
    leaves; each leaf enforced locally, from its own share and running total,
    with no shared store (`spending`). `leaves_le`, `bound_of_spends`,
    `spending_bound` (over any run, the total across the tree is within the
    root's budget); the issuer's check (`addKid`, `resplit`):
    `resplit_refused` (an over-split is refused), `leaf_cannot_split`;
    `resplit_ok`, `build_ok`, `chain_bound` (splitting composes down the
    chain: every tree the issuer builds stays within the root's budget).
    (b) A shared total: the budget issued as units, linear facts in the
    store; a spend consumes the units it names, all or none (`shared`). For
    any store meeting `StoreContract`: `contract_wf`, `conservation_of_meets`
    (issued = available + consumed, from the contract alone), `shared_bound`
    (no unit spent twice, spent at most issued, conservation). The bound is
    conditional on the store's contract (linearizability).
  - `BudgetUseCase.lean`: H's $500 split to A $300 and a $200 reserve, A's
    to B $200 and C $100; over-splits refused (A, H, B's leaf, a reused id);
    B's overspend refused; the total $500 (`tree_total`). The shared total:
    five $100 units issued by H only; two spenders racing for the last two
    units, one succeeds and the other gets nothing; conservation.
  - `ReplicatedVerifier.lean`: the bank as several replicas, each checking
    tokens statelessly (`Verifier.Valid`), with single use recorded as the
    consumption of a linear fact, the capability's use (nonce and expiry), in
    one shared store; the environment routes each attempt to a replica
    (`replicated`). `accepted_once`, `accepted_caps_once` (for any store
    meeting `StoreContract`, no capability accepted twice across replicas),
    `accepted_valid`; `perReplica_double_accept`, `perReplica_not_once` (with
    a used set per replica, two replicas each accept the same capability:
    a decided counterexample), `replicated_single_accept`;
    `replicated_refines` (with the sequential store, a chronological trace
    and nonces fresh within a capability's lifetime, the replicas allow
    exactly what the single `Verifier` allows, whatever the routing).
  - `ReplicatedVerifierUseCase.lean`: the bank's replicas on H's capability
    for B: two replicas, one accepts; a replay refused; with per-replica used
    sets, both accept; a later capability reusing the nonce accepted; the same
    allowed set as the single verifier.
- `aria-amep.md`: the use case written out as AMEP 0.3.5 objects with the
  proposed extensions (X1–X19; not AMEP), and the ARIA side, with a note of
  where 0.3.9 differs.
- `tools/lean2md.py`: renders the Lean as Markdown, for reading, into `doc/`.

## Building

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake build
```

The toolchain is pinned in `lean-toolchain`. There are no dependencies beyond
Lean's core library. A successful build means every `#guard` held and every
`#check_failure` failed.

To read the Lean as Markdown:

```sh
python3 -I tools/lean2md.py
```

and open `doc/README.md`.

To regenerate the AMEP runs in `vectors/runs/` (`<amep>` is a checkout of AMEP
at tag v0.3.9; the groups' key sets extend its delegation-continuity folder's
`keys.json`):

```sh
lake exe amep-runs /tmp/runs                       # unsigned packets, keys-model.json, manifest.json
python3 -m venv .venv && .venv/bin/pip install amep-protocol==0.3.9
.venv/bin/python -I tools/sign_runs.py /tmp/runs /tmp/signed
.venv/bin/python -I tools/runs_folder.py /tmp/signed \
    <amep>/interop/w3c-agent-identity/delegation-continuity/keys.json vectors/runs
```

Signing is deterministic: the same packets give the same signed bytes. Check
with `amep-protocol check-suite vectors/runs/<group>` for each group.

## What is assumed

- `Honest`: a fresh, well-placed fact signed by its warrantor (here a system of record) is true.
- `SigOk`: signatures are assumed, not checked, and are outside what is
  proved. The goals check a fact's issuer, path, type and freshness. `Honest`
  is stated and used by no theorem.
- `Conforms`: a tool behaves to its contract. This is checked after the call,
  against the effect receipt.
- Tools read what they release under their own access. T looks up the
  interviewer's name at the HRIS to build the candidate's invitation; B causes
  that flow without holding the name, and T's receipt cites the facts it used.
- Instructions in H's prompt that are not authority ("shortlisted", "not an
  executive") are not enforced. The agent that makes the choice applies them,
  and the record shows what it read before acting (`aria-amep.md` §5).
- Signatures on mandates and delegations are assumed, as on facts. Who may
  sign a delegation and who may act (X13, X15, X16) are checked by the run's
  PEP (`HiringRun.lean`, `pep_calls_ok`) and judged after the fact
  (`Evidence.lean`); proposals (X14) and performer-signed contracts (X17) are
  not modelled.

## License

Copyright 2026 Matthew Fuchs. Licensed under the Apache License, Version 2.0
(`LICENSE`); see `NOTICE`. Material quoted from AMEP is from stafordtituss/amep,
under its own licenses.
