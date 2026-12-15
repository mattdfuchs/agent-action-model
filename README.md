# Agent action model: delegation continuity, worked in Lean

A formal model, in Lean 4, of one agent delegating a bounded task to another,
and of the evidence the run leaves behind. It maps onto AMEP (the Agentic
Mandate Evidence Protocol), with 19 proposed extensions (X1–X19), and onto ARIA
1.0 agent identities.

This is an independent project. It is not part of AMEP or ARIA, is not endorsed
by their authors, and is not a work product of the W3C
[Agent Identity Registry Protocol Community Group](https://www.w3.org/community/agent-identity/),
which has not adopted AMEP. The extensions X1–X19 are this model's proposals.
AMEP has since adopted three of them, credited to this model: X11, X15 and X16
(release 0.3.6), and X8 in part (0.3.7). The others are not part of AMEP.
AMEP™ is a trademark of Staford Titus Selvaraj.

## The scenario

The HR lead H authorizes the hiring agent A to schedule an interview for
requisition req-1042. A delegates the scheduling of one interview to the
scheduling agent B. B chooses an interviewer from the requisition's panel,
offers the candidate slots through an emailer, and books the meeting on the
company calendar T.

The model constrains the agents so they cannot substitute anything outside the
intent:
- the wrong candidate;
- an interviewer not on the panel;
- a slot outside the window, or one the interviewer is not free for;
- a message to anyone but the intended recipient, or carrying data they may
  not have.

It is a minimal example, not a hiring application. It builds on the
delegation-continuity use case in AMEP
(`interop/w3c-agent-identity/delegation-continuity/USE-CASE.md` in
[stafordtituss/amep](https://github.com/stafordtituss/amep)): the mandate m-1
from H to A, valid until t=100, and the delegation d-1 from A to B, valid
until t=90. H's exclusion of executives (in the use case, a deny on executive
calendars) is treated here as H's instruction in the prompt, not as authority:
B reads each panel member's level to apply it, and the record shows whether it
did (`aria-amep.md` §5, step 5). The choice of interviewer, the offer to the
candidate, and the candidate's and interviewer's personal data are added here.

The model has two layers:
- **The configuration is a type.** A delegation is a value of
  `Delegation parent` only if it narrows its parent, and a tool is `Usable`
  under a grant only if its contract fits. A delegation that widens the
  ceiling, adds a flow or widens a view, and a tool that can delete or that
  hands data back to the agent, do not compile.
- **Each act is a decidable goal.** At run time each of B's acts is checked
  against the signed facts it cites: from the right source, at exactly the
  right path, and fresh.

The type checks safety only: that a delegation permits nothing outside its
mandate. A delegation that permits nothing at all passes it too, so doability
is checked separately: there must be a run, in the world, whose every act
passes (`Doable.lean`).

## Status at a glance

Pinned to **AMEP 0.3.9** (tag v0.3.9, commit 17d9a6a). Lean v4.30.0, no
dependencies beyond Lean's core library.

| Check | Result |
|---|---|
| AMEP's core conformance vectors in the revocation fragment (`lake exe amep-vectors`) | 96 of 96 agree; 40 of 40 hand translations match |
| AMEP's delegation-continuity vectors in that fragment | 7 of 7 agree |
| The hiring runs as signed AMEP packets (`vectors/runs/`) | 118 runs, 375 calls |
| The model's after-the-fact verifier on those runs, under AMEP 0.3.9's settings (`lake exe amep-runs-check`) | 118 of 118 runs and 375 of 375 calls agree with AMEP |
| The same, under the model's settings | 88 of 118 runs and 313 of 375 calls agree; 30 runs and 62 calls differ |
| AMEP's own verifiers on the runs (`amep-protocol check-suite` 0.3.9, Python and npm) | 118 of 118 |

The runs carry 41 recorded disagreements between the model and AMEP
(`model.disagreement` in each vector), and 8 more runs differ only in the
model's profile settings (`model.setting`: reads through views, and who may
revoke). The 30 runs that differ after the fact are not the 41: a recorded
disagreement is any point where the two part ways on a run (what the PEP sends,
one call's verdict, an earlier AMEP version, or the packet's verdict), while
the after-the-fact count is only of runs whose packet verdict differs. At this
tag that is 28 of the 41 and 2 setting-only runs; the other 13 leave the packet
verdict as AMEP's. `vectors/runs/README.md` ("Counts") lists the kinds.

Of AMEP's 496 core vectors, 154 are in scope for the model, 165 partly and 177
out (`vectors/scope.tsv`). The 96 run are the revocation fragment; the other 58
in scope wait on an AMEP-shaped check for their fragment. Attenuation (I1) is
next.

## What is proved

Every theorem below is checked by `lake build`. There is no `sorry`, no
`native_decide` and no axiom of our own; signatures are an opaque predicate
(`SigOk`), assumed, not proved (see "Assumptions and limitations").

| Theorem | Module | Statement, and its premises |
|---|---|---|
| `pep_calls_ok` | `HiringRun` | With the PEP on, in every run and for every profile: each forwarded call rests on a chain whose delegations are signed as the core and profile admit, and its actor is the holder of the node it cites (X15, X16). |
| `forwarded_mono` | `HiringRun` | A stricter profile forwards a subset of what a looser one forwards, on every trace. |
| `pep_latency_order`, `pep_latency_order_model` | `HiringRun` | With the PEP on, T executing within `L` of the call, and true time not running backwards: every forwarded call is no later than any honoured revocation of its chain, and every execution at most `L` after it. |
| `Revocation.pep_prevents` | `Revocation` | If the PEP verified the chain, the packet's only revocation evidence is the PEP's statuses (none revoked, each from a signer with standing and fresh for every action) and nothing is malformed, the verdict is neither `violated` (I6) nor `unresolved` (I7). |
| `Revocation.honest_no_I6` | `Revocation` | If every reported time is within its key's declared skew, each action is at most `L` after a revocation in true time, and the window exceeds `L + 2(εR + εA)`, the verdict is neither `violated` nor `unresolved` on I6. The link to `pep_latency_order` is checked on runs, not proved (`window-bound.md`). |
| `Verifier.only_issued`, `allowed_once`, `revoked_bound`, `relay_refused`, `used_bounded` | `Verifier` | The bank as a token verifier: nothing allowed without H's capability for that act and body (premise: what H signs, H issued); no capability allowed twice on a chronological trace; nothing allowed from `d + maxLife` on once H stops issuing at `d`; a relay cannot spend what it relays; the state holds only the initial live entries and capabilities allowed in the last `maxLife`. |
| `allowed_inject`, `valid_used_once`, `revoked_root_bound`, `revoked_link_bound` | `Capability` | One-time capabilities from the principal: every allowed transfer presented its own capability issued by H, whose pin the body meets, and none twice; a valid capability is allowed once; once H revokes m-1 (or an honest A revokes d-1) at `d`, nothing relying on it is allowed from `d + L` on. Shared clocks. |
| `traced_authority`, `relay_cannot_escalate`, `revoked_at_issuance`, `honest_gets_asked` | `Issuance` | H's issuing policy: every allowed transfer traces to a request whose chain is linked from m-1 to the caller; an untrusted relay adds no authority; nothing allowed from `d + maxLife` once H revokes m-1 at `d`, whatever A does; honest B gets what it asked for. |
| `accepted_once`, `replicated_refines`, `perReplica_double_accept` | `ReplicatedVerifier` | Replicas sharing a store that meets its contract never accept a capability twice, and refine the single verifier exactly; with a used set per replica, a capability is accepted twice (a decided counterexample). Premise: the store is linearizable. |
| `consume_once_of_meets`, `conservation_run` | `Facts` | Any store meeting the store contract consumes each linear fact at most once; issued = available + consumed. |
| `take_up_once`, `world_take_up_once`, `cont_after_execution`, `consume_once_world`, `held_blocks` | `Continuation` | For a target meeting its attempt contract: the effect executes at most once per capability; a continuation is accepted only after the effect happened (nobody signs as the performer); no linear success is consumed twice; a continuation is held while the outcome is unknown. |
| `task_effect_once`, `content_effects_bounded`, `relay_cannot_fence`, `h_gate_held` | `TaskIssuance` | H as the gate: one effect per task across all its capabilities; at most `maxRepeat` effects per content; A and B cannot fence a nonce H issued; the gate holds a task while a capability for it is open. |
| `spending_bound`, `chain_bound`, `shared_bound`, `conservation_of_meets` | `Budget` | A split budget is never overspent across the tree, for every tree the issuer builds; a shared budget of linear units, for a store meeting its contract, spends no unit twice and conserves units. |
| `paid_only_with_mandate`, `paid_once`, `stop_signing_bound`, `signer_at_most_one` | `AP2` | Our reading of AP2 v0.2: nothing is paid without the user's mandate (premise: the user's key signs only what the user approved); each mandate is paid once; nothing is paid from `d + maxLife` once the user stops signing; one outstanding presentation per open mandate. |
| `role_required_never_within` | `AP2` | **True by construction**: AP2's records name no payee role, so a check that requires one can never answer "within". It records what AP2 lacks. |
| `d1_doable`, `dPaths_safe_and_empty` | `Doable` | d-1 is doable in the concrete world (the correct run is the witness); a delegation that narrows the mandate and covers nothing is doable in no world. |
| `conforming_effect_granted` | `Acts` | A call that type-checks, with an effect that conforms to its tool's contract, released only granted flows, each to the party its recipient role is bound to. |
| `run_flows_granted` | `Intent` | Every flow the run's messages release is one H's task grants. |
| `slot_meets_task` | `Acts` | Under any delegation from `mandate t`, a slot the PEP accepts lies in the task's window and has its length. |

## What is checked, not proved

- **The use case's acts.** The correct run and every substitution, each refused,
  are `#guard`s and `#check_failure`s decided when the library builds
  (`UseCase.lean` and the other `*UseCase.lean` modules).
- **The after-the-fact verifier.** `Evidence.lean` is written from AMEP 0.3.9's
  evaluation procedure (§10.2 to §10.5). It is tested, against the 118 runs
  and AMEP's verdict on each, not proved. It implements only the rules the
  runs use (not I3 pins, I4, I5, I8, I9, budgets, limits or approvals) and
  flags a packet that needs one.
- **The revocation model against AMEP's vectors.** `Revocation.lean` is the
  model's reading of AMEP 0.3.9 §5.12; its agreement with AMEP is the 96 of 96
  and 7 of 7 above, a test, not a proof.
- **The link between the run and its evidence.** That the packet `evidence`
  writes, as `AmepJson` decodes it, carries the machine's times and chain is
  checked on runs, not proved (`window-bound.md`).
- **The window bound's tightness.** Checked on a worst-case run (3 s and
  3.001 s), not proved (`window-bound.md`).

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean v4.30.0). A successful build
means every theorem is proved, every `#guard` held and every `#check_failure`
failed.

To read the Lean as Markdown, run `python3 -I tools/lean2md.py` and open
`doc/README.md`.

## Run

The checks against AMEP need a checkout of AMEP at tag v0.3.9:

```sh
git clone https://github.com/stafordtituss/amep <amep>
git -C <amep> checkout v0.3.9
```

**AMEP's core vectors** (`AmepVectors.lean`):

```sh
lake exe amep-vectors <amep>
```

prints `96 in the revocation fragment: 96 agree, 0 do not` and `40 of 40 hand
translations match the decoded packet; 0 differ`.

**AMEP's delegation-continuity vectors:**

```sh
lake exe amep-vectors <amep> vectors/scope-dc.tsv \
  interop/w3c-agent-identity/delegation-continuity/keys.json
```

prints `7 in the revocation fragment: 7 agree, 0 do not`.

**The runs, after the fact** (`AmepRunsCheck.lean`; no checkout needed):

```sh
lake exe amep-runs-check vectors/runs
```

prints `AMEP 0.3.9 settings: 118 of 118 runs agree on the packet verdict; 375
of 375 calls agree with model.amep` and, under the model's settings, `30 runs
differ from AMEP's packet verdict; 62 calls differ`, with each run listed. Exit
status 0.

**The runs, with AMEP's own verifiers:** see `vectors/runs/README.md`.

**Regenerating the runs** (`AmepRuns.lean`, `tools/sign_runs.py`,
`tools/runs_folder.py`):

```sh
lake exe amep-runs /tmp/runs        # 118 packets in 5 groups, and manifest.json
python3 -m venv .venv && .venv/bin/pip install amep-protocol==0.3.9
.venv/bin/python -I tools/sign_runs.py /tmp/runs /tmp/signed
.venv/bin/python -I tools/runs_folder.py /tmp/signed \
    <amep>/interop/w3c-agent-identity/delegation-continuity/keys.json vectors/runs
```

Signing is deterministic: the same packets give the same signed bytes. The
test keys are public by construction (seed = SHA-256 of
`amep-test-vector-key-v1:` + kid, as in AMEP's own vectors) and protect
nothing.

## Relation to AMEP

| Part | AMEP version |
|---|---|
| `Revocation.lean`, `AmepJson.lean`, `Evidence.lean`, `HiringRun.lean`, `vectors/` | 0.3.9 (tag v0.3.9, 17d9a6a) |
| `aria-amep.md` (the use case written out as AMEP objects) | 0.3.5 (@9c4f4a3), first written against v0.2 (@031945b); it notes where 0.3.9 differs |

AMEP's specification labels sections with conformance-suite revisions
(v0.3.10 to v0.3.24), all inside release 0.3.9; a label such as `v0.3.13` is
not later than the pin. A version in parentheses in the Lean names the AMEP
revision that introduced a rule; every rule cited is in force at 0.3.9.

The extensions X1–X19 (typed schemas, full paths, signed facts, fact
references, role-relative flows, caveats, views, signer identity, who may sign a
delegation, the actor's own signature, and others) are listed with their
reasons, their place in the Lean and their status in AMEP in `aria-amep.md` §1.
AMEP 0.3.6 adopted X11 (the recipient class `self`, §5.1.2 and §19.4), X15 (who
may sign a delegation, §5.5 rule 1, in a looser form: it also admits the root
mandate's `issuer`, and skips the check where the key set names no controller)
and X16 (the actor is the holder of the node it cites, §5.5 rule 2; the actor's
own signature, `actor_proof`, §5.8.4). AMEP 0.3.7 took X8's reading of what a
`completed` call statement asserts as a clarification of §5.14.

The model and AMEP differ in three ways:
- **Runtime vs after the fact.** The model's PEP decides each call before it is
  sent (`HiringRun.lean`); AMEP judges the evidence afterwards. The model also
  has an after-the-fact verifier (`Evidence.lean`), so the two can be compared
  on the same packets.
- **Settings.** Where the model chooses differently from AMEP (who may sign a
  delegation, whose revocation counts, whether reads may go through views,
  whether a gate's own record settles a refusal, whether arguments are checked
  against facts), the choice is a setting: `HiringRun.Profile` for the PEP,
  `Evidence.Choices` after the fact, each with an `amep039` value and a `model`
  value. Reads through views and who may revoke are held out of the recorded
  disagreements as settings.
- **What the evidence carries.** AMEP has no member that ties an argument's
  value to the signed facts it should equal, so a swap that changes only an
  argument passes AMEP; the model refuses the call. With `Deployment.facts` the
  runs carry the arguments and facts as extension members (`x-call`,
  `x-facts`), which AMEP ignores.

## Relation to ARIA

The agents are ARIA 1.0 agents
([trustlayer-foundation/aria-protocol](https://github.com/trustlayer-foundation/aria-protocol),
tag v1.0.0): `did:aria:acme.example:hiring-agent` (A) and
`did:aria:acme.example:scheduling-agent` (B). `aria-amep.md` §4 writes out the
ARIA side (the agents, the delegation as a sub-agent credential, a request);
its JSON layout is illustrative and unchecked against ARIA 1.0.

The use case's five questions, and where each is answered here:

| Question | Here |
|---|---|
| 1. Whose authority is B exercising? | The chain m-1 → d-1, which names B as its `delegate` (`aria-amep.md` §5). Who may sign a delegation (X15) and who may act (X16) are checked by the run's PEP (`HiringRun.lean`, `pep_calls_ok`) and for the capability chain (`Capability.lean`); H's issuing traces every allowed transfer back through that chain (`Issuance.lean`, `traced_authority`). |
| 2. Which of H's constraints survived the hand-off? | `Claims.Narrows` and `Delegation parent` (`Intent.lean`): each grant within one of the parent's (actions and resources, AMEP §5.3), flows, views, ceiling, expiry, depth. H's exclusion of executives is an instruction in the prompt, not authority: whether it was passed on is what an intent on the chain (X18) and AMEP's `purpose` would make checkable, and whether B applied it is for the record to show (B reads the levels). Denies that are authority, as paths to a condition, are proposed as X10 (not modelled). |
| 3. Was A allowed to delegate at all? | Depth (`Narrows`: the child's depth is smaller; a one-time capability does not count against it). Who may sign is X15 (above). |
| 4. Did the effective scope grow along the chain? | `Narrows`, checked when the configuration is written: a widening delegation does not compile (`UseCase.lean`). `Doable.lean` adds the converse: a delegation can narrow correctly and still permit nothing, or permit the acts while leaving the delegate unable to read the facts they rely on. |
| 5. Had anything upstream been revoked when B acted? | `Revocation.lean`, after AMEP §5.12, checked against AMEP's revocation vectors (`lake exe amep-vectors`, and by hand in `RevocationVectors.lean`) and in the scenario (`RevocationUseCase.lean`). At decision time: confirmations with lifetimes from each element's signer, and the bound that nothing is allowed from `d + maxLife` on once an issuer revokes at `d` (`Capability.lean`, `Verifier.lean`, `Issuance.lean`). Facts are trusted until they expire; their revocation is not modelled. |

And its open questions:

| Open question | Here |
|---|---|
| 1. Binding a delegation to the delegate's DID | d-1 names its `delegate` (required by X15), and the invocation carries the actor's own signature (X16). The ARIA sub-agent credential points at d-1's claims (`aria-amep.md` §4.2). |
| 2. Status freshness: verification time or action time? | Facts are checked fresh at the time of each act (`At`). Revocation status must be fresh for each action, the effects included (AMEP rule 3): a status fetched at the call is stale for the booking that follows it, and since AMEP 0.3.8 a status from another party must be dated after the action by more than the two keys' skews (`RevocationUseCase.lean`). Since 0.3.9 a revocation or status counts only from a signer with standing over its target (`Revocation.lean`). At decision time, a confirmation whose lifetime the issuer promises covers the action instead (`Capability.lean`). |
| 4. Scope granularity below ARIA's three segments | Resources are full paths (X2) covering one interview, and reaching other people's records only through declared views (X9). |

## Relation to the CG

The delegation-continuity test folder in AMEP was also proposed to the W3C
[Agent Identity Registry Protocol Community Group](https://www.w3.org/community/agent-identity/)
in the draft pull request
[w3c-cg/agent-identity#8](https://github.com/w3c-cg/agent-identity/pull/8),
which is open and not merged. Its `from-the-model/` holds 2 vectors from this
model. `tools/cg_folder.py` prepared a selection of 31 runs in that folder's
format (tag `amep-cg-pr8`); the full runs are `vectors/runs/` (tag
`amep-runs-2026-12-09`, superseded for documentation and the index by
`amep-runs-2026-12-14`, packets unchanged). The CG has not adopted AMEP, and
nothing here is a CG work product.

## Glossary

- **AMEP**: the Agentic Mandate Evidence Protocol
  ([stafordtituss/amep](https://github.com/stafordtituss/amep)): signed
  mandates, delegations, invocations and effects, and a verifier that judges a
  packet of them after the fact.
- **ARIA**: an agent identity protocol (version 1.0): DNS-anchored DIDs for
  agents, sub-agent credentials, signed requests.
- **PEP**: policy enforcement point; here B's host's proxy, which decides each
  call before it is sent.
- **I1–I11**: AMEP's invariants (§8): I1 attenuation, I2 effect within
  authority, I3 interpretation, I4 influence, I5 release, I6 liveness, I7
  evidence, I8 approval binding, I9 self-protection, I10 observer
  independence, I11 no orphan effects. A verdict is `preserved`, or `violated`
  or `unresolved` with the invariant concerned.
- **X1–X19**: the extensions to AMEP this model proposes (`aria-amep.md` §1);
  X11, X15, X16 and part of X8 are now in AMEP.
- **Views** (X9): a delegation's restriction of a referenced record to some of
  its fields, so that B can read the interviewer's free time and nothing else.
- **Profile, settings**: the choices an organisation makes on top of the core
  rules, before the fact (`HiringRun.Profile`) and after it
  (`Evidence.Choices`); `amep039` is AMEP 0.3.9's choices, `model` the
  model's.

## Layout

Each module's docstring describes it in full.

- `AgentActivity.lean`: imports every module (the module map).
- `AgentActivity/`
  - `Val.lean`: the world as a JSON-like tree, and the encoding of nodes.
  - `Ontology.lean`: ids, node types, `World`, the schema as data.
  - `Signed.lean`: signed facts (`Signed α`), `WellPlaced`, `SigOk`, `Honest`.
  - `Intent.lean`: H's task; AMEP claims as grants, with views and caveats; `Narrows`, `Delegation`.
  - `Acts.lean`: roles, tool contracts, and one decidable goal per act.
  - `UseCase.lean`: the concrete world, the correct run, and the substitutions.
  - `Doable.lean`: safe is not enough; d-1 is doable, a safe empty delegation is not.
  - `Revocation.lean`: liveness of the chain after AMEP 0.3.9 §5.12 (I6, I7).
  - `RevocationVectors.lean`: 40 of AMEP's vectors, translated by hand.
  - `RevocationUseCase.lean`: the scenario's revocation cases.
  - `AmepJson.lean`: decodes AMEP's JSON into the revocation model.
  - `HiringRun.lean`: the hiring flow as a run with a PEP, and the packet it leaves.
  - `Evidence.lean`: the after-the-fact verifier for whole packets.
  - `Capability.lean`, `CapabilityUseCase.lean`: approval as a one-time capability.
  - `Verifier.lean`, `VerifierMachine.lean`: the bank as a token verifier.
  - `Issuance.lean`, `IssuanceUseCase.lean`: H's issuing policy and an untrusted relay.
  - `ReplicatedVerifier.lean`, `ReplicatedVerifierUseCase.lean`: the verifier replicated over a shared store.
  - `Machine.lean`: the runtime contract and its induction lemma.
  - `Facts.lean`: facts as tokens; the linear store.
  - `Continuation.lean`, `ContinuationUseCase.lean`: attempts, retries and continuations.
  - `TaskIssuance.lean`, `TaskIssuanceUseCase.lean`: H as the gate, at issuance.
  - `Budget.lean`, `BudgetUseCase.lean`: split and shared budgets.
  - `AP2.lean`, `AP2UseCase.lean`: our reading of Google's Agent Payments Protocol v0.2.
- `AmepVectors.lean`, `AmepRuns.lean`, `AmepRunsCheck.lean`: the three executables.
- `tools/sign_runs.py`, `tools/runs_folder.py`, `tools/cg_folder.py`: sign and assemble the runs.
- `tools/lean2md.py`: renders the Lean as Markdown into `doc/`.
- `vectors/scope.tsv`, `vectors/scope-dc.tsv`: AMEP's vectors sorted against the model, with a reason each.
- `vectors/runs/`: the 118 runs as signed AMEP vectors; `README.md` is the index.
- `aria-amep.md`: the use case written out as AMEP objects with the extensions, and the ARIA side.
- `window-bound.md`: the window bound, what is proved and what is checked.

## Assumptions and limitations

- `SigOk`: signatures are assumed, not checked, and are outside what is
  proved. The goals check a fact's issuer, path, type and freshness. The JSON
  decoders count an object with a `proof` as signed.
- `Honest`: a fresh, well-placed fact signed by its warrantor (here a system of
  record) is true. It is stated and used by no theorem.
- `Conforms`: a tool behaves to its contract. This is checked after the call,
  against the effect receipt.
- Tools read what they release under their own access. T looks up the
  interviewer's name at the HRIS to build the candidate's invitation; B causes
  that flow without holding the name, and T's receipt cites the facts it used.
- Instructions in H's prompt that are not authority ("shortlisted", "not an
  executive") are not enforced. The agent that makes the choice applies them,
  and the record shows what it read before acting (`aria-amep.md` §5).
- Who may sign a delegation and who may act (X13, X15, X16) are checked by the
  run's PEP and judged after the fact; proposals (X14) and performer-signed
  contracts (X17) are not modelled.
- Facts are trusted until they expire; their revocation is not modelled.
- The capability, verifier and issuance results assume shared clocks; per-key
  clocks are modelled for revocation (`Revocation.lean`, `HiringRun.lean`).
- Results that rest on a store or target contract (`StoreContract`,
  `AttemptContract`) hold for any implementation that meets it; for a
  replicated store, that means being linearizable.

## Licence and trademarks

Copyright 2026 Matthew Fuchs. Licensed under the Apache License, Version 2.0
(`LICENSE`); see `NOTICE`. Material quoted from AMEP is from
stafordtituss/amep, under its own licences.

AMEP™ is a trademark of Staford Titus Selvaraj. This project does not claim
conformance to AMEP: it reports where the model's verdicts agree with AMEP's
vectors and verifiers, and where they differ.
