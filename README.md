# Agent action model: delegation continuity, worked in Lean

A hiring manager H's agent A delegates the scheduling of one interview to agent
B. B chooses an interviewer from the requisition's panel, offers the candidate
slots, and books the meeting.

This builds on the delegation-continuity use case in AMEP
(`interop/w3c-agent-identity/delegation-continuity/USE-CASE.md` in
[stafordtituss/amep](https://github.com/stafordtituss/amep)). The aim is a model
that translates directly to AMEP and ARIA, and that constrains the agents so they
cannot substitute anything outside the intent:
- the wrong candidate;
- an interviewer not on the panel;
- a slot outside the window, or one the interviewer is not free for;
- a message to anyone but the intended recipient, or carrying data they may not
  have.

It is a minimal example, not a hiring application.

This is an independent project. It is not the official AMEP repository and is
not endorsed by AMEP's author. The extensions (X1–X19) are proposals; they are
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
| 1. Whose authority is B exercising? | The chain m-1 → d-1, which names B as its `delegate` (`aria-amep.md` §5). Who may sign a delegation, and the actor's own signature, are proposed as X15 and X16; they are written out, not modelled in the Lean. |
| 2. Which of H's constraints survived the hand-off? | `Claims.Narrows` and `Delegation parent` (`Intent.lean`): each grant within one of the parent's (actions and resources, AMEP 0.3 §5.3), flows, views, ceiling, expiry, depth. H's exclusion of executives is treated as an instruction in the prompt, not authority: whether it was passed on is what an intent on the chain (X18) and AMEP's `purpose` would make checkable, and whether B applied it is for the record to show (B reads the levels). Denies that are authority, as paths to a condition, are proposed as X10 (not modelled). |
| 3. Was A allowed to delegate at all? | Depth (`Narrows`: the child's depth is smaller). Who may sign is X15 (written out only). |
| 4. Did the effective scope grow along the chain? | `Narrows`, checked when the configuration is written: a widening delegation does not compile (`UseCase.lean`). `Doable.lean` adds the converse: a delegation can narrow correctly and still permit nothing, or permit the acts while leaving the delegate unable to read the facts they rely on. |
| 5. Had anything upstream been revoked when B acted? | Grants: `Revocation.lean`, after AMEP §5.12, checked against AMEP's I6 vectors (`RevocationVectors.lean`) and in the scenario (`RevocationUseCase.lean`). Facts are still trusted until they expire; their revocation is not modelled. |

The use case's open questions:

| Open question | Here |
|---|---|
| 1. Binding a delegation to the delegate's DID | d-1 names its `delegate` (required by X15), and the invocation carries the actor's own signature (X16). The ARIA sub-agent credential points at d-1's claims (`aria-amep.md` §4.2). |
| 2. Status freshness: verification time or action time? | Facts are checked fresh at the time of each act (`At`). Revocation status must be as of each action, the effects included (AMEP rule 3): a status fetched at the call is stale for the booking that follows it (`RevocationUseCase.lean`). |
| 4. Scope granularity below ARIA's three segments | Resources are full paths (X2) covering one interview, and reaching other people's records only through declared views (X9). |

The AMEP side is written against `spec/amep-v0.2.md` at stafordtituss/amep
@031945b. AMEP has since released 0.3.5, with v0.3 material (`grants`,
`audiences`, `limits`, purpose at the effect, CallStatement, key operators).
Neither the model nor the extensions (X1–X19) has been rechecked against it
yet.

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
  - `Revocation.lean`: liveness of the chain, after AMEP 0.3.5 §5.12 (I6, I7):
    signed revocations and statuses, effect times as well as the call's, the
    propagation window, and the clocks of different operators. Two extensions,
    off in AMEP's verdict: a status counts only if signed by the service the node
    names (`standing`), and a stale, an unfetched and a failed-fetch status are
    told apart (`statusReasons`). `pep_prevents`: if the packet's only revocation
    evidence is the PEP's statuses, none revoked and each as of every action, the
    verdict is neither violated (I6) nor unresolved (I7).
  - `RevocationVectors.lean`: 40 of AMEP's conformance vectors at 9c4f4a3
    (all 14 I6 vectors, and the I7, I2-on-the-same-clocks and positive ones that
    bear on liveness), hand-translated; each `#guard` checks the expected
    outcome. The 16 excluded, and why, are listed in the file.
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
    `nbf`-`exp` window, depth 0, a nonce. The resource's PEP (`Pep.step`)
    allows a call only if the chain narrows from the mandate, the signer has
    standing (is the party the caveat names, not merely an `approver` key),
    the body meets the pin, the call is inside the window, the chain is live,
    and the nonce is unused; allowing consumes it. `allowed_inject`: whatever
    calls, delegations and capabilities subverted agents send, every allowed
    transfer presented its own capability issued by H, whose pin the body
    meets. `valid_used_once` is the converse. A closing note maps the
    capability to AMEP 0.3.5's ApprovalBinding (§5.10).
  - `CapabilityUseCase.lean`: H, A, B and the bank. d-1 dropping the caveat, or
    naming A, fails `Narrows`; the honest payment is allowed; a replay, a
    changed payee, amount or unit, a capability signed by A (whose key is an
    `approver` key) or by B, an expired or not-yet-valid one, one presented by
    A, and one on a revoked chain are refused; a capped capability allows a
    smaller debit once; and on an adversarial trace only the honest calls get
    through.
- `aria-amep.md`: the use case written out as AMEP v0.2 objects with the proposed
  extensions (X1–X19), and the ARIA side.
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

## What is assumed

- `Honest`: a fresh, well-placed fact signed by its warrantor (here a system of record) is true.
- `SigOk`: signatures are not checked. The goals check a fact's issuer, path,
  type and freshness.
- `Conforms`: a tool behaves to its contract. This is checked after the call,
  against the effect receipt.
- Tools read what they release under their own access. T looks up the
  interviewer's name at the HRIS to build the candidate's invitation; B causes
  that flow without holding the name, and T's receipt cites the facts it used.
- Instructions in H's prompt that are not authority ("shortlisted", "not an
  executive") are not enforced. The agent that makes the choice applies them,
  and the record shows what it read before acting (`aria-amep.md` §5).
- The chain layer is not modelled: signatures on mandates and delegations, who
  may sign what, and the binding of keys to parties (X13–X17 in `aria-amep.md`).

## License

Copyright 2026 Matthew Fuchs. Licensed under the Apache License, Version 2.0
(`LICENSE`). Material quoted from AMEP is from stafordtituss/amep, under its own
licenses.
