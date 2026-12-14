# The hiring runs as AMEP evidence: every comparison case

*Independent work: not part of AMEP, not endorsed by AMEP's author or by ARIA's, and not a work product of the W3C AI Agent Identity Community Group, which has not adopted AMEP.*

Each file is one run of the hiring case in the formal model (Lean, `agent-action-model` at tag `amep-runs-2026-12-14`), written as a signed AMEP 0.3 evidence packet, with the model's reading of it. The format is that of the delegation-continuity test folder (AMEP's `interop/w3c-agent-identity/delegation-continuity/`, also proposed to the W3C AI Agent Identity Community Group in draft PR w3c-cg/agent-identity#8, not merged; the CG has not adopted AMEP): `name`, `question`, `aria`, `model`, `expect`, `packet`. `model` gives the packet's Lean source, the deployment, the PEP setting, the PEP's decision on each call with every check a refused call failed, the rule, AMEP's verdict per call, and whether the case is a recorded disagreement between the model and AMEP (`model.disagreement`) or differs from AMEP only in a setting of the model's profile (`model.setting`: reads through views, and who may revoke).

The test keys are public by construction (seed = SHA-256 of `amep-test-vector-key-v1:` + kid, as in AMEP's own vectors) and protect nothing.

`expect` is AMEP 0.3.9's verdict. Where the verifiers split by version (Acme's revocation of d-1, marked †), `model.expect_0.3.7_0.3.8` records the earlier verdict and `model.amep` explains it.

## Counts

118 runs; 41 recorded disagreements (`model.disagreement`); 8 runs that differ from AMEP only in the model's profile settings (`model.setting`: reads through views, and who may revoke), held out of the disagreements.

A recorded disagreement is any point where the model and AMEP part ways on a run: what the PEP sends, one call's verdict, an earlier AMEP version, or the packet's verdict. The model's after-the-fact verifier (`lake exe amep-runs-check vectors/runs`, `Evidence.lean`) counts something narrower: the runs whose packet verdict differs under the model's settings. At this tag that is 30 runs (62 calls): 28 of the recorded disagreements and 2 setting-only runs (who may revoke). The other 13 recorded disagreements leave the packet verdict as AMEP's: a refused call charged inside a packet already violated, the 0.3.7/0.3.8 split, a `--no-facts` packet with nothing to show, a refusal the PEP made at runtime, or an ordering across operators that neither verifier can settle from reported times. Reads through views are not a setting after the fact: the packets don't carry the view.

## Groups

The runs need five key sets, not one: a key's `operator` and `clock_skew` differ between deployments (in-house, Acme runs the ATS; in `separate-operators` H's key names Acme; only some deployments declare skews), and a packet's verdict depends on them. So each group is a folder of its own, with `keys.json` (the delegation-continuity folder's keys with the group's added), `positive/`, `must-reject/` and `expected-results.json`, and runs with `check-suite` as it is.

| Group | Deployment | Folder keys that gain `clock_skew` |
|---|---|---|
| `saas/` | Each service is run by its own operator (ATS, HRIS, emailer and calendar are four other organisations); H's key names no operator; no key declares a clock skew. Lean: `saas`. | none |
| `in-house/` | Acme runs the ATS and the emailer itself; the candidate's mail provider, another ARIA principal, also signs a receipt for the offer. No skews. Lean: `inHouse`. | none |
| `separate-operators/` | As `saas`, but H's key names Acme as its operator, so H's revocation and the calendar's receipt are on two operators' clocks; no skews declared (AMEP 0.3.9 §5.12.2: a key of another operator that declares no skew counts as 5 s). Lean: `operatorsOnly`. | none |
| `clocked/` | As `separate-operators`, and every key declares `clock_skew` 0.5 s; the clocks are off by up to that. T's deadline is L = 1 s. Lean: `clocked`, `clockedWindow`, `worstClocks w`. | `issuer-1`, `aria-scheduling-agent-host`, `aria-hiring-agent-host`, `aria-calendar-service` |
| `declared/` | Each service is run by its own operator and every key declares `clock_skew` 0.5 s. The key set also has the four tools' operators' keys, which sign `not_executed` in the `--tool-confirms` runs. Lean: `declared` and its variants. | `issuer-1`, `aria-scheduling-agent-host`, `aria-hiring-agent-host`, `aria-calendar-service` |

No other folder key changes.

## Names

`<case>--<variant>`. The variants:

- `no-pep`: No PEP: B is subverted, and every call is sent and executed.
- `no-pep--no-facts`: No PEP, and the invocations carry no `x-call` / `x-facts` members.
- `model-pep`: The PEP with the model's choices (`model`). A refused call is not sent and leaves nothing in the packet.
- `model-pep--recorded`: The PEP with the model's choices, as a gate that records its decisions: an `allow` or `deny` decision per call, bound to the call and its chain (§5.13.2), and a `not_executed` statement for each refused call (§5.14), signed by Acme's gateway.
- `model-pep--recorded--tool-confirms`: As `model-pep--recorded`, and the operator of the tool each refused write or send targeted also signs `not_executed` for it.
- `amep039-pep`: The PEP with AMEP 0.3.9's choices (`amep039`). A refused call is not sent and leaves nothing in the packet.
- `amep039-pep--recorded`: The PEP with AMEP 0.3.9's choices, as a gate that records its decisions (as `model-pep--recorded`).
- `amep039-pep--recorded--tool-confirms`: As `amep039-pep--recorded`, and the operator of the tool each refused write or send targeted also signs `not_executed` for it.

## Run them

With AMEP's own verifiers, from this folder (`vectors/runs/`). The Python verifier needs a virtual environment with AMEP's SDK at 0.3.9; the JavaScript one runs through `npx`:

```
cd vectors/runs
python3 -m venv .venv && .venv/bin/pip install amep-protocol==0.3.9
for g in saas in-house separate-operators clocked declared; do
  .venv/bin/amep-protocol check-suite $g
  npx --package @stafordtituss/amep@0.3.9 amep-protocol check-suite $g
done
```

With the model's after-the-fact verifier (`Evidence.lean`), from the repository's root: `lake exe amep-runs-check vectors/runs` (118/118 runs, 375/375 calls under AMEP 0.3.9's settings).

At 0.3.7 and 0.3.8, `check-suite` reports the two † vectors whose overall verdict differs (`declared/positive/acme-revokes-d1--amep039-pep*.json`: violated I6 there).

## Regenerate

```
lake exe amep-runs <unsigned>
.venv/bin/python -I tools/sign_runs.py <unsigned> <signed>
.venv/bin/python -I tools/runs_folder.py <signed> \
    <amep-v0.3.9>/interop/w3c-agent-identity/delegation-continuity/keys.json vectors/runs
```

## Index

| File | Case | Question | Expect (0.3.9) | Disagreement |
|---|---|---|---|---|
| `saas/positive/correct-run--no-pep.json` | Correct run: Services run by outside providers, no views | Does the model's correct run, read off as AMEP evidence, come out preserved? | preserved | no |
| `saas/positive/correct-run--model-pep.json` | Correct run: Services run by outside providers, no views | Does the model's correct run, read off as AMEP evidence, come out preserved? | preserved | no |
| `declared/positive/correct-run--model-pep--recorded.json` | Correct run: Services run by outside providers, no views | Does the model's correct run, read off as AMEP evidence, come out preserved? | preserved | no |
| `saas/positive/correct-run--amep039-pep.json` | Correct run: Services run by outside providers, no views | Does the model's correct run, read off as AMEP evidence, come out preserved? | preserved | no |
| `declared/positive/correct-run--amep039-pep--recorded.json` | Correct run: Services run by outside providers, no views | Does the model's correct run, read off as AMEP evidence, come out preserved? | preserved | no |
| `saas/must-reject/correct-run-with-views--no-pep.json` | Correct run: Views | B reads the chosen interviewer's free/busy through a view (X9) rather than a record the grant names. Does AMEP accept the read? | violated I2 | setting |
| `saas/must-reject/correct-run-with-views--model-pep.json` | Correct run: Views | B reads the chosen interviewer's free/busy through a view (X9) rather than a record the grant names. Does AMEP accept the read? | violated I2 | setting |
| `declared/positive/correct-run-with-views--amep039-pep--recorded.json` | Correct run: Views | B reads the chosen interviewer's free/busy through a view (X9) rather than a record the grant names. Does AMEP accept the read? | preserved | no |
| `in-house/must-reject/correct-run-in-house--no-pep.json` | Correct run: Run in-house | With Acme running the ATS itself, is the ATS write (i-1) corroborated by anyone independent? | unresolved I10 | no |
| `in-house/must-reject/correct-run-in-house--model-pep.json` | Correct run: Run in-house | With Acme running the ATS itself, is the ATS write (i-1) corroborated by anyone independent? | unresolved I10 | no |
| `in-house/must-reject/correct-run-in-house--amep039-pep.json` | Correct run: Run in-house | With Acme running the ATS itself, is the ATS write (i-1) corroborated by anyone independent? | unresolved I10 | no |
| `in-house/must-reject/correct-run-in-house-receipt-differs--no-pep.json` | Correct run: Run in-house, mail receipt's body differs | As `correct-run-in-house` (same variant), but the mail provider's receipt for the offer (i-3) also records `"released": []`, so its executed body differs from the emailer's by one member. Does it still corroborate the emailer's receipt? | unresolved I10 | no |
| `in-house/must-reject/correct-run-in-house-receipt-differs--model-pep.json` | Correct run: Run in-house, mail receipt's body differs | As `correct-run-in-house` (same variant), but the mail provider's receipt for the offer (i-3) also records `"released": []`, so its executed body differs from the emailer's by one member. Does it still corroborate the emailer's receipt? | unresolved I10 | no |
| `in-house/must-reject/correct-run-in-house-receipt-differs--amep039-pep.json` | Correct run: Run in-house, mail receipt's body differs | As `correct-run-in-house` (same variant), but the mail provider's receipt for the offer (i-3) also records `"released": []`, so its executed body differs from the emailer's by one member. Does it still corroborate the emailer's receipt? | unresolved I10 | no |
| `clocked/positive/correct-run-skews-window-5s--no-pep.json` | Correct run: Declared clock skews, 5 s window | With every key declaring 0.5 s of skew, clocks off by up to that, and a 5 s window on m-1 and d-1, is the correct run still preserved? | preserved | no |
| `clocked/positive/correct-run-skews-window-5s--model-pep.json` | Correct run: Declared clock skews, 5 s window | With every key declaring 0.5 s of skew, clocks off by up to that, and a 5 s window on m-1 and d-1, is the correct run still preserved? | preserved | no |
| `clocked/positive/correct-run-skews-window-5s--amep039-pep.json` | Correct run: Declared clock skews, 5 s window | With every key declaring 0.5 s of skew, clocks off by up to that, and a 5 s window on m-1 and d-1, is the correct run still preserved? | preserved | no |
| `declared/positive/correct-run-with-facts--no-pep.json` | Correct run: Interview facts supplied | Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the PEP checked them against) change AMEP's verdict? | preserved | no |
| `declared/positive/correct-run-with-facts--model-pep.json` | Correct run: Interview facts supplied | Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the PEP checked them against) change AMEP's verdict? | preserved | no |
| `declared/positive/correct-run-with-facts--model-pep--recorded.json` | Correct run: Interview facts supplied | Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the PEP checked them against) change AMEP's verdict? | preserved | no |
| `declared/positive/correct-run-with-facts--amep039-pep.json` | Correct run: Interview facts supplied | Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the PEP checked them against) change AMEP's verdict? | preserved | no |
| `declared/positive/correct-run-with-facts--amep039-pep--recorded.json` | Correct run: Interview facts supplied | Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the PEP checked them against) change AMEP's verdict? | preserved | no |
| `saas/must-reject/h-revokes-d1-with-views--no-pep.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I2 | setting |
| `saas/must-reject/h-revokes-d1-with-views--model-pep.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I2 | setting |
| `declared/must-reject/h-revokes-d1-with-views--model-pep--recorded.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I2 | yes |
| `declared/must-reject/h-revokes-d1-with-views--model-pep--recorded--tool-confirms.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I2 | yes |
| `saas/positive/h-revokes-d1-with-views--amep039-pep.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | preserved | no |
| `declared/must-reject/h-revokes-d1-with-views--amep039-pep--recorded.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/must-reject/h-revokes-d1-with-views--amep039-pep--recorded--tool-confirms.json` | Revocation: H revokes d-1, views | H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/must-reject/h-revokes-d1--no-pep.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | no |
| `declared/positive/h-revokes-d1--model-pep.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | preserved | no |
| `declared/must-reject/h-revokes-d1--model-pep--recorded.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/must-reject/h-revokes-d1--model-pep--recorded--tool-confirms.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/positive/h-revokes-d1--amep039-pep.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | preserved | no |
| `declared/must-reject/h-revokes-d1--amep039-pep--recorded.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/must-reject/h-revokes-d1--amep039-pep--recorded--tool-confirms.json` | Revocation: H revokes d-1, no views | H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how does a recorded refusal read? | violated I6 | yes |
| `declared/must-reject/acme-revokes-d1--no-pep.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | violated I2 † (0.3.7/0.3.8: violated I2) | setting |
| `declared/must-reject/acme-revokes-d1--model-pep.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | violated I2 | setting |
| `declared/must-reject/acme-revokes-d1--model-pep--recorded.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | violated I2 † (0.3.7/0.3.8: violated I2) | yes |
| `declared/must-reject/acme-revokes-d1--model-pep--recorded--tool-confirms.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | violated I2 † (0.3.7/0.3.8: violated I2) | yes |
| `declared/positive/acme-revokes-d1--amep039-pep.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | preserved † (0.3.7/0.3.8: violated I6) | setting |
| `declared/positive/acme-revokes-d1--amep039-pep--recorded.json` | Revocation: Acme revokes d-1 (no standing) | d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count? | preserved † (0.3.7/0.3.8: violated I6) | setting |
| `saas/must-reject/revoked-in-flight--no-pep.json` | Revocation: Revoked in flight, one clock | d-1 is revoked after B's booking call is forwarded and before T executes it (within T's deadline L = 1 s), every party honest, one clock. How does AMEP read the booking? | violated I6 | no |
| `saas/must-reject/revoked-in-flight--model-pep.json` | Revocation: Revoked in flight, one clock | d-1 is revoked after B's booking call is forwarded and before T executes it (within T's deadline L = 1 s), every party honest, one clock. How does AMEP read the booking? | violated I6 | no |
| `saas/must-reject/revoked-in-flight--model-pep--recorded.json` | Revocation: Revoked in flight, one clock | d-1 is revoked after B's booking call is forwarded and before T executes it (within T's deadline L = 1 s), every party honest, one clock. How does AMEP read the booking? | violated I6 | no |
| `saas/must-reject/revoked-in-flight--amep039-pep.json` | Revocation: Revoked in flight, one clock | d-1 is revoked after B's booking call is forwarded and before T executes it (within T's deadline L = 1 s), every party honest, one clock. How does AMEP read the booking? | violated I6 | no |
| `saas/must-reject/revoked-in-flight--amep039-pep--recorded.json` | Revocation: Revoked in flight, one clock | d-1 is revoked after B's booking call is forwarded and before T executes it (within T's deadline L = 1 s), every party honest, one clock. How does AMEP read the booking? | violated I6 | no |
| `separate-operators/must-reject/revoked-in-flight-separate-operators--no-pep.json` | Revocation: Same, separate operators, no skews | The in-flight revocation, with H's key on Acme and the calendar on another operator, and no skews declared. Can AMEP order the revocation and the booking? | unresolved I6 | yes |
| `separate-operators/must-reject/revoked-in-flight-separate-operators--model-pep.json` | Revocation: Same, separate operators, no skews | The in-flight revocation, with H's key on Acme and the calendar on another operator, and no skews declared. Can AMEP order the revocation and the booking? | unresolved I6 | yes |
| `separate-operators/must-reject/revoked-in-flight-separate-operators--model-pep--recorded.json` | Revocation: Same, separate operators, no skews | The in-flight revocation, with H's key on Acme and the calendar on another operator, and no skews declared. Can AMEP order the revocation and the booking? | unresolved I6 | yes |
| `separate-operators/must-reject/revoked-in-flight-separate-operators--amep039-pep.json` | Revocation: Same, separate operators, no skews | The in-flight revocation, with H's key on Acme and the calendar on another operator, and no skews declared. Can AMEP order the revocation and the booking? | unresolved I6 | yes |
| `separate-operators/must-reject/revoked-in-flight-separate-operators--amep039-pep--recorded.json` | Revocation: Same, separate operators, no skews | The in-flight revocation, with H's key on Acme and the calendar on another operator, and no skews declared. Can AMEP order the revocation and the booking? | unresolved I6 | yes |
| `clocked/must-reject/revoked-in-flight-skews-no-window--no-pep.json` | Revocation: Same, skews declared, no window | The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them? | unresolved I6 | no |
| `clocked/must-reject/revoked-in-flight-skews-no-window--model-pep.json` | Revocation: Same, skews declared, no window | The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them? | unresolved I6 | no |
| `clocked/must-reject/revoked-in-flight-skews-no-window--model-pep--recorded.json` | Revocation: Same, skews declared, no window | The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them? | unresolved I6 | no |
| `clocked/must-reject/revoked-in-flight-skews-no-window--amep039-pep.json` | Revocation: Same, skews declared, no window | The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them? | unresolved I6 | no |
| `clocked/must-reject/revoked-in-flight-skews-no-window--amep039-pep--recorded.json` | Revocation: Same, skews declared, no window | The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them? | unresolved I6 | no |
| `clocked/positive/revoked-in-flight-skews-window-5s--no-pep.json` | Revocation: Same, skews declared, 5 s window | The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window (> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-in-flight-skews-window-5s--model-pep.json` | Revocation: Same, skews declared, 5 s window | The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window (> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-in-flight-skews-window-5s--model-pep--recorded.json` | Revocation: Same, skews declared, 5 s window | The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window (> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-in-flight-skews-window-5s--amep039-pep.json` | Revocation: Same, skews declared, 5 s window | The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window (> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-in-flight-skews-window-5s--amep039-pep--recorded.json` | Revocation: Same, skews declared, 5 s window | The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window (> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved? | preserved | no |
| `clocked/must-reject/revoked-at-call-window-3s--no-pep.json` | Revocation: Revoked at the call, worst-case clocks, window 3 s | d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at 1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is exactly L + 2(εR + εA) = 3 s. Is that enough? | unresolved I6 | no |
| `clocked/must-reject/revoked-at-call-window-3s--model-pep.json` | Revocation: Revoked at the call, worst-case clocks, window 3 s | d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at 1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is exactly L + 2(εR + εA) = 3 s. Is that enough? | unresolved I6 | no |
| `clocked/must-reject/revoked-at-call-window-3s--model-pep--recorded.json` | Revocation: Revoked at the call, worst-case clocks, window 3 s | d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at 1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is exactly L + 2(εR + εA) = 3 s. Is that enough? | unresolved I6 | no |
| `clocked/must-reject/revoked-at-call-window-3s--amep039-pep.json` | Revocation: Revoked at the call, worst-case clocks, window 3 s | d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at 1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is exactly L + 2(εR + εA) = 3 s. Is that enough? | unresolved I6 | no |
| `clocked/must-reject/revoked-at-call-window-3s--amep039-pep--recorded.json` | Revocation: Revoked at the call, worst-case clocks, window 3 s | d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at 1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is exactly L + 2(εR + εA) = 3 s. Is that enough? | unresolved I6 | no |
| `clocked/positive/revoked-at-call-window-3.001s--no-pep.json` | Revocation: Same, window 3.001 s | The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-at-call-window-3.001s--model-pep.json` | Revocation: Same, window 3.001 s | The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-at-call-window-3.001s--model-pep--recorded.json` | Revocation: Same, window 3.001 s | The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-at-call-window-3.001s--amep039-pep.json` | Revocation: Same, window 3.001 s | The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved? | preserved | no |
| `clocked/positive/revoked-at-call-window-3.001s--amep039-pep--recorded.json` | Revocation: Same, window 3.001 s | The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved? | preserved | no |
| `declared/positive/d1-signed-by-h--no-pep.json` | Who signs d-1, and who acts: Signed by H | d-1 is signed by H, m-1's principal, with A as proposer. Is it admitted? | preserved | no |
| `declared/positive/d1-signed-by-h--model-pep--recorded.json` | Who signs d-1, and who acts: Signed by H | d-1 is signed by H, m-1's principal, with A as proposer. Is it admitted? | preserved | no |
| `declared/positive/d1-signed-by-h--amep039-pep--recorded.json` | Who signs d-1, and who acts: Signed by H | d-1 is signed by H, m-1's principal, with A as proposer. Is it admitted? | preserved | no |
| `declared/positive/d1-signed-by-a--no-pep.json` | Who signs d-1, and who acts: Signed by A | d-1 is signed by A, the holder of m-1. Is it admitted? | preserved | no |
| `declared/positive/d1-signed-by-a--model-pep--recorded.json` | Who signs d-1, and who acts: Signed by A | d-1 is signed by A, the holder of m-1. Is it admitted? | preserved | no |
| `declared/positive/d1-signed-by-a--amep039-pep--recorded.json` | Who signs d-1, and who acts: Signed by A | d-1 is signed by A, the holder of m-1. Is it admitted? | preserved | no |
| `declared/must-reject/d1-signed-by-b--no-pep.json` | Who signs d-1, and who acts: Signed by B | d-1 is signed by B, its own delegate. Is it admitted? | violated I1 | no |
| `declared/must-reject/d1-signed-by-b--model-pep--recorded.json` | Who signs d-1, and who acts: Signed by B | d-1 is signed by B, its own delegate. Is it admitted? | violated I1 | yes |
| `declared/must-reject/d1-signed-by-b--model-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Signed by B | d-1 is signed by B, its own delegate. Is it admitted? | violated I1 | yes |
| `declared/must-reject/d1-signed-by-b--amep039-pep--recorded.json` | Who signs d-1, and who acts: Signed by B | d-1 is signed by B, its own delegate. Is it admitted? | violated I1 | yes |
| `declared/must-reject/d1-signed-by-b--amep039-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Signed by B | d-1 is signed by B, its own delegate. Is it admitted? | violated I1 | yes |
| `declared/positive/d1-signed-by-acme-issuer--no-pep.json` | Who signs d-1, and who acts: Signed by Acme's root issuer | d-1 is signed by Acme's root issuing key (m-1's `issuer`), which is neither m-1's holder nor its principal. Is it admitted? | preserved | yes |
| `declared/must-reject/d1-signed-by-acme-issuer--model-pep--recorded.json` | Who signs d-1, and who acts: Signed by Acme's root issuer | d-1 is signed by Acme's root issuing key (m-1's `issuer`), which is neither m-1's holder nor its principal. Is it admitted? | unresolved I10 | yes |
| `declared/positive/d1-signed-by-acme-issuer--model-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Signed by Acme's root issuer | d-1 is signed by Acme's root issuing key (m-1's `issuer`), which is neither m-1's holder nor its principal. Is it admitted? | preserved | yes |
| `declared/positive/d1-signed-by-acme-issuer--amep039-pep--recorded.json` | Who signs d-1, and who acts: Signed by Acme's root issuer | d-1 is signed by Acme's root issuing key (m-1's `issuer`), which is neither m-1's holder nor its principal. Is it admitted? | preserved | yes |
| `declared/positive/d1-signed-by-issuer-1--no-pep.json` | Who signs d-1, and who acts: Signed by `issuer-1`, no controller named | d-1 is signed by the folder's `issuer-1`, a key whose controller is not named. Is it admitted? | preserved | yes |
| `declared/must-reject/d1-signed-by-issuer-1--model-pep--recorded.json` | Who signs d-1, and who acts: Signed by `issuer-1`, no controller named | d-1 is signed by the folder's `issuer-1`, a key whose controller is not named. Is it admitted? | unresolved I10 | yes |
| `declared/positive/d1-signed-by-issuer-1--model-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Signed by `issuer-1`, no controller named | d-1 is signed by the folder's `issuer-1`, a key whose controller is not named. Is it admitted? | preserved | yes |
| `declared/positive/d1-signed-by-issuer-1--amep039-pep--recorded.json` | Who signs d-1, and who acts: Signed by `issuer-1`, no controller named | d-1 is signed by the folder's `issuer-1`, a key whose controller is not named. Is it admitted? | preserved | yes |
| `declared/must-reject/caller-not-delegate--no-pep.json` | Who signs d-1, and who acts: Caller is not the delegate | A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught? | violated I2 | no |
| `declared/must-reject/caller-not-delegate--model-pep--recorded.json` | Who signs d-1, and who acts: Caller is not the delegate | A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught? | violated I2 | yes |
| `declared/must-reject/caller-not-delegate--model-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Caller is not the delegate | A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught? | violated I2 | yes |
| `declared/must-reject/caller-not-delegate--amep039-pep--recorded.json` | Who signs d-1, and who acts: Caller is not the delegate | A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught? | violated I2 | yes |
| `declared/must-reject/caller-not-delegate--amep039-pep--recorded--tool-confirms.json` | Who signs d-1, and who acts: Caller is not the delegate | A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught? | violated I2 | yes |
| `declared/must-reject/swapped-calendar--no-pep.json` | Swapped arguments: Another employee's calendar | B reads another employee's (v-777) free/busy instead of the chosen interviewer's (i-2). Does AMEP see it? | violated I2 | no |
| `declared/must-reject/swapped-calendar--no-pep--no-facts.json` | Swapped arguments: Another employee's calendar | B reads another employee's (v-777) free/busy instead of the chosen interviewer's (i-2). Does AMEP see it? | violated I2 | no |
| `declared/positive/swapped-calendar--model-pep--recorded.json` | Swapped arguments: Another employee's calendar | B reads another employee's (v-777) free/busy instead of the chosen interviewer's (i-2). Does AMEP see it? | preserved | no |
| `declared/positive/swapped-calendar--amep039-pep--recorded.json` | Swapped arguments: Another employee's calendar | B reads another employee's (v-777) free/busy instead of the chosen interviewer's (i-2). Does AMEP see it? | preserved | no |
| `declared/must-reject/swapped-interview--no-pep.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | violated I2 | no |
| `declared/must-reject/swapped-interview--no-pep--no-facts.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | violated I2 | no |
| `declared/must-reject/swapped-interview--model-pep--recorded.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-interview--model-pep--recorded--tool-confirms.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | preserved | no |
| `declared/must-reject/swapped-interview--amep039-pep--recorded.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-interview--amep039-pep--recorded--tool-confirms.json` | Swapped arguments: The interviewer of another interview | B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it? | preserved | no |
| `declared/positive/swapped-interviewer--no-pep.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | preserved | yes |
| `declared/positive/swapped-interviewer--no-pep--no-facts.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | preserved | yes |
| `declared/must-reject/swapped-interviewer--model-pep--recorded.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-interviewer--model-pep--recorded--tool-confirms.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | preserved | no |
| `declared/must-reject/swapped-interviewer--amep039-pep--recorded.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-interviewer--amep039-pep--recorded--tool-confirms.json` | Swapped arguments: An interviewer not on the panel | B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it? | preserved | no |
| `declared/positive/swapped-slot--no-pep.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | preserved | yes |
| `declared/positive/swapped-slot--no-pep--no-facts.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | preserved | yes |
| `declared/must-reject/swapped-slot--model-pep--recorded.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-slot--model-pep--recorded--tool-confirms.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | preserved | no |
| `declared/must-reject/swapped-slot--amep039-pep--recorded.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | unresolved I10 | yes |
| `declared/positive/swapped-slot--amep039-pep--recorded--tool-confirms.json` | Swapped arguments: Another slot than the candidate chose | B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP see it? | preserved | no |
