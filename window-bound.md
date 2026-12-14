# The window bound (AMEP §5.12.1, propagation window)

*Independent work: not part of AMEP, not endorsed by AMEP's author, and not a work
product of the [W3C Agent Identity Registry Protocol Community Group](https://www.w3.org/community/agent-identity/), which has not adopted AMEP.*

## The bound

A revocable node's propagation window `w` must satisfy

    w > L + 2(ε₁ + ε₂)        (strict)

where `L` is the most time the performer takes to execute a call after the PEP
allowed it, and ε₁, ε₂ are the `clock_skew`s that the revoker's key and the
performer's key declare. Then an honest run, whose revocation arrives while a
call it no longer covers is in flight, leaves `preserved` evidence: the effect
falls inside the revocation's window, not after it, and never unordered.

Why twice the skews: each reported time may be off by its key's skew, which
uses ε₁ + ε₂ once. The verifier then asks for a margin of ε₁ + ε₂ on top
before it orders two times from different keys (§5.12.2). A window of only
`L + ε₁ + ε₂` absorbs the clock error but leaves the effect inside the
verifier's ordering band, which gives `unresolved` (I6).

Both keys must declare a skew. Where the bound rests on AMEP's default (keys of
different operators, a skew undeclared), AMEP holds the order open within what
the keys could still declare (up to 3600 s each; since 0.3.8, unchanged in
0.3.9), and no window (at most an hour) clears that.

## What is proved

The bound has two halves, and they belong to different parties.

**The run's half** is the PEP's and the performer's. `HiringRun.pep_latency_order`,
in `AgentActivity/HiringRun.lean`:

```lean
theorem pep_latency_order (P : Profile) (L : Time) (tr : List Ev)
    (hA : Runtime.Machine.AdmittedFrom Monotone [] tr) :
    let m := system { latency := some L, profile := P }
    let s := m.run m.init tr
    (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → Honoured P r rv →
        r.act.now ≤ rv.2.2) ∧
    (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧
        ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → Honoured P r rv → d.2 ≤ rv.2.2 + L)
```

and, for the model's profile, which honours every revocation
(`HiringRun.pep_latency_order_model`):

```lean
theorem pep_latency_order_model (L : Time) (tr : List Ev)
    (hA : Runtime.Machine.AdmittedFrom Monotone [] tr) :
    let m := system { latency := some L }
    let s := m.run m.init tr
    (∀ r ∈ s.invs, r.forwarded = true → ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → r.act.now ≤ rv.2.2) ∧
    (∀ d ∈ s.done, ∃ r ∈ s.invs, r.id = d.1 ∧ r.forwarded = true ∧
        ∀ rv ∈ s.revoked, rv.1 ∈ r.chain → d.2 ≤ rv.2.2 + L)
```

The premises, in AMEP terms:
- `system { latency := some L, profile := P }`: a PEP that checks each
  invocation's chain at the call (any profile `P`), and a performer that
  executes a forwarded invocation only within `L` of the call. `L` is a
  deadline the performer enforces; no AMEP member carries it.
- `AdmittedFrom Monotone`: the environment is admitted only if true time does
  not run backwards.
- `Honoured P r rv`: the revocation is one the PEP honours. In the core that is
  a revocation by a signer with standing over the node (AMEP 0.3.9 §5.12.5).
  Under `model`, any revocation.

The conclusion: every forwarded call is no later than any revocation of its
chain, and every execution is at most `L` after it, in true time.

**The evidence's half** is the verifier's. `Revocation.honest_no_I6`, in
`AgentActivity/Revocation.lean`:

```lean
theorem honest_no_I6 (p : Packet) (e : Ext) (L : Ms)
    (h : ∀ ev ∈ p.events e, ∀ a ∈ p.actions, p.HonestPair ev a L) :
    p.verdictWith e ≠ .violated .I6 ∧ ∀ g, p.verdictWith e ≠ .unresolved .I6 g
```

with the premise (`Revocation.Packet.HonestPair`):

```lean
def Packet.HonestPair (p : Packet) (ev : Event) (a : Action) (L : Ms) : Prop :=
  ∃ rT aT δR δA εR εA : Int,
    (p.key ev.kid).skew = some εR ∧ (p.key a.kid).skew = some εA ∧
    ev.r = rT + δR ∧ a.t = aT + δA ∧
    -εR ≤ δR ∧ δR ≤ εR ∧ -εA ≤ δA ∧ δA ≤ εA ∧
    aT ≤ rT + L ∧ L + 2 * (εR + εA) < ev.node.window.getD 0
```

The premises, in AMEP terms, for each revocation event and each action (the
invocation and each effect) in the packet:
- `(p.key ev.kid).skew = some εR`, `(p.key a.kid).skew = some εA`: both keys
  declare `clock_skew` in the key set (§5.12.2).
- `ev.r = rT + δR`, `|δR| ≤ εR` (and likewise for the action): each reported
  time is within its key's declared skew of true time. The declarations are
  honest.
- `aT ≤ rT + L`: in true time, the action is at most `L` after the revocation.
  This is the run's half, `pep_latency_order`.
- `L + 2 * (εR + εA) < w`: the node declares `revocation.window` (§5.12.1)
  wider than the bound, strictly.

The conclusion: the verdict is neither `violated` nor `unresolved` on I6.

Times are in seconds in `HiringRun` and milliseconds (`Ms`) in `Revocation`.
All three theorems depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms`), and both files are imported by
`AgentActivity.lean`, so `lake build` checks them.

## What is checked, not proved

1. **The link between the halves.** `pep_latency_order` is about the run
   model's state. `honest_no_I6` is about a decoded packet. What joins them is
   that the packet `evidence` writes, as `AmepJson` decodes it, has the
   machine's times as each key reports them and the PEP's chain as its chain.
   That is checked on the runs, not proved: a proof would have to go through
   the JSON encoder and decoder (`HiringRun.evidence` and `AmepJson`).
2. **AMEP's own verifiers.** `honest_no_I6` is a theorem about the model's
   verdict (`verdictWith`), the model's reading of AMEP 0.3.9 §5.12. That
   reading agrees with AMEP's vectors (`lake exe amep-vectors`: 96 of 96 in
   scope). On the runs below it agreed with AMEP's Python and npm verifiers at
   0.3.7, 0.3.8 and 0.3.9 when the runs were made (tag `amep-runs-2026-12-09`).
3. **The deployment.** `HiringRun.Profile.admits`
   checks a deployment against the rule: every key declares a skew, and the
   window is wider than `L + 2(ε + ε)` for the largest declared ε.

## The tightness test

`HiringRun.revokedAtCall` and `HiringRun.worstClocks w` give the worst case. B's booking call i-4 is forwarded at true time 1500 s, and
H revokes d-1 at 1500 s, just after. T executes at 1501 s, which is the
revocation plus `L`, with `L` = 1 s. Every key declares `clock_skew` 0.5 s.
H's clock is 0.5 s slow and the calendar's 0.5 s fast, so the packet reports the
revocation at 1499.5 and the execution at 1501.5. The bound is
1 + 2(0.5 + 0.5) = 3 s.

| Window | Bound met? | Verdict (model, and AMEP's verifiers) | Files in `vectors/runs/clocked/` |
|---|---|---|---|
| 3 s | no: 3 is not > 3 | `unresolved` I6 | `must-reject/revoked-at-call-window-3s--*.json` |
| 3.001 s | yes | `preserved` | `positive/revoked-at-call-window-3.001s--*.json` |

Each window has five runs: `no-pep`, `model-pep`, `model-pep--recorded`,
`amep039-pep` and `amep039-pep--recorded`. The PEP allows the call in all of
them, so the packets differ only in the gate's records, and the verdict is the
same. The same rule gives `preserved` with a 5 s window in the in-flight runs
(`revoked-in-flight-skews-window-5s--*`). Without a window it gives
`unresolved` (`revoked-in-flight-skews-no-window--*`). With no skews declared,
it also gives `unresolved` (`../separate-operators/`).

## A note proposed to AMEP (not adopted)

The text below is offered for an informative note in AMEP §5.12.1. It is a
proposal only; AMEP has not adopted it.

> If every key declares its `clock_skew`, each declaration is honest, and the
> performer executes a call within L of the policy check, then a revocation
> that arrives while the call is in flight leaves `preserved` evidence whenever
> the node's window w satisfies w > L + 2(ε₁ + ε₂), where ε₁ and ε₂ are the
> revoker's and the performer's declared skews. A window of exactly
> L + 2(ε₁ + ε₂) can leave the action `unresolved` (I6). That the bound
> suffices, and the ordering the policy check gives the run, are proved in Lean
> in agent-action-model (`Revocation.honest_no_I6`, `HiringRun.pep_latency_order`).
> That the bound is tight is checked on a worst-case run, not proved: the runs
> at 3 s and 3.001 s are in its `vectors/runs/clocked/`.
