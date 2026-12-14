import AgentActivity.Revocation

/-!
# Revocation in the scenario

**In brief.** The scenario's m-1 and d-1 with status services. A status as of
the call is stale for T's later booking; revoking m-1 between the call and the
booking is violated, or unresolved on silent clocks, or preserved inside a 60 s
window; and the three cases AMEP's vectors miss: revoking d-1, a status from a
key with no standing, and stale vs unfetched vs failed.

m-1 (H's mandate to A, issued by the authority) and d-1 (A's delegation to B,
signed by H) each name a status service. B's call i-4 is at 1500 s, signed by
B's host; T's booking (its effect) at 1501 s, observed by the calendar. Each key
declares a clock skew of 0.1 s. Times are milliseconds. The statuses are dated
1501.3 s: since AMEP 0.3.8 a status from another party must be dated after the
action by more than the two keys' summed skew (0.2 s), so 1501.2 s no longer
does.

The guards show, in order:
1. the correct run, with statuses fetched after the effect, is `preserved`;
2. a status fetched at the call only is stale for the effect (AMEP rule 3): the
   PEP's check at the call is not the evidence the packet needs;
3. revoking m-1 between the call and the effect is `violated` (cascade); with
   undeclared skews of different operators it is `unresolved` (ordering); with a
   60 s propagation window it is `preserved`, `within_window`;
4. the three cases missing from AMEP's vectors:
   (a) revoking d-1, the middle hop;
   (b) a status signed by an issuer key with no standing over the grant;
   (c) a stale status, a status nobody fetched, and a failed fetch.
-/

namespace AgentActivity.Revocation.UseCase
open AgentActivity.Revocation

def acmeStatus : String := "https://auth.acme.example/status"

def keys (skew : Option Ms := some 100) : List Key :=
  [ ⟨"issuer-acme", ["issuer"], some "op:acme", skew, none, none, none, [], none⟩,
    ⟨"h-1", ["issuer"], some "op:acme", skew, none, none, none, [], none⟩,                      -- H signs d-1
    ⟨"status-acme", ["issuer"], some "op:acme-status", skew, some acmeStatus, none, none, [], none⟩,
    ⟨"host-b", ["host"], some "op:acme-agents", skew, none, none, none, [], none⟩,
    ⟨"cal-1", ["observer"], some "op:calendar", skew, none, none, none, [], none⟩,
    ⟨"issuer-other", ["issuer"], some "op:other", skew, some "https://other.example/status", none, none, [], none⟩ ]

def m1 (window : Option Ms := none) : Node :=
  { id := "m-1", signer := "issuer-acme", exp := some (sec 5000), window, statusRef := some acmeStatus }

def d1 : Node :=
  { id := "d-1", parent := some "m-1", signer := "h-1", exp := some (sec 4000), statusRef := some acmeStatus }

def tCall : Ms := 1500000
def tBook : Ms := 1501000

def status (target : String) (asOf : Ms) (kid := "status-acme") (revokedAt : Option Ms := none) : Status :=
  { target, asOf, revokedAt, kid }

/-- Statuses fetched after the booking, from the named service. -/
def freshStatuses : List Status := [status "m-1" 1501300, status "d-1" 1501300]

def run (sts : List Status := freshStatuses) (revs : List Revocation := []) (window : Option Ms := none)
    (skew : Option Ms := some 100) (failed : List String := []) : Packet :=
  { keys := keys skew, nodes := [m1 window, d1], authority := "d-1", revocations := revs,
    statuses := sts, invocation := ⟨tCall, "host-b"⟩, effects := [⟨tBook, "cal-1"⟩],
    fetchFailed := failed }

/-! ### 1. The correct run -/

def correct := run
#guard correct.verdict == .preserved none
#guard correct.verdictExt == .preserved none

/-- The PEP's check holds for the correct run, so `pep_prevents` applies. -/
example : correct.PepChecked := by decide
example : correct.verdictWith ext ≠ .violated .I6 ∧ ∀ g, correct.verdictWith ext ≠ .unresolved .I7 g :=
  pep_prevents correct ext (by decide) (by decide) rfl (by decide) (by decide)

/-! ### 2. A status as of the call only -/

def atCallOnly := run (sts := [status "m-1" tCall, status "d-1" tCall])
#guard atCallOnly.verdict == .unresolved .I7 .statusMissing
#guard atCallOnly.verdictExt == .unresolved .I7 .statusStale

/-! ### 3. Revoking the mandate mid-action -/

def revokeM1 : Revocation := ⟨"m-1", 1500500, some "status-acme", true, none⟩

-- the cascade: d-1 is not revoked, but its parent is, before the booking
def m1Revoked := run (revs := [revokeM1])
#guard m1Revoked.verdict == .violated .I6
-- the same with no declared skews: different operators, 5 s each, so 0.5 s apart can't be ordered
def m1RevokedSilentClocks := run (revs := [revokeM1]) (skew := none)
#guard m1RevokedSilentClocks.verdict == .unresolved .I6 .ordering
-- with a 60 s propagation window on m-1, the booking is inside it
def m1RevokedWindow := run (revs := [revokeM1]) (window := some (sec 60))
#guard m1RevokedWindow.verdict == .preserved (some ⟨"m-1", 1500500, sec 60⟩)

/-! ### 4a. Revoking d-1, the middle hop (no AMEP vector targets a delegation) -/

def d1Revoked := run (revs := [⟨"d-1", 1500500, some "status-acme", true, none⟩])
#guard d1Revoked.verdict == .violated .I6
-- through a status, too
def d1RevokedByStatus := run (sts := [status "m-1" 1501300, status "d-1" 1501300 (revokedAt := some 1500500)])
#guard d1RevokedByStatus.verdict == .violated .I6

/-! ### 4b. A status from a key with no standing over the grant

`issuer-other` holds role `issuer`, so AMEP counts its statuses for any node.
With no status from the service the nodes name, AMEP still finds the status rule
met; under the status-service extension (`statusService`) the statuses don't count. The reverse case is a
denial of service: a revocation shown by a key with no standing. -/

def otherStatuses := run (sts := [status "m-1" 1501300 "issuer-other", status "d-1" 1501300 "issuer-other"])
#guard otherStatuses.verdict == .preserved none
#guard otherStatuses.verdictExt == .unresolved .I7 .statusNone

def otherRevokes := run (sts := freshStatuses ++ [status "m-1" 1501300 "issuer-other" (revokedAt := some 1400000)])
#guard otherRevokes.verdict == .violated .I6
#guard otherRevokes.verdictExt == .preserved none

/-! ### 4c. Stale, unfetched, failed: one gap in AMEP, three under the extension -/

def stale := run (sts := [status "m-1" 1499000, status "d-1" 1501300])
def unfetched := run (sts := [status "d-1" 1501300])
def fetchFailed := run (sts := [status "d-1" 1501300]) (failed := ["m-1"])

#guard stale.verdict == .unresolved .I7 .statusMissing
#guard unfetched.verdict == .unresolved .I7 .statusMissing
#guard fetchFailed.verdict == .unresolved .I7 .statusMissing

#guard stale.verdictExt == .unresolved .I7 .statusStale
#guard unfetched.verdictExt == .unresolved .I7 .statusNone
#guard fetchFailed.verdictExt == .unresolved .I7 .statusFetchFailed

end AgentActivity.Revocation.UseCase
