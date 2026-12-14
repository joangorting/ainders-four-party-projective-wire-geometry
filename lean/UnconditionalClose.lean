import OAI.Hierarchy.Flat
import Discharge
import Kite
import Check
import Paper3NonAttainment

/-!
# Unconditional Plane Discharge (`--plane`)

Plugs `OAI.Hierarchy.HasSpectralFlat.plane k` from pinned `OAI/Hierarchy/Flat.lean`
into every top-level theorem of Unified Paper 3, removing the final geometric premise
over every field `k`.
-/

namespace UnifiedPaper3
universe u

theorem closed_six_wire_geometry (k : Type u) [Field k] : TestSix.Law k :=
  AnchorProof.six k (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_six_wire_limit (k : Type u) [Field k] : TestSix.LimitLaw k :=
  AnchorProof.limit k (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_kite_octic (k : Type u) [Field k] : TestSix.KiteLaw k :=
  Kite.result k (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_matching_geometry (k : Type u) [Field k] : MatchTarget.Rays k :=
  matching_geometry k (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_matching_limit (k : Type u) [Field k] : MatchTarget.Law k :=
  matching_limit k (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_operational_nonattainment (k : Type u) [Field k]
    {m n : ℕ} [NeZero m] [NeZero n] (S : MatchPrice.Rows m) (T : MatchPrice.Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : MatchPrice.cover T)
    {r : ℝ} (hr : 53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 = 0) :
    ¬ Filter.Tendsto (MatchPrice.R k S T) Filter.atTop (nhds r) :=
  Paper3NonAttainment.operational_exclusion k (OAI.Hierarchy.HasSpectralFlat.plane k) S T hm hn ht hr

end UnifiedPaper3

#print axioms OAI.Hierarchy.HasSpectralFlat.plane
#print axioms UnifiedPaper3.closed_six_wire_geometry
#print axioms UnifiedPaper3.closed_six_wire_limit
#print axioms UnifiedPaper3.closed_kite_octic
#print axioms UnifiedPaper3.closed_matching_geometry
#print axioms UnifiedPaper3.closed_matching_limit
#print axioms UnifiedPaper3.closed_operational_nonattainment
