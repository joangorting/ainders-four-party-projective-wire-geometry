import Sharp
import CrownJewel1OAIBridge

namespace Sharp
open Real OAI.Computability.VPVNP.WireTensor

theorem spectral_floor {k : Type*} [Field k] (F : SpectralPoint k (Fin 4))
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : poly s = 0)
    (x y z X Y Z : ι → ℝ) (hx : Same x X) (hy : Same y Y) (hz : Same z Z)
    (e : ∀ i j, x i + y i + z i = X j + Y j + Z j) :
    let a := F.wireDistance 0 1 + F.wireDistance 2 3
    let b := F.wireDistance 3 0 + F.wireDistance 1 2
    let c := F.wireDistance 0 2 + F.wireDistance 1 3
    rate s * log (∑ i, exp (a*x i+b*y i+c*z i)) ≤
      log (∑ i, exp (a*X i+b*Y i+c*Z i)) := by
  obtain ⟨ha,hb,hc,qa,qb,qc⟩ := CrownJewel1OAIBridge.spectralPoint_wireDistance_matching_acute F
  exact unsorted _ _ _ _ ha hb hc qa qb qc h hs hp _ _ _ _ _ _ hx hy hz e

#print axioms spectral_floor
end Sharp
