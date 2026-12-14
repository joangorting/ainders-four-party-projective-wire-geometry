import LimitTarget
noncomputable section
namespace TestSix
open OAI.Computability.VPVNP.WireTensor Filter
open scoped Topology
universe u

def KiteLaw (k : Type u) [Field k] : Prop :=
  let S : Fin 4 → Graph := ![[(0,1),(0,1)],[(0,3),(0,3)],[(1,2)],[(2,3)]]
  let T : Fin 2 → Graph := ![[(0,2),(1,3),(0,1)],[]]
  let R := fun q : ℕ => sSup {z : ℝ | ∃ l j : ℕ, 0 < l ∧
    Restricts (tensorPowerFin l (flags k q 4 S)) (tensorPowerFin j (flags k q 2 T)) ∧ z = (j:ℝ)/l}
  ∃ M : ℝ, 0 < M ∧ M^8-50*M^6+1017*M^4-7720*M^2+1568=0 ∧
    Tendsto R atTop (𝓝 (2/(1+M)))
end TestSix
