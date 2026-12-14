import MatchTarget
noncomputable section
namespace MatchTarget
open OAI.Computability.VPVNP.WireTensor
universe u

def Trade (k : Type u) [Field k] : Prop :=
  ∃ r : ℝ, 0.8871777730410993 < r ∧ r < 0.8871777730410994 ∧ 53*r^3-95*r^2+73*r-27=0 ∧
  ∀ (m q : ℕ) (T S : Fin m → Profile),
    ((∃ f : Equiv.Perm (Fin m), ∀ i, (S (f i)).1 = (T i).1) ∧
     (∃ g : Equiv.Perm (Fin m), ∀ i, (S (g i)).2.1 = (T i).2.1) ∧
     (∃ h : Equiv.Perm (Fin m), ∀ i, (S (h i)).2.2 = (T i).2.2) ∧
     ∀ i j, (T i).1 + (T i).2.1 + (T i).2.2 = (S j).1 + (S j).2.1 + (S j).2.2) →
    2 ≤ m → 2 ≤ q → ∀ W : Four k,
    let E := fun (i j : Fin 4) => wire (k := k) i j (Fin q)
    let pair := fun (i j l h : Fin 4) => tensorProduct (E i j) (E l h)
    let block := fun (p : Profile) =>
      tensorProduct (tensorProduct (tensorPowerFin p.1 (pair 0 1 2 3))
        (tensorPowerFin p.2.1 (pair 0 3 1 2))) (tensorPowerFin p.2.2 (pair 0 2 1 3))
    let P := assemble k m (fun i => block (S i))
    let Q := assemble k m (fun i => block (T i))
    let R := fun (U V : Four k) => sSup {v : ℝ | ∃ l j : ℕ, 0 < l ∧
      Restricts (tensorPowerFin l U) (tensorPowerFin j V) ∧ v = (j:ℝ) / l}
    r ≤ R P Q ∧ r ≤ R Q P ∧
    r ≤ R (directSum P W) (directSum Q W) ∧ r ≤ R (directSum Q W) (directSum P W)
end MatchTarget
