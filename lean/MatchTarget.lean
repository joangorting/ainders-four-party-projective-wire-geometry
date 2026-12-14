import OAI.Computability.VPVNP.TensorSpectralComparison
import OAI.Hierarchy.FlatPrices
open OAI.Computability.VPVNP.WireTensor Filter
open scoped Topology
noncomputable section
namespace MatchTarget
universe u

def Rays (k : Type u) [Field k] : Prop :=
  ∀ a b c : ℝ,
  (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a^2 ≤ b^2 + c^2 ∧ b^2 ≤ c^2 + a^2 ∧ c^2 ≤ a^2 + b^2) ↔
  ∃ (F : SpectralPoint k (Fin 4)) (s : ℝ), 0 ≤ s ∧
    a = s * (F.wireDistance 0 1 + F.wireDistance 2 3) ∧
    b = s * (F.wireDistance 0 3 + F.wireDistance 1 2) ∧
    c = s * (F.wireDistance 0 2 + F.wireDistance 1 3)

abbrev Profile := ℕ × ℕ × ℕ
abbrev Four (k : Type u) := Tensor.{u,0,0} k (Fin 4)
def assemble (k : Type u) [Field k] : (n : ℕ) → (Fin n → Four k) → Four k
  | 0, _ => diagonal (Fin 0)
  | n+1, B => directSum (B 0) (assemble k n (fun i => B i.succ))

def Law (k : Type u) [Field k] : Prop :=
  ∀ (m n : ℕ) (_ : 2 ≤ m) (_ : 2 ≤ n) (S : Fin m → Profile) (T : Fin n → Profile),
  let x := ∃ i, 0 < (T i).1
  let y := ∃ i, 0 < (T i).2.1
  let z := ∃ i, 0 < (T i).2.2
  (x ∧ y ∨ y ∧ z ∨ z ∧ x) →
  let cost := fun (a b c : ℝ) (p : Profile) => a*p.1 + b*p.2.1 + c*p.2.2
  let D := {r : ℝ | ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a^2 ≤ b^2+c^2 → b^2 ≤ c^2+a^2 → c^2 ≤ a^2+b^2 →
    ∀ j, ∃ i, r * cost a b c (T j) ≤ cost a b c (S i)}
  let E := fun (q : ℕ) (i j : Fin 4) => wire (k := k) i j (Fin q)
  let pair := fun (q : ℕ) (i j l h : Fin 4) => tensorProduct (E q i j) (E q l h)
  let block := fun (q : ℕ) (p : Profile) =>
    tensorProduct (tensorProduct (tensorPowerFin p.1 (pair q 0 1 2 3))
      (tensorPowerFin p.2.1 (pair q 0 3 1 2))) (tensorPowerFin p.2.2 (pair q 0 2 1 3))
  let R := fun q : ℕ => sSup {v : ℝ | ∃ l j : ℕ, 0 < l ∧
    Restricts (tensorPowerFin l (assemble k m (fun i => block q (S i))))
      (tensorPowerFin j (assemble k n (fun i => block q (T i)))) ∧ v = (j:ℝ) / l}
  IsGreatest D (sSup D) ∧ Tendsto R atTop (𝓝 (sSup D))
end MatchTarget
