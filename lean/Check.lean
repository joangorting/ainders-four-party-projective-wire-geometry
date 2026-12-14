import MatchTarget
import Envelope

open MatchPrice
universe u

theorem matching_sum (k : Type u) [Field k] (n : ℕ) (B : Fin n → MatchTarget.Four k) :
    MatchTarget.assemble k n B = sumRows k n B := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MatchTarget.assemble,sumRows,ih]

theorem matching_geometry (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    MatchTarget.Rays k := rays hp

theorem matching_limit (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    MatchTarget.Law k := by
  intro m n hm hn S T x y z ht
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  simp only [matching_sum]
  exact law hp S T hm hn ht

#print axioms matching_sum
#print axioms matching_geometry
#print axioms matching_limit
