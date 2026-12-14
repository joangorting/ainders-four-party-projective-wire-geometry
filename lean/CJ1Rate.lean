import Rate
import CrownJewel1
import CrownJewel1OAIBridge

/-! Concrete four-party tensors, prices, caps and exact operational rates.
A,B,C,D are respectively 0,1,2,3. All local maps act separately at the four parties. -/

noncomputable section
namespace CJ1Rate

open OAI.Computability.VPVNP WireTensor RestrictionClass ExactRate
universe u
abbrev Party := Fin 4
abbrev Four (k : Type u) := Tensor.{u,0,0} k Party
variable (k : Type u) [Field k]
local infixl:70 " ⊠ " => tensorProduct
local infixl:65 " ⊞ " => directSum

def X (q : ℕ) : Four k := wire 0 1 (Fin q) ⊠ wire 2 3 (Fin q)
def Y (q : ℕ) : Four k := wire 0 3 (Fin q) ⊠ wire 1 2 (Fin q)
def Z (q : ℕ) : Four k := wire 0 2 (Fin q) ⊠ wire 1 3 (Fin q)
def U (q : ℕ) : Four k :=
  X k q ⊠ X k q ⊠ Y k q ⊞ Y k q ⊠ Y k q ⊠ Z k q ⊞ Z k q ⊠ Z k q ⊠ X k q
def V (q : ℕ) : Four k :=
  X k q ⊠ Y k q ⊠ Y k q ⊞ Y k q ⊠ Z k q ⊠ Z k q ⊞ Z k q ⊠ X k q ⊠ X k q
def chain : Four k := wire 0 1 (Fin 2) ⊠ wire 1 2 (Fin 3) ⊠ wire 2 3 (Fin 5)
def U' (q : ℕ) : Four k := U k q ⊠ chain k
def V' (q : ℕ) : Four k := V k q ⊠ chain k

/-- At each site select the same binary coordinate on every incident wire.
The surviving coefficients force equality successively along AB, BC, CD. -/
theorem chain_two : suppliesTwo (chain k) := by
  classical
  let W : Four k := wire 0 1 (Fin 2) ⊠ wire 1 2 (Fin 2) ⊠ wire 2 3 (Fin 2)
  have hc : Restricts (chain k) W :=
    ((Restricts.refl _).tensorProduct (wire_restricts_of_le 1 2 (by decide : 2 ≤ 3))).tensorProduct
      (wire_restricts_of_le 2 3 (by decide : 2 ≤ 5))
  apply hc.trans
  let sel (j : Party) (i : Fin 2) : W.Basis j :=
    (((fun _ => i, fun _ => i), (fun _ => i, fun _ => i)), (fun _ => i, fun _ => i))
  refine ⟨_, (applyLocal_pullback sel W.coeff).trans ?_⟩
  funext x
  change Party → Fin 2 at x
  have he : (∃ i : Fin 2, ∀ j, x j = i) ↔ x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 := by
    constructor
    · rintro ⟨_,h⟩
      exact ⟨(h 0).trans (h 1).symm, (h 1).trans (h 2).symm, (h 2).trans (h 3).symm⟩
    · rintro ⟨ha,hb,hc'⟩
      refine ⟨x 3, fun j => ?_⟩
      fin_cases j
      · exact ha.trans (hb.trans hc')
      · exact hb.trans hc'
      · exact hc'
      · rfl
  simp only [W, sel, tensorProduct, wire, diagonal, he]
  split_ifs <;> simp_all

variable {k}
variable {S T : Four k} {a b c d : ℕ}

/-- An interval in the restriction order. Natural numbers here are diagonal tensors. -/
def betweenDiags (S : Four k) (a b : ℕ) : Prop :=
  (a : RestrictionClass k Party) ≤ ofTensor S ∧ ofTensor S ≤ (b : RestrictionClass k Party)

theorem betweenDiags.product (hs : betweenDiags S a b) (ht : betweenDiags T c d) :
    betweenDiags (S ⊠ T) (a*c) (b*d) := by
  have hm {x y z w : RestrictionClass k Party} (h : x ≤ y) (g : z ≤ w) :
      x*z ≤ y*w := by
    apply (orderBounds.mul_mono x g).trans
    rw [mul_comm x, mul_comm y]
    exact orderBounds.mul_mono w h
  simp only [betweenDiags, Nat.cast_mul, ofTensor_tensorProduct]
  exact ⟨hm hs.1 ht.1, hm hs.2 ht.2⟩

theorem betweenDiags.sum (hs : betweenDiags S a b) (ht : betweenDiags T c d) :
    betweenDiags (S ⊞ T) (a+c) (b+d) := by
  simp only [betweenDiags, Nat.cast_add, ofTensor_directSum]
  exact ⟨orderBounds.add_mono hs.1 ht.1, orderBounds.add_mono hs.2 ht.2⟩

theorem betweenDiags.prices (hs : betweenDiags S a b) (F : SpectralPoint k Party) :
    (a : ℝ) ≤ (F.value S : ℝ) ∧ (F.value S : ℝ) ≤ (b : ℝ) := by
  have hm := ofSpectralPoint_monotone F
  simpa only [map_natCast, ofSpectralPoint_ofTensor] using And.intro (hm hs.1) (hm hs.2)

theorem betweenDiags.two (hs : betweenDiags S 3 b) : suppliesTwo S := by
  have h : (2 : RestrictionClass k Party) ≤ (3 : RestrictionClass k Party) := by
    have hadd : (2 : RestrictionClass k Party) + 1 = 3 := by norm_num
    simpa only [add_zero, hadd] using orderBounds.add_mono (le_refl (2 : RestrictionClass k Party))
      (orderBounds.zero_le (1 : RestrictionClass k Party))
  exact (ofTensor_le_iff _ _).mp (h.trans hs.1)

variable (k)
theorem wire_bounds (i j : Party) {n : ℕ} (hn : 1 ≤ n) :
    betweenDiags (wire (k := k) i j (Fin n)) 1 n := by
  rw [betweenDiags, Nat.cast_one, ← ofTensor_unit]
  exact ⟨(ofTensor_le_iff _ _).mpr ((wire_restricts_of_le i j hn).trans (wire_one i j).2),
    (ofTensor_le_iff _ _).mpr (diagonal_restricts_wire i j (Fin n))⟩

theorem chain_bounds : betweenDiags (chain k) 2 30 := by
  have h := ((wire_bounds k 0 1 (by decide : 1 ≤ 2)).product
    (wire_bounds k 1 2 (by decide : 1 ≤ 3))).product (wire_bounds k 2 3 (by decide : 1 ≤ 5))
  exact ⟨(ofTensor_le_iff _ _).mpr (chain_two k), h.2⟩

theorem tensor_bounds {q : ℕ} (hq : 2 ≤ q) :
    betweenDiags (U k q) 3 (3*q^6) ∧ betweenDiags (V k q) 3 (3*q^6) := by
  have w (i j : Party) := wire_bounds k i j (show 1 ≤ q by omega)
  have hx : betweenDiags (X k q) 1 (q*q) := (w 0 1).product (w 2 3)
  have hy : betweenDiags (Y k q) 1 (q*q) := (w 0 3).product (w 1 2)
  have hz : betweenDiags (Z k q) 1 (q*q) := (w 0 2).product (w 1 3)
  rw [show 3*q^6 = q*q*(q*q)*(q*q) + q*q*(q*q)*(q*q) + q*q*(q*q)*(q*q) by ring]
  exact ⟨(((hx.product hx).product hy).sum ((hy.product hy).product hz)).sum
      ((hz.product hz).product hx),
    (((hx.product hy).product hy).sum ((hy.product hz).product hz)).sum
      ((hz.product hx).product hx)⟩

variable {k}
theorem concrete_7_4 (F : SpectralPoint k Party) {q : ℕ} (hq : 2 ≤ q) :
    let P := (F.value (U k q) : ℝ)
    let Q := (F.value (V k q) : ℝ)
    CrownJewel1.lambdaConst * Q^13 ≤ P^14 ∧ CrownJewel1.lambdaConst * P^13 ≤ Q^14 := by
  let a := F.wireDistance 0 1 + F.wireDistance 2 3
  let b := F.wireDistance 3 0 + F.wireDistance 1 2
  let c := F.wireDistance 0 2 + F.wireDistance 1 3
  have hn : 0 < q := by omega
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hn
  have hx : (F.value (X k q) : ℝ) = (q : ℝ) ^ a := by
    rw [X, F.value_tensorProduct, NNReal.coe_mul,
      F.value_wire_eq_rpow _ _ hn, F.value_wire_eq_rpow _ _ hn, ← Real.rpow_add hq0]
  have hy : (F.value (Y k q) : ℝ) = (q : ℝ) ^ b := by
    rw [Y, F.value_tensorProduct, NNReal.coe_mul,
      F.value_wire_eq_rpow _ _ hn, F.value_wire_eq_rpow _ _ hn, ← Real.rpow_add hq0,
      F.wireDistance_comm 0 3]
  have hz : (F.value (Z k q) : ℝ) = (q : ℝ) ^ c := by
    rw [Z, F.value_tensorProduct, NNReal.coe_mul,
      F.value_wire_eq_rpow _ _ hn, F.value_wire_eq_rpow _ _ hn, ← Real.rpow_add hq0]
  have hu : (F.value (U k q) : ℝ) =
      (q : ℝ)^(2*a+b) + (q : ℝ)^(2*b+c) + (q : ℝ)^(2*c+a) := by
    simp only [U, F.value_directSum, F.value_tensorProduct, NNReal.coe_add, NNReal.coe_mul,
      hx, hy, hz, ← Real.rpow_add hq0, two_mul]
  have hv : (F.value (V k q) : ℝ) =
      (q : ℝ)^(a+2*b) + (q : ℝ)^(b+2*c) + (q : ℝ)^(c+2*a) := by
    simp only [V, F.value_directSum, F.value_tensorProduct, NNReal.coe_add, NNReal.coe_mul,
      hx, hy, hz, ← Real.rpow_add hq0, two_mul, add_assoc]
  dsimp only
  rw [hu,hv]
  exact CrownJewel1OAIBridge.spectralPoint_theorem_7_4_unconditional F
    (show 1 < (q : ℝ) by exact_mod_cast (show 1 < q by omega))

def basicBound (q : ℕ) : ℝ :=
  13/14 + Real.log CrownJewel1.lambdaConst / (14 * Real.log (3*(q : ℝ)^6))
def primedBound (q : ℕ) : ℝ :=
  13/14 + Real.log (2*CrownJewel1.lambdaConst) / (14 * Real.log (90*(q : ℝ)^6))

theorem with_chain (A : Four k) (ha : suppliesTwo A) : suppliesTwo (A ⊠ chain k) := by
  have hc : 1 ≤ ofTensor (chain k) := by simpa using supply_labels (chain_two k) 1
  have hh := orderBounds.mul_mono (ofTensor A) hc
  rw [mul_one] at hh
  exact (ofTensor_le_iff _ _).mp (((ofTensor_le_iff _ _).mpr ha).trans hh)

/-- One oriented instance, with the caps and auxiliary resources proved inside Lean. -/
theorem directional {q : ℕ} (hs : betweenDiags S 3 (3*q^6)) (ht : betweenDiags T 3 (3*q^6))
    (h : ∀ F : SpectralPoint k Party, CrownJewel1.lambdaConst * (F.value T : ℝ)^13 ≤
      (F.value S : ℝ)^14) :
    basicBound q ≤ rate S T ∧ primedBound q ≤ rate (S ⊠ chain k) (T ⊠ chain k) := by
  have cap (F : SpectralPoint k Party) : (F.value T : ℝ) ≤ 3*(q : ℝ)^6 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using (ht.prices F).2
  constructor
  · apply lower hs.two ht.two
    intro F
    exact CrownJewel1.corollary_7_5_explicit_rate_lower_bound
      (zero_lt_one.trans (value_gt_one hs.two F)) (value_gt_one ht.two F) (cap F) (h F)
  · apply lower (with_chain S hs.two) (with_chain T ht.two)
    intro F
    have hg : 2 ≤ (F.value (chain k) : ℝ) ∧ (F.value (chain k) : ℝ) ≤ 30 := by
      simpa only [Nat.cast_ofNat] using (chain_bounds k).prices F
    have hT := value_gt_one ht.two F
    have hT0 := zero_lt_one.trans hT
    have hbig : 1 < (F.value (chain k) : ℝ) * (F.value T : ℝ) := by
      exact one_lt_mul_of_le_of_lt (by linarith [hg.1]) hT
    have hcap : (F.value (chain k) : ℝ) * (F.value T : ℝ) ≤ 90*(q : ℝ)^6 := by
      exact (mul_le_mul hg.2 (cap F) hT0.le (by norm_num)).trans_eq (by ring)
    rw [priceRatio, F.value_tensorProduct, F.value_tensorProduct, NNReal.coe_mul,
      NNReal.coe_mul, mul_comm (F.value S : ℝ), mul_comm (F.value T : ℝ)]
    exact CrownJewel1.corollary_7_5_primed_rate_lower_bound
      (zero_lt_one.trans (value_gt_one hs.two F)) hT0 hg.1 hbig hcap (h F)

variable (k)
/-- Corollary 7.5 for (2.1), with no assumptions about prices, curvature or overhead. -/
theorem corollary_7_5 (q : ℕ) (hq : 2 ≤ q) :
    basicBound q ≤ rate (U k q) (V k q) ∧ basicBound q ≤ rate (V k q) (U k q) ∧
    primedBound q ≤ rate (U' k q) (V' k q) ∧ primedBound q ≤ rate (V' k q) (U' k q) := by
  obtain ⟨hu,hv⟩ := tensor_bounds k hq
  have fwd := directional hu hv (fun F => (concrete_7_4 F hq).1)
  have rev := directional hv hu (fun F => (concrete_7_4 F hq).2)
  exact ⟨fwd.1,rev.1,fwd.2,rev.2⟩

end CJ1Rate
#print axioms CJ1Rate.chain_two
#print axioms CJ1Rate.betweenDiags.product
#print axioms CJ1Rate.betweenDiags.sum
#print axioms CJ1Rate.betweenDiags.prices
#print axioms CJ1Rate.betweenDiags.two
#print axioms CJ1Rate.wire_bounds
#print axioms CJ1Rate.chain_bounds
#print axioms CJ1Rate.tensor_bounds
#print axioms CJ1Rate.concrete_7_4
#print axioms CJ1Rate.with_chain
#print axioms CJ1Rate.directional
#print axioms CJ1Rate.corollary_7_5
