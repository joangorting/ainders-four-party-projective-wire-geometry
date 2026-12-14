import Rays
import CJ1Rate

noncomputable section
namespace MatchPrice
open OAI.Computability.VPVNP.WireTensor RestrictionClass ExactRate CJ1Rate
universe u
variable {k : Type u} [Field k] {m n q : ℕ}

abbrev Row := ℕ × ℕ × ℕ
abbrev Rows (n : ℕ) := Fin n → Row
def cost (a b c : ℝ) (p : Row) : ℝ := a*p.1 + b*p.2.1 + c*p.2.2
def price (F : Pt k) := cost (A F) (B F) (C F)
def block (k : Type u) [Field k] (q : ℕ) (p : Row) : Four k :=
  tensorProduct (tensorProduct (tensorPowerFin p.1 (X k q)) (tensorPowerFin p.2.1 (Y k q)))
    (tensorPowerFin p.2.2 (Z k q))
def sumRows (k : Type u) [Field k] : (n : ℕ) → (Fin n → Four k) → Four k
  | 0, _ => diagonal (Fin 0)
  | n+1, B => directSum (B 0) (sumRows k n (fun i => B i.succ))
def flags (k : Type u) [Field k] (q : ℕ) (S : Rows m) : Four k :=
  sumRows k m (fun i => block k q (S i))

theorem sumRows_eval (F : Pt k) (B : Fin m → Four k) :
    (F.value (sumRows k m B) : ℝ) = ∑ i, (F.value (B i) : ℝ) := by
  induction m with
  | zero => simp [sumRows,F.value_diagonal_fin]
  | succ n ih =>
    rw [sumRows,F.value_directSum,NNReal.coe_add,ih,Fin.sum_univ_succ]

theorem pow_eval (F : Pt k) (n : ℕ) (T : Four k) :
    (F.value (tensorPowerFin n T) : ℝ) = (F.value T : ℝ)^n := by
  rw [← ofSpectralPoint_ofTensor,ofTensor_tensorPowerFin,map_pow,ofSpectralPoint_ofTensor]

theorem eval (F : Pt k) (S : Rows m) (hq : 2 ≤ q) :
    (F.value (flags k q S) : ℝ) = ∑ i, (q:ℝ)^(price F (S i)) := by
  have hn : 0 < q := by omega
  have h : 0 < (q:ℝ) := by exact_mod_cast hn
  rw [flags,sumRows_eval]
  apply Finset.sum_congr rfl
  intro i _
  simp only [block,F.value_tensorProduct,NNReal.coe_mul,pow_eval,X,Y,Z,
    F.value_wire_eq_rpow _ _ hn,price,cost,A,B,C,Real.rpow_add h,Real.rpow_mul_natCast h.le]

theorem pow_one_le {T : Four k} (h : 1 ≤ ofTensor T) (n : ℕ) :
    1 ≤ ofTensor (tensorPowerFin n T) := by
  rw [ofTensor_tensorPowerFin]
  induction n with
  | zero => exact le_of_eq (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ]
    exact ih.trans (by simpa using orderBounds.mul_mono (ofTensor T ^ n) h)

theorem block_one (k : Type u) [Field k] (hq : 2 ≤ q) (p : Row) :
    1 ≤ ofTensor (block k q p) := by
  have w (i j : Party) : 1 ≤ ofTensor (wire (k := k) i j (Fin q)) := by
    simpa only [Nat.cast_one] using (wire_bounds k i j (show 1 ≤ q by omega)).1
  have mul {S T : Four k} (hs : 1 ≤ ofTensor S) (ht : 1 ≤ ofTensor T) :
      1 ≤ ofTensor (tensorProduct S T) :=
    hs.trans (by simpa only [mul_one,ofTensor_tensorProduct] using orderBounds.mul_mono (ofTensor S) ht)
  exact mul (mul (pow_one_le (mul (w 0 1) (w 2 3)) p.1)
    (pow_one_le (mul (w 0 3) (w 1 2)) p.2.1)) (pow_one_le (mul (w 0 2) (w 1 3)) p.2.2)

theorem supplies (k : Type u) [Field k] (S : Rows m) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    suppliesTwo (flags k q S) := by
  have aux {l : ℕ} (T : Rows l) : (l : RestrictionClass k Party) ≤ ofTensor (flags k q T) := by
    induction l with
    | zero => rw [Nat.cast_zero]; exact orderBounds.zero_le _
    | succ n ih =>
      rw [flags,sumRows,ofTensor_directSum,Nat.cast_succ,add_comm]
      exact orderBounds.add_mono (block_one k hq (T 0)) (ih fun i => T i.succ)
  apply (ofTensor_le_iff _ _).mp
  rw [ofTensor_diagonal_fin]
  apply le_trans _ (aux S)
  have he := orderBounds.add_mono (le_refl ((2:ℕ) : RestrictionClass k Party))
    (orderBounds.zero_le ((m-2:ℕ) : RestrictionClass k Party))
  rw [add_zero,← Nat.cast_add, Nat.add_sub_of_le hm] at he
  exact he

def peak [NeZero m] (S : Rows m) (a b c : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => cost a b c (S i))
def high [NeZero m] (S : Rows m) (F : Pt k) : ℝ := peak S (A F) (B F) (C F)

theorem at_peak [NeZero m] (S : Rows m) (a b c : ℝ) :
    ∃ i, peak S a b c = cost a b c (S i) := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => cost a b c (S i))
  exact ⟨i,h⟩

theorem le_peak [NeZero m] (S : Rows m) (a b c : ℝ) (i : Fin m) :
    cost a b c (S i) ≤ peak S a b c :=
  Finset.le_sup' (fun j => cost a b c (S j)) (Finset.mem_univ i)

theorem logs [NeZero m] (F : Pt k) (S : Rows m) (hq : 2 ≤ q) :
    high S F * Real.log q ≤ Real.log (F.value (flags k q S)) ∧
    Real.log (F.value (flags k q S)) ≤ high S F * Real.log q + Real.log m := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have h0 := zero_lt_one.trans h
  have hp := Real.rpow_pos_of_pos h0 (high S F)
  have low : (q:ℝ)^(high S F) ≤ (F.value (flags k q S) : ℝ) := by
    obtain ⟨i,hi⟩ := at_peak S (A F) (B F) (C F)
    rw [eval F S hq,high,hi]
    exact Finset.single_le_sum (f := fun j => (q:ℝ)^(price F (S j)))
      (fun j _ => (Real.rpow_pos_of_pos h0 _).le) (Finset.mem_univ i)
  have up : (F.value (flags k q S) : ℝ) ≤ (m:ℝ) * (q:ℝ)^(high S F) := by
    rw [eval F S hq]
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Real.rpow_le_rpow_of_exponent_le h.le (le_peak S (A F) (B F) (C F) i)))
    simp [high]
  have hl := Real.log_le_log hp low
  have hu := Real.log_le_log (hp.trans_le low) up
  rw [Real.log_mul (by exact_mod_cast (NeZero.ne m)) hp.ne',Real.log_rpow h0,add_comm] at hu
  rw [Real.log_rpow h0] at hl
  exact ⟨hl,hu⟩

end MatchPrice
#print axioms MatchPrice.sumRows_eval
#print axioms MatchPrice.pow_eval
#print axioms MatchPrice.eval
#print axioms MatchPrice.pow_one_le
#print axioms MatchPrice.block_one
#print axioms MatchPrice.supplies
#print axioms MatchPrice.at_peak
#print axioms MatchPrice.le_peak
#print axioms MatchPrice.logs
