import Flags
import Bridge
noncomputable section
namespace MatchPrice
open OAI.Computability.VPVNP.WireTensor ExactRate CJ1Rate
open Real
universe u
variable {k : Type u} [Field k] {m q : ℕ}

def marg (x : Row → ℕ) (T S : Rows m) :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i, x (S (σ i)) = x (T i)

def balanced (T S : Rows m) : Prop :=
  marg Prod.fst T S ∧ marg (fun p => p.2.1) T S ∧ marg (fun p => p.2.2) T S ∧
  ∀ i j, (T i).1 + (T i).2.1 + (T i).2.2 = (S j).1 + (S j).2.1 + (S j).2.2

theorem swap_balanced {T S : Rows m} (h : balanced T S) : balanced S T := by
  have inv (x : Row → ℕ) (e : marg x T S) : marg x S T := by
    obtain ⟨σ,hσ⟩ := e
    exact ⟨σ.symm,fun i => by rw [← hσ,Equiv.apply_symm_apply]⟩
  exact ⟨inv _ h.1,inv _ h.2.1,inv _ h.2.2.1,fun i j => (h.2.2.2 j i).symm⟩

theorem general_price [NeZero m] (F : Pt k) (s : ℝ)
    (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : Sharp.poly s = 0)
    {T S : Rows m} (hb : balanced T S) (hq : 2 ≤ q) :
    Sharp.rate s * log (F.value (flags k q T)) ≤ log (F.value (flags k q S)) := by
  let L := log (q:ℝ)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hl : 0 < L := log_pos hq'
  let X := fun (V : Rows m) (i : Fin m) => L * (V i).1
  let Y := fun (V : Rows m) (i : Fin m) => L * (V i).2.1
  let Z := fun (V : Rows m) (i : Fin m) => L * (V i).2.2
  have same (x : Row → ℕ) (hx : marg x T S) :
      Sharp.Same (fun i => L*x (T i)) (fun i => L*x (S i)) := by
    obtain ⟨σ,hσ⟩ := hx
    exact ⟨fun _ => by positivity,fun _ => by positivity,σ,fun i => by simp only [hσ i]⟩
  have e (i j) : X T i + Y T i + Z T i = X S j + Y S j + Z S j := by
    unfold X Y Z
    simp only [← mul_add,← Nat.cast_add,hb.2.2.2 i j]
  have p := Sharp.spectral_floor F s h hs hp (X T) (Y T) (Z T) (X S) (Y S) (Z S)
    (same _ hb.1) (same _ hb.2.1) (same _ hb.2.2.1) e
  have expr (V : Rows m) : (F.value (flags k q V) : ℝ) =
      ∑ i, exp (A F*X V i + B F*Y V i + C F*Z V i) := by
    rw [eval F V hq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq')]
    unfold price cost X Y Z L
    congr 1
    ring
  rw [expr T,expr S]
  unfold B
  rw [F.wireDistance_comm 0 3]
  exact p

theorem common_log {r a b w : ℝ} (hr : r ≤ 1) (ha : 1 < a) (hb : 1 < b) (hw : 0 ≤ w)
    (h : r*log b ≤ log a) : r*log (b+w) ≤ log (a+w) := by
  rcases le_total b a with e|e
  · have g := log_nonneg (show 1 ≤ b+w by linarith)
    exact (mul_le_of_le_one_left g hr).trans (log_le_log (by linarith) (by linarith))
  have p : 0 < a := by linarith
  have p' : 0 < b := by linarith
  have hh (t : ℝ) (ht : 0 < t) : log (t+w) = log t + log (1+w/t) := by
    rw [← log_mul ht.ne' (by positivity),mul_add,mul_one,mul_div_cancel₀ _ ht.ne']
  have u := div_le_div_of_nonneg_left hw p e
  have v := log_le_log (show 0 < 1+w/b by positivity) (add_le_add_right u 1)
  have g := log_nonneg (show 1 ≤ 1+w/b by simpa using div_nonneg hw p'.le)
  rw [hh a p,hh b p',mul_add]
  exact add_le_add h ((mul_le_of_le_one_left g hr).trans v)

theorem one_way (k : Type u) [Field k] (s : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/3)
    (hp : Sharp.poly s = 0) {T S : Rows m} (hb : balanced T S)
    (hm : 2 ≤ m) (hq : 2 ≤ q) (W : Four k) :
    Sharp.rate s ≤ rate (flags k q S) (flags k q T) ∧
    Sharp.rate s ≤ rate (directSum (flags k q S) W) (directSum (flags k q T) W) := by
  let : NeZero m := ⟨by omega⟩
  have a := supplies k S hm hq
  have b := supplies k T hm hq
  have ad {U : Four k} (hu : suppliesTwo U) : suppliesTwo (directSum U W) :=
    (directSum_restricts_left U W).trans hu
  constructor
  · apply lower a b
    exact fun F => (le_div_iff₀ (log_pos (value_gt_one b F))).mpr (general_price F s h hs hp hb hq)
  · apply lower (ad a) (ad b)
    intro F
    rw [priceRatio,le_div_iff₀ (log_pos (value_gt_one (ad b) F)),
        F.value_directSum,F.value_directSum,NNReal.coe_add,NNReal.coe_add]
    exact common_log (Sharp.signs s h hs).2.2.2 (value_gt_one a F) (value_gt_one b F)
      (NNReal.coe_nonneg _) (general_price F s h hs hp hb hq)

theorem finite_floor (k : Type u) [Field k] :
    ∃ s ∈ Set.Icc (317182646506/10^12 : ℝ) (317182646507/10^12), Sharp.poly s = 0 ∧
      ∀ (m q : ℕ) (T S : Rows m), balanced T S → 2 ≤ m → 2 ≤ q → ∀ W : Four k,
       Sharp.rate s ≤ rate (flags k q S) (flags k q T) ∧
       Sharp.rate s ≤ rate (flags k q T) (flags k q S) ∧
       Sharp.rate s ≤ rate (directSum (flags k q S) W) (directSum (flags k q T) W) ∧
       Sharp.rate s ≤ rate (directSum (flags k q T) W) (directSum (flags k q S) W) := by
  obtain ⟨s,e,hp⟩ := Sharp.root_exists
  refine ⟨s,e,hp,?_⟩
  intro m q T S hb hm hq W
  have h : 0 ≤ s := by linarith [e.1]
  have hs : s ≤ 1/3 := by linarith [e.2]
  obtain ⟨a,b⟩ := one_way k s h hs hp hb hm hq W
  obtain ⟨c,d⟩ := one_way k s h hs hp (swap_balanced hb) hm hq W
  exact ⟨a,c,b,d⟩

end MatchPrice
#print axioms MatchPrice.swap_balanced
#print axioms MatchPrice.general_price
#print axioms MatchPrice.common_log
#print axioms MatchPrice.one_way
#print axioms MatchPrice.finite_floor

namespace MatchPrice
set_option maxHeartbeats 800000 in
theorem cubic (s : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : Sharp.poly s = 0) :
    53 * Sharp.rate s ^ 3 - 95 * Sharp.rate s ^ 2 + 73 * Sharp.rate s - 27 = 0 := by
  let D := Sharp.den s
  let E := D + Sharp.num s
  have pos : 0 < E := add_pos_of_pos_of_nonneg (Sharp.signs s h hs).1 (Sharp.signs s h hs).2.1
  have e : 53*D^3-95*D^2*E+73*D*E^2-27*E^3 = Sharp.poly s *
      (4-16*s-32*s^2+248*s^3-432*s^4+152*s^5+288*s^6+56*s^7-404*s^8-152*s^9) := by
    unfold E D Sharp.den Sharp.num Sharp.poly
    ring
  rw [hp,zero_mul] at e
  change 53*(D/E)^3 - 95*(D/E)^2 + 73*(D/E) - 27 = 0
  field_simp
  linarith only [e]
end MatchPrice
#print axioms MatchPrice.cubic
