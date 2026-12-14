import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Sharp
open Real

def poly (s : ℝ) := 1-2*s-3*s^2-2*s^3
def num (s : ℝ) := 2*s^2*(1-2*s-s^2)
def den (s : ℝ) := (1-s)^3*(1+s)
noncomputable def rate (s : ℝ) := den s / (den s + num s)

theorem root_exists :
    ∃ s ∈ Set.Icc (317182646506/10^12 : ℝ) (317182646507/10^12), poly s = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  exact intermediate_value_Icc (by norm_num : (317182646506/10^12 : ℝ) ≤ 317182646507/10^12)
    (f := fun x => -poly x) hc.neg.continuousOn (show (-0:ℝ) ∈ _ from
      ⟨by unfold poly; norm_num, by unfold poly; norm_num⟩) |>.imp fun x h =>
        ⟨h.1, neg_injective h.2⟩

theorem root_unique (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : poly s = 0) (g : poly t = 0) : s=t := by
  have f : (s-t)*(2+3*(s+t)+2*(s^2+s*t+t^2))=0 := by
    unfold poly at h g
    linarith only [h,g]
  have hp : 0 < 2+3*(s+t)+2*(s^2+s*t+t^2) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right hp.ne')

theorem signs (s : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/3) :
    0 < den s ∧ 0 ≤ num s ∧ 0 < rate s ∧ rate s ≤ 1 := by
  have e : 0 < 1-s := by linarith
  have hd : 0 < den s := by unfold den; positivity
  have ha : 0 < 1-2*s-s^2 := by nlinarith
  have hn : 0 ≤ num s := by unfold num; positivity
  refine ⟨hd,hn,?_,?_⟩
  · unfold rate; positivity
  · unfold rate; exact (div_le_one (by positivity)).mpr (by linarith)

-- At the positive root the numerator of the deficit factors exactly.
theorem optimizer (s t : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/3)
    (hp : poly s = 0) (ht : 0 ≤ t) :
    num t * den s ≤ num s * den t := by
  let A := 2*(1-2*s-s^2)
  let C := 2*den s-num s
  let B := 4*den s+2*num s+2*s*C
  have ha : 0 < A := by unfold A; nlinarith
  have he : C=A+8*s^3 := by unfold C A num den; ring
  have hc : 0 < C := by rw [he]; positivity
  obtain ⟨hd,hn,_,_⟩ := signs s h hs
  have hb : 0 < B := by unfold B; positivity
  have eq : num s * den t - num t * den s =
      (t-s)^2*(A+B*t+C*t^2) + 4*(1-s)^2*t*(s-t)*poly s := by
    unfold B C A den num poly; ring
  rw [hp, mul_zero, add_zero] at eq
  apply sub_nonneg.mp
  rw [eq]
  positivity

theorem curvature (a b c s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hq : c^2 ≤ a^2+b^2) (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : poly s = 0) :
    (c-b)*(b-a)*den s ≤ b*(c-a)*num s := by
  obtain ⟨hd,hn,_,_⟩ := signs s h hs
  have hb : 0 ≤ b := ha.trans hab
  rcases hb.eq_or_lt with hh | hb'
  · have : a=0 := by linarith
    rw [← hh,this]; simp
  let d := √(a^2+b^2)
  have he : d^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hcd : c ≤ d := by nlinarith
  let l := b+d
  have hl : 0 < l := by unfold l; positivity
  have hl₁ : a^2=(d-b)*l := by unfold l; linarith
  have hl₂ : l^2-a^2=2*b*l := by unfold l; linarith
  have hl₃ : (l-a)^2=2*(d-a)*l := by unfold l; linarith
  have hN : num (a/l) * l^4 = 4*l^2*(d-b)*(b-a) := by
    calc
      _ = 2*a^2*((l^2-a^2)-2*a*l) := by unfold num; field_simp; ring
      _ = _ := by rw [hl₂,hl₁]; ring
  have hD : den (a/l) * l^4 = 4*l^2*b*(d-a) := by
    calc
      _ = (l-a)^2*(l^2-a^2) := by unfold den; field_simp; ring
      _ = _ := by rw [hl₃,hl₂]; ring
  have g := mul_le_mul_of_nonneg_right (optimizer s (a/l) h hs hp (by positivity))
      (show 0 ≤ l^4 by positivity)
  rw [mul_right_comm, hN, mul_assoc (num s), hD] at g
  have f : (d-b)*(b-a)*den s ≤ b*(d-a)*num s := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*l^2 by positivity)
    linarith only [g]
  by_cases e : d = a
  · have : a=b := by linarith
    rw [this]; nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hbc)) hn]
  have hm : 0 < d-a := sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm e))
  apply le_of_mul_le_mul_left _ hm
  have t := mul_le_mul_of_nonneg_left f (show 0 ≤ c-a by linarith)
  have u := mul_nonneg (mul_nonneg (sq_nonneg (b-a)) (sub_nonneg.mpr hcd)) hd.le
  linarith only [t,u]

theorem weights (a b c s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hq : c^2 ≤ a^2+b^2) (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : poly s = 0) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
      rate s * b ≤ (1-w)*b+w*a ∧ rate s*c ≤ (1-w)*b+w*c := by
  obtain ⟨hd,hn,hr,h1⟩ := signs s h hs
  have hb : 0 ≤ b := ha.trans hab
  rcases (hab.trans hbc).eq_or_lt with he | he
  · have hh := mul_le_mul_of_nonneg_right h1 hb
    have e : b=c := by linarith
    refine ⟨0,le_rfl,zero_le_one,by linarith,?_⟩
    rw [← e]; linarith
  let w := rate s*(c-b)/(c-a)
  have he' : 0 < c-a := by linarith
  have wn : 0 ≤ w := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hbc)) he'.le
  have we : w*(c-a)=rate s*(c-b) := div_mul_cancel₀ _ he'.ne'
  have wr : w ≤ rate s := by
    apply le_of_mul_le_mul_right _ he'
    linarith only [we,mul_nonneg hr.le (sub_nonneg.mpr hab)]
  have wl : rate s*b ≤ (1-w)*b+w*a := by
    have hq' := curvature a b c s ha hab hbc hq h hs hp
    have t : rate s*(c-b)*(b-a) ≤ (1-rate s)*b*(c-a) := by
      unfold rate
      field_simp
      linarith only [hq']
    apply le_of_mul_le_mul_right _ he'
    linarith only [t,congrArg (fun z => z*(b-a)) we]
  exact ⟨w,wn,wr.trans h1,wl,by linarith only [wl,we]⟩

-- A common height allows two different permutations of the source flags.
theorem term (a b c r w x y z Y Z X' Y' : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hr : r ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : r*b ≤ (1-w)*b+w*a) (hc : r*c ≤ (1-w)*b+w*c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hZ : 0 ≤ Z) (hY' : 0 ≤ Y') (e : Y+Z=y+z) (e' : X'+Y'=x+y) :
    r*(a*x+b*y+c*z) ≤ (1-w)*(a*x+b*Y+c*Z)+w*(a*X'+b*Y'+c*z) := by
  have le₁ : a*x+b*(y+z) ≤ a*x+b*Y+c*Z := by
    rw [← e]; linarith only [mul_nonneg (sub_nonneg.mpr hbc) hZ]
  have le₂ : a*(x+y)+c*z ≤ a*X'+b*Y'+c*z := by
    rw [← e']; linarith only [mul_nonneg (sub_nonneg.mpr hab) hY']
  linarith only [mul_le_mul_of_nonneg_left le₁ (sub_nonneg.mpr hw'),
    mul_le_mul_of_nonneg_left le₂ hw, mul_le_mul_of_nonneg_right hb hy,
    mul_le_mul_of_nonneg_right hc hz, mul_le_mul_of_nonneg_right hr (mul_nonneg ha hx)]

theorem log_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ)
    (σ τ : Equiv.Perm ι) (r w : ℝ) (hr : r ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h : ∀ i, r*f i ≤ (1-w)*g (σ i)+w*g (τ i)) :
    r * log (∑ i, exp (f i)) ≤ log (∑ i, exp (g i)) := by
  let L := log (∑ i, exp (f i))
  have pos : 0 < ∑ i, exp (f i) := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have eL : exp L = ∑ i, exp (f i) := exp_log pos
  have bound (i : ι) : exp (f i) ≤ exp ((1-r)*L) *
      ((1-w)*exp (g (σ i))+w*exp (g (τ i))) := by
    have lf : f i ≤ L := by
      rw [← exp_le_exp,eL]
      exact Finset.single_le_sum (f := fun j => exp (f j)) (fun j _ => (exp_pos _).le)
        (Finset.mem_univ i)
    have cg := convexOn_exp.2 (Set.mem_univ (g (σ i))) (Set.mem_univ (g (τ i)))
        (sub_nonneg.mpr hw') hw (by ring)
    simp only [smul_eq_mul] at cg
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cg (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left lf (sub_nonneg.mpr hr),h i]
  have f₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Equiv.sum_comp σ (fun i => exp (g i)),Equiv.sum_comp τ (fun i => exp (g i)),
      ← add_mul, sub_add_cancel, one_mul, ← eL] at f₁
  have pp : 0 < ∑ i, exp (g i) := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  change r * L ≤ _
  rw [← exp_le_exp, exp_log pp]
  apply le_of_mul_le_mul_left _ (exp_pos ((1-r)*L))
  rw [← exp_add,show (1-r)*L+r*L=L by ring]
  exact f₁
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Same (x X : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ X i) ∧ ∃ σ : Equiv.Perm ι, ∀ i, X (σ i) = x i

theorem sorted (a b c s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hq : c^2 ≤ a^2+b^2) (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : poly s = 0)
    (x y z X Y Z : ι → ℝ) (hx : Same x X) (hy : Same y Y) (hz : Same z Z)
    (e : ∀ i j, x i + y i + z i = X j + Y j + Z j) :
    rate s * log (∑ i, exp (a*x i+b*y i+c*z i)) ≤
      log (∑ i, exp (a*X i+b*Y i+c*Z i)) := by
  obtain ⟨w, hw, hw', hb, hc⟩ := weights a b c s ha hab hbc hq h hs hp
  obtain ⟨h₁,_,σ,es⟩ := hx
  obtain ⟨h₂,h₂',_⟩ := hy
  obtain ⟨h₃,h₃',τ,et⟩ := hz
  have hr := (signs s h hs).2.2.2
  apply log_sum _ _ σ τ _ _ hr hw hw'
  intro i
  rw [es i,et i]
  exact term a b c _ _ _ _ _ _ _ _ _ ha hab hbc hr hw hw' hb hc
    (h₁ i) (h₂ i) (h₃ i) (h₃' _) (h₂' _)
    (by linarith only [e i (σ i), es i]) (by linarith only [e i (τ i), et i])

theorem unsorted (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (qa : a^2 ≤ b^2+c^2) (qb : b^2 ≤ c^2+a^2) (qc : c^2 ≤ a^2+b^2)
    (h : 0 ≤ s) (hs : s ≤ 1/3) (hp : poly s = 0)
    (x y z X Y Z : ι → ℝ) (hx : Same x X) (hy : Same y Y) (hz : Same z Z)
    (e : ∀ i j, x i + y i + z i = X j + Y j + Z j) :
    rate s * log (∑ i, exp (a*x i+b*y i+c*z i)) ≤
      log (∑ i, exp (a*X i+b*Y i+c*Z i)) := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact sorted a b c s ha hab hbc qc h hs hp _ _ _ _ _ _ hx hy hz e
    · rcases le_total a c with hac|hca
      · simpa only [add_comm,add_assoc,add_left_comm] using
          sorted a c b s ha hac hcb (by linarith) h hs hp _ _ _ _ _ _ hx hz hy
            (fun i j => by linarith only [e i j])
      · simpa only [add_comm,add_assoc,add_left_comm] using
          sorted c a b s hc hca hab qb h hs hp _ _ _ _ _ _ hz hx hy
            (fun i j => by linarith only [e i j])
  · rcases le_total a c with hac|hca
    · simpa only [add_comm,add_assoc,add_left_comm] using
        sorted b a c s hb hba hac (by linarith) h hs hp _ _ _ _ _ _ hy hx hz
          (fun i j => by linarith only [e i j])
    · rcases le_total b c with hbc|hcb
      · simpa only [add_comm,add_assoc,add_left_comm] using
          sorted b c a s hb hbc hca qa h hs hp _ _ _ _ _ _ hy hz hx
            (fun i j => by linarith only [e i j])
      · simpa only [add_comm,add_assoc,add_left_comm] using
          sorted c b a s hc hcb hba (by linarith) h hs hp _ _ _ _ _ _ hz hy hx
            (fun i j => by linarith only [e i j])

#print axioms root_exists
#print axioms root_unique
#print axioms signs
#print axioms optimizer
#print axioms curvature
#print axioms weights
#print axioms term
#print axioms log_sum
#print axioms sorted
#print axioms unsorted

end Sharp
