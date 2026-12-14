import SiteBridge
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.Hierarchy.FlatPrices
import OAI.Computability.VPVNP.SpanningStar
import CrownJewel1OAIBridge

noncomputable section
namespace MatchPrice
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.Computability.VPVNP.WireTensor RectangleSite
open scoped Classical
universe u
variable {k : Type u} [Field k]
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Pt (k : Type u) [Field k] := SpectralPoint k (Fin 4)
def A (F : Pt k) := F.wireDistance 0 1 + F.wireDistance 2 3
def B (F : Pt k) := F.wireDistance 0 3 + F.wireDistance 1 2
def C (F : Pt k) := F.wireDistance 0 2 + F.wireDistance 1 3

def Cone (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a^2 ≤ b^2 + c^2 ∧ b^2 ≤ c^2 + a^2 ∧ c^2 ≤ a^2 + b^2

theorem necessary (F : Pt k) : Cone (A F) (B F) (C F) := by
  unfold B
  rw [F.wireDistance_comm 0 3]
  exact CrownJewel1OAIBridge.spectralPoint_wireDistance_matching_acute F

theorem mass (F : Pt k) : 1 ≤ A F + B F + C F := by
  have hh := F.one_le_sum_wireDistance 0
  simp only [Fin.sum_univ_succ, F.wireDistance_self, Finset.univ_eq_empty, Finset.sum_empty] at hh
  change 1 ≤ 0 + (F.wireDistance 0 1 + (F.wireDistance 0 2 + (F.wireDistance 0 3 + 0))) at hh
  unfold A B C
  linarith only [hh,F.wireDistance_nonneg 2 3,F.wireDistance_nonneg 1 2,F.wireDistance_nonneg 1 3]

/-- Pull a point on the occupied sites back along a surjection. This includes
coincident corners and the cut directions. -/
theorem placement (P : SpectralPlacementPrices k Plane) (p : Fin 4 → Plane)
    (hne : ∃ i j, p i ≠ p j) :
    ∃ (F : Pt k) (s : ℝ), 0 < s ∧ ∀ i j, dist (p i) (p j) = s * F.wireDistance i j := by
  let J := Set.range p
  let q : Fin 4 → J := Set.rangeFactorization p
  let v : J ↪ Plane := Function.Embedding.subtype _
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨i,j,hij⟩ := hne
  let : Nontrivial J := ⟨q i, q j, fun h => hij (congrArg v h)⟩
  have hs : Function.Surjective q := Set.rangeFactorization_surjective
  obtain ⟨φ,hpos,hφ⟩ := P.normalized_group v
  let ψ : Point k (Fin 4) := groupSpectralPoint q hs φ
  refine ⟨convertPoint ψ,_,hpos, fun a b => ?_⟩
  have hn : (Raw.diagonal (Fin 2) k (Fin 2)).coeff ≠ 0 := by
    intro hz
    have hh := congrFun hz (fun _ => (0 : Fin 2))
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at hh
    simp at hh
    exact one_ne_zero hh
  have hd := hφ q _ (((Raw.diagonal (Fin 2) k (Fin 2)).group_ne_zero_iff ![a,b]).mpr hn)
  rw [← P.group, P.wire, ← groupClass_ofRaw, ← wire_class] at hd
  exact hd

def pix (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

theorem length (a b c d t : ℝ) (ht : 0 ≤ t) (h : (a-c)^2+(b-d)^2=t^2) :
    dist (pix a b) (pix c d) = t := by
  simp [pix, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, h, Real.sqrt_sq ht]

theorem trapezoid (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (hh : c^2 ≤ a^2+b^2) :
    ∃ p : Fin 4 → Plane, dist (p 0) (p 1) + dist (p 2) (p 3) = 2*a ∧
      dist (p 0) (p 3) + dist (p 1) (p 2) = 2*b ∧
      dist (p 0) (p 2) + dist (p 1) (p 3) = 2*c := by
  let d := √(c^2-a^2)
  let t := √(a^2+b^2-c^2)
  have he : d^2=c^2-a^2 := Real.sq_sqrt (by nlinarith)
  have hf : t^2=a^2+b^2-c^2 := Real.sq_sqrt (by linarith)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ≤ a := by nlinarith
  refine ⟨![pix 0 0, pix (a+t) 0, pix a d, pix t d],?_,?_,?_⟩
  · rw [show 2*a = (a+t)+(a-t) by ring]
    exact congrArg₂ (· + ·) (length 0 0 (a+t) 0 _ (by linarith) (by ring))
      (length a d t d _ (by linarith) (by ring))
  · rw [two_mul]
    exact congrArg₂ (· + ·) (length 0 0 t d _ hb (by linarith))
      (length (a+t) 0 a d _ hb (by linarith))
  · rw [two_mul]
    exact congrArg₂ (· + ·) (length 0 0 a d _ (ha.trans hac) (by linarith))
      (length (a+t) 0 t d _ (ha.trans hac) (by linarith))

theorem layout (a b c : ℝ) (h : Cone a b c) :
    ∃ p : Fin 4 → Plane, dist (p 0) (p 1) + dist (p 2) (p 3) = 2*a ∧
      dist (p 0) (p 3) + dist (p 1) (p 2) = 2*b ∧
      dist (p 0) (p 2) + dist (p 1) (p 3) = 2*c := by
  obtain ⟨ha,hb,hc,qa,qb,qc⟩ := h
  by_cases e : a ≤ c ∧ b ≤ c
  · exact trapezoid a b c ha hb e.1 e.2 qc
  by_cases f : b ≤ a ∧ c ≤ a
  · obtain ⟨p,h1,h2,h3⟩ := trapezoid c b a hc hb f.2 f.1 (by linarith)
    refine ⟨![p 0,p 2,p 1,p 3],h3,?_,h1⟩
    change dist (p 0) (p 3) + dist (p 2) (p 1) = _
    rw [dist_comm (p 2) (p 1),h2]
  push Not at e f
  obtain ⟨p,h1,h2,h3⟩ := trapezoid a c b ha hc (by grind) (by grind) (by linarith)
  refine ⟨![p 0,p 1,p 3,p 2],?_,h3,h2⟩
  change dist (p 0) (p 1) + dist (p 3) (p 2) = _
  rw [dist_comm (p 3) (p 2),h1]

theorem rays (hp : OAI.Hierarchy.HasSpectralFlat k 2) (a b c : ℝ) :
    Cone a b c ↔ ∃ (F : Pt k) (s : ℝ), 0 ≤ s ∧ a=s*A F ∧ b=s*B F ∧ c=s*C F := by
  constructor
  · intro h
    obtain ⟨p,ha,hb,hc⟩ := layout a b c h
    obtain ⟨P⟩ := hp
    by_cases hn : ∃ i j, p i ≠ p j
    · obtain ⟨F,s,hs,e⟩ := placement P p hn
      simp only [e] at ha hb hc
      refine ⟨F,s/2,by positivity,?_,?_,?_⟩ <;> simp only [A,B,C] <;> linarith
    push Not at hn
    have e (i j) : dist (p i) (p j) = 0 := dist_eq_zero.mpr (hn i j)
    simp only [e] at ha hb hc
    exact ⟨flatteningPoint 0,0,le_rfl,by linarith,by linarith,by linarith⟩
  · rintro ⟨F,s,hs,rfl,rfl,rfl⟩
    obtain ⟨ha,hb,hc,qa,qb,qc⟩ := necessary F
    unfold Cone
    simp only [mul_pow, ← mul_add]
    exact ⟨mul_nonneg hs ha, mul_nonneg hs hb, mul_nonneg hs hc,
      mul_le_mul_of_nonneg_left qa (sq_nonneg s),mul_le_mul_of_nonneg_left qb (sq_nonneg s),
      mul_le_mul_of_nonneg_left qc (sq_nonneg s)⟩

end MatchPrice
#print axioms MatchPrice.necessary
#print axioms MatchPrice.mass
#print axioms MatchPrice.placement
#print axioms MatchPrice.length
#print axioms MatchPrice.trapezoid
#print axioms MatchPrice.layout
#print axioms MatchPrice.rays
