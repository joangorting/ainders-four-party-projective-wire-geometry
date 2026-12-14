import Octic
import Limit
import KiteTarget
noncomputable section
namespace Kite
open TestSix Six Filter ExactRate OAI.Computability.VPVNP.WireTensor
open scoped Topology
universe u

def S : Rows 4 := ![[(0,1),(0,1)],[(0,3),(0,3)],[(1,2)],[(2,3)]]
def T : Rows 2 := ![[(0,2),(1,3),(0,1)],[]]

theorem connected : cover T := by
  have t01 : adj T 0 1 := Or.inr ⟨0,Or.inl (by simp [T])⟩
  have t02 : adj T 0 2 := Or.inr ⟨0,Or.inl (by simp [T])⟩
  have t13 : adj T 1 3 := Or.inr ⟨0,Or.inl (by simp [T])⟩
  have z : adj T 0 0 := Or.inl rfl
  intro i
  fin_cases i
  · exact ⟨0,0,z,z,z⟩
  · exact ⟨0,0,z,z,t01⟩
  · exact ⟨0,0,z,z,t02⟩
  · exact ⟨0,1,z,t01,t13⟩

theorem objective {d : Map4} (h : Rules d) :
    peak T d = d 0 2+d 1 3+d 0 1 := by
  have hi := le_peak T d 0
  simp [cost,T] at hi
  obtain ⟨i,e⟩ := at_peak T d
  fin_cases i <;> simp [cost,T] at e ⊢ <;> linarith [h.2.2.1 0 2,h.2.2.1 1 3,h.2.2.1 0 1]

theorem inequality {u v M : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < M) (e : u+v=2)
    (r : u*v*M^2=(1+u*v)*(2*u+8*v)) {d : Map4} (h : Rules d) :
    (2/(1+M))*peak T d ≤ peak S d := by
  let L := peak S d / 2
  have a : d 0 1 ≤ L := by
    have := le_peak S d 0; simp [S,cost] at this; unfold L S; linarith
  have b : d 0 3 ≤ L := by
    have := le_peak S d 1; simp [S,cost] at this; unfold L S; linarith
  have c : d 2 1 ≤ 2*L := by
    have := le_peak S d 2; simp [S,cost] at this; unfold L S; rw [h.2.1 2 1]; linarith
  have f : d 2 3 ≤ 2*L := by
    have := le_peak S d 3; simp [S,cost] at this; unfold L S; linarith
  have hh := h.2.2.2.2 0 2 1 3 u v 1 1 hu.le hv.le zero_le_one zero_le_one (by linarith)
  have bound : u*v*d 0 2^2+d 1 3^2 ≤ (2*u+8*v)*L^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.2.2.1 _ _) a 2) hu.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.2.2.1 _ _) b 2) hu.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.2.2.1 _ _) c 2) hv.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.2.2.1 _ _) f 2) hv.le]
  have z : d 0 2+d 1 3 ≤ M*L := by
    apply le_of_sq_le_sq _ (mul_nonneg hm.le ((h.2.2.1 _ _).trans a))
    apply le_of_mul_le_mul_left _ (mul_pos hu hv)
    linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ 1+u*v by positivity),
      sq_nonneg (u*v*d 0 2-d 1 3),congrArg (fun q => q*L^2) r]
  rw [objective h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold L at *
  linarith

theorem lower_limit {u v M : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < M) (e : u+v=2)
    (r : u*v*M^2=(1+u*v)*(2*u+8*v)) : 2/(1+M) ≤ limit S T := by
  apply (greatest S T connected).1.2
  intro d a b c e' f j
  obtain ⟨i,hi⟩ := at_peak S d
  refine ⟨i,?_⟩
  rw [← hi]
  exact (mul_le_mul_of_nonneg_left (le_peak T d j) (by positivity : 0 ≤ 2/(1+M))).trans
    (inequality hu hv hm e r ⟨a,b,c,e',f⟩)

theorem witness {k : Type u} [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    {x y t M : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (a : x^2+t^2=1) (b : y^2+t^2=4) (m : M=x+y+2*t) :
    ∃ F : Pt k, high S F = (2/(1+M))*high T F := by
  let p : Idx → Plane := ![pt (-x) 0,pt 0 t,pt y 0,pt 0 (-t)]
  obtain ⟨F,l,hl,h⟩ := plane hp p
  dsimp only at h
  have ab : l*F.wireDistance 0 1=1 := (h 0 1).symm.trans
    (length (-x) 0 0 t 1 zero_le_one (by linarith))
  have ad : l*F.wireDistance 0 3=1 := (h 0 3).symm.trans
    (length (-x) 0 0 (-t) 1 zero_le_one (by linarith))
  have bc : l*F.wireDistance 1 2=2 := (h 1 2).symm.trans
    (length 0 t y 0 2 (by norm_num) (by linarith))
  have cd : l*F.wireDistance 2 3=2 := (h 2 3).symm.trans
    (length y 0 0 (-t) 2 (by norm_num) (by linarith))
  have ac : l*F.wireDistance 0 2=x+y := (h 0 2).symm.trans
    (length (-x) 0 y 0 (x+y) (by positivity) (by ring))
  have bd : l*F.wireDistance 1 3=2*t := (h 1 3).symm.trans
    (length 0 t 0 (-t) (2*t) (by positivity) (by ring))
  have lp : 0 < l := hl.lt_of_ne (by intro h0; rw [← h0,zero_mul] at ab; norm_num at ab)
  have src : l*high S F=2 := by
    obtain ⟨i,hi⟩ := at_peak S F.wireDistance
    rw [high,hi]
    fin_cases i <;> norm_num [S,cost] <;> linarith
  have tgt : l*high T F=1+M := by rw [high,objective (actual F)]; linarith
  refine ⟨F,mul_left_cancel₀ lp.ne' ?_⟩
  rw [src,mul_left_comm,tgt,div_mul_cancel₀ _ (show 1+M ≠ 0 by linarith)]

theorem result (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    KiteLaw k := by
  obtain ⟨u,v,x,y,t,M,hu,hv,hx,hy,ht,hm,eq,a,b,m,r,poly⟩ := parameters
  obtain ⟨F,hF⟩ := witness hp hx hy ht a b m
  have lo := lower_limit hu hv hm eq r
  let z := 2/(1+M)
  refine ⟨M,hm,poly,?_⟩
  change Tendsto (R k S T) atTop (𝓝 z)
  have hl : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have upper : Tendsto (fun q : ℕ => z+9*Real.log 4/Real.log q) atTop (𝓝 z) :=
    by simpa using ((tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := 9*Real.log 4)).div_atTop hl))
  have lower : Tendsto (fun q : ℕ => z-9*limit S T*Real.log 2/Real.log q) atTop (𝓝 z) :=
    by simpa using ((tendsto_const_nhds (x := z)).sub
      ((tendsto_const_nhds (x := 9*limit S T*Real.log 2)).div_atTop hl))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · apply (eventually_ge_atTop 2).mono
    intro q hq
    have h := lower_window k S T (by decide) (by decide) connected hq
    norm_num only [Nat.cast_ofNat] at h
    exact (sub_le_sub lo le_rfl).trans h
  apply (eventually_ge_atTop 2).mono
  intro q hq
  have h := (prop_5_2 (supplies k S (by decide) hq) (supplies k T (by decide) hq)).2 (Set.mem_range_self F)
  rw [priceRatio,le_div_iff₀ (Real.log_pos (value_gt_one (supplies k T (by decide) hq) F))] at h
  change R k S T q * _ ≤ _ at h
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have ln : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have low := (logs F T hq).1
  have highS := (logs F S hq).2
  norm_num only [Nat.cast_ofNat] at highS
  rw [hF] at highS
  have e : 1/9 * Real.log q ≤ Real.log (F.value (flags k q 2 T)) :=
    (mul_le_mul_of_nonneg_right (Six.floor T connected F) lq.le).trans low
  let err := 9*Real.log 4 / Real.log q
  have en : 0 ≤ err := by unfold err; positivity
  have et : err*Real.log q=9*Real.log 4 := div_mul_cancel₀ _ lq.ne'
  apply le_of_mul_le_mul_right _ (Real.log_pos (value_gt_one (supplies k T (by decide) hq) F))
  change _ ≤ (2/(1+M)+err)*_
  linarith only [h,highS,mul_le_mul_of_nonneg_left low (show 0 ≤ 2/(1+M) by positivity),
    et,mul_le_mul_of_nonneg_left e en]
end Kite
#print axioms Kite.connected
#print axioms Kite.objective
#print axioms Kite.inequality
#print axioms Kite.lower_limit
#print axioms Kite.witness
#print axioms Kite.result
