import Flags
noncomputable section
namespace MatchPrice
open OAI.Computability.VPVNP.WireTensor ExactRate Filter
open scoped Topology
universe u
variable {k : Type u} [Field k] {m n q : ℕ}

def cover (T : Rows n) :=
  let x := ∃ i, 0 < (T i).1
  let y := ∃ i, 0 < (T i).2.1
  let z := ∃ i, 0 < (T i).2.2
  x ∧ y ∨ y ∧ z ∨ z ∧ x

def domain (S : Rows m) (T : Rows n) := {r : ℝ | ∀ a b c : ℝ,
  0 ≤ a → 0 ≤ b → 0 ≤ c → a^2 ≤ b^2+c^2 → b^2 ≤ c^2+a^2 → c^2 ≤ a^2+b^2 →
  ∀ j, ∃ i, r * cost a b c (T j) ≤ cost a b c (S i)}

variable [NeZero m] [NeZero n]

theorem floor (T : Rows n) (ht : cover T) {a b c : ℝ} (h : Cone a b c)
    (hs : 1 ≤ a+b+c) : 1/4 ≤ peak T a b c := by
  obtain ⟨ha,hb,hc,qa,qb,qc⟩ := h
  have ha' : a ≤ b+c := by nlinarith
  have hb' : b ≤ c+a := by nlinarith
  have hc' : c ≤ a+b := by nlinarith
  have x (e : ∃ i, 0 < (T i).1) : a ≤ peak T a b c := by
    obtain ⟨i,hi⟩ := e
    apply le_trans _ (le_peak T a b c i)
    unfold cost
    have he : (1:ℝ) ≤ (T i).1 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_left he ha,
      mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (T i).2.1),mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (T i).2.2)]
  have y (e : ∃ i, 0 < (T i).2.1) : b ≤ peak T a b c := by
    obtain ⟨i,hi⟩ := e
    apply le_trans _ (le_peak T a b c i)
    unfold cost
    have he : (1:ℝ) ≤ (T i).2.1 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_left he hb,
      mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (T i).1),mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (T i).2.2)]
  have z (e : ∃ i, 0 < (T i).2.2) : c ≤ peak T a b c := by
    obtain ⟨i,hi⟩ := e
    apply le_trans _ (le_peak T a b c i)
    unfold cost
    have he : (1:ℝ) ≤ (T i).2.2 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_left he hc,
      mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (T i).1),mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (T i).2.1)]
  rcases ht with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · linarith [x u,y v]
  · linarith [y u,z v]
  · linarith [z u,x v]

theorem compare (S : Rows m) (T : Rows n) {r : ℝ} (hr : r ∈ domain S T)
    {a b c : ℝ} (h : Cone a b c) : r * peak T a b c ≤ peak S a b c := by
  obtain ⟨ha,hb,hc,qa,qb,qc⟩ := h
  obtain ⟨j,hj⟩ := at_peak T a b c
  obtain ⟨i,hi⟩ := hr a b c ha hb hc qa qb qc j
  rw [hj]
  exact hi.trans (le_peak S a b c i)

theorem greatest (S : Rows m) (T : Rows n) (ht : cover T) :
    IsGreatest (domain S T) (sSup (domain S T)) ∧ 0 ≤ sSup (domain S T) := by
  have zero : 0 ∈ domain S T := by
    intro a b c ha hb hc _ _ _ j
    refine ⟨0,?_⟩
    rw [zero_mul]; unfold cost; positivity
  have bdd : BddAbove (domain S T) := by
    have h : Cone 1 1 1 := by unfold Cone; norm_num
    have pos : 0 < peak T 1 1 1 := lt_of_lt_of_le (by norm_num) (floor T ht h (by norm_num))
    exact ⟨peak S 1 1 1 / peak T 1 1 1,
      fun _ hh => (le_div_iff₀ pos).mpr (compare S T hh h)⟩
  refine ⟨⟨?_,fun _ h => le_csSup bdd h⟩,le_csSup bdd zero⟩
  intro a b c ha hb hc qa qb qc j
  obtain ⟨i,hi⟩ := at_peak S a b c
  refine ⟨i,?_⟩
  rw [← hi]
  have p : 0 ≤ cost a b c (T j) := by unfold cost; positivity
  rcases p.eq_or_lt with he|he
  · rw [← he,mul_zero,hi]; unfold cost; positivity
  rw [← le_div_iff₀ he]
  apply csSup_le ⟨0,zero⟩
  intro r hr
  obtain ⟨l,hl⟩ := hr a b c ha hb hc qa qb qc j
  exact (le_div_iff₀ he).mpr (hl.trans (le_peak S a b c l))

/-- The nonnegative restriction is needed when passing from a maximum
to an arbitrary target term. -/
theorem admissible (hp : OAI.Hierarchy.HasSpectralFlat k 2) (S : Rows m) (T : Rows n)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ F : Pt k, r * high T F ≤ high S F) :
    r ∈ domain S T := by
  intro a b c ha hb hc qa qb qc j
  obtain ⟨F,u,hu,rfl,rfl,rfl⟩ := (rays hp a b c).mp ⟨ha,hb,hc,qa,qb,qc⟩
  obtain ⟨i,hi⟩ := at_peak S (A F) (B F) (C F)
  have he := (mul_le_mul_of_nonneg_left (le_peak T (A F) (B F) (C F) j) hr).trans (h F)
  rw [high,hi] at he
  refine ⟨i,?_⟩
  unfold cost at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he hu]

def R (k : Type u) [Field k] (S : Rows m) (T : Rows n) (q : ℕ) :=
  rate (flags k q S) (flags k q T)
def limit (S : Rows m) (T : Rows n) := sSup (domain S T)

theorem lower_window (k : Type u) [Field k] (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) (hq : 2 ≤ q) :
    limit S T - (4*limit S T*Real.log n)/Real.log q ≤ R k S T q := by
  apply lower (supplies k S hm hq) (supplies k T hn hq)
  intro F
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  obtain ⟨g,hr⟩ := greatest S T ht
  have hr' : 0 ≤ limit S T := hr
  have hl := (logs F S hq).1
  obtain ⟨hx,hy⟩ := logs F T hq
  have hh : limit S T * high T F ≤ high S F := compare S T g.1 (necessary F)
  have he : 1/4 ≤ high T F := floor T ht (necessary F) (mass F)
  have ht' : 1/4 * Real.log q ≤ Real.log (F.value (flags k q T)) :=
    (mul_le_mul_of_nonneg_right he lq.le).trans hx
  have pos : 0 < Real.log (F.value (flags k q T)) := lt_of_lt_of_le (by positivity) ht'
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let e := (4*limit S T*Real.log n)/Real.log q
  have en : 0 ≤ e := by unfold e; positivity
  have eq : e*Real.log q = 4*limit S T*Real.log n := div_mul_cancel₀ _ lq.ne'
  rw [priceRatio,le_div_iff₀ pos]
  change (limit S T - e) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hy hr',mul_le_mul_of_nonneg_right hh lq.le,hl,
    mul_le_mul_of_nonneg_left ht' en,eq]

theorem upper_window (hp : OAI.Hierarchy.HasSpectralFlat k 2) (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) (hq : 2 ≤ q) :
    R k S T q ≤ limit S T + 4*Real.log m/Real.log q := by
  rw [← sub_le_iff_le_add]
  obtain ⟨g,hr⟩ := greatest S T ht
  let r := R k S T q - 4*Real.log m/Real.log q
  by_cases e : 0 ≤ r
  · apply g.2
    apply admissible hp S T e
    intro F
    have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    have ln : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have he : 1/4 ≤ high T F := floor T ht (necessary F) (mass F)
    have h := (prop_5_2 (supplies k S hm hq) (supplies k T hn hq)).2 (Set.mem_range_self F)
    rw [priceRatio,le_div_iff₀ (Real.log_pos (value_gt_one (supplies k T hn hq) F))] at h
    change R k S T q * _ ≤ _ at h
    have hR : 0 ≤ R k S T q := by unfold r at e; linarith [show 0 ≤ 4*Real.log m/Real.log q by positivity]
    apply le_of_mul_le_mul_right _ lq
    unfold r
    rw [sub_mul,sub_mul,mul_right_comm (4*Real.log m/Real.log q),div_mul_cancel₀ _ lq.ne']
    linarith only [h,mul_le_mul_of_nonneg_left (logs F T hq).1 hR,
      (logs F S hq).2,mul_le_mul_of_nonneg_right he ln]
  · exact (le_of_not_ge e).trans hr

theorem law (hp : OAI.Hierarchy.HasSpectralFlat k 2) (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) :
    IsGreatest (domain S T) (limit S T) ∧ Tendsto (R k S T) atTop (𝓝 (limit S T)) := by
  refine ⟨(greatest S T ht).1,?_⟩
  have hl : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u (a : ℝ) : Tendsto (fun q : ℕ => limit S T+a/Real.log q) atTop (𝓝 (limit S T)) :=
    by simpa using ((tendsto_const_nhds (x := limit S T)).add ((tendsto_const_nhds (x := a)).div_atTop hl))
  have l (a : ℝ) : Tendsto (fun q : ℕ => limit S T-a/Real.log q) atTop (𝓝 (limit S T)) :=
    by simpa using ((tendsto_const_nhds (x := limit S T)).sub ((tendsto_const_nhds (x := a)).div_atTop hl))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (l (4*limit S T*Real.log n)) (u (4*Real.log m))
  · exact (eventually_ge_atTop 2).mono fun _ hq => lower_window k S T hm hn ht hq
  · exact (eventually_ge_atTop 2).mono fun _ hq => upper_window hp S T hm hn ht hq

end MatchPrice
#print axioms MatchPrice.floor
#print axioms MatchPrice.compare
#print axioms MatchPrice.greatest
#print axioms MatchPrice.admissible
#print axioms MatchPrice.lower_window
#print axioms MatchPrice.upper_window
#print axioms MatchPrice.law
