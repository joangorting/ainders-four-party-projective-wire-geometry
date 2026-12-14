import Envelope
import BalancedCheck

/-!
# Theorem 3 & Cubic Non-Attainment for Paper 3 (Four-Party Matching Rates)

Kernel-verifies the paper deductions of `PAPER.md (Sections 6-7)` (§§4–5):
1. `cubic_no_rat_root` and `cubic_not_quadratic`: `53 r^3 - 95 r^2 + 73 r - 27 = 0`
   has no rational root (via `ZMod 5`) and no real root satisfies any nonzero rational
   quadratic equation `A r^2 + B r + C = 0`.
2. `finite_candidate_attainment`: for every fixed pair `S : Fin m → Profile`,
   `T : Fin n → Profile` (`2 ≤ m`, `2 ≤ n`, `cover T`), `ρ = MatchPrice.limit S T`
   is attained at a normalized admissible direction `x ∈ NormCone` belonging to one
   of the three finite candidate classes of Theorem 3:
   - Class 1: cut direction (`a = 0 ∨ b = 0 ∨ c = 0`),
   - Class 2: tight quadratic arc (`a^2 = b^2+c^2 ∨ b^2 = c^2+a^2 ∨ c^2 = a^2+b^2`)
     with a nontrivial active source tie `cost x (S i) = cost x (S p_idx)` (`S i ≠ S p_idx`),
   - Class 3: independent triple source tie (`(S i₁ - S p_idx) × (S i₂ - S p_idx) ≠ 0`).
3. `limit_satisfies_nonzero_quadratic`: every such fixed-pair limit `ρ = MatchPrice.limit S T`
   satisfies a nonzero rational quadratic `A * ρ^2 + B * ρ + C = 0` (`(A, B, C) ≠ (0, 0, 0)`),
   i.e., algebraic degree at most two over `ℚ`.
4. `cubic_infimum_never_attained` and `trade_root_never_attained_by_fixed_pair`:
   no real root `r` of `53 r^3 - 95 r^2 + 73 r - 27 = 0` (in particular, the universal
   infimum `r_* ∈ (0.8871777730410993, 0.8871777730410994)` from `MatchTarget.Trade`)
   equals `MatchPrice.limit S T` for ANY fixed pair `(S, T)` covered by Theorem 2.

The first six theorems below are unconditional (no `HasSpectralFlat` premise); `operational_exclusion` is parameterized on `OAI.Hierarchy.HasSpectralFlat k 2`.
-/

noncomputable section
namespace Paper3NonAttainment

open MatchPrice

/-! ## Part 1: Cubic irreducibility over ℚ and non-quadraticity -/

private theorem zmod5_cubic_homog_only_zero :
    ∀ x y : ZMod 5, 53 * x ^ 3 - 95 * x ^ 2 * y + 73 * x * y ^ 2 - 27 * y ^ 3 = 0 →
      x = 0 ∧ y = 0 := by
  decide

/-- `53 X^3 - 95 X^2 + 73 X - 27` has no rational root (hence is irreducible over `ℚ`). -/
theorem cubic_no_rat_root (q : ℚ) :
    53 * q ^ 3 - 95 * q ^ 2 + 73 * q - 27 ≠ 0 := by
  intro hq
  have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := hden_pos.ne'
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff hden_ne).mp (Rat.num_div_den q)
  have hq_int :
      ((53 * q.num ^ 3 - 95 * q.num ^ 2 * (q.den : ℤ) +
        73 * q.num * (q.den : ℤ) ^ 2 - 27 * (q.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hnum]
    have hmul :
        53 * (q * (q.den : ℚ)) ^ 3 - 95 * (q * (q.den : ℚ)) ^ 2 * (q.den : ℚ) +
        73 * (q * (q.den : ℚ)) * (q.den : ℚ) ^ 2 - 27 * (q.den : ℚ) ^ 3 =
        (53 * q ^ 3 - 95 * q ^ 2 + 73 * q - 27) * (q.den : ℚ) ^ 3 := by ring
    rw [hmul, hq, zero_mul]
  have hint :
      53 * q.num ^ 3 - 95 * q.num ^ 2 * (q.den : ℤ) +
      73 * q.num * (q.den : ℤ) ^ 2 - 27 * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hq_int
  have hmod :
      53 * (q.num : ZMod 5) ^ 3 - 95 * (q.num : ZMod 5) ^ 2 * ((q.den : ℤ) : ZMod 5) +
      73 * (q.num : ZMod 5) * ((q.den : ℤ) : ZMod 5) ^ 2 -
      27 * ((q.den : ℤ) : ZMod 5) ^ 3 = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 5)) hint
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_zero] using hcast
  obtain ⟨ha5, hb5⟩ := zmod5_cubic_homog_only_zero _ _ hmod
  have hda : (5 : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 5).mp ha5
  have hdb : (5 : ℤ) ∣ (q.den : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 5).mp hb5
  have hda_nat : 5 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hda
  have hdb_nat : 5 ∣ q.den := Int.ofNat_dvd.mp hdb
  have hgcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hda_nat hdb_nat
  rw [q.reduced] at hgcd
  omega

/-- No real root of `53 r^3 - 95 r^2 + 73 r - 27 = 0` satisfies any nonzero rational
quadratic equation `A r^2 + B r + C = 0`. -/
theorem cubic_not_quadratic {r : ℝ} (hr : 53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 = 0)
    {A B C : ℚ} (hq : (A : ℝ) * r ^ 2 + (B : ℝ) * r + (C : ℝ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  by_cases hA : A = 0
  · subst hA
    simp only [Rat.cast_zero, zero_mul, zero_add] at hq
    by_cases hB : B = 0
    · subst hB
      simp only [Rat.cast_zero, zero_mul, zero_add] at hq
      exact ⟨rfl, rfl, by exact_mod_cast hq⟩
    · have hB' : (B : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hB
      have hr_eq : r = ((-C / B : ℚ) : ℝ) := by
        push_cast
        field_simp [hB']
        linarith
      rw [hr_eq] at hr
      have hrat : ((53 * (-C / B) ^ 3 - 95 * (-C / B) ^ 2 + 73 * (-C / B) - 27 : ℚ) : ℝ) = 0 := by
        push_cast at hr ⊢; exact hr
      exact False.elim (cubic_no_rat_root (-C / B) (by exact_mod_cast hrat))
  · exfalso
    have hA' : (A : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hA
    let p : ℚ := B / A
    let q : ℚ := C / A
    have hpq : r ^ 2 + (p : ℝ) * r + (q : ℝ) = 0 := by
      have h1 : (p : ℝ) = (B : ℝ) / (A : ℝ) := by dsimp only [p]; push_cast; rfl
      have h2 : (q : ℝ) = (C : ℝ) / (A : ℝ) := by dsimp only [q]; push_cast; rfl
      rw [h1, h2]
      have h3 : (A : ℝ) * (r ^ 2 + (B : ℝ) / (A : ℝ) * r + (C : ℝ) / (A : ℝ)) = 0 := by
        field_simp [hA']; linarith
      exact (mul_eq_zero.mp h3).resolve_left hA'
    let L : ℚ := 53 * (p ^ 2 - q) + 95 * p + 73
    let M : ℚ := 53 * p * q + 95 * q - 27
    have hlin : (L : ℝ) * r + (M : ℝ) = 0 := by
      have hid :
          53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 =
          (53 * r - (53 * (p : ℝ) + 95)) * (r ^ 2 + (p : ℝ) * r + (q : ℝ)) +
          ((L : ℝ) * r + (M : ℝ)) := by
        dsimp only [L, M]
        push_cast
        ring
      rw [hpq, mul_zero, zero_add] at hid
      linarith
    by_cases hL : L = 0
    · have hM_real : (M : ℝ) = 0 := by
        rw [hL, Rat.cast_zero, zero_mul, zero_add] at hlin
        exact hlin
      have hM : M = 0 := by exact_mod_cast hM_real
      let x : ℚ := p + 95 / 53
      have hx : 53 * x ^ 3 - 95 * x ^ 2 + 73 * x - 27 = 0 := by
        have hpoly :
            53 * x ^ 3 - 95 * x ^ 2 + 73 * x - 27 =
            (53 * x - (53 * p + 95)) * (x ^ 2 + p * x + q) + (L * x + M) := by
          dsimp only [L, M]; ring
        have hfac : 53 * x - (53 * p + 95) = 0 := by dsimp only [x]; ring
        rw [hpoly, hfac, zero_mul, zero_add, hL, hM, zero_mul, add_zero]
      exact cubic_no_rat_root x hx
    · have hL' : (L : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hL
      have hr_eq : r = ((-M / L : ℚ) : ℝ) := by
        push_cast
        field_simp [hL']
        linarith
      rw [hr_eq] at hr
      have hrat : ((53 * (-M / L) ^ 3 - 95 * (-M / L) ^ 2 + 73 * (-M / L) - 27 : ℚ) : ℝ) = 0 := by
        push_cast at hr ⊢; exact hr
      exact cubic_no_rat_root (-M / L) (by exact_mod_cast hrat)

/-! ## Part 2: Vector algebra & finite candidate attainment (Theorem 3, §4) -/

abbrev Vec3 := ℝ × ℝ × ℝ
abbrev QVec3 := ℚ × ℚ × ℚ

def vdot (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def vnormSq (v : Vec3) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def vadd (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def vsmul (t : ℝ) (v : Vec3) : Vec3 :=
  (t * v.1, t * v.2.1, t * v.2.2)

def psub (p q : Row) : QVec3 :=
  ((p.1 : ℚ) - (q.1 : ℚ), (p.2.1 : ℚ) - (q.2.1 : ℚ), (p.2.2 : ℚ) - (q.2.2 : ℚ))

def qtoR (u : QVec3) : Vec3 :=
  ((u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ))

def qdot (u v : QVec3) : ℚ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def qcross (u v : QVec3) : QVec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def rowToQ (p : Row) : QVec3 :=
  ((p.1 : ℚ), (p.2.1 : ℚ), (p.2.2 : ℚ))

private lemma cost_sub_eq_vdot (x : Vec3) (p q : Row) :
    cost x.1 x.2.1 x.2.2 p - cost x.1 x.2.1 x.2.2 q = vdot (qtoR (psub p q)) x := by
  unfold cost vdot qtoR psub
  push_cast
  ring

private lemma cost_eq_vdot_row (x : Vec3) (p : Row) :
    cost x.1 x.2.1 x.2.2 p = vdot (qtoR (rowToQ p)) x := by
  unfold cost vdot qtoR rowToQ
  push_cast
  ring

private lemma cost_vadd (x w : Vec3) (p : Row) :
    cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 p =
    cost x.1 x.2.1 x.2.2 p + cost w.1 w.2.1 w.2.2 p := by
  unfold vadd cost; ring

private lemma cost_vsmul (t : ℝ) (w : Vec3) (p : Row) :
    cost (vsmul t w).1 (vsmul t w).2.1 (vsmul t w).2.2 p =
    t * cost w.1 w.2.1 w.2.2 p := by
  unfold vsmul cost; ring

/-- Normalized admissible region `NormCone = { (a, b, c) ∈ Cone : a + b + c = 1 }`. -/
def NormCone : Set Vec3 :=
  { v | Cone v.1 v.2.1 v.2.2 ∧ v.1 + v.2.1 + v.2.2 = 1 }

private lemma normCone_isCompact : IsCompact NormCone := by
  have hsub : NormCone ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨a, b, c⟩ ⟨⟨ha, hb, hc, _, _, _⟩, hsum⟩
    refine ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩
  have hclosed : IsClosed NormCone := by
    have h1 : IsClosed { v : Vec3 | 0 ≤ v.1 } := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { v : Vec3 | 0 ≤ v.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h3 : IsClosed { v : Vec3 | 0 ≤ v.2.2 } :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h4 : IsClosed { v : Vec3 | v.1 ^ 2 ≤ v.2.1 ^ 2 + v.2.2 ^ 2 } :=
      isClosed_le (continuous_fst.pow 2)
        (((continuous_fst.comp continuous_snd).pow 2).add
          ((continuous_snd.comp continuous_snd).pow 2))
    have h5 : IsClosed { v : Vec3 | v.2.1 ^ 2 ≤ v.2.2 ^ 2 + v.1 ^ 2 } :=
      isClosed_le ((continuous_fst.comp continuous_snd).pow 2)
        (((continuous_snd.comp continuous_snd).pow 2).add (continuous_fst.pow 2))
    have h6 : IsClosed { v : Vec3 | v.2.2 ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 } :=
      isClosed_le ((continuous_snd.comp continuous_snd).pow 2)
        ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
    have h7 : IsClosed { v : Vec3 | v.1 + v.2.1 + v.2.2 = 1 } :=
      isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd))
        continuous_const
    have heq : NormCone =
        { v : Vec3 | 0 ≤ v.1 } ∩ { v : Vec3 | 0 ≤ v.2.1 } ∩ { v : Vec3 | 0 ≤ v.2.2 } ∩
        { v : Vec3 | v.1 ^ 2 ≤ v.2.1 ^ 2 + v.2.2 ^ 2 } ∩
        { v : Vec3 | v.2.1 ^ 2 ≤ v.2.2 ^ 2 + v.1 ^ 2 } ∩
        { v : Vec3 | v.2.2 ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 } ∩
        { v : Vec3 | v.1 + v.2.1 + v.2.2 = 1 } := by
      ext ⟨a, b, c⟩
      simp only [NormCone, Cone, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset hclosed hsub

private lemma normCone_nonempty : NormCone.Nonempty :=
  ⟨(1 / 3, 1 / 3, 1 / 3), ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩⟩

private lemma continuous_cost (p : Row) :
    Continuous (fun v : Vec3 => cost v.1 v.2.1 v.2.2 p) := by
  unfold cost
  exact ((continuous_fst.mul continuous_const).add
    ((continuous_fst.comp continuous_snd).mul continuous_const)).add
    ((continuous_snd.comp continuous_snd).mul continuous_const)

private lemma continuous_finset_sup'_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Vec3 → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun v => s.sup' hs (fun i => f i v)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have h_eq : (fun v => (insert a s).sup' hs (fun i => f i v)) =
          (fun v => max (f a v) (s.sup' hs' (fun i => f i v))) := by
        funext v
        exact Finset.sup'_insert hs' (fun i => f i v)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuous_peak {n : ℕ} [NeZero n] (S : Rows n) :
    Continuous (fun v : Vec3 => peak S v.1 v.2.1 v.2.2) := by
  unfold peak
  exact continuous_finset_sup'_real Finset.univ Finset.univ_nonempty
    (fun i v => cost v.1 v.2.1 v.2.2 (S i)) (fun i _ => continuous_cost (S i))

private lemma exists_ball_pos_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hcont : ∀ i ∈ s, Continuous (f i)) (hpos : ∀ i ∈ s, 0 < f i 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i ∈ s, 0 < f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := ih (fun i hi => hcont i (Finset.mem_insert_of_mem hi))
      (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
    have hc : ContinuousAt (f a) 0 := (hcont a (Finset.mem_insert_self a s)).continuousAt
    have hp := hpos a (Finset.mem_insert_self a s)
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < f a t :=
      hc.eventually (Ioi_mem_nhds hp)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ₂, hδ₂, hball⟩ := hnhds
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hball (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht (min_le_right _ _))
    · exact h1 t (lt_of_lt_of_le ht (min_le_left _ _)) i hi'

private lemma exists_small_step_of_linear_strict {m : ℕ} (S : Rows m) (p_idx : Fin m)
    (x w : Vec3)
    (hact : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      cost w.1 w.2.1 w.2.2 (S i) = cost w.1 w.2.1 w.2.2 (S p_idx))
    (hle : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) ≤ cost x.1 x.2.1 x.2.2 (S p_idx)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i : Fin m,
      cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S i) ≤
      cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S p_idx) := by
  classical
  let inactive : Finset (Fin m) :=
    Finset.univ.filter (fun i => cost x.1 x.2.1 x.2.2 (S i) < cost x.1 x.2.1 x.2.2 (S p_idx))
  let g (i : Fin m) (t : ℝ) : ℝ :=
    (cost x.1 x.2.1 x.2.2 (S p_idx) - cost x.1 x.2.1 x.2.2 (S i)) +
    t * (cost w.1 w.2.1 w.2.2 (S p_idx) - cost w.1 w.2.1 w.2.2 (S i))
  have hcont : ∀ i ∈ inactive, Continuous (g i) := by
    intro i _
    unfold g
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hpos : ∀ i ∈ inactive, 0 < g i 0 := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    unfold g
    linarith
  obtain ⟨δ, hδ, hball⟩ := exists_ball_pos_finset inactive g hcont hpos
  refine ⟨δ, hδ, fun t ht i => ?_⟩
  rw [cost_vadd, cost_vadd, cost_vsmul, cost_vsmul]
  rcases (hle i).eq_or_lt with heq | hlt
  · rw [heq, hact i heq]
  · have hi : i ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hg := hball t ht i hi
    unfold g at hg
    linarith

/-- The three candidate direction classes of Theorem 3 (§4 of `PAPER.md (Sections 6-7)`). -/
def IsCandidate {m : ℕ} (S : Rows m) (p_idx : Fin m) (x : Vec3) : Prop :=
  -- Class 1: cut direction
  (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0) ∨
  -- Class 2: tight quadratic arc with a nontrivial active source tie
  ((x.1 ^ 2 = x.2.1 ^ 2 + x.2.2 ^ 2 ∨
    x.2.1 ^ 2 = x.2.2 ^ 2 + x.1 ^ 2 ∨
    x.2.2 ^ 2 = x.1 ^ 2 + x.2.1 ^ 2) ∧
   ∃ i : Fin m, S i ≠ S p_idx ∧
     cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx)) ∨
  -- Class 3: two independent active source ties
  (∃ i₁ i₂ : Fin m,
    cost x.1 x.2.1 x.2.2 (S i₁) = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
    cost x.1 x.2.1 x.2.2 (S i₂) = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
    qcross (psub (S i₁) (S p_idx)) (psub (S i₂) (S p_idx)) ≠ (0, 0, 0))

/-- Helper: strict positivity of a single continuous function near `0`. -/
private lemma exists_ball_pos_one (f : ℝ → ℝ) (hc : Continuous f) (h0 : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → 0 < f t := by
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < f t :=
    (hc.continuousAt (x := (0 : ℝ))).eventually (Ioi_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  exact ⟨δ, hδ, fun t ht => hball (by rw [Real.dist_eq, sub_zero]; exact ht)⟩

/-- Helper: tangent step on a tight quadratic arc `c^2 = a^2 + b^2` (with `a, b, c > 0`
and other two arcs strict) stays strictly inside `NormCone` in BOTH `±t` directions! -/
private lemma arc_tangent_contradiction {m : ℕ} (S : Rows m) (p_idx : Fin m)
    {x : Vec3} (hx : x ∈ NormCone)
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2)
    (hle : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) ≤ cost x.1 x.2.1 x.2.2 (S p_idx))
    (hno_tie : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      S i = S p_idx)
    (hmid : ∀ w : Vec3, w ≠ (0, 0, 0) →
      ¬ ((vadd x w ∈ NormCone ∧ ∀ i, cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) ≤
            cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx)) ∧
         (vadd x (vsmul (-1) w) ∈ NormCone ∧
          ∀ i, cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) ≤
            cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx))))
    (harc : x.2.2 ^ 2 = x.1 ^ 2 + x.2.1 ^ 2) : False := by
  have hqa_lt : x.1 ^ 2 < x.2.1 ^ 2 + x.2.2 ^ 2 := by nlinarith
  have hqb_lt : x.2.1 ^ 2 < x.2.2 ^ 2 + x.1 ^ 2 := by nlinarith
  let w : Vec3 := (-(x.2.1 + x.2.2), x.1 + x.2.2, x.2.1 - x.1)
  have hw_ne : w ≠ (0, 0, 0) := by
    intro h
    have h2 : x.1 + x.2.2 = 0 := congrArg (fun v : Vec3 => v.2.1) h
    linarith
  have hw_sum : w.1 + w.2.1 + w.2.2 = 0 := by dsimp only [w]; ring
  have hact : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      cost w.1 w.2.1 w.2.2 (S i) = cost w.1 w.2.1 w.2.2 (S p_idx) := by
    intro i hi; rw [hno_tie i hi]
  obtain ⟨δ_s, hδ_s, hstep_s⟩ := exists_small_step_of_linear_strict S p_idx x w hact hle
  obtain ⟨δ_1, hδ_1, h1⟩ := exists_ball_pos_one (fun t => x.1 + t * w.1)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using ha)
  obtain ⟨δ_2, hδ_2, h2⟩ := exists_ball_pos_one (fun t => x.2.1 + t * w.2.1)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using hb)
  obtain ⟨δ_3, hδ_3, h3⟩ := exists_ball_pos_one (fun t => x.2.2 + t * w.2.2)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using hc)
  obtain ⟨δ_a, hδ_a, hqa⟩ := exists_ball_pos_one
    (fun t => (x.2.1 + t * w.2.1) ^ 2 + (x.2.2 + t * w.2.2) ^ 2 - (x.1 + t * w.1) ^ 2)
    ((((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2))
    (by simp; linarith)
  obtain ⟨δ_b, hδ_b, hqb⟩ := exists_ball_pos_one
    (fun t => (x.2.2 + t * w.2.2) ^ 2 + (x.1 + t * w.1) ^ 2 - (x.2.1 + t * w.2.1) ^ 2)
    ((((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2))
    (by simp; linarith)
  let δ := min (min (min δ_s δ_1) (min δ_2 δ_3)) (min δ_a δ_b)
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ_s hδ_1) (lt_min hδ_2 hδ_3)) (lt_min hδ_a hδ_b)
  let ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  have hε_lt : ε < δ := half_lt_self hδ
  have hmem : ∀ t : ℝ, |t| < δ →
      vadd x (vsmul t w) ∈ NormCone ∧
      ∀ i, cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S i) ≤
        cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S p_idx) := by
    intro t ht
    have ht_s : |t| < δ_s := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have ht_1 : |t| < δ_1 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have ht_2 : |t| < δ_2 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have ht_3 : |t| < δ_3 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have ht_a : |t| < δ_a := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_b : |t| < δ_b := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
    have hqc : (x.2.2 + t * w.2.2) ^ 2 ≤ (x.1 + t * w.1) ^ 2 + (x.2.1 + t * w.2.1) ^ 2 := by
      have hid :
          (x.1 + t * w.1) ^ 2 + (x.2.1 + t * w.2.1) ^ 2 - (x.2.2 + t * w.2.2) ^ 2 =
          (x.1 ^ 2 + x.2.1 ^ 2 - x.2.2 ^ 2) +
          2 * t ^ 2 * (x.2.2 ^ 2 + x.2.1 * x.2.2 + x.1 * x.2.2 + x.1 * x.2.1) := by
        dsimp only [w]; ring
      have hpos_term : 0 ≤ 2 * t ^ 2 * (x.2.2 ^ 2 + x.2.1 * x.2.2 + x.1 * x.2.2 + x.1 * x.2.1) := by
        positivity
      linarith
    have hqa_t := hqa t ht_a
    have hqb_t := hqb t ht_b
    refine ⟨⟨⟨(h1 t ht_1).le, (h2 t ht_2).le, (h3 t ht_3).le, ?_, ?_, hqc⟩, ?_⟩, hstep_s t ht_s⟩
    · change (x.1 + t * w.1) ^ 2 ≤ (x.2.1 + t * w.2.1) ^ 2 + (x.2.2 + t * w.2.2) ^ 2; linarith
    · change (x.2.1 + t * w.2.1) ^ 2 ≤ (x.2.2 + t * w.2.2) ^ 2 + (x.1 + t * w.1) ^ 2; linarith
    · change (x.1 + t * w.1) + (x.2.1 + t * w.2.1) + (x.2.2 + t * w.2.2) = 1
      calc
        (x.1 + t * w.1) + (x.2.1 + t * w.2.1) + (x.2.2 + t * w.2.2) =
            (x.1 + x.2.1 + x.2.2) + t * (w.1 + w.2.1 + w.2.2) := by ring
        _ = 1 := by rw [hx.2, hw_sum]; ring
  have hεw_ne : vsmul ε w ≠ (0, 0, 0) := by
    intro h
    apply hw_ne
    have h1' : ε * w.1 = 0 := congrArg Prod.fst h
    have h2' : ε * w.2.1 = 0 := congrArg (fun v : Vec3 => v.2.1) h
    have h3' : ε * w.2.2 = 0 := congrArg (fun v : Vec3 => v.2.2) h
    ext <;> dsimp only
    · exact (mul_eq_zero.mp h1').resolve_left hε_pos.ne'
    · exact (mul_eq_zero.mp h2').resolve_left hε_pos.ne'
    · exact (mul_eq_zero.mp h3').resolve_left hε_pos.ne'
  have hneg_eq : vsmul (-1) (vsmul ε w) = vsmul (-ε) w := by
    unfold vsmul; ext <;> dsimp only <;> ring
  apply hmid (vsmul ε w) hεw_ne
  refine ⟨hmem ε (by rw [abs_of_pos hε_pos]; exact hε_lt), ?_⟩
  rw [hneg_eq]
  exact hmem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_lt)

/-- Symmetric versions for `a^2 = b^2 + c^2` and `b^2 = c^2 + a^2`. -/
private lemma arc_tangent_contradiction_a {m : ℕ} (S : Rows m) (p_idx : Fin m)
    {x : Vec3} (hx : x ∈ NormCone)
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2)
    (hle : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) ≤ cost x.1 x.2.1 x.2.2 (S p_idx))
    (hno_tie : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      S i = S p_idx)
    (hmid : ∀ w : Vec3, w ≠ (0, 0, 0) →
      ¬ ((vadd x w ∈ NormCone ∧ ∀ i, cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) ≤
            cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx)) ∧
         (vadd x (vsmul (-1) w) ∈ NormCone ∧
          ∀ i, cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) ≤
            cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx))))
    (harc : x.1 ^ 2 = x.2.1 ^ 2 + x.2.2 ^ 2) : False := by
  let S' : Rows m := fun i => ((S i).2.1, (S i).2.2, (S i).1)
  let x' : Vec3 := (x.2.1, x.2.2, x.1)
  have hcost_rot : ∀ (v : Vec3) (i : Fin m),
      cost v.2.1 v.2.2 v.1 (S' i) = cost v.1 v.2.1 v.2.2 (S i) := by
    intro v i; unfold cost S'; dsimp only; ring
  have hx' : x' ∈ NormCone := by
    obtain ⟨⟨h1, h2, h3, q1, q2, q3⟩, hs⟩ := hx
    exact ⟨⟨h2, h3, h1, q2, q3, q1⟩, by dsimp only [x']; linarith⟩
  apply arc_tangent_contradiction S' p_idx hx' hb hc ha
    (fun i => by dsimp only [x']; rw [hcost_rot x i, hcost_rot x p_idx]; exact hle i)
    (fun i hi => by
      dsimp only [x'] at hi
      rw [hcost_rot x i, hcost_rot x p_idx] at hi
      have hsi := hno_tie i hi
      dsimp only [S']; rw [hsi])
    ?_ (by dsimp only [x']; exact harc)
  intro w' hw' hpair
  let w : Vec3 := (w'.2.2, w'.1, w'.2.1)
  have hw_ne : w ≠ (0, 0, 0) := by
    intro h; apply hw'
    ext <;> dsimp only
    · exact congrArg (fun v : Vec3 => v.2.1) h
    · exact congrArg (fun v : Vec3 => v.2.2) h
    · exact congrArg Prod.fst h
  apply hmid w hw_ne
  obtain ⟨⟨h1n, h1c⟩, ⟨h2n, h2c⟩⟩ := hpair
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨⟨a1, b1, c1, q1, q2, q3⟩, hs⟩ := h1n
    exact ⟨⟨c1, a1, b1, q3, q1, q2⟩, by dsimp only [vadd, x', w] at hs ⊢; linarith⟩
  · intro i
    have hi := h1c i
    have eq1 : cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) =
        cost (vadd x' w').1 (vadd x' w').2.1 (vadd x' w').2.2 (S' i) := by
      dsimp only [vadd, x', w, S']; unfold cost; ring
    have eq2 : cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx) =
        cost (vadd x' w').1 (vadd x' w').2.1 (vadd x' w').2.2 (S' p_idx) := by
      dsimp only [vadd, x', w, S']; unfold cost; ring
    linarith
  · obtain ⟨⟨a1, b1, c1, q1, q2, q3⟩, hs⟩ := h2n
    exact ⟨⟨c1, a1, b1, q3, q1, q2⟩, by dsimp only [vadd, vsmul, x', w] at hs ⊢; linarith⟩
  · intro i
    have hi := h2c i
    have eq1 : cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) =
        cost (vadd x' (vsmul (-1) w')).1 (vadd x' (vsmul (-1) w')).2.1 (vadd x' (vsmul (-1) w')).2.2 (S' i) := by
      dsimp only [vadd, vsmul, x', w, S']; unfold cost; ring
    have eq2 : cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx) =
        cost (vadd x' (vsmul (-1) w')).1 (vadd x' (vsmul (-1) w')).2.1 (vadd x' (vsmul (-1) w')).2.2 (S' p_idx) := by
      dsimp only [vadd, vsmul, x', w, S']; unfold cost; ring
    linarith

private lemma arc_tangent_contradiction_b {m : ℕ} (S : Rows m) (p_idx : Fin m)
    {x : Vec3} (hx : x ∈ NormCone)
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2)
    (hle : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) ≤ cost x.1 x.2.1 x.2.2 (S p_idx))
    (hno_tie : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      S i = S p_idx)
    (hmid : ∀ w : Vec3, w ≠ (0, 0, 0) →
      ¬ ((vadd x w ∈ NormCone ∧ ∀ i, cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) ≤
            cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx)) ∧
         (vadd x (vsmul (-1) w) ∈ NormCone ∧
          ∀ i, cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) ≤
            cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx))))
    (harc : x.2.1 ^ 2 = x.2.2 ^ 2 + x.1 ^ 2) : False := by
  let S' : Rows m := fun i => ((S i).2.2, (S i).1, (S i).2.1)
  let x' : Vec3 := (x.2.2, x.1, x.2.1)
  have hcost_rot : ∀ (v : Vec3) (i : Fin m),
      cost v.2.2 v.1 v.2.1 (S' i) = cost v.1 v.2.1 v.2.2 (S i) := by
    intro v i; unfold cost S'; dsimp only; ring
  have hx' : x' ∈ NormCone := by
    obtain ⟨⟨h1, h2, h3, q1, q2, q3⟩, hs⟩ := hx
    exact ⟨⟨h3, h1, h2, q3, q1, q2⟩, by dsimp only [x']; linarith⟩
  apply arc_tangent_contradiction S' p_idx hx' hc ha hb
    (fun i => by dsimp only [x']; rw [hcost_rot x i, hcost_rot x p_idx]; exact hle i)
    (fun i hi => by
      dsimp only [x'] at hi
      rw [hcost_rot x i, hcost_rot x p_idx] at hi
      have hsi := hno_tie i hi
      dsimp only [S']; rw [hsi])
    ?_ (by dsimp only [x']; exact harc)
  intro w' hw' hpair
  let w : Vec3 := (w'.2.1, w'.2.2, w'.1)
  have hw_ne : w ≠ (0, 0, 0) := by
    intro h; apply hw'
    ext <;> dsimp only
    · exact congrArg (fun v : Vec3 => v.2.2) h
    · exact congrArg Prod.fst h
    · exact congrArg (fun v : Vec3 => v.2.1) h
  apply hmid w hw_ne
  obtain ⟨⟨h1n, h1c⟩, ⟨h2n, h2c⟩⟩ := hpair
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨⟨a1, b1, c1, q1, q2, q3⟩, hs⟩ := h1n
    exact ⟨⟨b1, c1, a1, q2, q3, q1⟩, by dsimp only [vadd, x', w] at hs ⊢; linarith⟩
  · intro i
    have hi := h1c i
    have eq1 : cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) =
        cost (vadd x' w').1 (vadd x' w').2.1 (vadd x' w').2.2 (S' i) := by
      dsimp only [vadd, x', w, S']; unfold cost; ring
    have eq2 : cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx) =
        cost (vadd x' w').1 (vadd x' w').2.1 (vadd x' w').2.2 (S' p_idx) := by
      dsimp only [vadd, x', w, S']; unfold cost; ring
    linarith
  · obtain ⟨⟨a1, b1, c1, q1, q2, q3⟩, hs⟩ := h2n
    exact ⟨⟨b1, c1, a1, q2, q3, q1⟩, by dsimp only [vadd, vsmul, x', w] at hs ⊢; linarith⟩
  · intro i
    have hi := h2c i
    have eq1 : cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) =
        cost (vadd x' (vsmul (-1) w')).1 (vadd x' (vsmul (-1) w')).2.1 (vadd x' (vsmul (-1) w')).2.2 (S' i) := by
      dsimp only [vadd, vsmul, x', w, S']; unfold cost; ring
    have eq2 : cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx) =
        cost (vadd x' (vsmul (-1) w')).1 (vadd x' (vsmul (-1) w')).2.1 (vadd x' (vsmul (-1) w')).2.2 (S' p_idx) := by
      dsimp only [vadd, vsmul, x', w, S']; unfold cost; ring
    linarith

/-- Helper: if `x` is strictly interior to `NormCone` and all active source ties are collinear,
there exists a nonzero perturbation `w` in the normalization plane orthogonal to all active ties,
contradicting the midpoint property. -/
private lemma interior_collinear_contradiction {m : ℕ} (S : Rows m) (p_idx : Fin m)
    {x : Vec3} (hx : x ∈ NormCone)
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2)
    (hqa : x.1 ^ 2 < x.2.1 ^ 2 + x.2.2 ^ 2)
    (hqb : x.2.1 ^ 2 < x.2.2 ^ 2 + x.1 ^ 2)
    (hqc : x.2.2 ^ 2 < x.1 ^ 2 + x.2.1 ^ 2)
    (hle : ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) ≤ cost x.1 x.2.1 x.2.2 (S p_idx))
    (hcol : ∀ i₁ i₂ : Fin m,
      cost x.1 x.2.1 x.2.2 (S i₁) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      cost x.1 x.2.1 x.2.2 (S i₂) = cost x.1 x.2.1 x.2.2 (S p_idx) →
      qcross (psub (S i₁) (S p_idx)) (psub (S i₂) (S p_idx)) = (0, 0, 0))
    (hmid : ∀ w : Vec3, w ≠ (0, 0, 0) →
      ¬ ((vadd x w ∈ NormCone ∧ ∀ i, cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) ≤
            cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx)) ∧
         (vadd x (vsmul (-1) w) ∈ NormCone ∧
          ∀ i, cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) ≤
            cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx)))) :
    False := by
  have h1m10_ne : ((1 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ (0, 0, 0) := by
    intro h; have : (1 : ℝ) = 0 := congrArg Prod.fst h; norm_num at this
  have hw_ex : ∃ w : Vec3, w ≠ (0, 0, 0) ∧ w.1 + w.2.1 + w.2.2 = 0 ∧
      ∀ i : Fin m, cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) →
        cost w.1 w.2.1 w.2.2 (S i) = cost w.1 w.2.1 w.2.2 (S p_idx) := by
    by_cases hex : ∃ i₀ : Fin m,
        cost x.1 x.2.1 x.2.2 (S i₀) = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
        psub (S i₀) (S p_idx) ≠ (0, 0, 0)
    · obtain ⟨i₀, hi₀_eq, hi₀_ne⟩ := hex
      let u : QVec3 := psub (S i₀) (S p_idx)
      by_cases hpar : qcross (1, 1, 1) u = (0, 0, 0)
      · refine ⟨(1, -1, 0), h1m10_ne, by norm_num, fun i hi => ?_⟩
        have hc0 := hcol i₀ i hi₀_eq hi
        let v := psub (S i) (S p_idx)
        have hu1 : 1 * u.2.2 - 1 * u.2.1 = 0 := congrArg Prod.fst hpar
        have hu2 : 1 * u.1 - 1 * u.2.2 = 0 := congrArg (fun z : QVec3 => z.2.1) hpar
        have hu3 : 1 * u.2.1 - 1 * u.1 = 0 := congrArg (fun z : QVec3 => z.2.2) hpar
        have hu_nz : u.1 ≠ 0 := by
          intro h0; apply hi₀_ne
          ext <;> dsimp only <;> linarith
        have hcr3 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := congrArg (fun z : QVec3 => z.2.2) hc0
        have hv_eq : v.1 = v.2.1 := by
          have heq_u : u.2.1 = u.1 := by linarith
          rw [heq_u] at hcr3
          have : u.1 * (v.2.1 - v.1) = 0 := by ring_nf at hcr3 ⊢; linarith
          have := (mul_eq_zero.mp this).resolve_left hu_nz
          linarith
        have hsub : cost (1 : ℝ) (-1) 0 (S i) - cost 1 (-1) 0 (S p_idx) = 0 := by
          have h := cost_sub_eq_vdot (1, -1, 0) (S i) (S p_idx)
          dsimp only at h
          rw [h]
          unfold vdot qtoR
          change (v.1 : ℝ) * 1 + (v.2.1 : ℝ) * (-1) + (v.2.2 : ℝ) * 0 = 0
          rw [hv_eq]; ring
        linarith
      · let wq : QVec3 := qcross (1, 1, 1) u
        refine ⟨qtoR wq, ?_, ?_, fun i hi => ?_⟩
        · intro h0
          apply hpar
          ext
          · exact Rat.cast_eq_zero.mp (congrArg Prod.fst h0)
          · exact Rat.cast_eq_zero.mp (congrArg (fun z : Vec3 => z.2.1) h0)
          · exact Rat.cast_eq_zero.mp (congrArg (fun z : Vec3 => z.2.2) h0)
        · unfold qtoR wq qcross; push_cast; ring
        · have hc0 := hcol i₀ i hi₀_eq hi
          let v := psub (S i) (S p_idx)
          have h1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 := congrArg Prod.fst hc0
          have h2 : u.2.2 * v.1 - u.1 * v.2.2 = 0 := congrArg (fun z : QVec3 => z.2.1) hc0
          have h3 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := congrArg (fun z : QVec3 => z.2.2) hc0
          have hdot_q : qdot v wq = 0 := by
            unfold qdot wq qcross
            dsimp only
            linarith
          have hsub : cost (qtoR wq).1 (qtoR wq).2.1 (qtoR wq).2.2 (S i) -
              cost (qtoR wq).1 (qtoR wq).2.1 (qtoR wq).2.2 (S p_idx) = 0 := by
            rw [cost_sub_eq_vdot]
            have : vdot (qtoR v) (qtoR wq) = ((qdot v wq : ℚ) : ℝ) := by
              unfold vdot qtoR qdot; push_cast; ring
            rw [this, hdot_q, Rat.cast_zero]
          linarith
    · push Not at hex
      refine ⟨(1, -1, 0), h1m10_ne, by norm_num, fun i hi => ?_⟩
      have h0 := hex i hi
      have hsub : cost (1 : ℝ) (-1) 0 (S i) - cost 1 (-1) 0 (S p_idx) = 0 := by
        have h := cost_sub_eq_vdot (1, -1, 0) (S i) (S p_idx)
        dsimp only at h
        rw [h, h0]
        unfold vdot qtoR; simp
      linarith
  obtain ⟨w, hw_ne, hw_sum, hact⟩ := hw_ex
  obtain ⟨δ_s, hδ_s, hstep_s⟩ := exists_small_step_of_linear_strict S p_idx x w hact hle
  obtain ⟨δ_1, hδ_1, h1⟩ := exists_ball_pos_one (fun t => x.1 + t * w.1)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using ha)
  obtain ⟨δ_2, hδ_2, h2⟩ := exists_ball_pos_one (fun t => x.2.1 + t * w.2.1)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using hb)
  obtain ⟨δ_3, hδ_3, h3⟩ := exists_ball_pos_one (fun t => x.2.2 + t * w.2.2)
    (continuous_const.add (continuous_id.mul continuous_const)) (by simpa using hc)
  obtain ⟨δ_a, hδ_a, hqa'⟩ := exists_ball_pos_one
    (fun t => (x.2.1 + t * w.2.1) ^ 2 + (x.2.2 + t * w.2.2) ^ 2 - (x.1 + t * w.1) ^ 2)
    ((((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2))
    (by simp; linarith)
  obtain ⟨δ_b, hδ_b, hqb'⟩ := exists_ball_pos_one
    (fun t => (x.2.2 + t * w.2.2) ^ 2 + (x.1 + t * w.1) ^ 2 - (x.2.1 + t * w.2.1) ^ 2)
    ((((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2))
    (by simp; linarith)
  obtain ⟨δ_c, hδ_c, hqc'⟩ := exists_ball_pos_one
    (fun t => (x.1 + t * w.1) ^ 2 + (x.2.1 + t * w.2.1) ^ 2 - (x.2.2 + t * w.2.2) ^ 2)
    ((((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2))
    (by simp; linarith)
  let δ := min (min (min δ_s δ_1) (min δ_2 δ_3)) (min (min δ_a δ_b) δ_c)
  have hδ : 0 < δ :=
    lt_min (lt_min (lt_min hδ_s hδ_1) (lt_min hδ_2 hδ_3)) (lt_min (lt_min hδ_a hδ_b) hδ_c)
  let ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  have hε_lt : ε < δ := half_lt_self hδ
  have hmem : ∀ t : ℝ, |t| < δ →
      vadd x (vsmul t w) ∈ NormCone ∧
      ∀ i, cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S i) ≤
        cost (vadd x (vsmul t w)).1 (vadd x (vsmul t w)).2.1 (vadd x (vsmul t w)).2.2 (S p_idx) := by
    intro t ht
    have ht_s : |t| < δ_s := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have ht_1 : |t| < δ_1 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have ht_2 : |t| < δ_2 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have ht_3 : |t| < δ_3 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have ht_a : |t| < δ_a := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have ht_b : |t| < δ_b := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have ht_c : |t| < δ_c := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
    have hqa_t := hqa' t ht_a
    have hqb_t := hqb' t ht_b
    have hqc_t := hqc' t ht_c
    refine ⟨⟨⟨(h1 t ht_1).le, (h2 t ht_2).le, (h3 t ht_3).le, ?_, ?_, ?_⟩, ?_⟩, hstep_s t ht_s⟩
    · change (x.1 + t * w.1) ^ 2 ≤ (x.2.1 + t * w.2.1) ^ 2 + (x.2.2 + t * w.2.2) ^ 2; linarith
    · change (x.2.1 + t * w.2.1) ^ 2 ≤ (x.2.2 + t * w.2.2) ^ 2 + (x.1 + t * w.1) ^ 2; linarith
    · change (x.2.2 + t * w.2.2) ^ 2 ≤ (x.1 + t * w.1) ^ 2 + (x.2.1 + t * w.2.1) ^ 2; linarith
    · change (x.1 + t * w.1) + (x.2.1 + t * w.2.1) + (x.2.2 + t * w.2.2) = 1
      calc
        (x.1 + t * w.1) + (x.2.1 + t * w.2.1) + (x.2.2 + t * w.2.2) =
            (x.1 + x.2.1 + x.2.2) + t * (w.1 + w.2.1 + w.2.2) := by ring
        _ = 1 := by rw [hx.2, hw_sum]; ring
  have hεw_ne : vsmul ε w ≠ (0, 0, 0) := by
    intro h
    apply hw_ne
    have h1' : ε * w.1 = 0 := congrArg Prod.fst h
    have h2' : ε * w.2.1 = 0 := congrArg (fun v : Vec3 => v.2.1) h
    have h3' : ε * w.2.2 = 0 := congrArg (fun v : Vec3 => v.2.2) h
    ext <;> dsimp only
    · exact (mul_eq_zero.mp h1').resolve_left hε_pos.ne'
    · exact (mul_eq_zero.mp h2').resolve_left hε_pos.ne'
    · exact (mul_eq_zero.mp h3').resolve_left hε_pos.ne'
  have hneg_eq : vsmul (-1) (vsmul ε w) = vsmul (-ε) w := by
    unfold vsmul; ext <;> dsimp only <;> ring
  apply hmid (vsmul ε w) hεw_ne
  refine ⟨hmem ε (by rw [abs_of_pos hε_pos]; exact hε_lt), ?_⟩
  rw [hneg_eq]
  exact hmem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_lt)

/-- **Theorem 3 (Finite Candidate Attainment, §4 of `PAPER.md (Sections 6-7)`).**
For every fixed pair `S : Fin m → Profile`, `T : Fin n → Profile` (`2 ≤ m`, `2 ≤ n`, `cover T`),
`ρ = MatchPrice.limit S T` is attained at a normalized admissible direction `x ∈ NormCone`
belonging to one of the three finite candidate classes (cut direction, tight quadratic arc
with active source tie, or two independent active source ties). -/
theorem finite_candidate_attainment {m n : ℕ} [NeZero m] [NeZero n]
    (S : Rows m) (T : Rows n) (ht : cover T) :
    ∃ (x : Vec3) (p_idx : Fin m) (t_idx : Fin n),
      x ∈ NormCone ∧
      0 < cost x.1 x.2.1 x.2.2 (T t_idx) ∧
      cost x.1 x.2.1 x.2.2 (S p_idx) = limit S T * cost x.1 x.2.1 x.2.2 (T t_idx) ∧
      peak S x.1 x.2.1 x.2.2 = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
      peak T x.1 x.2.1 x.2.2 = cost x.1 x.2.1 x.2.2 (T t_idx) ∧
      IsCandidate S p_idx x := by
  let ρ := limit S T
  have hT_pos : ∀ v ∈ NormCone, 0 < peak T v.1 v.2.1 v.2.2 := by
    intro v hv
    have hf := floor T ht hv.1 (by linarith [hv.2])
    linarith
  have hcont_ratio : ContinuousOn (fun v : Vec3 => peak S v.1 v.2.1 v.2.2 / peak T v.1 v.2.1 v.2.2)
      NormCone :=
    (continuous_peak S).continuousOn.div (continuous_peak T).continuousOn
      (fun v hv => (hT_pos v hv).ne')
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := normCone_isCompact.exists_isMinOn normCone_nonempty hcont_ratio
  have hρ_eq : peak S d₀.1 d₀.2.1 d₀.2.2 / peak T d₀.1 d₀.2.1 d₀.2.2 = ρ := by
    obtain ⟨hg, _⟩ := greatest S T ht
    have hle1 : ρ ≤ peak S d₀.1 d₀.2.1 d₀.2.2 / peak T d₀.1 d₀.2.1 d₀.2.2 := by
      rw [le_div_iff₀ (hT_pos d₀ hd₀_mem)]
      exact compare S T hg.1 hd₀_mem.1
    have hle2 : peak S d₀.1 d₀.2.1 d₀.2.2 / peak T d₀.1 d₀.2.1 d₀.2.2 ≤ ρ := by
      apply hg.2
      intro a b c ha hb hc qa qb qc j
      obtain ⟨i, hi⟩ := at_peak S a b c
      refine ⟨i, ?_⟩
      rw [← hi]
      by_cases hsum0 : a + b + c = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        have hc0 : c = 0 := by linarith
        subst ha0; subst hb0; subst hc0
        have hcj : cost 0 0 0 (T j) = 0 := by unfold cost; ring
        have hps : peak S 0 0 0 = 0 := by
          obtain ⟨k, hk⟩ := at_peak S 0 0 0
          rw [hk]; unfold cost; ring
        rw [hcj, mul_zero, hps]
      · have hs_pos : 0 < a + b + c := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
        let s := a + b + c
        let v : Vec3 := (a / s, b / s, c / s)
        have hv_mem : v ∈ NormCone := by
          refine ⟨⟨div_nonneg ha hs_pos.le, div_nonneg hb hs_pos.le, div_nonneg hc hs_pos.le,
            ?_, ?_, ?_⟩, ?_⟩
          · rw [div_pow, div_pow, div_pow, ← add_div]
            exact div_le_div_of_nonneg_right qa (sq_nonneg s)
          · rw [div_pow, div_pow, div_pow, ← add_div]
            exact div_le_div_of_nonneg_right qb (sq_nonneg s)
          · rw [div_pow, div_pow, div_pow, ← add_div]
            exact div_le_div_of_nonneg_right qc (sq_nonneg s)
          · change a / s + b / s + c / s = 1
            rw [← add_div, ← add_div]
            exact div_self hs_pos.ne'
        have hmin_v : peak S d₀.1 d₀.2.1 d₀.2.2 / peak T d₀.1 d₀.2.1 d₀.2.2 ≤
            peak S v.1 v.2.1 v.2.2 / peak T v.1 v.2.1 v.2.2 := hd₀_min hv_mem
        rw [le_div_iff₀ (hT_pos v hv_mem)] at hmin_v
        have hscale_cost : ∀ (p : Row), cost v.1 v.2.1 v.2.2 p = cost a b c p / s := by
          intro p; unfold cost v; field_simp [hs_pos.ne']
        have hscale_S : peak S v.1 v.2.1 v.2.2 = peak S a b c / s := by
          obtain ⟨k1, hk1⟩ := at_peak S v.1 v.2.1 v.2.2
          obtain ⟨k2, hk2⟩ := at_peak S a b c
          apply le_antisymm
          · rw [hk1, hscale_cost]
            exact div_le_div_of_nonneg_right (le_peak S a b c k1) hs_pos.le
          · rw [hk2, ← hscale_cost]
            exact le_peak S v.1 v.2.1 v.2.2 k2
        have hscale_T : peak T v.1 v.2.1 v.2.2 = peak T a b c / s := by
          obtain ⟨k1, hk1⟩ := at_peak T v.1 v.2.1 v.2.2
          obtain ⟨k2, hk2⟩ := at_peak T a b c
          apply le_antisymm
          · rw [hk1, hscale_cost]
            exact div_le_div_of_nonneg_right (le_peak T a b c k1) hs_pos.le
          · rw [hk2, ← hscale_cost]
            exact le_peak T v.1 v.2.1 v.2.2 k2
        rw [hscale_S, hscale_T, ← mul_div_assoc] at hmin_v
        have hmul := (div_le_div_iff_of_pos_right hs_pos).mp hmin_v
        have hrat_nn : 0 ≤ peak S d₀.1 d₀.2.1 d₀.2.2 / peak T d₀.1 d₀.2.1 d₀.2.2 := by
          apply div_nonneg _ (hT_pos d₀ hd₀_mem).le
          obtain ⟨k, hk⟩ := at_peak S d₀.1 d₀.2.1 d₀.2.2
          rw [hk]; unfold cost
          obtain ⟨ha0, hb0, hc0, _, _, _⟩ := hd₀_mem.1
          positivity
        exact (mul_le_mul_of_nonneg_left (le_peak T a b c j) hrat_nn).trans hmul
    exact le_antisymm hle2 hle1
  obtain ⟨p_idx, hp_idx⟩ := at_peak S d₀.1 d₀.2.1 d₀.2.2
  obtain ⟨t_idx, ht_idx⟩ := at_peak T d₀.1 d₀.2.1 d₀.2.2
  let C : Set Vec3 :=
    { v | v ∈ NormCone ∧ ∀ i : Fin m, cost v.1 v.2.1 v.2.2 (S i) ≤ cost v.1 v.2.1 v.2.2 (S p_idx) }
  let Z : Set Vec3 :=
    { v | v ∈ C ∧ cost v.1 v.2.1 v.2.2 (S p_idx) = ρ * cost v.1 v.2.1 v.2.2 (T t_idx) }
  have hd₀_Z : d₀ ∈ Z := by
    refine ⟨⟨hd₀_mem, fun i => by rw [← hp_idx]; exact le_peak S d₀.1 d₀.2.1 d₀.2.2 i⟩, ?_⟩
    have hmul : peak S d₀.1 d₀.2.1 d₀.2.2 = ρ * peak T d₀.1 d₀.2.1 d₀.2.2 :=
      (div_eq_iff (hT_pos d₀ hd₀_mem).ne').mp hρ_eq
    rw [hp_idx, ht_idx] at hmul
    exact hmul
  have hZ_closed : IsClosed Z := by
    have hC_closed : IsClosed C := by
      have h1 : IsClosed (⋂ i : Fin m, { v : Vec3 | cost v.1 v.2.1 v.2.2 (S i) ≤
          cost v.1 v.2.1 v.2.2 (S p_idx) }) :=
        isClosed_iInter (fun i => isClosed_le (continuous_cost (S i)) (continuous_cost (S p_idx)))
      have heq : C = NormCone ∩ ⋂ i : Fin m, { v : Vec3 | cost v.1 v.2.1 v.2.2 (S i) ≤
          cost v.1 v.2.1 v.2.2 (S p_idx) } := by
        ext v; simp [C]
      rw [heq]
      exact normCone_isCompact.isClosed.inter h1
    have h2 : IsClosed { v : Vec3 | cost v.1 v.2.1 v.2.2 (S p_idx) =
        ρ * cost v.1 v.2.1 v.2.2 (T t_idx) } :=
      isClosed_eq (continuous_cost (S p_idx)) (continuous_const.mul (continuous_cost (T t_idx)))
    exact hC_closed.inter h2
  have hZ_compact : IsCompact Z :=
    normCone_isCompact.of_isClosed_subset hZ_closed (fun v hv => hv.1.1)
  have hnorm_cont : Continuous vnormSq := by
    unfold vnormSq
    exact ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
      ((continuous_snd.comp continuous_snd).pow 2)
  obtain ⟨x, hx_Z, hx_max⟩ := hZ_compact.exists_isMaxOn ⟨d₀, hd₀_Z⟩ hnorm_cont.continuousOn
  obtain ⟨⟨hx_K, hx_cell⟩, hx_eq⟩ := hx_Z
  have hslack_nn : ∀ v ∈ C, ρ * cost v.1 v.2.1 v.2.2 (T t_idx) ≤ cost v.1 v.2.1 v.2.2 (S p_idx) := by
    intro v hv
    obtain ⟨hg, hρ_nn⟩ := greatest S T ht
    have hS_eq : peak S v.1 v.2.1 v.2.2 = cost v.1 v.2.1 v.2.2 (S p_idx) := by
      apply le_antisymm
      · obtain ⟨k, hk⟩ := at_peak S v.1 v.2.1 v.2.2
        rw [hk]; exact hv.2 k
      · exact le_peak S v.1 v.2.1 v.2.2 p_idx
    have hcomp := compare S T hg.1 hv.1.1
    rw [hS_eq] at hcomp
    exact (mul_le_mul_of_nonneg_left (le_peak T v.1 v.2.1 v.2.2 t_idx) hρ_nn).trans hcomp
  have ht'_ex : ∃ t' : Fin n, 0 < cost x.1 x.2.1 x.2.2 (T t') ∧
      cost x.1 x.2.1 x.2.2 (S p_idx) = ρ * cost x.1 x.2.1 x.2.2 (T t') := by
    by_cases hpos : 0 < cost x.1 x.2.1 x.2.2 (T t_idx)
    · exact ⟨t_idx, hpos, hx_eq⟩
    · have h0 : cost x.1 x.2.1 x.2.2 (T t_idx) = 0 := by
        have hnn : 0 ≤ cost x.1 x.2.1 x.2.2 (T t_idx) := by
          unfold cost; obtain ⟨ha, hb, hc, _, _, _⟩ := hx_K.1; positivity
        linarith
      have hS0 : cost x.1 x.2.1 x.2.2 (S p_idx) = 0 := by rw [hx_eq, h0, mul_zero]
      have hpeakS0 : peak S x.1 x.2.1 x.2.2 = 0 := by
        obtain ⟨k, hk⟩ := at_peak S x.1 x.2.1 x.2.2
        have hnn : 0 ≤ cost x.1 x.2.1 x.2.2 (S k) := by
          unfold cost; obtain ⟨ha, hb, hc, _, _, _⟩ := hx_K.1; positivity
        rw [hk]
        linarith [hx_cell k, hS0, hnn]
      obtain ⟨hg, hρ_nn⟩ := greatest S T ht
      have hcomp := compare S T hg.1 hx_K.1
      rw [hpeakS0] at hcomp
      change 0 ≤ ρ at hρ_nn
      change ρ * peak T x.1 x.2.1 x.2.2 ≤ 0 at hcomp
      have hρ0 : ρ = 0 := by nlinarith [hT_pos x hx_K]
      obtain ⟨t', ht'⟩ := at_peak T x.1 x.2.1 x.2.2
      exact ⟨t', by rw [← ht']; exact hT_pos x hx_K, by rw [hS0, hρ0, zero_mul]⟩
  obtain ⟨t', ht'_pos, ht'_eq⟩ := ht'_ex
  have hmid : ∀ w : Vec3, w ≠ (0, 0, 0) →
      ¬ ((vadd x w ∈ NormCone ∧ ∀ i, cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S i) ≤
            cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx)) ∧
         (vadd x (vsmul (-1) w) ∈ NormCone ∧
          ∀ i, cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S i) ≤
            cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx))) := by
    intro w hw ⟨hp, hm⟩
    have hsp := hslack_nn (vadd x w) hp
    have hsm := hslack_nn (vadd x (vsmul (-1) w)) hm
    have hsum_s :
        cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (S p_idx) +
        cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (S p_idx) =
        2 * cost x.1 x.2.1 x.2.2 (S p_idx) := by
      unfold vadd vsmul cost; ring
    have hsum_t :
        cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (T t_idx) +
        cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (T t_idx) =
        2 * cost x.1 x.2.1 x.2.2 (T t_idx) := by
      unfold vadd vsmul cost; ring
    have hsum_mul :
        ρ * cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (T t_idx) +
        ρ * cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (T t_idx) =
        2 * (ρ * cost x.1 x.2.1 x.2.2 (T t_idx)) := by
      calc
        _ = ρ * (cost (vadd x w).1 (vadd x w).2.1 (vadd x w).2.2 (T t_idx) +
              cost (vadd x (vsmul (-1) w)).1 (vadd x (vsmul (-1) w)).2.1 (vadd x (vsmul (-1) w)).2.2 (T t_idx)) := by ring
        _ = ρ * (2 * cost x.1 x.2.1 x.2.2 (T t_idx)) := by rw [hsum_t]
        _ = 2 * (ρ * cost x.1 x.2.1 x.2.2 (T t_idx)) := by ring
    have hpZ : vadd x w ∈ Z := ⟨hp, by linarith only [hsp, hsm, hsum_s, hsum_mul, hx_eq]⟩
    have hmZ : vadd x (vsmul (-1) w) ∈ Z := ⟨hm, by linarith only [hsp, hsm, hsum_s, hsum_mul, hx_eq]⟩
    have hnp : vnormSq (vadd x w) ≤ vnormSq x := hx_max hpZ
    have hnm : vnormSq (vadd x (vsmul (-1) w)) ≤ vnormSq x := hx_max hmZ
    have hpar : vnormSq (vadd x w) + vnormSq (vadd x (vsmul (-1) w)) = 2 * vnormSq x + 2 * vnormSq w := by
      unfold vnormSq vadd vsmul; ring
    have hw0 : vnormSq w ≤ 0 := by linarith
    unfold vnormSq at hw0
    apply hw
    ext <;> dsimp only <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2.1, sq_nonneg w.2.2]
  have hpmax : peak S x.1 x.2.1 x.2.2 = cost x.1 x.2.1 x.2.2 (S p_idx) := by
    obtain ⟨i, hi⟩ := at_peak S x.1 x.2.1 x.2.2
    exact le_antisymm (hi.le.trans (hx_cell i)) (le_peak S _ _ _ p_idx)
  obtain ⟨j, hj⟩ := at_peak T x.1 x.2.1 x.2.2
  obtain ⟨hgreat, hnn⟩ := greatest S T ht
  have heqpeak : peak S x.1 x.2.1 x.2.2 = limit S T * peak T x.1 x.2.1 x.2.2 := by
    apply le_antisymm _ (compare S T hgreat.1 hx_K.1)
    rw [hpmax, ht'_eq]
    exact mul_le_mul_of_nonneg_left (le_peak T _ _ _ t') hnn
  refine ⟨x, p_idx, j, hx_K, by rw [← hj]; exact hT_pos x hx_K,
    by rw [← hpmax, ← hj]; exact heqpeak, hpmax, hj, ?_⟩
  have ⟨⟨ha0, hb0, hc0, qa, qb, qc⟩, _⟩ := hx_K
  by_cases hcut : x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0
  · exact Or.inl hcut
  push Not at hcut
  have ha : 0 < x.1 := lt_of_le_of_ne ha0 (Ne.symm hcut.1)
  have hb : 0 < x.2.1 := lt_of_le_of_ne hb0 (Ne.symm hcut.2.1)
  have hc : 0 < x.2.2 := lt_of_le_of_ne hc0 (Ne.symm hcut.2.2)
  by_cases harc : x.1 ^ 2 = x.2.1 ^ 2 + x.2.2 ^ 2 ∨
      x.2.1 ^ 2 = x.2.2 ^ 2 + x.1 ^ 2 ∨
      x.2.2 ^ 2 = x.1 ^ 2 + x.2.1 ^ 2
  · by_cases htie : ∃ i : Fin m, S i ≠ S p_idx ∧
        cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx)
    · exact Or.inr (Or.inl ⟨harc, htie⟩)
    · push Not at htie
      have hno_tie : ∀ i : Fin m,
          cost x.1 x.2.1 x.2.2 (S i) = cost x.1 x.2.1 x.2.2 (S p_idx) → S i = S p_idx := by
        intro i hi; by_contra hne; exact htie i hne hi
      rcases harc with hA | hB | hC
      · exact False.elim (arc_tangent_contradiction_a S p_idx hx_K ha hb hc hx_cell hno_tie hmid hA)
      · exact False.elim (arc_tangent_contradiction_b S p_idx hx_K ha hb hc hx_cell hno_tie hmid hB)
      · exact False.elim (arc_tangent_contradiction S p_idx hx_K ha hb hc hx_cell hno_tie hmid hC)
  · push Not at harc
    have hqa_lt : x.1 ^ 2 < x.2.1 ^ 2 + x.2.2 ^ 2 := lt_of_le_of_ne qa harc.1
    have hqb_lt : x.2.1 ^ 2 < x.2.2 ^ 2 + x.1 ^ 2 := lt_of_le_of_ne qb harc.2.1
    have hqc_lt : x.2.2 ^ 2 < x.1 ^ 2 + x.2.1 ^ 2 := lt_of_le_of_ne qc harc.2.2
    by_cases hind : ∃ i₁ i₂ : Fin m,
        cost x.1 x.2.1 x.2.2 (S i₁) = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
        cost x.1 x.2.1 x.2.2 (S i₂) = cost x.1 x.2.1 x.2.2 (S p_idx) ∧
        qcross (psub (S i₁) (S p_idx)) (psub (S i₂) (S p_idx)) ≠ (0, 0, 0)
    · exact Or.inr (Or.inr hind)
    · push Not at hind
      exact False.elim (interior_collinear_contradiction S p_idx hx_K ha hb hc
        hqa_lt hqb_lt hqc_lt hx_cell hind hmid)

/-! ## Part 3: Algebraic degree ≤ 2 at every candidate class -/

/-- Helper: if `x ∈ NormCone` is collinear with a nonzero rational vector `v : QVec3`
and `cost x (T t_idx) > 0`, then `ρ` is rational (satisfies a nonzero rational quadratic with `A = 0`). -/
private lemma rational_of_collinear_qvec {x : Vec3} {ρ : ℝ} {p t : Row}
    (hx_sum : x.1 + x.2.1 + x.2.2 = 1)
    (ht_pos : 0 < cost x.1 x.2.1 x.2.2 t)
    (hρ : cost x.1 x.2.1 x.2.2 p = ρ * cost x.1 x.2.1 x.2.2 t)
    (v : QVec3) (hv_ne : v ≠ (0, 0, 0))
    (hcol1 : (v.2.1 : ℝ) * x.2.2 = (v.2.2 : ℝ) * x.2.1)
    (hcol2 : (v.2.2 : ℝ) * x.1 = (v.1 : ℝ) * x.2.2)
    (hcol3 : (v.1 : ℝ) * x.2.1 = (v.2.1 : ℝ) * x.1) :
    ∃ A B C : ℚ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * ρ ^ 2 + (B : ℝ) * ρ + (C : ℝ) = 0 := by
  have hs1 : (v.1 : ℝ) = x.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) := by
    push_cast
    calc
      (v.1 : ℝ) = (v.1 : ℝ) * (x.1 + x.2.1 + x.2.2) := by rw [hx_sum, mul_one]
      _ = (v.1 : ℝ) * x.1 + (v.1 : ℝ) * x.2.1 + (v.1 : ℝ) * x.2.2 := by ring
      _ = (v.1 : ℝ) * x.1 + (v.2.1 : ℝ) * x.1 + (v.2.2 : ℝ) * x.1 := by rw [hcol3, ← hcol2]
      _ = x.1 * ((v.1 : ℝ) + (v.2.1 : ℝ) + (v.2.2 : ℝ)) := by ring
  have hs2 : (v.2.1 : ℝ) = x.2.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) := by
    push_cast
    calc
      (v.2.1 : ℝ) = (v.2.1 : ℝ) * (x.1 + x.2.1 + x.2.2) := by rw [hx_sum, mul_one]
      _ = (v.2.1 : ℝ) * x.1 + (v.2.1 : ℝ) * x.2.1 + (v.2.1 : ℝ) * x.2.2 := by ring
      _ = (v.1 : ℝ) * x.2.1 + (v.2.1 : ℝ) * x.2.1 + (v.2.2 : ℝ) * x.2.1 := by rw [← hcol3, hcol1]
      _ = x.2.1 * ((v.1 : ℝ) + (v.2.1 : ℝ) + (v.2.2 : ℝ)) := by ring
  have hs3 : (v.2.2 : ℝ) = x.2.2 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) := by
    push_cast
    calc
      (v.2.2 : ℝ) = (v.2.2 : ℝ) * (x.1 + x.2.1 + x.2.2) := by rw [hx_sum, mul_one]
      _ = (v.2.2 : ℝ) * x.1 + (v.2.2 : ℝ) * x.2.1 + (v.2.2 : ℝ) * x.2.2 := by ring
      _ = (v.1 : ℝ) * x.2.2 + (v.2.1 : ℝ) * x.2.2 + (v.2.2 : ℝ) * x.2.2 := by rw [hcol2, ← hcol1]
      _ = x.2.2 * ((v.1 : ℝ) + (v.2.1 : ℝ) + (v.2.2 : ℝ)) := by ring
  have hvs_ne : (v.1 + v.2.1 + v.2.2 : ℚ) ≠ 0 := by
    intro h0
    apply hv_ne
    have h0r : ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) = 0 := by exact_mod_cast h0
    rw [h0r, mul_zero] at hs1 hs2 hs3
    ext <;> dsimp only
    · exact Rat.cast_eq_zero.mp hs1
    · exact Rat.cast_eq_zero.mp hs2
    · exact Rat.cast_eq_zero.mp hs3
  let B : ℚ := qdot (rowToQ t) v
  let C : ℚ := -(qdot (rowToQ p) v)
  have hB_rel : (B : ℝ) = cost x.1 x.2.1 x.2.2 t * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) := by
    calc
      (B : ℝ) = (t.1 : ℝ) * (v.1 : ℝ) + (t.2.1 : ℝ) * (v.2.1 : ℝ) + (t.2.2 : ℝ) * (v.2.2 : ℝ) := by
        dsimp only [B, qdot, rowToQ]; push_cast; ring
      _ = (t.1 : ℝ) * (x.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) +
          (t.2.1 : ℝ) * (x.2.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) +
          (t.2.2 : ℝ) * (x.2.2 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) := by rw [hs1, hs2, hs3]
      _ = cost x.1 x.2.1 x.2.2 t * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) := by unfold cost; ring
  have hC_rel : (C : ℝ) = -(cost x.1 x.2.1 x.2.2 p * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) := by
    calc
      (C : ℝ) = -((p.1 : ℝ) * (v.1 : ℝ) + (p.2.1 : ℝ) * (v.2.1 : ℝ) + (p.2.2 : ℝ) * (v.2.2 : ℝ)) := by
        dsimp only [C, qdot, rowToQ]; push_cast; ring
      _ = -((p.1 : ℝ) * (x.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) +
          (p.2.1 : ℝ) * (x.2.1 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) +
          (p.2.2 : ℝ) * (x.2.2 * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ))) := by rw [hs1, hs2, hs3]
      _ = -(cost x.1 x.2.1 x.2.2 p * ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ)) := by unfold cost; ring
  have hB_ne : B ≠ 0 := by
    intro h0
    have h0r : (B : ℝ) = 0 := by exact_mod_cast h0
    rw [h0r] at hB_rel
    have hvs_r : ((v.1 + v.2.1 + v.2.2 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hvs_ne
    exact (mul_ne_zero ht_pos.ne' hvs_r) hB_rel.symm
  refine ⟨0, B, C, Or.inr (Or.inl hB_ne), ?_⟩
  rw [Rat.cast_zero, zero_mul, zero_add, hB_rel, hC_rel, hρ]
  ring

/-- Helper: Lorentz elimination on the tight arc `c^2 = a^2 + b^2` with a nontrivial rational
orthogonality `u · x = 0` (`u ≠ 0`). Yields a nonzero rational quadratic for `ρ`. -/
private lemma arc_gives_quadratic {x : Vec3} {ρ : ℝ} {p t : Row}
    (hx_sum : x.1 + x.2.1 + x.2.2 = 1)
    (hc : 0 < x.2.2)
    (harc : x.2.2 ^ 2 = x.1 ^ 2 + x.2.1 ^ 2)
    (ht_pos : 0 < cost x.1 x.2.1 x.2.2 t)
    (hρ : cost x.1 x.2.1 x.2.2 p = ρ * cost x.1 x.2.1 x.2.2 t)
    (u : QVec3) (hu_ne : u ≠ (0, 0, 0)) (hu_orth : vdot (qtoR u) x = 0) :
    ∃ A B C : ℚ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * ρ ^ 2 + (B : ℝ) * ρ + (C : ℝ) = 0 := by
  let α : QVec3 := qcross u (rowToQ p)
  let β : QVec3 := qcross u (rowToQ t)
  let v1 : ℝ := (α.1 : ℝ) - ρ * (β.1 : ℝ)
  let v2 : ℝ := (α.2.1 : ℝ) - ρ * (β.2.1 : ℝ)
  let v3 : ℝ := (α.2.2 : ℝ) - ρ * (β.2.2 : ℝ)
  have hw_orth :
      ((p.1 : ℝ) - ρ * (t.1 : ℝ)) * x.1 +
      ((p.2.1 : ℝ) - ρ * (t.2.1 : ℝ)) * x.2.1 +
      ((p.2.2 : ℝ) - ρ * (t.2.2 : ℝ)) * x.2.2 = 0 := by
    unfold cost at hρ; linarith
  have hu_orth' : (u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2 = 0 := hu_orth
  have hcol1 : v2 * x.2.2 = v3 * x.2.1 := by
    have hid :
        v2 * x.2.2 - v3 * x.2.1 =
        ((p.1 : ℝ) - ρ * (t.1 : ℝ)) * ((u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2) -
        (u.1 : ℝ) * (((p.1 : ℝ) - ρ * (t.1 : ℝ)) * x.1 +
          ((p.2.1 : ℝ) - ρ * (t.2.1 : ℝ)) * x.2.1 + ((p.2.2 : ℝ) - ρ * (t.2.2 : ℝ)) * x.2.2) := by
      dsimp only [v2, v3, α, β, qcross, rowToQ]
      push_cast
      ring
    rw [hu_orth', hw_orth, mul_zero, mul_zero, sub_zero] at hid
    linarith
  have hcol2 : v3 * x.1 = v1 * x.2.2 := by
    have hid :
        v3 * x.1 - v1 * x.2.2 =
        ((p.2.1 : ℝ) - ρ * (t.2.1 : ℝ)) * ((u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2) -
        (u.2.1 : ℝ) * (((p.1 : ℝ) - ρ * (t.1 : ℝ)) * x.1 +
          ((p.2.1 : ℝ) - ρ * (t.2.1 : ℝ)) * x.2.1 + ((p.2.2 : ℝ) - ρ * (t.2.2 : ℝ)) * x.2.2) := by
      dsimp only [v1, v3, α, β, qcross, rowToQ]
      push_cast
      ring
    rw [hu_orth', hw_orth, mul_zero, mul_zero, sub_zero] at hid
    linarith
  have hlor : v1 ^ 2 + v2 ^ 2 - v3 ^ 2 = 0 := by
    have hmul : x.2.2 ^ 2 * (v1 ^ 2 + v2 ^ 2 - v3 ^ 2) = 0 := by
      have hid :
          x.2.2 ^ 2 * (v1 ^ 2 + v2 ^ 2 - v3 ^ 2) =
          (v1 * x.2.2 - v3 * x.1) * (v1 * x.2.2 + v3 * x.1) +
          (v2 * x.2.2 - v3 * x.2.1) * (v2 * x.2.2 + v3 * x.2.1) +
          v3 ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2 - x.2.2 ^ 2) := by ring
      rw [hid, show v1 * x.2.2 - v3 * x.1 = 0 by linarith,
        show v2 * x.2.2 - v3 * x.2.1 = 0 by linarith,
        show x.1 ^ 2 + x.2.1 ^ 2 - x.2.2 ^ 2 = 0 by linarith]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc.ne')
  let A : ℚ := β.1 ^ 2 + β.2.1 ^ 2 - β.2.2 ^ 2
  let B : ℚ := -2 * (α.1 * β.1 + α.2.1 * β.2.1 - α.2.2 * β.2.2)
  let C : ℚ := α.1 ^ 2 + α.2.1 ^ 2 - α.2.2 ^ 2
  have hquad : (A : ℝ) * ρ ^ 2 + (B : ℝ) * ρ + (C : ℝ) = 0 := by
    have hexp : (A : ℝ) * ρ ^ 2 + (B : ℝ) * ρ + (C : ℝ) = v1 ^ 2 + v2 ^ 2 - v3 ^ 2 := by
      dsimp only [A, B, C, v1, v2, v3]
      push_cast
      ring
    rw [hexp, hlor]
  by_cases hnz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0
  · exact ⟨A, B, C, hnz, hquad⟩
  · push Not at hnz
    obtain ⟨hA0, hB0, hC0⟩ := hnz
    have hβ_ne : β ≠ (0, 0, 0) := by
      intro hβ0
      have hb1 : u.2.1 * (t.2.2 : ℚ) - u.2.2 * (t.2.1 : ℚ) = 0 := congrArg Prod.fst hβ0
      have hb2 : u.2.2 * (t.1 : ℚ) - u.1 * (t.2.2 : ℚ) = 0 := congrArg (fun z : QVec3 => z.2.1) hβ0
      have hb3 : u.1 * (t.2.1 : ℚ) - u.2.1 * (t.1 : ℚ) = 0 := congrArg (fun z : QVec3 => z.2.2) hβ0
      have hb1r : (u.2.1 : ℝ) * (t.2.2 : ℝ) - (u.2.2 : ℝ) * (t.2.1 : ℝ) = 0 := by exact_mod_cast hb1
      have hb2r : (u.2.2 : ℝ) * (t.1 : ℝ) - (u.1 : ℝ) * (t.2.2 : ℝ) = 0 := by exact_mod_cast hb2
      have hb3r : (u.1 : ℝ) * (t.2.1 : ℝ) - (u.2.1 : ℝ) * (t.1 : ℝ) = 0 := by exact_mod_cast hb3
      have hm1 : (u.1 : ℝ) * cost x.1 x.2.1 x.2.2 t = 0 := by
        have hid : (u.1 : ℝ) * cost x.1 x.2.1 x.2.2 t =
            (t.1 : ℝ) * ((u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2) +
            x.2.1 * ((u.1 : ℝ) * (t.2.1 : ℝ) - (u.2.1 : ℝ) * (t.1 : ℝ)) -
            x.2.2 * ((u.2.2 : ℝ) * (t.1 : ℝ) - (u.1 : ℝ) * (t.2.2 : ℝ)) := by unfold cost; ring
        rw [hid, hu_orth', hb3r, hb2r]; ring
      have hm2 : (u.2.1 : ℝ) * cost x.1 x.2.1 x.2.2 t = 0 := by
        have hid : (u.2.1 : ℝ) * cost x.1 x.2.1 x.2.2 t =
            (t.2.1 : ℝ) * ((u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2) -
            x.1 * ((u.1 : ℝ) * (t.2.1 : ℝ) - (u.2.1 : ℝ) * (t.1 : ℝ)) +
            x.2.2 * ((u.2.1 : ℝ) * (t.2.2 : ℝ) - (u.2.2 : ℝ) * (t.2.1 : ℝ)) := by unfold cost; ring
        rw [hid, hu_orth', hb3r, hb1r]; ring
      have hm3 : (u.2.2 : ℝ) * cost x.1 x.2.1 x.2.2 t = 0 := by
        have hid : (u.2.2 : ℝ) * cost x.1 x.2.1 x.2.2 t =
            (t.2.2 : ℝ) * ((u.1 : ℝ) * x.1 + (u.2.1 : ℝ) * x.2.1 + (u.2.2 : ℝ) * x.2.2) +
            x.1 * ((u.2.2 : ℝ) * (t.1 : ℝ) - (u.1 : ℝ) * (t.2.2 : ℝ)) -
            x.2.1 * ((u.2.1 : ℝ) * (t.2.2 : ℝ) - (u.2.2 : ℝ) * (t.2.1 : ℝ)) := by unfold cost; ring
        rw [hid, hu_orth', hb2r, hb1r]; ring
      have hu1 : u.1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_right ht_pos.ne')
      have hu2 : u.2.1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hm2).resolve_right ht_pos.ne')
      have hu3 : u.2.2 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hm3).resolve_right ht_pos.ne')
      exact hu_ne (Prod.ext hu1 (Prod.ext hu2 hu3))
    have hβ3_ne : β.2.2 ≠ 0 := by
      intro h0
      have hsq : β.1 ^ 2 + β.2.1 ^ 2 = 0 := by dsimp only [A] at hA0; rw [h0] at hA0; linarith
      have hb1 : β.1 = 0 := by nlinarith [sq_nonneg β.1, sq_nonneg β.2.1]
      have hb2 : β.2.1 = 0 := by nlinarith [sq_nonneg β.1, sq_nonneg β.2.1]
      exact hβ_ne (Prod.ext hb1 (Prod.ext hb2 h0))
    let r₀ : ℚ := α.2.2 / β.2.2
    have hα_eq : α.1 = r₀ * β.1 ∧ α.2.1 = r₀ * β.2.1 ∧ α.2.2 = r₀ * β.2.2 := by
      have h3 : α.2.2 = r₀ * β.2.2 := by dsimp only [r₀]; field_simp [hβ3_ne]
      have hdot : α.1 * β.1 + α.2.1 * β.2.1 = r₀ * β.2.2 ^ 2 := by
        dsimp only [B] at hB0; rw [h3] at hB0; linarith
      have h1 : α.1 ^ 2 + α.2.1 ^ 2 = r₀ ^ 2 * β.2.2 ^ 2 := by
        dsimp only [C] at hC0; rw [h3] at hC0; linarith
      have h2 : β.1 ^ 2 + β.2.1 ^ 2 = β.2.2 ^ 2 := by dsimp only [A] at hA0; linarith
      have hsq1 : (α.1 - r₀ * β.1) ^ 2 + (α.2.1 - r₀ * β.2.1) ^ 2 = 0 := by
        have hid : (α.1 - r₀ * β.1) ^ 2 + (α.2.1 - r₀ * β.2.1) ^ 2 =
            (α.1 ^ 2 + α.2.1 ^ 2) - 2 * r₀ * (α.1 * β.1 + α.2.1 * β.2.1) +
            r₀ ^ 2 * (β.1 ^ 2 + β.2.1 ^ 2) := by ring
        rw [hid, h1, hdot, h2]; ring
      have h1' : α.1 - r₀ * β.1 = 0 := by nlinarith [sq_nonneg (α.1 - r₀ * β.1), sq_nonneg (α.2.1 - r₀ * β.2.1)]
      have h2' : α.2.1 - r₀ * β.2.1 = 0 := by nlinarith [sq_nonneg (α.1 - r₀ * β.1), sq_nonneg (α.2.1 - r₀ * β.2.1)]
      exact ⟨by linarith, by linarith, h3⟩
    by_cases hρ_eq : ρ = (r₀ : ℝ)
    · exact ⟨0, 1, -r₀, Or.inr (Or.inl one_ne_zero), by push_cast; linarith⟩
    · have hne : (r₀ : ℝ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_eq)
      have hv1 : v1 = ((r₀ : ℝ) - ρ) * (β.1 : ℝ) := by
        dsimp only [v1]; rw [hα_eq.1]; push_cast; ring
      have hv2 : v2 = ((r₀ : ℝ) - ρ) * (β.2.1 : ℝ) := by
        dsimp only [v2]; rw [hα_eq.2.1]; push_cast; ring
      have hv3 : v3 = ((r₀ : ℝ) - ρ) * (β.2.2 : ℝ) := by
        dsimp only [v3]; rw [hα_eq.2.2]; push_cast; ring
      have hcol1' : (β.2.1 : ℝ) * x.2.2 = (β.2.2 : ℝ) * x.2.1 := by
        rw [hv2, hv3] at hcol1
        have : ((r₀ : ℝ) - ρ) * ((β.2.1 : ℝ) * x.2.2 - (β.2.2 : ℝ) * x.2.1) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hne]
      have hcol2' : (β.2.2 : ℝ) * x.1 = (β.1 : ℝ) * x.2.2 := by
        rw [hv1, hv3] at hcol2
        have : ((r₀ : ℝ) - ρ) * ((β.2.2 : ℝ) * x.1 - (β.1 : ℝ) * x.2.2) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hne]
      have hcol3' : (β.1 : ℝ) * x.2.1 = (β.2.1 : ℝ) * x.1 := by
        have hid : x.2.2 * ((β.1 : ℝ) * x.2.1 - (β.2.1 : ℝ) * x.1) =
            x.2.1 * ((β.1 : ℝ) * x.2.2 - (β.2.2 : ℝ) * x.1) -
            x.1 * ((β.2.1 : ℝ) * x.2.2 - (β.2.2 : ℝ) * x.2.1) := by ring
        rw [show (β.1 : ℝ) * x.2.2 - (β.2.2 : ℝ) * x.1 = 0 by linarith,
          show (β.2.1 : ℝ) * x.2.2 - (β.2.2 : ℝ) * x.2.1 = 0 by linarith,
          mul_zero, mul_zero, sub_zero] at hid
        linarith [(mul_eq_zero.mp hid).resolve_left hc.ne']
      exact rational_of_collinear_qvec hx_sum ht_pos hρ β hβ_ne hcol1' hcol2' hcol3'

/-- **Theorem 3 (Algebraic Degree ≤ 2 over `ℚ`, §4 of `PAPER.md (Sections 6-7)`).**
For every fixed pair `S : Fin m → Profile`, `T : Fin n → Profile` (`2 ≤ m`, `2 ≤ n`, `cover T`),
`ρ = MatchPrice.limit S T` satisfies a nonzero rational quadratic equation
`A * ρ^2 + B * ρ + C = 0` (`A, B, C : ℚ`, `(A, B, C) ≠ (0, 0, 0)`). -/
theorem limit_satisfies_nonzero_quadratic {m n : ℕ} [NeZero m] [NeZero n]
    (S : Rows m) (T : Rows n) (ht : cover T) :
    ∃ A B C : ℚ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      (A : ℝ) * (limit S T) ^ 2 + (B : ℝ) * (limit S T) + (C : ℝ) = 0 := by
  obtain ⟨x, p_idx, t_idx, hx_K, ht_pos, hρ, _, _, hcand⟩ := finite_candidate_attainment S T ht
  obtain ⟨⟨ha0, hb0, hc0, qa, qb, qc⟩, hsum⟩ := hx_K
  rcases hcand with hcut | ⟨harc, i, hSi_ne, htie⟩ | ⟨i₁, i₂, htie1, htie2, hind⟩
  · rcases hcut with ha | hb | hc
    · have hbc : x.2.1 = x.2.2 := by nlinarith [qa, qb, qc]
      exact rational_of_collinear_qvec hsum ht_pos hρ (0, 1, 1) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · have hac : x.1 = x.2.2 := by nlinarith [qa, qb, qc]
      exact rational_of_collinear_qvec hsum ht_pos hρ (1, 0, 1) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · have hab : x.1 = x.2.1 := by nlinarith [qa, qb, qc]
      exact rational_of_collinear_qvec hsum ht_pos hρ (1, 1, 0) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · by_cases hcut' : x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0
    · rcases hcut' with ha | hb | hc
      · have hbc : x.2.1 = x.2.2 := by nlinarith [qa, qb, qc]
        exact rational_of_collinear_qvec hsum ht_pos hρ (0, 1, 1) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · have hac : x.1 = x.2.2 := by nlinarith [qa, qb, qc]
        exact rational_of_collinear_qvec hsum ht_pos hρ (1, 0, 1) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · have hab : x.1 = x.2.1 := by nlinarith [qa, qb, qc]
        exact rational_of_collinear_qvec hsum ht_pos hρ (1, 1, 0) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push Not at hcut'
    have ha : 0 < x.1 := lt_of_le_of_ne ha0 (Ne.symm hcut'.1)
    have hb : 0 < x.2.1 := lt_of_le_of_ne hb0 (Ne.symm hcut'.2.1)
    have hc : 0 < x.2.2 := lt_of_le_of_ne hc0 (Ne.symm hcut'.2.2)
    let u : QVec3 := psub (S i) (S p_idx)
    have hu_ne : u ≠ (0, 0, 0) := by
      intro h0; apply hSi_ne
      have h1 : (S i).1 = (S p_idx).1 := by
        have := congrArg Prod.fst h0; dsimp only [u, psub] at this; exact_mod_cast sub_eq_zero.mp this
      have h2 : (S i).2.1 = (S p_idx).2.1 := by
        have := congrArg (fun z : QVec3 => z.2.1) h0; dsimp only [u, psub] at this; exact_mod_cast sub_eq_zero.mp this
      have h3 : (S i).2.2 = (S p_idx).2.2 := by
        have := congrArg (fun z : QVec3 => z.2.2) h0; dsimp only [u, psub] at this; exact_mod_cast sub_eq_zero.mp this
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hu_orth : vdot (qtoR u) x = 0 := by rw [← cost_sub_eq_vdot]; linarith
    rcases harc with hA | hB | hC
    · let x' : Vec3 := (x.2.1, x.2.2, x.1)
      let p' : Row := ((S p_idx).2.1, (S p_idx).2.2, (S p_idx).1)
      let t' : Row := ((T t_idx).2.1, (T t_idx).2.2, (T t_idx).1)
      let u' : QVec3 := (u.2.1, u.2.2, u.1)
      have hu'_ne : u' ≠ (0, 0, 0) := by
        intro h0; apply hu_ne
        exact Prod.ext (congrArg (fun z : QVec3 => z.2.2) h0)
          (Prod.ext (congrArg (fun z : QVec3 => z.1) h0) (congrArg (fun z : QVec3 => z.2.1) h0))
      have hcp : cost x'.1 x'.2.1 x'.2.2 p' = cost x.1 x.2.1 x.2.2 (S p_idx) := by
        dsimp only [x', p']; unfold cost; ring
      have hct : cost x'.1 x'.2.1 x'.2.2 t' = cost x.1 x.2.1 x.2.2 (T t_idx) := by
        dsimp only [x', t']; unfold cost; ring
      have hu'_orth : vdot (qtoR u') x' = 0 := by
        dsimp only [vdot, qtoR, u', x'] at hu_orth ⊢; linarith
      exact arc_gives_quadratic (by dsimp only [x']; linarith) ha (by dsimp only [x']; exact hA)
        (by rw [hct]; exact ht_pos) (by rw [hcp, hct]; exact hρ) u' hu'_ne hu'_orth
    · let x' : Vec3 := (x.2.2, x.1, x.2.1)
      let p' : Row := ((S p_idx).2.2, (S p_idx).1, (S p_idx).2.1)
      let t' : Row := ((T t_idx).2.2, (T t_idx).1, (T t_idx).2.1)
      let u' : QVec3 := (u.2.2, u.1, u.2.1)
      have hu'_ne : u' ≠ (0, 0, 0) := by
        intro h0; apply hu_ne
        exact Prod.ext (congrArg (fun z : QVec3 => z.2.1) h0)
          (Prod.ext (congrArg (fun z : QVec3 => z.2.2) h0) (congrArg (fun z : QVec3 => z.1) h0))
      have hcp : cost x'.1 x'.2.1 x'.2.2 p' = cost x.1 x.2.1 x.2.2 (S p_idx) := by
        dsimp only [x', p']; unfold cost; ring
      have hct : cost x'.1 x'.2.1 x'.2.2 t' = cost x.1 x.2.1 x.2.2 (T t_idx) := by
        dsimp only [x', t']; unfold cost; ring
      have hu'_orth : vdot (qtoR u') x' = 0 := by
        dsimp only [vdot, qtoR, u', x'] at hu_orth ⊢; linarith
      exact arc_gives_quadratic (by dsimp only [x']; linarith) hb (by dsimp only [x']; exact hB)
        (by rw [hct]; exact ht_pos) (by rw [hcp, hct]; exact hρ) u' hu'_ne hu'_orth
    · exact arc_gives_quadratic hsum hc hC ht_pos hρ u hu_ne hu_orth
  · let u₁ : QVec3 := psub (S i₁) (S p_idx)
    let u₂ : QVec3 := psub (S i₂) (S p_idx)
    let v : QVec3 := qcross u₁ u₂
    have ho1 : (u₁.1 : ℝ) * x.1 + (u₁.2.1 : ℝ) * x.2.1 + (u₁.2.2 : ℝ) * x.2.2 = 0 := by
      have h := cost_sub_eq_vdot x (S i₁) (S p_idx)
      unfold vdot qtoR at h; linarith
    have ho2 : (u₂.1 : ℝ) * x.1 + (u₂.2.1 : ℝ) * x.2.1 + (u₂.2.2 : ℝ) * x.2.2 = 0 := by
      have h := cost_sub_eq_vdot x (S i₂) (S p_idx)
      unfold vdot qtoR at h; linarith
    have hcol1 : (v.2.1 : ℝ) * x.2.2 = (v.2.2 : ℝ) * x.2.1 := by
      have hid : (v.2.1 : ℝ) * x.2.2 - (v.2.2 : ℝ) * x.2.1 =
          (u₂.1 : ℝ) * ((u₁.1 : ℝ) * x.1 + (u₁.2.1 : ℝ) * x.2.1 + (u₁.2.2 : ℝ) * x.2.2) -
          (u₁.1 : ℝ) * ((u₂.1 : ℝ) * x.1 + (u₂.2.1 : ℝ) * x.2.1 + (u₂.2.2 : ℝ) * x.2.2) := by
        dsimp only [v, qcross]; push_cast; ring
      rw [ho1, ho2, mul_zero, mul_zero, sub_zero] at hid; linarith
    have hcol2 : (v.2.2 : ℝ) * x.1 = (v.1 : ℝ) * x.2.2 := by
      have hid : (v.2.2 : ℝ) * x.1 - (v.1 : ℝ) * x.2.2 =
          (u₂.2.1 : ℝ) * ((u₁.1 : ℝ) * x.1 + (u₁.2.1 : ℝ) * x.2.1 + (u₁.2.2 : ℝ) * x.2.2) -
          (u₁.2.1 : ℝ) * ((u₂.1 : ℝ) * x.1 + (u₂.2.1 : ℝ) * x.2.1 + (u₂.2.2 : ℝ) * x.2.2) := by
        dsimp only [v, qcross]; push_cast; ring
      rw [ho1, ho2, mul_zero, mul_zero, sub_zero] at hid; linarith
    have hcol3 : (v.1 : ℝ) * x.2.1 = (v.2.1 : ℝ) * x.1 := by
      have hid : (v.1 : ℝ) * x.2.1 - (v.2.1 : ℝ) * x.1 =
          (u₂.2.2 : ℝ) * ((u₁.1 : ℝ) * x.1 + (u₁.2.1 : ℝ) * x.2.1 + (u₁.2.2 : ℝ) * x.2.2) -
          (u₁.2.2 : ℝ) * ((u₂.1 : ℝ) * x.1 + (u₂.2.1 : ℝ) * x.2.1 + (u₂.2.2 : ℝ) * x.2.2) := by
        dsimp only [v, qcross]; push_cast; ring
      rw [ho1, ho2, mul_zero, mul_zero, sub_zero] at hid; linarith
    exact rational_of_collinear_qvec hsum ht_pos hρ v hind hcol1 hcol2 hcol3

/-! ## Part 4: Cubic Non-Attainment Corollary -/

/-- **Cubic Non-Attainment Corollary (§5 of `PAPER.md (Sections 6-7)`).**
No real root `r` of `53 r^3 - 95 r^2 + 73 r - 27 = 0` can equal `MatchPrice.limit S T`
for ANY fixed pair `S : Fin m → Profile`, `T : Fin n → Profile` (`2 ≤ m`, `2 ≤ n`, `cover T`). -/
theorem cubic_infimum_never_attained {m n : ℕ} [NeZero m] [NeZero n]
    (S : Rows m) (T : Rows n) (ht : cover T)
    {r : ℝ} (hr : 53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 = 0) :
    limit S T ≠ r := by
  intro heq
  obtain ⟨A, B, C, hnz, hq⟩ := limit_satisfies_nonzero_quadratic S T ht
  rw [heq] at hq
  obtain ⟨hA, hB, hC⟩ := cubic_not_quadratic hr hq
  rcases hnz with h | h | h
  · exact h hA
  · exact h hB
  · exact h hC

/-- Direct link to `MatchTarget.Trade` (universal infimum `r_* ∈ (0.8871777730410993, 0.8871777730410994)`):
every equal-marginal constant-height pair has operational rate `≥ r_*`, yet NO fixed pair covered
by Theorem 2 has limiting rate equal to `r_*`. -/
theorem trade_root_never_attained_by_fixed_pair (k : Type*) [Field k] :
    ∃ r : ℝ,
      0.8871777730410993 < r ∧ r < 0.8871777730410994 ∧
      53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 = 0 ∧
      (∀ (m n : ℕ) [NeZero m] [NeZero n] (S : Rows m) (T : Rows n),
        cover T → limit S T ≠ r) := by
  obtain ⟨r, hlo, hhi, hcub, _⟩ := matching_trade k
  exact ⟨r, hlo, hhi, hcub, fun _ _ _ _ S T ht => cubic_infimum_never_attained S T ht hcub⟩


/-- Operational non-attainment bridge (§8.4): combining `cubic_infimum_never_attained`
    with `MatchPrice.law`, under `OAI.Hierarchy.HasSpectralFlat k 2` no fixed covered
    matching pair `(S, T)` has operational restriction rate converging to any real root
    of `53 * r^3 - 95 * r^2 + 73 * r - 27 = 0`. -/
theorem operational_exclusion (k : Type*) [Field k]
    (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    {m n : ℕ} [NeZero m] [NeZero n] (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T)
    {r : ℝ} (hr : 53 * r ^ 3 - 95 * r ^ 2 + 73 * r - 27 = 0) :
    ¬ Filter.Tendsto (R k S T) Filter.atTop (nhds r) := by
  intro h
  exact cubic_infimum_never_attained S T ht hr
    (tendsto_nhds_unique (law hp S T hm hn ht).2 h)

#print axioms operational_exclusion

end Paper3NonAttainment

#print axioms Paper3NonAttainment.cubic_no_rat_root
#print axioms Paper3NonAttainment.cubic_not_quadratic
#print axioms Paper3NonAttainment.finite_candidate_attainment
#print axioms Paper3NonAttainment.limit_satisfies_nonzero_quadratic
#print axioms Paper3NonAttainment.cubic_infimum_never_attained
#print axioms Paper3NonAttainment.trade_root_never_attained_by_fixed_pair
