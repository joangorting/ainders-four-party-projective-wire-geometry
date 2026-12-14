/-
  CrownJewel1.lean — Formal verification of the core geometric, algebraic,
  and combinatorial theorems for Crown Jewel 1:
  "Four-Party Entanglement Indistinguishable Under Every Proper Grouping (13/14)".

  Toolchain: Lean 4 v4.34.1 + Mathlib v4.34.1 (isolated harness).
  Zero `sorry`, standard axioms only (`#print axioms` checked at end of file).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrownJewel1

/-! ## Section 1: Ptolemy + CAT(0) Quadrilateral Inequality => Acute-or-Right Sums -/

/--
Combining Ptolemy's inequality `d_AC * d_BD ≤ d_AB * d_CD + d_DA * d_BC` with
the CAT(0) quadrilateral inequality `d_AC^2 + d_BD^2 ≤ d_AB^2 + d_BC^2 + d_CD^2 + d_DA^2`
immediately yields `(d_AC + d_BD)^2 ≤ (d_AB + d_CD)^2 + (d_DA + d_BC)^2`.
-/
theorem ptolemy_cat0_side_sum_sq
    (d_AB d_BC d_CD d_DA d_AC d_BD : ℝ)
    (h_ptol : d_AC * d_BD ≤ d_AB * d_CD + d_DA * d_BC)
    (h_cat0 : d_AC ^ 2 + d_BD ^ 2 ≤ d_AB ^ 2 + d_BC ^ 2 + d_CD ^ 2 + d_DA ^ 2) :
    (d_AC + d_BD) ^ 2 ≤ (d_AB + d_CD) ^ 2 + (d_DA + d_BC) ^ 2 := by
  nlinarith

/--
If a 4-point metric space satisfies Ptolemy and the CAT(0) quadrilateral inequality
across all three pairings of `{A, B, C, D}`, then the three opposite-edge sums
`a = d_AB + d_CD`, `b = d_DA + d_BC`, `c = d_AC + d_BD` satisfy all three
acute-or-right inequalities simultaneously.
-/
theorem ptolemy_cat0_all_three_acute
    (d_AB d_BC d_CD d_DA d_AC d_BD : ℝ)
    (h_ptol_1 : d_AC * d_BD ≤ d_AB * d_CD + d_DA * d_BC)
    (h_ptol_2 : d_AB * d_CD ≤ d_AC * d_BD + d_DA * d_BC)
    (h_ptol_3 : d_DA * d_BC ≤ d_AB * d_CD + d_AC * d_BD)
    (h_cat0_1 : d_AC ^ 2 + d_BD ^ 2 ≤ d_AB ^ 2 + d_BC ^ 2 + d_CD ^ 2 + d_DA ^ 2)
    (h_cat0_2 : d_AB ^ 2 + d_CD ^ 2 ≤ d_AC ^ 2 + d_BC ^ 2 + d_BD ^ 2 + d_DA ^ 2)
    (h_cat0_3 : d_DA ^ 2 + d_BC ^ 2 ≤ d_AB ^ 2 + d_BD ^ 2 + d_CD ^ 2 + d_AC ^ 2) :
    let a := d_AB + d_CD
    let b := d_DA + d_BC
    let c := d_AC + d_BD
    a ^ 2 ≤ b ^ 2 + c ^ 2 ∧ b ^ 2 ≤ c ^ 2 + a ^ 2 ∧ c ^ 2 ≤ a ^ 2 + b ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ## Section 2: Sharp Constrained Minimum `13/14`, Attainment, Uniqueness & `S_3` Symmetry -/

/--
Cleared-denominator sharp lower bound:
for all `0 ≤ a ≤ b ≤ c` with `c^2 ≤ a^2 + b^2`,
`13 * (2 * c + b) ≤ 14 * max (2 * b + c) (2 * c + a)`.
-/
theorem crown_jewel_min_13_14_mul
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    13 * (2 * c + b) ≤ 14 * max (2 * b + c) (2 * c + a) := by
  by_contra hlt
  push Not at hlt
  have h1 : 14 * (2 * b + c) < 13 * (2 * c + b) := by
    have := le_max_left (2 * b + c) (2 * c + a)
    linarith
  have h2 : 14 * (2 * c + a) < 13 * (2 * c + b) := by
    have := le_max_right (2 * b + c) (2 * c + a)
    linarith
  have hb_lt : 5 * b < 4 * c := by linarith
  have ha_lt : 5 * a < 3 * c := by linarith
  have hb_nonneg : 0 ≤ b := le_trans ha hab
  have hc_nonneg : 0 ≤ c := le_trans hb_nonneg hbc
  have hsq_b : (5 * b) ^ 2 < (4 * c) ^ 2 := by nlinarith
  have hsq_a : (5 * a) ^ 2 < (3 * c) ^ 2 := by nlinarith
  nlinarith

/--
Exact ratio form of the sharp `13/14` lower bound on the sorted domain
`0 ≤ a ≤ b ≤ c`, `0 < c`, `c^2 ≤ a^2 + b^2`.
-/
theorem crown_jewel_min_13_14
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 0 < c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    (13 : ℝ) / 14 ≤ max (2 * b + c) (2 * c + a) / (2 * c + b) := by
  have hden : 0 < 2 * c + b := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 14) hden]
  have hmul := crown_jewel_min_13_14_mul a b c ha hab hbc h_acute
  linarith

/--
Full three-term tropical ratio bound on the sorted domain `0 ≤ a ≤ b ≤ c`, `0 < c`,
`c^2 ≤ a^2 + b^2`:
`max (2a+b) (max (2b+c) (2c+a)) / max (a+2b) (max (b+2c) (c+2a)) ≥ 13/14`.
-/
theorem crown_jewel_full_three_term_min_13_14
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 0 < c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    (13 : ℝ) / 14 ≤
      max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
        max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) := by
  have hnum : max (2 * a + b) (max (2 * b + c) (2 * c + a)) = max (2 * b + c) (2 * c + a) := by
    apply max_eq_right
    exact le_trans (by linarith : 2 * a + b ≤ 2 * b + c) (le_max_left _ _)
  have hden : max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) = 2 * c + b := by
    have hinner : max (b + 2 * c) (c + 2 * a) = b + 2 * c :=
      max_eq_left (by linarith)
    rw [hinner]
    have houter : max (a + 2 * b) (b + 2 * c) = b + 2 * c :=
      max_eq_right (by linarith)
    rw [houter]
    ring
  rw [hnum, hden]
  exact crown_jewel_min_13_14 a b c ha hab hbc hc h_acute

/--
Exact attainment at the 3-4-5 right triangle `(a, b, c) = (3/5, 4/5, 1)`:
all constraints hold and the ratio equals `13/14` exactly.
-/
theorem crown_jewel_attained_3_4_5 :
    (0 : ℝ) ≤ 3 / 5 ∧ (3 : ℝ) / 5 ≤ 4 / 5 ∧ (4 : ℝ) / 5 ≤ 1 ∧
      (1 : ℝ) ^ 2 ≤ ((3 : ℝ) / 5) ^ 2 + ((4 : ℝ) / 5) ^ 2 ∧
      max (2 * ((4 : ℝ) / 5) + 1) (2 * 1 + 3 / 5) / (2 * 1 + 4 / 5) = 13 / 14 := by
  norm_num

/--
Uniqueness of the normalized minimizer on `c = 1`:
among all `0 ≤ a ≤ b ≤ 1` with `1 ≤ a^2 + b^2`, equality `13/14` holds
if and only if `(a, b) = (3/5, 4/5)`.
-/
theorem crown_jewel_unique_minimizer
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (h_acute : (1 : ℝ) ≤ a ^ 2 + b ^ 2) :
    max (2 * b + 1) (2 + a) / (2 + b) = 13 / 14 ↔ a = 3 / 5 ∧ b = 4 / 5 := by
  constructor
  · intro heq
    have hden : 0 < 2 + b := by linarith
    have hmul : 14 * max (2 * b + 1) (2 + a) = 13 * (2 + b) := by
      have h1 := (div_eq_div_iff (ne_of_gt hden) (by norm_num : (14 : ℝ) ≠ 0)).mp heq
      linarith
    have h1 : 14 * (2 * b + 1) ≤ 13 * (2 + b) := by
      have := le_max_left (2 * b + 1) (2 + a)
      linarith
    have h2 : 14 * (2 + a) ≤ 13 * (2 + b) := by
      have := le_max_right (2 * b + 1) (2 + a)
      linarith
    have hb_le : b ≤ 4 / 5 := by linarith
    have ha_le : a ≤ 3 / 5 := by linarith
    have hb_nonneg : 0 ≤ b := le_trans ha hab
    -- If either a < 3/5 or b < 4/5, then a^2 + b^2 < (3/5)^2 + (4/5)^2 = 1, contradiction.
    have ha_eq : a = 3 / 5 := by
      by_contra hne
      have ha_lt : a < 3 / 5 := lt_of_le_of_ne ha_le hne
      have hsq_a : a ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
      have hsq_b : b ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hb_eq : b = 4 / 5 := by
      by_contra hne
      have hb_lt : b < 4 / 5 := lt_of_le_of_ne hb_le hne
      have hsq_b : b ^ 2 < (4 / 5 : ℝ) ^ 2 := by nlinarith
      rw [ha_eq] at h_acute
      nlinarith
    exact ⟨ha_eq, hb_eq⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/--
Contrast theorem (triangle inequality alone, without CAT(0) curvature):
for all `0 ≤ a ≤ b ≤ c`, `0 < c` satisfying ONLY the triangle inequality `c ≤ a + b`,
the sharp universal lower bound is `7/8` (strictly below the CAT(0) floor `13/14`),
uniquely attained on `c = 1` at `(a, b, c) = (1/3, 2/3, 1)` (`1 : 2 : 3`).
-/
theorem triangle_only_min_7_8
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 0 < c)
    (h_tri : c ≤ a + b) :
    (7 : ℝ) / 8 ≤ max (2 * b + c) (2 * c + a) / (2 * c + b) := by
  have _ := hbc
  have hden : 0 < 2 * c + b := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hden]
  by_contra hlt
  push Not at hlt
  have h1 : 8 * (2 * b + c) < 7 * (2 * c + b) := by
    have := le_max_left (2 * b + c) (2 * c + a)
    linarith
  have h2 : 8 * (2 * c + a) < 7 * (2 * c + b) := by
    have := le_max_right (2 * b + c) (2 * c + a)
    linarith
  linarith

theorem triangle_only_attained_1_2_3 :
    (0 : ℝ) ≤ 1 / 3 ∧ (1 : ℝ) / 3 ≤ 2 / 3 ∧ (2 : ℝ) / 3 ≤ 1 ∧
      (1 : ℝ) ≤ 1 / 3 + 2 / 3 ∧
      max (2 * ((2 : ℝ) / 3) + 1) (2 * 1 + 1 / 3) / (2 * 1 + 2 / 3) = 7 / 8 := by
  norm_num

theorem triangle_only_unique_minimizer
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (h_tri : (1 : ℝ) ≤ a + b) :
    max (2 * b + 1) (2 + a) / (2 + b) = 7 / 8 ↔ a = 1 / 3 ∧ b = 2 / 3 := by
  constructor
  · intro heq
    have hden : 0 < 2 + b := by linarith
    have hmul : 8 * max (2 * b + 1) (2 + a) = 7 * (2 + b) := by
      have h1 := (div_eq_div_iff (ne_of_gt hden) (by norm_num : (8 : ℝ) ≠ 0)).mp heq
      linarith
    have h1 : 8 * (2 * b + 1) ≤ 7 * (2 + b) := by
      have := le_max_left (2 * b + 1) (2 + a)
      linarith
    have h2 : 8 * (2 + a) ≤ 7 * (2 + b) := by
      have := le_max_right (2 * b + 1) (2 + a)
      linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem cat0_strictly_improves_triangle_floor :
    (7 : ℝ) / 8 < 13 / 14 ∧ (13 : ℝ) / 14 - 7 / 8 = 3 / 56 := by
  norm_num

/-- Helper: cyclic shift leaves `max (2a+b) (max (2b+c) (2c+a))` invariant. -/
private lemma max3_cyclic (x y z : ℝ) :
    max x (max y z) = max y (max z x) := by
  rw [← max_assoc, max_comm x y, max_assoc, max_comm x z]

/-- Helper: on sorted `0 ≤ a ≤ b ≤ c` with `0 < c`, the full 3-term ratio is `≤ 1`. -/
private lemma full_three_term_le_one
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 0 < c) :
    max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
      max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ≤ 1 := by
  have hden_pos : 0 < max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) := by
    have : 0 < b + 2 * c := by linarith
    exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [div_le_one hden_pos]
  have hle : ∀ t, t ≤ b + 2 * c → t ≤ max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) := fun t ht =>
    le_trans ht (le_trans (le_max_left _ _) (le_max_right _ _))
  apply max_le
  · exact hle _ (by linarith)
  · apply max_le
    · exact hle _ (by linarith)
    · exact hle _ (by linarith)

/--
Helper: swapping two arguments inverts the tropical ratio
`T_U(a,b,c) / T_V(a,b,c)` (since `T_U(b,a,c) = T_V(a,b,c)`).
-/
private lemma tropical_swap_ab (a b c : ℝ) :
    max (2 * b + a) (max (2 * a + c) (2 * c + b)) =
      max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ∧
    max (b + 2 * a) (max (a + 2 * c) (c + 2 * b)) =
      max (2 * a + b) (max (2 * b + c) (2 * c + a)) := by
  constructor
  · have h1 : 2 * b + a = a + 2 * b := by ring
    have h2 : 2 * a + c = c + 2 * a := by ring
    have h3 : 2 * c + b = b + 2 * c := by ring
    rw [h1, h2, h3, max_comm (c + 2 * a) (b + 2 * c)]
  · have h1 : b + 2 * a = 2 * a + b := by ring
    have h2 : a + 2 * c = 2 * c + a := by ring
    have h3 : c + 2 * b = 2 * b + c := by ring
    rw [h1, h2, h3, max_comm (2 * c + a) (2 * b + c)]

/-- Helper: cyclic shift `(a, b, c) ↦ (b, c, a)` preserves both `T_U` and `T_V`. -/
private lemma tropical_cyclic (a b c : ℝ) :
    max (2 * a + b) (max (2 * b + c) (2 * c + a)) =
      max (2 * b + c) (max (2 * c + a) (2 * a + b)) ∧
    max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) =
      max (b + 2 * c) (max (c + 2 * a) (a + 2 * b)) := by
  exact ⟨max3_cyclic _ _ _, max3_cyclic _ _ _⟩

/-- Helper: on sorted `0 ≤ a ≤ b ≤ c`, `0 < c`, `c^2 ≤ a^2 + b^2`, both bounds hold. -/
private lemma sorted_both_bounds
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 0 < c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    (13 : ℝ) / 14 ≤
      max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
        max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ∧
    max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
      max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ≤ 14 / 13 := by
  refine ⟨crown_jewel_full_three_term_min_13_14 a b c ha hab hbc hc h_acute, ?_⟩
  exact le_trans (full_three_term_le_one a b c ha hab hbc hc) (by norm_num)

/-- Helper: inverting a ratio in `[13/14, 14/13]` keeps it in `[13/14, 14/13]`. -/
private lemma inv_bounds_13_14 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : (13 : ℝ) / 14 ≤ u / v) (hhi : u / v ≤ 14 / 13) :
    (13 : ℝ) / 14 ≤ v / u ∧ v / u ≤ 14 / 13 := by
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 14) hu]
    rw [div_le_div_iff₀ hv (by norm_num : (0 : ℝ) < 13)] at hhi
    linarith
  · rw [div_le_div_iff₀ hu (by norm_num : (0 : ℝ) < 13)]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 14) hv] at hlo
    linarith

/--
Full unsorted `S_3`-symmetric theorem:
for EVERY nonnegative non-zero triple `(a, b, c)` satisfying the three acute-or-right
inequalities `a^2 ≤ b^2 + c^2`, `b^2 ≤ c^2 + a^2`, `c^2 ≤ a^2 + b^2`,
the tropical ratio lies in `[13/14, 14/13]` in BOTH directions.
-/
theorem crown_jewel_unsorted_bounds_13_14
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hpos : 0 < a + b + c)
    (ha2 : a ^ 2 ≤ b ^ 2 + c ^ 2)
    (hb2 : b ^ 2 ≤ c ^ 2 + a ^ 2)
    (hc2 : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    (13 : ℝ) / 14 ≤
      max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
        max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ∧
    max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
      max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ≤ 14 / 13 := by
  have hTU_pos : 0 < max (2 * a + b) (max (2 * b + c) (2 * c + a)) := by
    have hsum : 0 < (2 * a + b) + (2 * b + c) + (2 * c + a) := by linarith
    by_contra hle
    push Not at hle
    have h1 : 2 * a + b ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : 2 * b + c ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    have h3 : 2 * c + a ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
    linarith
  have hTV_pos : 0 < max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) := by
    have hsum : 0 < (a + 2 * b) + (b + 2 * c) + (c + 2 * a) := by linarith
    by_contra hle
    push Not at hle
    have h1 : a + 2 * b ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : b + 2 * c ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    have h3 : c + 2 * a ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
    linarith
  -- Case split over all 6 total orderings of (a, b, c)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · -- a ≤ b ≤ c (even)
      exact sorted_both_bounds a b c ha hab hbc (by linarith) hc2
    · rcases le_total a c with hac | hca
      · -- a ≤ c ≤ b (odd: swap b, c = cyclic then swap first two)
        have h := sorted_both_bounds a c b ha hac hcb (by linarith) (by linarith)
        have ⟨hU, hV⟩ := tropical_cyclic a b c
        have ⟨hU2, hV2⟩ := tropical_cyclic b c a
        have ⟨hs1, hs2⟩ := tropical_swap_ab c a b
        have hEqU : max (2 * a + b) (max (2 * b + c) (2 * c + a)) =
            max (a + 2 * c) (max (c + 2 * b) (b + 2 * a)) := by
          rw [hU, hU2]
          have := (tropical_swap_ab a c b).2
          have hc1 := (tropical_cyclic c a b).1
          rw [← hs1, ← hV2] at *
          -- direct check via 3-way max equality
          have : max (2 * c + a) (max (2 * a + b) (2 * b + c)) =
              max (a + 2 * c) (max (c + 2 * b) (b + 2 * a)) := by
            have e1 : 2 * c + a = a + 2 * c := by ring
            have e2 : 2 * a + b = b + 2 * a := by ring
            have e3 : 2 * b + c = c + 2 * b := by ring
            rw [e1, e2, e3, max_comm (b + 2 * a) (c + 2 * b)]
          exact this
        have hEqV : max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) =
            max (2 * a + c) (max (2 * c + b) (2 * b + a)) := by
          rw [hV, hV2]
          have e1 : c + 2 * a = 2 * a + c := by ring
          have e2 : a + 2 * b = 2 * b + a := by ring
          have e3 : b + 2 * c = 2 * c + b := by ring
          rw [e1, e2, e3, max_comm (2 * b + a) (2 * c + b)]
        rw [hEqU, hEqV]
        exact inv_bounds_13_14 (by rw [← hEqV]; exact hTV_pos) (by rw [← hEqU]; exact hTU_pos) h.1 h.2
      · -- c ≤ a ≤ b (even: cyclic shift of (c, a, b))
        have h := sorted_both_bounds c a b hc hca hab (by linarith) (by linarith)
        have ⟨hU, hV⟩ := tropical_cyclic c a b
        rw [← hU, ← hV]
        exact h
  · rcases le_total a c with hac | hca
    · -- b ≤ a ≤ c (odd: swap a, b)
      have h := sorted_both_bounds b a c hb hba hac (by linarith) (by linarith)
      have ⟨hs1, hs2⟩ := tropical_swap_ab a b c
      rw [← hs2, ← hs1]
      exact inv_bounds_13_14 (by rw [hs1]; exact hTV_pos) (by rw [hs2]; exact hTU_pos) h.1 h.2
    · rcases le_total b c with hbc | hcb
      · -- b ≤ c ≤ a (even: cyclic shift of (b, c, a))
        have h := sorted_both_bounds b c a hb hbc hca (by linarith) (by linarith)
        have ⟨hU, hV⟩ := tropical_cyclic a b c
        rw [hU, hV]
        exact h
      · -- c ≤ b ≤ a (odd: reverse of (c, b, a))
        have h := sorted_both_bounds c b a hc hcb hba (by linarith) (by linarith)
        have hEqU : max (2 * a + b) (max (2 * b + c) (2 * c + a)) =
            max (c + 2 * b) (max (b + 2 * a) (a + 2 * c)) := by
          rw [max3_cyclic (2 * a + b) (2 * b + c) (2 * c + a)]
          have e1 : 2 * b + c = c + 2 * b := by ring
          have e2 : 2 * c + a = a + 2 * c := by ring
          have e3 : 2 * a + b = b + 2 * a := by ring
          rw [e1, e2, e3, max_comm (a + 2 * c) (b + 2 * a)]
        have hEqV : max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) =
            max (2 * c + b) (max (2 * b + a) (2 * a + c)) := by
          rw [max3_cyclic (a + 2 * b) (b + 2 * c) (c + 2 * a)]
          have e1 : b + 2 * c = 2 * c + b := by ring
          have e2 : c + 2 * a = 2 * a + c := by ring
          have e3 : a + 2 * b = 2 * b + a := by ring
          rw [e1, e2, e3, max_comm (2 * a + c) (2 * b + a)]
        rw [hEqU, hEqV]
        exact inv_bounds_13_14 (by rw [← hEqV]; exact hTV_pos) (by rw [← hEqU]; exact hTU_pos) h.1 h.2

/--
End-to-end geometric corollary: combining Section 1 (Ptolemy + CAT(0) quad)
with Section 2 (`S_3`-symmetric `13/14` bound).
-/
theorem cat0_ptolemy_tropical_rate_bounds
    (d_AB d_BC d_CD d_DA d_AC d_BD : ℝ)
    (h_nonneg : 0 ≤ d_AB ∧ 0 ≤ d_BC ∧ 0 ≤ d_CD ∧ 0 ≤ d_DA ∧ 0 ≤ d_AC ∧ 0 ≤ d_BD)
    (h_pos : 0 < d_AB + d_BC + d_CD + d_DA + d_AC + d_BD)
    (h_ptol_1 : d_AC * d_BD ≤ d_AB * d_CD + d_DA * d_BC)
    (h_ptol_2 : d_AB * d_CD ≤ d_AC * d_BD + d_DA * d_BC)
    (h_ptol_3 : d_DA * d_BC ≤ d_AB * d_CD + d_AC * d_BD)
    (h_cat0_1 : d_AC ^ 2 + d_BD ^ 2 ≤ d_AB ^ 2 + d_BC ^ 2 + d_CD ^ 2 + d_DA ^ 2)
    (h_cat0_2 : d_AB ^ 2 + d_CD ^ 2 ≤ d_AC ^ 2 + d_BC ^ 2 + d_BD ^ 2 + d_DA ^ 2)
    (h_cat0_3 : d_DA ^ 2 + d_BC ^ 2 ≤ d_AB ^ 2 + d_BD ^ 2 + d_CD ^ 2 + d_AC ^ 2) :
    let a := d_AB + d_CD
    let b := d_DA + d_BC
    let c := d_AC + d_BD
    (13 : ℝ) / 14 ≤
      max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
        max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ∧
    max (2 * a + b) (max (2 * b + c) (2 * c + a)) /
      max (a + 2 * b) (max (b + 2 * c) (c + 2 * a)) ≤ 14 / 13 := by
  have hac := ptolemy_cat0_all_three_acute d_AB d_BC d_CD d_DA d_AC d_BD
    h_ptol_1 h_ptol_2 h_ptol_3 h_cat0_1 h_cat0_2 h_cat0_3
  exact crown_jewel_unsorted_bounds_13_14
    (d_AB + d_CD) (d_DA + d_BC) (d_AC + d_BD)
    (by linarith) (by linarith) (by linarith) (by linarith)
    hac.1 hac.2.1 hac.2.2

/-! ## Section 3: Exact Finite-`q` Polynomial Identity & Strict Separation -/

/--
Exact algebraic identity in any commutative ring:
`(x^2 y + y^2 z + z^2 x) - (x y^2 + y z^2 + z x^2) = -((x - y)(y - z)(z - x))`.
-/
theorem finite_q_spectral_poly_identity {R : Type*} [CommRing R] (x y z : R) :
    (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) - (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) =
      -((x - y) * (y - z) * (z - x)) := by
  ring

/--
Strict spectral separation whenever `x < y < z` in `ℝ`:
`F(U_q) < F(V_q)` strictly.
-/
theorem finite_q_strict_separation {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    x ^ 2 * y + y ^ 2 * z + z ^ 2 * x < x * y ^ 2 + y * z ^ 2 + z * x ^ 2 := by
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < z - y := sub_pos.mpr hyz
  have h3 : 0 < z - x := sub_pos.mpr (lt_trans hxy hyz)
  have hprod : 0 < (y - x) * (z - y) * (z - x) := by positivity
  have hid : (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) =
      (y - x) * (z - y) * (z - x) := by ring
  linarith

/--
Concrete Theorem 1.1 instantiation on the `3 × 4` rectangle (`W(S) = 7`):
for EVERY real `q > 1`, setting `x = q^(6/7)`, `y = q^(8/7)`, `z = q^(10/7)` gives
strict spectral separation `F_S(U_q) < F_S(V_q)`.
-/
theorem finite_q_rectangle_3_4_strict_separation {q : ℝ} (hq : 1 < q) :
    let x := q ^ ((6 : ℝ) / 7)
    let y := q ^ ((8 : ℝ) / 7)
    let z := q ^ ((10 : ℝ) / 7)
    x ^ 2 * y + y ^ 2 * z + z ^ 2 * x < x * y ^ 2 + y * z ^ 2 + z * x ^ 2 := by
  dsimp only
  apply finite_q_strict_separation
  · exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)

/--
Strict logarithmic spectral-rate upper bound `< 1` for EVERY real `q > 1` on the
`3 × 4` rectangle (`W(S) = 7`), with any positive multiplicative chain factor `c₀ ≥ 1`
(covering both symmetric `(U_q, V_q)` at `c₀ = 1` and asymmetric `(U'_q, V'_q)`).
-/
theorem finite_q_rectangle_3_4_log_ratio_lt_one {q c₀ : ℝ} (hq : 1 < q) (hc₀ : 1 ≤ c₀) :
    let x := q ^ ((6 : ℝ) / 7)
    let y := q ^ ((8 : ℝ) / 7)
    let z := q ^ ((10 : ℝ) / 7)
    Real.log (c₀ * (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x)) /
      Real.log (c₀ * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2)) < 1 := by
  dsimp only
  set x : ℝ := q ^ ((6 : ℝ) / 7)
  set y : ℝ := q ^ ((8 : ℝ) / 7)
  set z : ℝ := q ^ ((10 : ℝ) / 7)
  have hq0 : 0 < q := by linarith
  have hx1 : 1 < x := Real.one_lt_rpow hq (by norm_num)
  have hy1 : 1 < y := Real.one_lt_rpow hq (by norm_num)
  have hz1 : 1 < z := Real.one_lt_rpow hq (by norm_num)
  have hFU_pos : 0 < x ^ 2 * y + y ^ 2 * z + z ^ 2 * x := by positivity
  have hsep : x ^ 2 * y + y ^ 2 * z + z ^ 2 * x < x * y ^ 2 + y * z ^ 2 + z * x ^ 2 :=
    finite_q_rectangle_3_4_strict_separation hq
  have hFV_gt1 : 1 < c₀ * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) := by
    have h1 : 1 < x * y ^ 2 := by nlinarith
    have h2 : 0 < y * z ^ 2 + z * x ^ 2 := by positivity
    nlinarith
  have hlogV_pos : 0 < Real.log (c₀ * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2)) :=
    Real.log_pos hFV_gt1
  rw [div_lt_one hlogV_pos]
  apply Real.log_lt_log (by positivity)
  nlinarith

/-! ## Section 4: Exact Combinatorial 6-Merger Equivalence, 7-Bipartition Equality, & `S_4` Asymmetry -/

/-- Undirected edge represented as an ordered pair `(min u v, max u v)` of vertices in `Fin 4`. -/
def normEdge (u v : Fin 4) : Nat × Nat :=
  if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)

/-- The three perfect-matching EPR tensors `X, Y, Z` on 4 parties `{0=A, 1=B, 2=C, 3=D}`. -/
def matchX : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
def matchY : List (Fin 4 × Fin 4) := [(0, 3), (1, 2)]
def matchZ : List (Fin 4 × Fin 4) := [(0, 2), (1, 3)]

/-- The 3 summands of `U_q = X^2 Y ⊕ Y^2 Z ⊕ Z^2 X`. -/
def U_summands : List (List (Fin 4 × Fin 4)) :=
  [ matchX ++ matchX ++ matchY,
    matchY ++ matchY ++ matchZ,
    matchZ ++ matchZ ++ matchX ]

/-- The 3 summands of `V_q = X Y^2 ⊕ Y Z^2 ⊕ Z X^2`. -/
def V_summands : List (List (Fin 4 × Fin 4)) :=
  [ matchX ++ matchY ++ matchY,
    matchY ++ matchZ ++ matchZ,
    matchZ ++ matchX ++ matchX ]

/-- Collapse two merged parties `p, q` into their canonical representative `min p q`. -/
def mergeVertex (p q v : Fin 4) : Fin 4 :=
  if v = p ∨ v = q then (if p.val ≤ q.val then p else q) else v

/-- Canonical edge-count signature of a summand after merging `p` and `q`,
    enumerated over all 10 unordered pairs `(i, j)` with `0 ≤ i ≤ j < 4` (including loops `i = j`). -/
def allPairKeys : List (Nat × Nat) :=
  [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)]

def mergedProfile (p q : Fin 4) (edges : List (Fin 4 × Fin 4)) : List Nat :=
  let mEdges := edges.map (fun e => normEdge (mergeVertex p q e.1) (mergeVertex p q e.2))
  allPairKeys.map (fun k => mEdges.count k)

/-- Check if two 3-element lists of profiles agree up to a permutation of `{0, 1, 2}`. -/
def sameUpToPerm3 {α : Type*} [BEq α] (xs ys : List α) : Bool :=
  match xs, ys with
  | [x0, x1, x2], [y0, y1, y2] =>
      (x0 == y0 && x1 == y1 && x2 == y2) ||
      (x0 == y0 && x1 == y2 && x2 == y1) ||
      (x0 == y1 && x1 == y0 && x2 == y2) ||
      (x0 == y1 && x1 == y2 && x2 == y0) ||
      (x0 == y2 && x1 == y0 && x2 == y1) ||
      (x0 == y2 && x1 == y1 && x2 == y0)
  | _, _ => false

/--
Exact combinatorial 6-merger equivalence:
for EVERY unordered pair `{p, q} ⊂ Fin 4` (`p < q`), merging `p` and `q` maps the
3 summands of `U_q` and `V_q` to the EXACT SAME multiset of 3-party EPR edge profiles
(including both crossing wires and internal merged wires!).
-/
theorem all_six_mergers_equivalent :
    ∀ p q : Fin 4, p < q →
      sameUpToPerm3
        (U_summands.map (mergedProfile p q))
        (V_summands.map (mergedProfile p q)) = true := by
  decide

/-- Membership of vertex `v : Fin 4` in a subset encoded by bitmask `mask : Fin 16`. -/
def inMask (mask : Fin 16) (v : Fin 4) : Bool :=
  (mask.val / (2 ^ v.val)) % 2 == 1

/-- For a bipartition `mask`, compute `(crossing_edges, internal_left_edges, internal_right_edges)`
    of a summand — this triple uniquely determines the exact Schmidt spectrum of the summand
    for every local dimension `q ≥ 1`. -/
def cutSignature (mask : Fin 16) (edges : List (Fin 4 × Fin 4)) : Nat × Nat × Nat :=
  let cross := edges.countP (fun e => inMask mask e.1 != inMask mask e.2)
  let inL   := edges.countP (fun e => inMask mask e.1 && inMask mask e.2)
  let inR   := edges.countP (fun e => !inMask mask e.1 && !inMask mask e.2)
  (cross, inL, inR)

/--
Exact combinatorial 7-bipartition (all 14 oriented nontrivial subsets `1 ≤ mask ≤ 14`)
Schmidt-spectrum profile equality between `U_q` and `V_q` for ALL `q ≥ 1`.
-/
theorem all_seven_bipartitions_equal :
    ∀ mask : Fin 16, 1 ≤ mask.val → mask.val ≤ 14 →
      sameUpToPerm3
        (U_summands.map (cutSignature mask))
        (V_summands.map (cutSignature mask)) = true := by
  decide

/-- Single-party Schmidt rank multipliers of the manuscript's asymmetric chain
    `C_asym = E_AB(2) ⊗ E_BC(3) ⊗ E_CD(5)` (Eq. 2.5): `(A: 2, B: 6, C: 15, D: 5)`. -/
def asymRank : Fin 4 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 5

/-- Injectivity of the asymmetric rank profile `(2, 6, 15, 5)`. -/
theorem asymRank_injective : Function.Injective asymRank := by
  decide

/--
Party-permutation asymmetry of `U'_q = U_q ⊗ C_asym` and `V'_q = V_q ⊗ C_asym`:
ANY party map `π : Fin 4 → Fin 4` preserving the four single-party Schmidt ranks
must be the identity `∀ i, π i = i`.
-/
theorem asymmetric_chain_breaks_all_nonid_perms (π : Fin 4 → Fin 4)
    (h : ∀ i : Fin 4, asymRank (π i) = asymRank i) :
    ∀ i : Fin 4, π i = i :=
  fun i => asymRank_injective (h i)

/-! ## Section 5: Weak Majorization (Lemma 7.2), Proposition 7.3, Theorem 7.4 (`P^14 ≥ Λ Q^13`), & Corollary 7.5 -/

/--
Lemma 7.2 (Exponential sums under weak majorization):
for any `q > 1` and real vectors `(p₁, p₂, p₃)` and `v₁ ≥ v₂ ≥ v₃` satisfying
the three partial-sum inequalities `p₁ ≥ v₁`, `p₁ + p₂ ≥ v₁ + v₂`, and
`p₁ + p₂ + p₃ ≥ v₁ + v₂ + v₃`, we have `q^v₁ + q^v₂ + q^v₃ ≤ q^p₁ + q^p₂ + q^p₃`.
-/
theorem weak_majorization_exp_sum
    {q p₁ p₂ p₃ v₁ v₂ v₃ : ℝ} (hq : 1 < q)
    (hv12 : v₂ ≤ v₁) (hv23 : v₃ ≤ v₂)
    (h1 : v₁ ≤ p₁) (h2 : v₁ + v₂ ≤ p₁ + p₂) (h3 : v₁ + v₂ + v₃ ≤ p₁ + p₂ + p₃) :
    q ^ v₁ + q ^ v₂ + q ^ v₃ ≤ q ^ p₁ + q ^ p₂ + q ^ p₃ := by
  have hq0 : 0 < q := by linarith
  set c : ℝ := Real.log q
  have hc : 0 < c := Real.log_pos hq
  -- Convexity lower bound: q^u - q^w ≥ c * q^w * (u - w) via e^x ≥ x + 1
  have hconv : ∀ u w : ℝ, c * q ^ w * (u - w) ≤ q ^ u - q ^ w := by
    intro u w
    rw [Real.rpow_def_of_pos hq0 u, Real.rpow_def_of_pos hq0 w]
    have hsplit : Real.exp (c * u) = Real.exp (c * w) * Real.exp (c * (u - w)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hexp := Real.add_one_le_exp (c * (u - w))
    have hpos : 0 < Real.exp (c * w) := Real.exp_pos (c * w)
    nlinarith
  have hc1 := hconv p₁ v₁
  have hc2 := hconv p₂ v₂
  have hc3 := hconv p₃ v₃
  -- Monotonicity of w ↦ q^w for q > 1
  have hq12 : q ^ v₂ ≤ q ^ v₁ := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hv12
  have hq23 : q ^ v₃ ≤ q ^ v₂ := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hv23
  have hq3_pos : 0 < q ^ v₃ := Real.rpow_pos_of_pos hq0 v₃
  -- Summation by parts on c * Σ q^(v_i) * (p_i - v_i)
  have hsbp :
      c * q ^ v₁ * (p₁ - v₁) + c * q ^ v₂ * (p₂ - v₂) + c * q ^ v₃ * (p₃ - v₃) =
        c * (q ^ v₁ - q ^ v₂) * (p₁ - v₁) +
        c * (q ^ v₂ - q ^ v₃) * ((p₁ + p₂) - (v₁ + v₂)) +
        c * q ^ v₃ * ((p₁ + p₂ + p₃) - (v₁ + v₂ + v₃)) := by
    ring
  have ht1 : 0 ≤ c * (q ^ v₁ - q ^ v₂) * (p₁ - v₁) := by
    have ha : 0 ≤ c * (q ^ v₁ - q ^ v₂) := by nlinarith
    nlinarith
  have ht2 : 0 ≤ c * (q ^ v₂ - q ^ v₃) * ((p₁ + p₂) - (v₁ + v₂)) := by
    have ha : 0 ≤ c * (q ^ v₂ - q ^ v₃) := by nlinarith
    nlinarith
  have ht3 : 0 ≤ c * q ^ v₃ * ((p₁ + p₂ + p₃) - (v₁ + v₂ + v₃)) := by
    have ha : 0 ≤ c * q ^ v₃ := by positivity
    nlinarith
  linarith

/--
Weak-majorization inequalities for sorted exponent vectors
`p = (max (2b+c) (2c+a), min (2b+c) (2c+a), 2a+b)` and
`v = (b+2c, max (a+2b) (c+2a), min (a+2b) (c+2a))`
under `0 ≤ a ≤ b ≤ c` and `c^2 ≤ a^2 + b^2`:
establishes BOTH the scaled weak majorization `13 * sum(v[:j]) ≤ 14 * sum(p[:j])`
(for Proposition 7.3) AND the shifted weak majorization `sum((v - N/14)[:j]) ≤ sum(p[:j])`
(for Theorem 7.4).
-/
theorem crown_jewel_weak_majorization_13_14
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    let p₁ := max (2 * b + c) (2 * c + a)
    let p₂ := min (2 * b + c) (2 * c + a)
    let p₃ := 2 * a + b
    let v₁ := b + 2 * c
    let v₂ := max (a + 2 * b) (c + 2 * a)
    let v₃ := min (a + 2 * b) (c + 2 * a)
    (v₂ ≤ v₁ ∧ v₃ ≤ v₂) ∧
    (13 * v₁ ≤ 14 * p₁ ∧
     13 * (v₁ + v₂) ≤ 14 * (p₁ + p₂) ∧
     13 * (v₁ + v₂ + v₃) ≤ 14 * (p₁ + p₂ + p₃)) ∧
    (v₁ - v₁ / 14 ≤ p₁ ∧
     (v₁ - v₁ / 14) + (v₂ - v₁ / 14) ≤ p₁ + p₂ ∧
     (v₁ - v₁ / 14) + (v₂ - v₁ / 14) + (v₃ - v₁ / 14) ≤ p₁ + p₂ + p₃) := by
  dsimp only
  have hp12 : max (2 * b + c) (2 * c + a) + min (2 * b + c) (2 * c + a) = (2 * b + c) + (2 * c + a) :=
    max_add_min _ _
  have hv23_sum : max (a + 2 * b) (c + 2 * a) + min (a + 2 * b) (c + 2 * a) = (a + 2 * b) + (c + 2 * a) :=
    max_add_min _ _
  have hv_ord1 : max (a + 2 * b) (c + 2 * a) ≤ b + 2 * c :=
    max_le (by linarith) (by linarith)
  have hv_ord2 : min (a + 2 * b) (c + 2 * a) ≤ max (a + 2 * b) (c + 2 * a) :=
    min_le_max
  have hv3_ge_p3 : 2 * a + b ≤ min (a + 2 * b) (c + 2 * a) :=
    le_min (by linarith) (by linarith)
  have hp1_bound : 13 * (b + 2 * c) ≤ 14 * max (2 * b + c) (2 * c + a) := by
    have h := crown_jewel_min_13_14_mul a b c ha hab hbc h_acute
    linarith
  have hsum2 : (b + 2 * c) + max (a + 2 * b) (c + 2 * a) ≤
      max (2 * b + c) (2 * c + a) + min (2 * b + c) (2 * c + a) := by
    linarith
  have hsum3 : (b + 2 * c) + max (a + 2 * b) (c + 2 * a) + min (a + 2 * b) (c + 2 * a) =
      max (2 * b + c) (2 * c + a) + min (2 * b + c) (2 * c + a) + (2 * a + b) := by
    linarith
  have hv1_nonneg : 0 ≤ b + 2 * c := by linarith
  have hv2_nonneg : 0 ≤ max (a + 2 * b) (c + 2 * a) :=
    le_trans (by linarith) (le_max_left _ _)
  have hv3_nonneg : 0 ≤ min (a + 2 * b) (c + 2 * a) :=
    le_trans (by linarith) hv3_ge_p3
  refine ⟨⟨hv_ord1, hv_ord2⟩, ⟨hp1_bound, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/--
Proposition 7.3 (Strict finite-`q` inequality without logarithmic loss):
for every `q > 1` and `0 ≤ a ≤ b ≤ c` with `c^2 ≤ a^2 + b^2`,
`Q^(13/14) < P` strictly.
-/
theorem crown_jewel_prop_7_3_strict
    {q a b c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    (q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)) ^ ((13 : ℝ) / 14) <
      q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) := by
  have hq0 : 0 < q := by linarith
  set r : ℝ := 13 / 14
  set p₁ := max (2 * b + c) (2 * c + a)
  set p₂ := min (2 * b + c) (2 * c + a)
  set p₃ := 2 * a + b
  set v₁ := b + 2 * c
  set v₂ := max (a + 2 * b) (c + 2 * a)
  set v₃ := min (a + 2 * b) (c + 2 * a)
  have hwm := crown_jewel_weak_majorization_13_14 a b c ha hab hbc h_acute
  -- Weak majorization on (p₁, p₂, p₃) vs (r*v₁, r*v₂, r*v₃)
  have hP_ge : q ^ (r * v₁) + q ^ (r * v₂) + q ^ (r * v₃) ≤ q ^ p₁ + q ^ p₂ + q ^ p₃ := by
    apply weak_majorization_exp_sum hq
    · have := hwm.1.1; dsimp only [r]; linarith
    · have := hwm.1.2; dsimp only [r]; linarith
    · have := hwm.2.1.1; dsimp only [r]; linarith
    · have := hwm.2.1.2.1; dsimp only [r]; linarith
    · have := hwm.2.1.2.2; dsimp only [r]; linarith
  -- Match sorted exponential sums to unsorted P and Q
  have hP_eq : q ^ p₁ + q ^ p₂ + q ^ p₃ = q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) := by
    rcases le_total (2 * b + c) (2 * c + a) with h | h
    · simp only [p₁, p₂, p₃, max_eq_right h, min_eq_left h]; ring
    · simp only [p₁, p₂, p₃, max_eq_left h, min_eq_right h]; ring
  have hQr_eq : q ^ (r * v₁) + q ^ (r * v₂) + q ^ (r * v₃) =
      (q ^ (a + 2 * b)) ^ r + (q ^ (b + 2 * c)) ^ r + (q ^ (c + 2 * a)) ^ r := by
    have hpow : ∀ x : ℝ, q ^ (r * x) = (q ^ x) ^ r := fun x => by
      rw [← Real.rpow_mul (le_of_lt hq0), mul_comm]
    rw [hpow v₁, hpow v₂, hpow v₃]
    rcases le_total (a + 2 * b) (c + 2 * a) with h | h
    · simp only [v₁, v₂, v₃, max_eq_right h, min_eq_left h]; ring
    · simp only [v₁, v₂, v₃, max_eq_left h, min_eq_right h]; ring
  -- Strict subadditivity: (t1 + t2 + t3)^r < t1^r + t2^r + t3^r for t_i > 0, 0 < r < 1
  set t₁ := q ^ (a + 2 * b)
  set t₂ := q ^ (b + 2 * c)
  set t₃ := q ^ (c + 2 * a)
  have ht1 : 0 < t₁ := Real.rpow_pos_of_pos hq0 _
  have ht2 : 0 < t₂ := Real.rpow_pos_of_pos hq0 _
  have ht3 : 0 < t₃ := Real.rpow_pos_of_pos hq0 _
  set S := t₁ + t₂ + t₃
  have hS : 0 < S := by positivity
  have hSr : 0 < S ^ r := Real.rpow_pos_of_pos hS r
  have hsub : ∀ t : ℝ, 0 < t → t < S → t / S < (t / S) ^ r := by
    intro t ht hlt
    have hu0 : 0 < t / S := div_pos ht hS
    have hu1 : t / S < 1 := (div_lt_one hS).mpr hlt
    calc t / S = (t / S) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (t / S) ^ r := Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 (by norm_num [r])
  have h1 := hsub t₁ ht1 (by linarith)
  have h2 := hsub t₂ ht2 (by linarith)
  have h3 := hsub t₃ ht3 (by linarith)
  have hsum_u : t₁ / S + t₂ / S + t₃ / S = 1 := by
    field_simp [ne_of_gt hS]
    simp [S]
  have hdiv_r : ∀ t : ℝ, 0 < t → (t / S) ^ r = t ^ r / S ^ r := fun t ht =>
    Real.div_rpow (le_of_lt ht) (le_of_lt hS) r
  rw [hdiv_r t₁ ht1] at h1
  rw [hdiv_r t₂ ht2] at h2
  rw [hdiv_r t₃ ht3] at h3
  have hstrict_div : 1 < (t₁ ^ r + t₂ ^ r + t₃ ^ r) / S ^ r := by
    have : t₁ ^ r / S ^ r + t₂ ^ r / S ^ r + t₃ ^ r / S ^ r = (t₁ ^ r + t₂ ^ r + t₃ ^ r) / S ^ r := by ring
    linarith
  have hstrict : S ^ r < t₁ ^ r + t₂ ^ r + t₃ ^ r := (one_lt_div hSr).mp hstrict_div
  linarith

/-- The absolute constant `Λ = 5 / 4^(4/5) = (5/4) * 4^(1/5) > 1` from Theorem 7.4. -/
noncomputable def lambdaConst : ℝ := 5 / (4 : ℝ) ^ ((4 : ℝ) / 5)

/-- Equivalence `Λ = (5/4) * 4^(1/5)` and strict positivity `1 < Λ`. -/
theorem lambdaConst_eq_and_gt_one :
    lambdaConst = (5 / 4 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 5) ∧ 1 < lambdaConst := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4_45_pos : 0 < (4 : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos h4pos _
  have hpow5 : ((4 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) = 256 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4pos)]
    norm_num
  have heq : lambdaConst = (5 / 4 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 5) := by
    unfold lambdaConst
    have hmul : (4 : ℝ) ^ ((4 : ℝ) / 5) * (4 : ℝ) ^ ((1 : ℝ) / 5) = 4 := by
      rw [← Real.rpow_add h4pos]
      norm_num
    rw [div_eq_iff (ne_of_gt h4_45_pos)]
    calc (5 : ℝ) = (5 / 4 : ℝ) * 4 := by ring
      _ = (5 / 4 : ℝ) * ((4 : ℝ) ^ ((4 : ℝ) / 5) * (4 : ℝ) ^ ((1 : ℝ) / 5)) := by rw [hmul]
      _ = (5 / 4 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 5) * (4 : ℝ) ^ ((4 : ℝ) / 5) := by ring
  have hgt1 : 1 < lambdaConst := by
    unfold lambdaConst
    rw [one_lt_div h4_45_pos]
    have hlt : (4 : ℝ) ^ ((4 : ℝ) / 5) < 4 := by
      calc (4 : ℝ) ^ ((4 : ℝ) / 5) < (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    linarith
  exact ⟨heq, hgt1⟩

/--
Exact algebraic proof (via positive-coefficient 5th-degree factorization, zero calculus)
that `t + t^(-4) ≥ Λ = 5 / 4^(4/5)` for EVERY `t > 0`.
-/
theorem t_plus_t_inv4_ge_lambda {t : ℝ} (ht : 0 < t) :
    lambdaConst ≤ t + t ^ (-4 : ℝ) := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4_45_pos : 0 < (4 : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos h4pos _
  have hlam_pos : 0 < lambdaConst := div_pos (by norm_num) h4_45_pos
  have hinv4 : t ^ (-4 : ℝ) = (t ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_natCast]
  rw [hinv4]
  set u : ℝ := t / 4
  set v : ℝ := (t ^ (4 : ℕ))⁻¹
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hsum_eq : t + v = 4 * u + v := by simp [u]; ring
  have hprod_eq : u ^ 4 * v = 1 / 256 := by
    simp only [u, v]
    field_simp [ne_of_gt ht]
    ring
  -- Exact positive-coefficient factorization:
  -- (4u + v)^5 - 3125 u^4 v = (u - v)^2 (1024 u^3 + 203 u^2 v + 22 u v^2 + v^3) ≥ 0
  have hfact : (4 * u + v) ^ 5 - 3125 * u ^ 4 * v =
      (u - v) ^ 2 * (1024 * u ^ 3 + 203 * u ^ 2 * v + 22 * u * v ^ 2 + v ^ 3) := by
    ring
  have hpoly_nonneg : 0 ≤ (4 * u + v) ^ 5 - 3125 * u ^ 4 * v := by
    rw [hfact]
    positivity
  have hlam5 : lambdaConst ^ (5 : ℕ) = 3125 / 256 := by
    unfold lambdaConst
    rw [div_pow]
    have h4pow : ((4 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4pos)]
      norm_num
    rw [h4pow]
    norm_num
  have hpow5_le : lambdaConst ^ (5 : ℕ) ≤ (t + v) ^ (5 : ℕ) := by
    rw [hlam5, hsum_eq]
    have h3125 : 3125 * u ^ 4 * v = 3125 / 256 := by
      have : 3125 * u ^ 4 * v = 3125 * (u ^ 4 * v) := by ring
      rw [this, hprod_eq]
      ring
    linarith
  by_contra hlt
  push Not at hlt
  have htv_pos : 0 < t + v := by positivity
  have hstrict5 : (t + v) ^ (5 : ℕ) < lambdaConst ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (le_of_lt htv_pos) (by norm_num)
  linarith

/--
Equation (7.17) in Theorem 7.4: for `0 ≤ a ≤ b ≤ c` with `c^2 ≤ a^2 + b^2`,
setting `δ₁ = (15b - 12c)/14` and `δ₂ = (14a + 2c - 13b)/14`, we have
`0 ≤ max δ₁ δ₂` and `-4 * max δ₁ δ₂ ≤ min δ₁ δ₂`.
-/
theorem theorem_7_4_delta_bounds
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    let δ₁ := (15 * b - 12 * c) / 14
    let δ₂ := (14 * a + 2 * c - 13 * b) / 14
    0 ≤ max δ₁ δ₂ ∧ -4 * max δ₁ δ₂ ≤ min δ₁ δ₂ := by
  dsimp only
  set δ₁ := (15 * b - 12 * c) / 14
  set δ₂ := (14 * a + 2 * c - 13 * b) / 14
  by_cases hcase : 4 * c ≤ 5 * b
  · -- Case 1: b ≥ 4c/5 => δ₁ ≥ 0 and a ≥ 3(c - b) => δ₂ ≥ -(11/3) δ₁ ≥ -4 δ₁
    have hδ1_nonneg : 0 ≤ δ₁ := by simp only [δ₁]; linarith
    have ha_ge : 3 * (c - b) ≤ a := by
      have hsq : (3 * (c - b)) ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith
    have hδ2_ge : -4 * δ₁ ≤ δ₂ := by
      simp only [δ₁, δ₂]
      linarith
    constructor
    · exact le_trans hδ1_nonneg (le_max_left _ _)
    · rcases le_total δ₁ δ₂ with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12]; linarith
      · rw [max_eq_left h21, min_eq_right h21]; exact hδ2_ge
  · -- Case 2: 5b < 4c => δ₁ ≤ 0 and a ≥ 3c/5 => δ₂ ≥ -(13/15) δ₁ ≥ 0 and δ₁ ≥ -(15/13) δ₂ ≥ -4 δ₂
    push Not at hcase
    have hδ1_nonpos : δ₁ ≤ 0 := by simp only [δ₁]; linarith
    have hb_nonneg : 0 ≤ b := le_trans ha hab
    have hc_nonneg : 0 ≤ c := le_trans hb_nonneg hbc
    have ha_ge : 3 * c ≤ 5 * a := by
      have hsq : (3 * c) ^ 2 ≤ (5 * a) ^ 2 := by nlinarith
      nlinarith
    have hδ2_nonneg : 0 ≤ δ₂ := by simp only [δ₂]; linarith
    have hδ1_ge : -4 * δ₂ ≤ δ₁ := by simp only [δ₁, δ₂]; linarith
    have h12 : δ₁ ≤ δ₂ := le_trans hδ1_nonpos hδ2_nonneg
    rw [max_eq_right h12, min_eq_left h12]
    exact ⟨hδ2_nonneg, hδ1_ge⟩

/--
Theorem 7.4 (Uniform finite-`q` inequality, sorted domain):
for every `q > 1` and every `0 ≤ a ≤ b ≤ c` with `c^2 ≤ a^2 + b^2`,
`P^14 ≥ Λ * Q^13`, where `Λ = 5 / 4^(4/5) = (5/4) * 4^(1/5)`.
-/
theorem theorem_7_4_uniform_finite_q
    {q a b c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    lambdaConst * (q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)) ^ (13 : ℕ) ≤
      (q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)) ^ (14 : ℕ) := by
  have hq0 : 0 < q := by linarith
  set P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
  set Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
  set N := b + 2 * c
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  -- Step 1 (Eq. 7.15): P ≥ q^(-N/14) * Q via Lemma 7.2 on v - (N/14)*(1,1,1)
  have hwm := crown_jewel_weak_majorization_13_14 a b c ha hab hbc h_acute
  set p₁ := max (2 * b + c) (2 * c + a)
  set p₂ := min (2 * b + c) (2 * c + a)
  set p₃ := 2 * a + b
  set v₁ := b + 2 * c
  set v₂ := max (a + 2 * b) (c + 2 * a)
  set v₃ := min (a + 2 * b) (c + 2 * a)
  have h715_raw :
      q ^ (v₁ - N / 14) + q ^ (v₂ - N / 14) + q ^ (v₃ - N / 14) ≤
        q ^ p₁ + q ^ p₂ + q ^ p₃ := by
    apply weak_majorization_exp_sum hq
    · have := hwm.1.1; linarith
    · have := hwm.1.2; linarith
    · exact hwm.2.2.1
    · exact hwm.2.2.2.1
    · exact hwm.2.2.2.2
  have hP_eq : q ^ p₁ + q ^ p₂ + q ^ p₃ = P := by
    rcases le_total (2 * b + c) (2 * c + a) with h | h
    · simp only [p₁, p₂, p₃, P, max_eq_right h, min_eq_left h]; ring
    · simp only [p₁, p₂, p₃, P, max_eq_left h, min_eq_right h]; ring
  have hQ_eq : q ^ v₁ + q ^ v₂ + q ^ v₃ = Q := by
    rcases le_total (a + 2 * b) (c + 2 * a) with h | h
    · simp only [v₁, v₂, v₃, Q, max_eq_right h, min_eq_left h]; ring
    · simp only [v₁, v₂, v₃, Q, max_eq_left h, min_eq_right h]; ring
  have hshift : q ^ (v₁ - N / 14) + q ^ (v₂ - N / 14) + q ^ (v₃ - N / 14) =
      q ^ (-(N / 14)) * Q := by
    have hsplit : ∀ x : ℝ, q ^ (x - N / 14) = q ^ (-(N / 14)) * q ^ x := fun x => by
      rw [show x - N / 14 = -(N / 14) + x by ring, Real.rpow_add hq0]
    rw [hsplit v₁, hsplit v₂, hsplit v₃, ← hQ_eq]
    ring
  have h715 : q ^ (-(N / 14)) * Q ≤ P := by linarith
  -- Step 2 (Eq. 7.18): P ≥ Λ * q^(13*N/14) via δ₁, δ₂ and t + t^(-4) ≥ Λ
  set δ₁ := (15 * b - 12 * c) / 14
  set δ₂ := (14 * a + 2 * c - 13 * b) / 14
  have hdel := theorem_7_4_delta_bounds a b c ha hab hbc h_acute
  set M := max δ₁ δ₂
  set m := min δ₁ δ₂
  have hM_nonneg : 0 ≤ M := hdel.1
  have hm_ge : -4 * M ≤ m := hdel.2
  set t := q ^ M
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hq0 M
  have hqm_ge : t ^ (-4 : ℝ) ≤ q ^ m := by
    calc t ^ (-4 : ℝ) = (q ^ M) ^ (-4 : ℝ) := rfl
      _ = q ^ (M * (-4 : ℝ)) := (Real.rpow_mul (le_of_lt hq0) M (-4)).symm
      _ = q ^ (-4 * M) := by congr 1; ring
      _ ≤ q ^ m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hm_ge
  have hqdel_sum : q ^ δ₁ + q ^ δ₂ = q ^ M + q ^ m := by
    rcases le_total δ₁ δ₂ with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h]; ring
    · simp only [M, m, max_eq_left h, min_eq_right h]
  have hlam_le_del : lambdaConst ≤ q ^ δ₁ + q ^ δ₂ := by
    have htl := t_plus_t_inv4_ge_lambda ht_pos
    linarith
  have h13N_pos : 0 < q ^ (13 * N / 14) := Real.rpow_pos_of_pos hq0 _
  have hmul_del : q ^ (13 * N / 14) * (q ^ δ₁ + q ^ δ₂) = q ^ (2 * b + c) + q ^ (2 * c + a) := by
    rw [mul_add, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    have e1 : 13 * N / 14 + δ₁ = 2 * b + c := by simp only [N, δ₁]; ring
    have e2 : 13 * N / 14 + δ₂ = 2 * c + a := by simp only [N, δ₂]; ring
    rw [e1, e2]
  have h718 : lambdaConst * q ^ (13 * N / 14) ≤ P := by
    have h1 : lambdaConst * q ^ (13 * N / 14) ≤ q ^ (13 * N / 14) * (q ^ δ₁ + q ^ δ₂) := by nlinarith
    have h2 : q ^ (2 * b + c) + q ^ (2 * c + a) ≤ P := by
      have : 0 < q ^ (2 * a + b) := Real.rpow_pos_of_pos hq0 _
      dsimp only [P]
      linarith
    linarith
  -- Step 3: Raise (7.15) to 13th power and multiply by (7.18)
  have h715_13 : (q ^ (-(N / 14)) * Q) ^ (13 : ℕ) ≤ P ^ (13 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h715 13
  have hcancel : (q ^ (-(N / 14))) ^ (13 : ℕ) * q ^ (13 * N / 14) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0), ← Real.rpow_add hq0]
    have hexp : -(N / 14) * (13 : ℕ) + 13 * N / 14 = 0 := by push_cast; ring
    rw [hexp, Real.rpow_zero]
  have hlam_pos : 0 < lambdaConst := by have := lambdaConst_eq_and_gt_one.2; linarith
  have hP14 : P ^ (14 : ℕ) = P ^ (13 : ℕ) * P := by ring
  rw [hP14]
  calc lambdaConst * Q ^ (13 : ℕ)
      = ((q ^ (-(N / 14))) ^ (13 : ℕ) * Q ^ (13 : ℕ)) * (lambdaConst * q ^ (13 * N / 14)) := by
        calc lambdaConst * Q ^ (13 : ℕ)
            = 1 * (lambdaConst * Q ^ (13 : ℕ)) := (one_mul _).symm
          _ = ((q ^ (-(N / 14))) ^ (13 : ℕ) * q ^ (13 * N / 14)) * (lambdaConst * Q ^ (13 : ℕ)) := by rw [hcancel]
          _ = ((q ^ (-(N / 14))) ^ (13 : ℕ) * Q ^ (13 : ℕ)) * (lambdaConst * q ^ (13 * N / 14)) := by ring
    _ = (q ^ (-(N / 14)) * Q) ^ (13 : ℕ) * (lambdaConst * q ^ (13 * N / 14)) := by rw [mul_pow]
    _ ≤ P ^ (13 : ℕ) * P :=
        mul_le_mul h715_13 h718 (by positivity) (by positivity)

/--
Full bidirectional `S_3`-symmetric Theorem 7.4:
for EVERY `q > 1` and EVERY nonnegative acute-or-right triple `(a, b, c)`
(`a^2 ≤ b^2 + c^2`, `b^2 ≤ c^2 + a^2`, `c^2 ≤ a^2 + b^2`), BOTH directions hold:
`Λ * Q^13 ≤ P^14` AND `Λ * P^13 ≤ Q^14`.
-/
theorem theorem_7_4_unsorted_both_directions
    {q a b c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha2 : a ^ 2 ≤ b ^ 2 + c ^ 2)
    (hb2 : b ^ 2 ≤ c ^ 2 + a ^ 2)
    (hc2 : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    let P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
    let Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
    lambdaConst * Q ^ (13 : ℕ) ≤ P ^ (14 : ℕ) ∧
      lambdaConst * P ^ (13 : ℕ) ≤ Q ^ (14 : ℕ) := by
  dsimp only
  have hq0 : 0 < q := by linarith
  -- On any sorted triple 0 ≤ u ≤ v ≤ w with w^2 ≤ u^2 + v^2, P_s ≤ Q_s and Λ Q_s^13 ≤ P_s^14,
  -- which immediately gives BOTH Λ Q_s^13 ≤ P_s^14 AND Λ P_s^13 ≤ Q_s^14!
  have hsorted : ∀ u v w : ℝ, 0 ≤ u → u ≤ v → v ≤ w → w ^ 2 ≤ u ^ 2 + v ^ 2 →
      let Ps := q ^ (2 * u + v) + q ^ (2 * v + w) + q ^ (2 * w + u)
      let Qs := q ^ (u + 2 * v) + q ^ (v + 2 * w) + q ^ (w + 2 * u)
      lambdaConst * Qs ^ (13 : ℕ) ≤ Ps ^ (14 : ℕ) ∧ lambdaConst * Ps ^ (13 : ℕ) ≤ Qs ^ (14 : ℕ) := by
    intro u v w hu huv hvw hw2
    dsimp only
    set Ps := q ^ (2 * u + v) + q ^ (2 * v + w) + q ^ (2 * w + u)
    set Qs := q ^ (u + 2 * v) + q ^ (v + 2 * w) + q ^ (w + 2 * u)
    have h1 := theorem_7_4_uniform_finite_q hq hu huv hvw hw2
    have hPQ : Ps ≤ Qs := by
      set x := q ^ u; set y := q ^ v; set z := q ^ w
      have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) huv
      have hyz : y ≤ z := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hvw
      have hpow2 : ∀ s t : ℝ, q ^ (2 * s + t) = (q ^ s) ^ 2 * q ^ t := fun s t => by
        rw [Real.rpow_add hq0, show (2 : ℝ) * s = s * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul (le_of_lt hq0), Real.rpow_natCast]
      have hpow2' : ∀ s t : ℝ, q ^ (s + 2 * t) = q ^ s * (q ^ t) ^ 2 := fun s t => by
        rw [Real.rpow_add hq0, show (2 : ℝ) * t = t * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul (le_of_lt hq0), Real.rpow_natCast]
      have hPs_eq : Ps = x ^ 2 * y + y ^ 2 * z + z ^ 2 * x := by
        simp only [Ps, x, y, z, hpow2]
      have hQs_eq : Qs = x * y ^ 2 + y * z ^ 2 + z * x ^ 2 := by
        simp only [Qs, x, y, z, hpow2']
      rw [hPs_eq, hQs_eq]
      have hid : (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) =
          (y - x) * (z - y) * (z - x) := by ring
      have hdiff_nonneg : 0 ≤ (y - x) * (z - y) * (z - x) := by
        have h1' : 0 ≤ y - x := by linarith
        have h2' : 0 ≤ z - y := by linarith
        have h3' : 0 ≤ z - x := by linarith
        positivity
      linarith
    have hPs_pos : 0 < Ps := by positivity
    have hQs_pos : 0 < Qs := by positivity
    have hlam_pos : 0 < lambdaConst := by have := lambdaConst_eq_and_gt_one.2; linarith
    have h2 : lambdaConst * Ps ^ (13 : ℕ) ≤ Qs ^ (14 : ℕ) := by
      calc lambdaConst * Ps ^ (13 : ℕ)
          ≤ lambdaConst * Qs ^ (13 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hPs_pos) hPQ 13) (le_of_lt hlam_pos)
        _ ≤ Ps ^ (14 : ℕ) := h1
        _ ≤ Qs ^ (14 : ℕ) := pow_le_pow_left₀ (le_of_lt hPs_pos) hPQ 14
    exact ⟨h1, h2⟩
  -- Case split across all 6 orderings of (a, b, c)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hsorted a b c ha hab hbc hc2
    · rcases le_total a c with hac | hca
      · have h := hsorted a c b ha hac hcb (by linarith)
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (a + 2 * c) + q ^ (c + 2 * b) + q ^ (b + 2 * a) := by
          have e1 : 2 * a + b = b + 2 * a := by ring
          have e2 : 2 * b + c = c + 2 * b := by ring
          have e3 : 2 * c + a = a + 2 * c := by ring
          rw [e1, e2, e3]; ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (2 * a + c) + q ^ (2 * c + b) + q ^ (2 * b + a) := by
          have e1 : a + 2 * b = 2 * b + a := by ring
          have e2 : b + 2 * c = 2 * c + b := by ring
          have e3 : c + 2 * a = 2 * a + c := by ring
          rw [e1, e2, e3]; ring
        rw [eP, eQ]; exact ⟨h.2, h.1⟩
      · have h := hsorted c a b hc hca hab hb2
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (2 * c + a) + q ^ (2 * a + b) + q ^ (2 * b + c) := by ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (c + 2 * a) + q ^ (a + 2 * b) + q ^ (b + 2 * c) := by ring
        rw [eP, eQ]; exact h
  · rcases le_total a c with hac | hca
    · have h := hsorted b a c hb hba hac (by linarith)
      have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
          q ^ (b + 2 * a) + q ^ (a + 2 * c) + q ^ (c + 2 * b) := by
        have e1 : 2 * a + b = b + 2 * a := by ring
        have e2 : 2 * b + c = c + 2 * b := by ring
        have e3 : 2 * c + a = a + 2 * c := by ring
        rw [e1, e2, e3]; ring
      have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
          q ^ (2 * b + a) + q ^ (2 * a + c) + q ^ (2 * c + b) := by
        have e1 : a + 2 * b = 2 * b + a := by ring
        have e2 : b + 2 * c = 2 * c + b := by ring
        have e3 : c + 2 * a = 2 * a + c := by ring
        rw [e1, e2, e3]; ring
      rw [eP, eQ]; exact ⟨h.2, h.1⟩
    · rcases le_total b c with hbc | hcb
      · have h := hsorted b c a hb hbc hca ha2
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (2 * b + c) + q ^ (2 * c + a) + q ^ (2 * a + b) := by ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (b + 2 * c) + q ^ (c + 2 * a) + q ^ (a + 2 * b) := by ring
        rw [eP, eQ]; exact h
      · have h := hsorted c b a hc hcb hba (by linarith)
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (c + 2 * b) + q ^ (b + 2 * a) + q ^ (a + 2 * c) := by
          have e1 : 2 * a + b = b + 2 * a := by ring
          have e2 : 2 * b + c = c + 2 * b := by ring
          have e3 : 2 * c + a = a + 2 * c := by ring
          rw [e1, e2, e3]; ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (2 * c + b) + q ^ (2 * b + a) + q ^ (2 * a + c) := by
          have e1 : a + 2 * b = 2 * b + a := by ring
          have e2 : b + 2 * c = 2 * c + b := by ring
          have e3 : c + 2 * a = 2 * a + c := by ring
          rw [e1, e2, e3]; ring
        rw [eP, eQ]; exact ⟨h.2, h.1⟩

/--
Corollary 7.5 (Explicit finite-`q` rate lower bounds, Eqs. (7.19) and (7.20)):
from `Λ * Q^13 ≤ P^14` and `1 < Q ≤ M` (with `M = 3 q^6` for `U_q, V_q`),
`(13/14) + log Λ / (14 log M) ≤ log P / log Q`;
and for the symmetry-broken pair with `2 ≤ g` and `1 < g Q ≤ M'` (`M' = 90 q^6`),
`(13/14) + log (2 Λ) / (14 log M') ≤ log (g P) / log (g Q)`.
-/
theorem corollary_7_5_explicit_rate_lower_bound
    {P Q M : ℝ} (hP : 0 < P) (hQ1 : 1 < Q) (hQM : Q ≤ M)
    (hineq : lambdaConst * Q ^ (13 : ℕ) ≤ P ^ (14 : ℕ)) :
    (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log M) ≤ Real.log P / Real.log Q := by
  have _ := hP
  have hlam1 : 1 < lambdaConst := lambdaConst_eq_and_gt_one.2
  have hlam0 : 0 < lambdaConst := by linarith
  have hQ0 : 0 < Q := by linarith
  have hM1 : 1 < M := lt_of_lt_of_le hQ1 hQM
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  have hlogM : 0 < Real.log M := Real.log_pos hM1
  have hlogLam : 0 < Real.log lambdaConst := Real.log_pos hlam1
  have hlog_le : Real.log (lambdaConst * Q ^ (13 : ℕ)) ≤ Real.log (P ^ (14 : ℕ)) :=
    Real.log_le_log (by positivity) hineq
  rw [Real.log_mul (ne_of_gt hlam0) (ne_of_gt (pow_pos hQ0 13)), Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le
  have hlogQM : Real.log Q ≤ Real.log M := Real.log_le_log hQ0 hQM
  have hmono : Real.log lambdaConst / (14 * Real.log M) ≤ Real.log lambdaConst / (14 * Real.log Q) := by
    apply div_le_div_of_nonneg_left (le_of_lt hlogLam) (by positivity) (by linarith)
  have hstep : (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log Q) ≤ Real.log P / Real.log Q := by
    rw [show (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log Q) =
          (13 * Real.log Q + Real.log lambdaConst) / (14 * Real.log Q) by field_simp]
    rw [div_le_div_iff₀ (by positivity) hlogQ]
    nlinarith
  linarith

theorem corollary_7_5_primed_rate_lower_bound
    {P Q g M' : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hg2 : 2 ≤ g)
    (hgQ1 : 1 < g * Q) (hgQM : g * Q ≤ M')
    (hineq : lambdaConst * Q ^ (13 : ℕ) ≤ P ^ (14 : ℕ)) :
    (13 : ℝ) / 14 + Real.log (2 * lambdaConst) / (14 * Real.log M') ≤
      Real.log (g * P) / Real.log (g * Q) := by
  have _ := hP
  have hlam1 : 1 < lambdaConst := lambdaConst_eq_and_gt_one.2
  have hlam0 : 0 < lambdaConst := by linarith
  have hg0 : 0 < g := by linarith
  have hprimed_ineq : (2 * lambdaConst) * (g * Q) ^ (13 : ℕ) ≤ (g * P) ^ (14 : ℕ) := by
    calc (2 * lambdaConst) * (g * Q) ^ (13 : ℕ)
        ≤ (g * lambdaConst) * (g * Q) ^ (13 : ℕ) := by
          have : 0 ≤ lambdaConst * (g * Q) ^ (13 : ℕ) := by positivity
          nlinarith
      _ = g ^ (14 : ℕ) * (lambdaConst * Q ^ (13 : ℕ)) := by ring
      _ ≤ g ^ (14 : ℕ) * P ^ (14 : ℕ) := mul_le_mul_of_nonneg_left hineq (by positivity)
      _ = (g * P) ^ (14 : ℕ) := (mul_pow g P 14).symm
  have hloggQ : 0 < Real.log (g * Q) := Real.log_pos hgQ1
  have hlogM' : 0 < Real.log M' := Real.log_pos (lt_of_lt_of_le hgQ1 hgQM)
  have hlog2Lam : 0 < Real.log (2 * lambdaConst) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((2 * lambdaConst) * (g * Q) ^ (13 : ℕ)) ≤ Real.log ((g * P) ^ (14 : ℕ)) :=
    Real.log_le_log (by positivity) hprimed_ineq
  rw [Real.log_mul (by positivity) (ne_of_gt (pow_pos (by positivity) 13)),
      Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le
  have hlogQM : Real.log (g * Q) ≤ Real.log M' := Real.log_le_log (by positivity) hgQM
  have hmono : Real.log (2 * lambdaConst) / (14 * Real.log M') ≤
      Real.log (2 * lambdaConst) / (14 * Real.log (g * Q)) :=
    div_le_div_of_nonneg_left (le_of_lt hlog2Lam) (by positivity) (by linarith)
  have hstep : (13 : ℝ) / 14 + Real.log (2 * lambdaConst) / (14 * Real.log (g * Q)) ≤
      Real.log (g * P) / Real.log (g * Q) := by
    rw [show (13 : ℝ) / 14 + Real.log (2 * lambdaConst) / (14 * Real.log (g * Q)) =
          (13 * Real.log (g * Q) + Real.log (2 * lambdaConst)) / (14 * Real.log (g * Q)) by
            field_simp]
    rw [div_le_div_iff₀ (by positivity) hloggQ]
    nlinarith
  linarith

/-! ## Section 6: Proposition 11.1 — Tree Pseudometrics Give `F(U_q) = F(V_q)` and `F(U'_q) = F(V'_q)` -/

/--
Buneman's four-point condition for a tree pseudometric on `{A, B, C, D}`:
among the three opposite-edge sums `a = d_AB + d_CD`, `b = d_DA + d_BC`, `c = d_AC + d_BD`,
each is at most the maximum of the other two (equivalently, the two largest coincide).
-/
def BunemanFourPoint (d_AB d_BC d_CD d_DA d_AC d_BD : ℝ) : Prop :=
  let a := d_AB + d_CD
  let b := d_DA + d_BC
  let c := d_AC + d_BD
  a ≤ max b c ∧ b ≤ max c a ∧ c ≤ max a b

/--
Every triple satisfying Buneman's four-point condition has at least two equal opposite-edge sums.
-/
theorem buneman_four_point_two_sums_equal
    (d_AB d_BC d_CD d_DA d_AC d_BD : ℝ)
    (htree : BunemanFourPoint d_AB d_BC d_CD d_DA d_AC d_BD) :
    let a := d_AB + d_CD
    let b := d_DA + d_BC
    let c := d_AC + d_BD
    a = b ∨ b = c ∨ c = a := by
  dsimp only [BunemanFourPoint] at htree ⊢
  set a := d_AB + d_CD
  set b := d_DA + d_BC
  set c := d_AC + d_BD
  rcases htree with ⟨ha, hb, hc⟩
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc] at ha
    rcases le_total a b with hab | hba
    · -- a ≤ b ≤ c, and c ≤ max a b = b => b = c
      rw [max_eq_right hab] at hc
      exact Or.inr (Or.inl (le_antisymm hbc hc))
    · -- b ≤ a ≤ c, and c ≤ max a b = a => c = a
      rw [max_eq_left hba] at hc
      exact Or.inr (Or.inr (le_antisymm hc ha))
  · rw [max_eq_left hcb] at ha
    rcases le_total a c with hac | hca
    · -- a ≤ c ≤ b, and b ≤ max c a = c => b = c
      rw [max_eq_left hac] at hb
      exact Or.inr (Or.inl (le_antisymm hb hcb))
    · -- c ≤ a ≤ b, and b ≤ max c a = a => a = b
      rw [max_eq_right hca] at hb
      exact Or.inl (le_antisymm ha hb)

/--
Explicit four-leaf weighted quartet tree model (pendant weights `w_A, w_B, w_C, w_D`
and central edge length `e ≥ 0` separating `{A, B}` from `{C, D}`) satisfies
Buneman's four-point condition with `d_DA + d_BC = d_AC + d_BD`.
-/
theorem quartet_tree_satisfies_buneman
    (w_A w_B w_C w_D e : ℝ) (he : 0 ≤ e) :
    let d_AB := w_A + w_B
    let d_CD := w_C + w_D
    let d_AC := w_A + e + w_C
    let d_BD := w_B + e + w_D
    let d_DA := w_D + e + w_A
    let d_BC := w_B + e + w_C
    BunemanFourPoint d_AB d_BC d_CD d_DA d_AC d_BD ∧
      d_DA + d_BC = d_AC + d_BD := by
  dsimp only [BunemanFourPoint]
  have hbc : (w_D + e + w_A) + (w_B + e + w_C) = (w_A + e + w_C) + (w_B + e + w_D) := by ring
  refine ⟨⟨?_, ?_, ?_⟩, hbc⟩
  · exact le_trans (by linarith : (w_A + w_B) + (w_C + w_D) ≤ (w_D + e + w_A) + (w_B + e + w_C))
      (le_max_left _ _)
  · exact le_trans (le_of_eq hbc) (le_max_left _ _)
  · exact le_trans (le_of_eq hbc.symm) (le_max_right _ _)

/--
Proposition 11.1 (Tree pseudometrics cannot distinguish `(U_q, V_q)` or `(U'_q, V'_q)`):
for ANY real `q > 0`, ANY four-point distances satisfying Buneman's four-point tree condition,
and ANY common chain spectral factor `g : ℝ`, we have BOTH
`F(U_q) = F(V_q)` AND `g * F(U_q) = g * F(V_q)`.
-/
theorem proposition_11_1_tree_metric_indistinguishable
    {q : ℝ} (d_AB d_BC d_CD d_DA d_AC d_BD g : ℝ)
    (htree : BunemanFourPoint d_AB d_BC d_CD d_DA d_AC d_BD) :
    let x := q ^ (d_AB + d_CD)
    let y := q ^ (d_DA + d_BC)
    let z := q ^ (d_AC + d_BD)
    (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x = x * y ^ 2 + y * z ^ 2 + z * x ^ 2) ∧
    (g * (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) = g * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2)) := by
  dsimp only
  set x := q ^ (d_AB + d_CD)
  set y := q ^ (d_DA + d_BC)
  set z := q ^ (d_AC + d_BD)
  have htwo := buneman_four_point_two_sums_equal d_AB d_BC d_CD d_DA d_AC d_BD htree
  have hUV : x ^ 2 * y + y ^ 2 * z + z ^ 2 * x = x * y ^ 2 + y * z ^ 2 + z * x ^ 2 := by
    have hid := finite_q_spectral_poly_identity x y z
    have hzero : (x - y) * (y - z) * (z - x) = 0 := by
      rcases htwo with hab | hbc | hca
      · have : x = y := by simp only [x, y, hab]
        rw [this]; ring
      · have : y = z := by simp only [y, z, hbc]
        rw [this]; ring
      · have : z = x := by simp only [z, x, hca]
        rw [this]; ring
    linarith
  exact ⟨hUV, by rw [hUV]⟩

end CrownJewel1

#print axioms CrownJewel1.ptolemy_cat0_side_sum_sq
#print axioms CrownJewel1.ptolemy_cat0_all_three_acute
#print axioms CrownJewel1.crown_jewel_min_13_14_mul
#print axioms CrownJewel1.crown_jewel_min_13_14
#print axioms CrownJewel1.crown_jewel_full_three_term_min_13_14
#print axioms CrownJewel1.crown_jewel_attained_3_4_5
#print axioms CrownJewel1.crown_jewel_unique_minimizer
#print axioms CrownJewel1.triangle_only_min_7_8
#print axioms CrownJewel1.triangle_only_attained_1_2_3
#print axioms CrownJewel1.triangle_only_unique_minimizer
#print axioms CrownJewel1.cat0_strictly_improves_triangle_floor
#print axioms CrownJewel1.crown_jewel_unsorted_bounds_13_14
#print axioms CrownJewel1.cat0_ptolemy_tropical_rate_bounds
#print axioms CrownJewel1.finite_q_spectral_poly_identity
#print axioms CrownJewel1.finite_q_strict_separation
#print axioms CrownJewel1.finite_q_rectangle_3_4_strict_separation
#print axioms CrownJewel1.finite_q_rectangle_3_4_log_ratio_lt_one
#print axioms CrownJewel1.all_six_mergers_equivalent
#print axioms CrownJewel1.all_seven_bipartitions_equal
#print axioms CrownJewel1.asymRank_injective
#print axioms CrownJewel1.asymmetric_chain_breaks_all_nonid_perms
#print axioms CrownJewel1.weak_majorization_exp_sum
#print axioms CrownJewel1.crown_jewel_weak_majorization_13_14
#print axioms CrownJewel1.crown_jewel_prop_7_3_strict
#print axioms CrownJewel1.lambdaConst_eq_and_gt_one
#print axioms CrownJewel1.t_plus_t_inv4_ge_lambda
#print axioms CrownJewel1.theorem_7_4_delta_bounds
#print axioms CrownJewel1.theorem_7_4_uniform_finite_q
#print axioms CrownJewel1.theorem_7_4_unsorted_both_directions
#print axioms CrownJewel1.corollary_7_5_explicit_rate_lower_bound
#print axioms CrownJewel1.corollary_7_5_primed_rate_lower_bound
#print axioms CrownJewel1.buneman_four_point_two_sums_equal
#print axioms CrownJewel1.quartet_tree_satisfies_buneman
#print axioms CrownJewel1.proposition_11_1_tree_metric_indistinguishable
