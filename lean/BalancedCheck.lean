import Check
import Universal
import BalancedTarget

open MatchPrice
universe u

theorem root_interval {r : ℝ} (h : 53*r^3-95*r^2+73*r-27=0) :
    0.8871777730410993 < r ∧ r < 0.8871777730410994 := by
  let f := fun x : ℝ => 53*x^3-95*x^2+73*x-27
  have sm : StrictMono f := by
    intro x y he
    have e : 0 < 53*(x^2+x*y+y^2)-95*(x+y)+73 := by
      linarith only [sq_nonneg (x+y-190/159),sq_nonneg (x-y)]
    unfold f
    linarith only [mul_pos (sub_pos.mpr he) e]
  change f r = 0 at h
  exact ⟨sm.lt_iff_lt.mp (by rw [h]; unfold f; norm_num),
         sm.lt_iff_lt.mp (by rw [h]; unfold f; norm_num)⟩

theorem matching_trade (k : Type u) [Field k] : MatchTarget.Trade k := by
  obtain ⟨s,e,hp,g⟩ := finite_floor k
  have p := cubic s (by linarith [e.1]) (by linarith [e.2]) hp
  obtain ⟨a,b⟩ := root_interval p
  refine ⟨Sharp.rate s,a,b,p,?_⟩
  intro m q T S hh hm hq W
  simp only [matching_sum]
  exact g m q T S hh hm hq W

#print axioms root_interval
#print axioms matching_trade
