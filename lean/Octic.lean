import Angles
noncomputable section
namespace Kite

def g (u : ℝ) := 3*u^4-12*u^3+15*u^2-16*u+16
def f (M : ℝ) := M^8-50*M^6+1017*M^4-7720*M^2+1568

theorem root : ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u+v=2 ∧ g u=0 := by
  have hc : Continuous (fun t => -g t) := by unfold g; fun_prop
  obtain ⟨u,⟨a,b⟩,h⟩ := intermediate_value_Icc (by norm_num : (153/100:ℝ) ≤ 154/100)
    hc.continuousOn (show (0:ℝ) ∈ _ from ⟨by unfold g; norm_num,by unfold g; norm_num⟩)
  exact ⟨u,2-u,by linarith,by linarith,by ring,by linarith⟩

set_option maxHeartbeats 1500000 in
theorem eliminate {u v M : ℝ} (hu : 0 < u) (hv : 0 < v) (e : u+v=2) (h : g u=0)
    (he : u*v*M^2=(1+u*v)*(2*u+8*v)) : f M=0 := by
  let D := u*v
  let N := (1+D)*(2*u+8*v)
  have he' : D*M^2=N := he
  apply mul_left_cancel₀ (show D^4 ≠ 0 by unfold D; positivity)
  calc
    D^4*f M = (D*M^2)^4-50*(D*M^2)^3*D+1017*(D*M^2)^2*D^2-7720*(D*M^2)*D^3+1568*D^4 := by
      unfold f; ring
    _ = g u*(432*u^8-2736*u^7+5436*u^6-2592*u^5-2244*u^4+4224*u^3-9408*u^2+5120*u+4096) := by
      rw [he']; unfold N D g; rw [show v=2-u by linarith]; ring
    _ = _ := by rw [h]; ring

theorem parameters :
    ∃ (u v x y t M : ℝ), 0 < u ∧ 0 < v ∧ 0 < x ∧ 0 < y ∧ 0 < t ∧ 0 < M ∧ u+v=2 ∧
      x^2+t^2=1 ∧ y^2+t^2=4 ∧ M=x+y+2*t ∧ u*v*M^2=(1+u*v)*(2*u+8*v) ∧ f M=0 := by
  obtain ⟨u,v,hu,hv,e,h⟩ := root
  let x := 1/√(1+u^2)
  let t := u*x
  let y := t/v
  let M := x+y+2*t
  have hx : 0 < x := by unfold x; positivity
  have ht : 0 < t := by unfold t; positivity
  have hy : 0 < y := div_pos ht hv
  have hm : 0 < M := by unfold M; positivity
  have ex : u*x=t := rfl
  have ey : v*y=t := mul_div_cancel₀ _ hv.ne'
  have ee : x^2+t^2=1 := by
    unfold t x
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have g' : 4*v^2*(1+u^2)=u^2*(1+v^2) := by
    rw [show v=2-u by linarith]; unfold g at h; linarith only [h]
  have ff : y^2+t^2=4 := by
    apply mul_left_cancel₀ (show v^2 ≠ 0 by positivity)
    rw [mul_add,← mul_pow,ey]
    unfold t
    rw [mul_pow] at *
    linarith only [congrArg (fun q => q*x^2) g',congrArg (fun q => 4*v^2*q) ee]
  have z : u*v*(x+y)=2*t := by
    linarith only [congrArg (fun q => v*q) ex,congrArg (fun q => u*q) ey,congrArg (fun q => t*q) e]
  have en : u*v*(x+y)^2+(2*t)^2=2*u+8*v := by
    linarith only [congrArg (fun q => (x+y)*q) z,congrArg (fun q => 2*x*q) ex,
      congrArg (fun q => 2*y*q) ey,congrArg (fun q => 2*u*q) ee,congrArg (fun q => 2*v*q) ff,
      congrArg (fun q => 2*t^2*q) e]
  have r : u*v*M^2=(1+u*v)*(2*u+8*v) := by
    unfold M
    rw [← en,← z]; ring
  exact ⟨u,v,x,y,t,M,hu,hv,hx,hy,ht,hm,e,ee,ff,rfl,r,eliminate hu hv e h r⟩
end Kite
#print axioms Kite.root
#print axioms Kite.eliminate
#print axioms Kite.parameters
