import Weight
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor
open scoped Classical
universe u

/-- A global geometric midpoint fails even on a wire and its sum with the unit. -/
theorem obstruction (k : Type u) [Field k] (J : Type) [Fintype J] [Nonempty J]
    (i j : J) (hne : i ≠ j) (G : SpectralPoint k (Option J)) :
    let E := wire (k := k) none (some i) (Fin 2)
    let B := directSum unit E
    let eq := fun T : Tensor.{u,0,0} k (Option J) =>
      (G.value T : ℝ)^2 = ((flatteningPoint (some j)).value T : ℝ) *
        ((flatteningPoint none).value T : ℝ)
    ¬ (eq E ∧ eq B) := by
  intro E B eq h
  obtain ⟨he,hb⟩ := h
  unfold eq at he hb
  have ha : ((flatteningPoint (some j)).value E : ℝ) = 1 := by
    let : DecidableEq (Option J) := fun a b => Classical.propDecidable (a=b)
    rw [coe_flatteningPoint_value]
    unfold E
    rw [flattening_rank_wire_away (by simp) (by simpa using hne.symm)]
    norm_num
  have hc : ((flatteningPoint none).value E : ℝ) = 2 := rank_spoke i
  simp only [B,SpectralPoint.value_directSum,SpectralPoint.value_unit,NNReal.coe_add,
    NNReal.coe_one,ha,hc] at he hb
  have e : (G.value E : ℝ) = 3/2 := by linarith
  rw [e] at he; norm_num at he
end AnchorProof
#print axioms AnchorProof.obstruction
