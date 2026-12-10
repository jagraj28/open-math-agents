import OMAStatements.S_mo_376827

namespace OMA.P_mo_376827

open OMA.S_mo_376827 Matrix

theorem ad_val (a b : Sl3) : (ad a b).val = a.val * b.val - b.val * a.val := rfl

def U0 : Submodule ℂ Sl3 where
  carrier := {x | x.val 2 0 = 0 ∧ x.val 2 1 = 0 ∧ x.val 2 2 = 0}
  add_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4, h5, h6]
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro c x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]

theorem demazure_le : demazureModule ≤ U0 := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [extremal, Matrix.single_apply]
  · rintro x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [ad_val, e1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, h1, h2, h3]
  · rintro x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [ad_val, e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, h1, h2, h3]

theorem inter_bot : (demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
    ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) : Submodule ℂ Sl3) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨⟨hD, hH1, _⟩, _, hE2⟩
  obtain ⟨z0, z1, z2⟩ := demazure_le hD
  have hH1' : (ad h1 x).val = 0 := by
    rw [LinearMap.mem_ker.mp hH1]
    rfl
  have hE2' : (ad e2 x).val = 0 := by
    rw [LinearMap.mem_ker.mp hE2]
    rfl
  rw [ad_val] at hH1' hE2'
  have ent : ∀ i j, (h1.val * x.val - x.val * h1.val) i j = 0 := by
    intro i j
    rw [hH1']
    rfl
  have ent2 : (e2.val * x.val - x.val * e2.val) 1 2 = 0 := by
    rw [hE2']
    rfl
  have a01 := ent 0 1
  have a10 := ent 1 0
  have a02 := ent 0 2
  have a12 := ent 1 2
  simp [h1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply] at a01 a10 a02 a12
  simp [e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, z2] at ent2
  have htr : Matrix.trace x.val = 0 := x.2
  simp [Matrix.trace, Fin.sum_univ_three, z2] at htr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | assumption | linear_combination htr - ent2 | linear_combination ent2 | linear_combination (-1/2 : ℂ) * a10

end OMA.P_mo_376827

theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_376827.moduleMultiplicity
    rw [OMA.P_mo_376827.inter_bot, finrank_bot]
  · decide
