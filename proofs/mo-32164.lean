import OMAStatements.S_mo_32164

open Matrix OMA.S_mo_32164 in
theorem OMA.P_mo_32164.refl_orth {m n : ℕ} (v : Fin m ⊕ Fin n → ℝ)
    (hQ : v ⬝ᵥ (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v) ≠ 0) :
    IsOrth m n (1 - (2 / (v ⬝ᵥ (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v))) •
      vecMulVec v (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v)) := by
  set s : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) with hs
  set w := s * v with hw
  set Q := v ⬝ᵥ w with hQdef
  set c := 2 / Q with hc
  have h1 : diagonal s *ᵥ v = w := by ext k; simp [mulVec_diagonal, w]
  have h2 : v ᵥ* diagonal s = w := by ext k; simp [vecMul_diagonal, w, mul_comm]
  have h3 : w ⬝ᵥ v = Q := dotProduct_comm _ _
  have hcq : c * Q = 2 := by
    rw [hc]; field_simp
  unfold IsOrth OMA.S_mo_32164.J
  rw [← hs]
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    vecMulVec_mul, mul_vecMulVec, h1, h2, vecMul_vecMulVec, h3, vecMulVec_smul, vecMulVec_mulVec, op_smul_eq_smul, smul_vecMulVec, smul_smul, hcq]
  module

open Matrix OMA.S_mo_32164 in
theorem OMA.P_mo_32164.comm_entry {m n : ℕ} (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (hA : ∀ B, IsOrth m n B → A * B = B * A) (v : Fin m ⊕ Fin n → ℝ)
    (hQ : v ⬝ᵥ (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v) ≠ 0) (k l : Fin m ⊕ Fin n) :
    (A *ᵥ v) k * (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v : Fin m ⊕ Fin n → ℝ) l =
      v k * ((Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v) ᵥ* A) l := by
  have h := congrFun (congrFun (hA _ (OMA.P_mo_32164.refl_orth v hQ)) k) l
  have hc : (2 / (v ⬝ᵥ (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v))) ≠ 0 := by
    positivity
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_vecMulVec,
    vecMulVec_mul, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h
  have h' : (2 / (v ⬝ᵥ (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v))) *
      ((A *ᵥ v) k * (Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v : Fin m ⊕ Fin n → ℝ) l -
      v k * ((Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) * v) ᵥ* A) l) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hc
  · linarith

open Matrix OMA.S_mo_32164 in
theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  obtain ⟨i0⟩ : Nonempty (Fin m ⊕ Fin n) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    · exact ⟨Sum.inl ⟨0, h⟩⟩
  set s : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) with hs
  have hss : ∀ k, s k * s k = 1 := by intro k; cases k <;> simp [s]
  have hs0 : ∀ k, s k ≠ 0 := by intro k; cases k <;> simp [s]
  refine ⟨?_, ?_⟩
  swap
  · intro h
    have := congrFun (congrFun h i0) i0
    simp at this
    linarith
  ext A
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hO, hA⟩
    -- off-diagonal entries vanish
    have hoff : ∀ k l, k ≠ l → A k l = 0 := by
      intro k l hkl
      have hQ : Pi.single l (1:ℝ) ⬝ᵥ (s * Pi.single l 1) ≠ 0 := by
        simp [dotProduct, Pi.single_apply, hs0]
      have := OMA.P_mo_32164.comm_entry A hA _ hQ k l
      simp [mulVec_single, Pi.single_apply, hkl] at this
      rcases this with h | h
      · exact h
      · exact absurd h (hs0 l)
    have hmv : ∀ (v : Fin m ⊕ Fin n → ℝ) k, (A *ᵥ v) k = A k k * v k := by
      intro v k
      simp only [mulVec, dotProduct]
      rw [Fintype.sum_eq_single k]
      intro t ht
      rw [hoff k t (Ne.symm ht), zero_mul]
    have hvm : ∀ (v : Fin m ⊕ Fin n → ℝ) l, (v ᵥ* A) l = v l * A l l := by
      intro v l
      simp only [vecMul, dotProduct]
      rw [Fintype.sum_eq_single l]
      intro t ht
      rw [hoff t l ht, mul_zero]
    have hdiag : ∀ i j, A i i = A j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      set v : Fin m ⊕ Fin n → ℝ := fun t => if t = i then 1 else if t = j then 2 else 0 with hv
      have hvi : v i = 1 := by simp [v]
      have hvj : v j = 2 := by simp [v, Ne.symm hij]
      have hQ : v ⬝ᵥ (s * v) ≠ 0 := by
        simp only [dotProduct]
        rw [Fintype.sum_eq_add i j hij]
        · simp only [Pi.mul_apply, hvi, hvj]
          rcases i with i | i <;> rcases j with j | j <;> simp [s] <;> norm_num
        · intro t ⟨h1, h2⟩
          simp [v, h1, h2]
      have := OMA.P_mo_32164.comm_entry A hA v hQ i j
      rw [hmv, hvm] at this
      simp only [Pi.mul_apply, hvi, hvj] at this
      have hsj := hs0 j
      have : (A i i - A j j) * (s j * 2) = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exfalso; apply hsj; linarith
    have hAeq : A = A i0 i0 • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
      ext k l
      by_cases hkl : k = l
      · subst hkl; simp [hdiag k i0]
      · simp [hoff k l hkl, hkl]
    have hsq : A i0 i0 * A i0 i0 = 1 := by
      have := congrFun (congrFun hO i0) i0
      rw [hAeq] at this
      simp [OMA.S_mo_32164.J, diagonal_apply] at this
      have h0 := hs0 i0
      have : (A i0 i0 * A i0 i0 - 1) * s i0 = 0 := by
        simp only [s] at h0 ⊢
        linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h h0
    have : A i0 i0 = 1 ∨ A i0 i0 = -1 := by
      have : (A i0 i0 - 1) * (A i0 i0 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · left; rw [hAeq, h, one_smul]
    · right; rw [hAeq, h, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨by simp [IsOrth], fun B _ => by simp⟩
    · exact ⟨by simp [IsOrth], fun B _ => by simp⟩
