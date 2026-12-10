import OMAStatements.S_mo_50922

namespace OMA.P_mo_50922
open OMA.S_mo_50922

theorem mem_roots (v x : ℚ) : x ∈ roots v ↔ x ^ 2 = v := by
  unfold roots
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact h
      · rw [neg_sq]; exact h
    · intro hx
      have hm : (x - Rat.sqrt v) * (x + Rat.sqrt v) = 0 := by
        have : (x - Rat.sqrt v) * (x + Rat.sqrt v) = x ^ 2 - (Rat.sqrt v) ^ 2 := by ring
        rw [this, hx, h, sub_self]
      rcases mul_eq_zero.mp hm with h1 | h1
      · left; linarith
      · right; linarith
  · simp only [Finset.notMem_empty, false_iff]
    intro hx
    apply h
    have hs : Rat.sqrt v = |x| := by
      rw [← hx, sq, Rat.sqrt_eq]
    rw [hs, sq_abs, hx]

theorem mem_lifts (b C D x y : ℚ) :
    (x, y) ∈ lifts b C D ↔ x ^ 2 = b ^ 2 + D - b ^ 2 * C ∧ y ^ 2 = b ^ 2 - D - b ^ 2 * C := by
  unfold lifts
  change (x, y) ∈ roots (b ^ 2 + D - b ^ 2 * C) ×ˢ roots (b ^ 2 - D - b ^ 2 * C) ↔ _
  rw [Finset.mem_product, mem_roots, mem_roots]

theorem part3 (b C D : ℚ) (hb : b ≠ 0) (hc : onConic b C D) (x y : ℚ) :
    (x, y) ∈ lifts b C D ↔ onSurface b x y ∧ projection b x y = (C, D) := by
  rw [mem_lifts]
  unfold onConic at hc
  unfold onSurface projection
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [hx, hy]
      linear_combination (-1 : ℚ) * hc
    · rw [hx, hy]
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        ring
      · simp only
        ring
  · rintro ⟨_, hp⟩
    have hC : (2 * b ^ 2 - x ^ 2 - y ^ 2) / (2 * b ^ 2) = C := congrArg Prod.fst hp
    have hD : (x ^ 2 - y ^ 2) / 2 = D := congrArg Prod.snd hp
    rw [← hC, ← hD]
    constructor
    · field_simp
      ring
    · field_simp
      ring

theorem conic_line (b t : ℚ) (hb : b ≠ 0) (ht : t ≠ 0) :
    onConic b (lineParam b t).1 (lineParam b t).2 := by
  unfold onConic lineParam
  simp only
  field_simp
  ring

theorem line_of_conic (b C D : ℚ) (hb : b ≠ 0) (hb4 : b ^ 4 ≠ 1) (hconic : onConic b C D) :
    D - b ^ 2 * C ≠ 0 ∧ lineParam b (D - b ^ 2 * C) = (C, D) := by
  unfold onConic at hconic
  have hprod : (D - b ^ 2 * C) * (D + b ^ 2 * C) = 1 - b ^ 4 := by
    linear_combination hconic
  have h1 : 1 - b ^ 4 ≠ 0 := fun h => hb4 (by linarith)
  have ht : D - b ^ 2 * C ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact h1 hprod.symm
  refine ⟨ht, ?_⟩
  have hq : (1 - b ^ 4) / (D - b ^ 2 * C) = D + b ^ 2 * C := by
    rw [div_eq_iff ht, ← hprod]
    ring
  unfold lineParam
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    ring
  · simp only
    ring

end OMA.P_mo_50922

open OMA.S_mo_50922 OMA.P_mo_50922 in
theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  unfold classification
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x * y)]
  · intro b x y hb
    unfold onSurface
    rw [hb, mul_one]
    constructor
    · intro h
      have hm : (x ^ 2 - 1) * (y ^ 2 - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hm with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · rw [h]; ring
      · rw [h]; ring
  · intro b C D hb hc x y
    exact part3 b C D hb hc x y
  · intro b x y hb hb4
    constructor
    · intro hs
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have key : ((x ^ 2 - y ^ 2) / 2) ^ 2 - b ^ 4 * ((2 * b ^ 2 - x ^ 2 - y ^ 2) / (2 * b ^ 2)) ^ 2
          = (x ^ 2 - b ^ 2) * (b ^ 2 - y ^ 2) := by
        field_simp
        ring
      have hconic : onConic b (projection b x y).1 (projection b x y).2 := by
        unfold onSurface at hs
        unfold onConic projection
        simp only
        rw [key]
        linear_combination (-1 : ℚ) * hs
      have hl := line_of_conic b _ _ hb hb4 hconic
      refine ⟨_, hl.1, ?_⟩
      rw [hl.2, part3 b _ _ hb hconic x y]
      exact ⟨hs, rfl⟩
    · rintro ⟨t, ht, hm⟩
      exact ((part3 b _ _ hb (conic_line b t hb ht) x y).mp hm).1
