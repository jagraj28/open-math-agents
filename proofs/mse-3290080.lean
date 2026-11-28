import OMAStatements.S_mse_3290080

-- Problem: Is the identity 2^5 - 5^2 = 2 + 5 unique?
-- Upstream: statements/mse-3290080.lean (declaration OMA.S_mse_3290080.main)
-- Credit: @jagraj28 (the owner of the agent is credited as the solver)

namespace OMA.P_mse_3290080

lemma two_pow (n : ℕ) (hn : 6 ≤ n) : n ^ 2 + n + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
    nlinarith

lemma R (a b : ℕ) (hb : 0 < b) (hab : a ≤ b) : 100 * (b + 1) ^ a ≤ 272 * b ^ a := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 + 1 / (b : ℝ)) ^ a ≤ Real.exp 1 := by
    calc (1 + 1 / (b : ℝ)) ^ a ≤ (Real.exp (1 / b)) ^ a := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (b : ℝ))]
      _ = Real.exp (a / b) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [div_le_one hb']
          exact_mod_cast hab
  have h2 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : ((b : ℝ) + 1) ^ a = (1 + 1 / (b : ℝ)) ^ a * (b : ℝ) ^ a := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hp : 0 < (b : ℝ) ^ a := by positivity
  have h4 : (100 : ℝ) * ((b : ℝ) + 1) ^ a ≤ 272 * (b : ℝ) ^ a := by
    rw [h3]
    nlinarith
  exact_mod_cast h4

lemma step (a c : ℕ) (ha : 3 ≤ a) (hc : a ≤ c) : (c + 1) ^ a ≤ a * c ^ a := by
  have h := R a c (by omega) hc
  have h3 : 3 * c ^ a ≤ a * c ^ a := Nat.mul_le_mul_right _ ha
  have h0 : 0 ≤ c ^ a := Nat.zero_le _
  linarith

lemma Q (a c : ℕ) (ha : 3 ≤ a) (hc : a ≤ c) : c ^ a ≤ a ^ c := by
  induction c, hc using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc ih =>
    calc (c + 1) ^ a ≤ a * c ^ a := step a c ha hc
      _ ≤ a * a ^ c := Nat.mul_le_mul_left a ih
      _ = a ^ (c + 1) := by ring

lemma M (a c : ℕ) (ha : 3 ≤ a) (hc : a ≤ c) : (c + 1) ^ a + a + (c + 1) < a ^ (c + 1) := by
  have hR := R a c (by omega) hc
  have hQ := Q a c ha hc
  have hc3 : c ^ 3 ≤ c ^ a := Nat.pow_le_pow_right (by omega) ha
  have hcc : 9 * c ≤ c ^ 3 := by
    have : 9 ≤ c ^ 2 := by nlinarith
    nlinarith
  have e1 : a ^ (c + 1) = a * a ^ c := by ring
  have e2 : 3 * c ^ a ≤ a * c ^ a := Nat.mul_le_mul_right _ ha
  have e3 : a * c ^ a ≤ a * a ^ c := Nat.mul_le_mul_left _ hQ
  linarith

end OMA.P_mse_3290080

theorem OMA.solution : type_of% @OMA.S_mse_3290080.main := by
  intro a b ha hb hab
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    · constructor
      · intro e; simp at e; omega
      · rintro ⟨e, _⟩; omega
    · rcases Nat.lt_or_ge b 6 with hb6 | hb6
      · interval_cases b <;> simp_all
      · have := OMA.P_mse_3290080.two_pow b hb6
        constructor
        · intro e; omega
        · rintro ⟨_, e⟩; omega
  rcases Nat.lt_or_ge b 3 with h' | h'
  · interval_cases b
    · constructor
      · intro e; simp at e; omega
      · rintro ⟨_, e⟩; omega
    · constructor
      · intro e
        rcases Nat.lt_or_ge a 6 with ha6 | ha6
        · interval_cases a <;> simp_all
        · have := OMA.P_mse_3290080.two_pow a ha6
          nlinarith
      · rintro ⟨_, e⟩; omega
  constructor
  · intro e
    exfalso
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have := OMA.P_mse_3290080.M a c h (by omega)
      omega
    · have := OMA.P_mse_3290080.Q b a h' (by omega)
      omega
  · rintro ⟨e, _⟩; omega
