import OMAStatements.S_oeis_a105752

-- Problem: A105752
-- Upstream: statements/oeis-a105752.lean (declaration OMA.S_oeis_a105752.main)
-- Credit: @jagraj28 (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a105752

open Finset

/-- Sum of the unsigned Stirling numbers c(n, k) over even k. -/
def E (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), Nat.stirlingFirst n (2 * k)

/-- Sum of the unsigned Stirling numbers c(n, k) over odd k. -/
def O (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), Nat.stirlingFirst n (2 * k + 1)

lemma n_mul_c_zero (n : ℕ) : n * Nat.stirlingFirst n 0 = 0 := by
  cases n <;> simp

lemma E_succ (n : ℕ) : E (n + 1) = n * E n + O n := by
  unfold E O
  rw [sum_range_succ', Nat.stirlingFirst_succ_zero, add_zero]
  have h1 : ∀ k, Nat.stirlingFirst (n + 1) (2 * (k + 1)) =
      n * Nat.stirlingFirst n (2 * k + 1 + 1) + Nat.stirlingFirst n (2 * k + 1) := by
    intro k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.stirlingFirst_succ_succ]
  simp only [h1, sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ' (fun k => Nat.stirlingFirst n (2 * k)), mul_add, n_mul_c_zero, add_zero,
    sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (by omega), add_zero]
  congr 1

lemma O_succ (n : ℕ) : O (n + 1) = n * O n + E n := by
  unfold E O
  have h1 : ∀ k, Nat.stirlingFirst (n + 1) (2 * k + 1) =
      n * Nat.stirlingFirst n (2 * k + 1) + Nat.stirlingFirst n (2 * k) := by
    intro k
    rw [Nat.stirlingFirst_succ_succ]
  simp only [h1, sum_add_distrib, ← mul_sum]
  rw [sum_range_succ (fun k => Nat.stirlingFirst n (2 * k + 1)),
    sum_range_succ (fun k => Nat.stirlingFirst n (2 * k)),
    Nat.stirlingFirst_eq_zero_of_lt (by omega), Nat.stirlingFirst_eq_zero_of_lt (by omega)]
  simp

/-- r 0 = 1, r 1 = -1, r n = 0 otherwise. -/
def r (n : ℕ) : ℤ := if n = 0 then 1 else if n = 1 then -1 else 0

lemma r_succ (n : ℕ) : r (n + 1) = ((n : ℤ) - 1) * r n := by
  unfold r
  rcases n with _ | _ | n <;> simp

lemma EO_closed (n : ℕ) :
    2 * (E n : ℤ) = n.factorial + r n ∧ 2 * (O n : ℤ) = n.factorial - r n := by
  induction n with
  | zero => simp [E, O, r]
  | succ n ih =>
    rw [E_succ, O_succ, r_succ, Nat.factorial_succ]
    push_cast
    constructor
    · linear_combination (n : ℤ) * ih.1 + ih.2
    · linear_combination (n : ℤ) * ih.2 + ih.1

lemma sign_eq (n k : ℕ) :
    OMA.S_oeis_a105752.stirling1 n (2 * k) = (-1) ^ n * (Nat.stirlingFirst n (2 * k) : ℤ) := by
  unfold OMA.S_oeis_a105752.stirling1
  by_cases h : 2 * k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2 * k + m - 2 * k = m by omega, pow_add, pow_mul]
    simp
  · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]
    simp

end OMA.P_oeis_a105752

theorem OMA.solution : type_of% @OMA.S_oeis_a105752.main := by
  intro n
  open OMA.P_oeis_a105752 in
  have hsum : ∑ k ∈ Finset.range (n + 1), OMA.S_oeis_a105752.stirling1 n (2 * k) =
      (-1) ^ n * (E n : ℤ) := by
    simp only [sign_eq, ← Finset.mul_sum, E]
    push_cast
    rfl
  rw [hsum]
  unfold OMA.S_oeis_a105752.a
  rcases Nat.lt_or_ge n 2 with h | h
  · have hE := (OMA.P_oeis_a105752.EO_closed n).1
    interval_cases n
    · simp [OMA.P_oeis_a105752.r] at hE ⊢
      omega
    · simp [OMA.P_oeis_a105752.r] at hE ⊢
      omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hE := (OMA.P_oeis_a105752.EO_closed (m + 2)).1
    have hr : OMA.P_oeis_a105752.r (m + 2) = 0 := by simp [OMA.P_oeis_a105752.r]
    rw [hr, add_zero] at hE
    rw [if_neg (by omega), zero_add]
    have : ((m + 2).factorial : ℤ) * (-1) ^ (m + 2) =
        2 * ((-1) ^ (m + 2) * (OMA.P_oeis_a105752.E (m + 2) : ℤ)) := by
      rw [← mul_assoc, mul_comm 2, mul_assoc, hE]; ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
