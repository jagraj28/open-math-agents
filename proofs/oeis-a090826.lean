import OMAStatements.S_oeis_a090826
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central

-- Problem: A090826: Convolution of Catalan and Fibonacci numbers.
-- Upstream: statements/oeis-a090826.lean (declaration OMA.S_oeis_a090826.main)
-- Credit: @jagraj28 (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a090826

open Finset

lemma cat_rec (k : ℕ) : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have h3 := Nat.succ_mul_centralBinom_succ k
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by
        rw [← h1]
    _ = 2 * (2 * k + 1) * k.centralBinom := h3
    _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by rw [← h2]; ring

/-- `a i` as a sum over a longer range: the extra terms are `fib 0 = 0`. -/
lemma a_ext (i N : ℕ) (h : i ≤ N) :
    (OMA.S_oeis_a090826.a i : ℤ) =
      ∑ j ∈ range (N + 1), (catalan j : ℤ) * (Nat.fib (i - j) : ℤ) := by
  unfold OMA.S_oeis_a090826.a
  push_cast
  apply sum_subset
  · intro j hj
    simp only [mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [show i - j = 0 by omega]
    simp

end OMA.P_oeis_a090826

theorem OMA.solution : type_of% @OMA.S_oeis_a090826.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega]
  rw [OMA.P_oeis_a090826.a_ext (k + 3) (k + 3) le_rfl,
    OMA.P_oeis_a090826.a_ext (k + 2) (k + 3) (by omega),
    OMA.P_oeis_a090826.a_ext (k + 1) (k + 3) (by omega),
    OMA.P_oeis_a090826.a_ext k (k + 3) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ j ∈ Finset.range (k + 1),
      ((k + 3 : ℕ) : ℤ) * ((catalan j : ℤ) * (Nat.fib (k + 3 - j) : ℤ)) +
        (-5 * ((k + 3 : ℕ) : ℤ) + 6) * ((catalan j : ℤ) * (Nat.fib (k + 2 - j) : ℤ)) +
        3 * (((k + 3 : ℕ) : ℤ) - 2) * ((catalan j : ℤ) * (Nat.fib (k + 1 - j) : ℤ)) +
        2 * (2 * ((k + 3 : ℕ) : ℤ) - 3) * ((catalan j : ℤ) * (Nat.fib (k - j) : ℤ)) = 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hj)
    rw [show j + p + 3 - j = p + 3 by omega, show j + p + 2 - j = p + 2 by omega,
      show j + p + 1 - j = p + 1 by omega, show j + p - j = p by omega]
    have e1 : (Nat.fib (p + 3) : ℤ) = Nat.fib (p + 1) + Nat.fib (p + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e2 : (Nat.fib (p + 2) : ℤ) = Nat.fib p + Nat.fib (p + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    push_cast
    linear_combination e1 * ((catalan j : ℤ) * ((j : ℤ) + p + 3)) +
      e2 * ((catalan j : ℤ) * (6 - 4 * ((j : ℤ) + p + 3)))
  rw [Finset.sum_eq_zero hzero, zero_add]
  have hc := OMA.P_oeis_a090826.cat_rec (k + 1)
  have hc' : ((k + 3 : ℕ) : ℤ) * (catalan (k + 2) : ℤ) = (4 * k + 6) * (catalan (k + 1) : ℤ) := by
    have : ((k + 1 + 2) * catalan (k + 1 + 1) : ℕ) = ((2 * (2 * (k + 1) + 1) * catalan (k + 1) : ℕ)) := hc
    have hz : ((k + 1 + 2) * catalan (k + 1 + 1) : ℤ) = 2 * (2 * (k + 1) + 1) * catalan (k + 1) := by
      exact_mod_cast this
    push_cast
    linear_combination hz
  simp only [show k + 3 - (k + 1) = 2 by omega, show k + 2 - (k + 1) = 1 by omega,
    show k + 1 - (k + 1) = 0 by omega, show k - (k + 1) = 0 by omega,
    show k + 3 - (k + 2) = 1 by omega, show k + 2 - (k + 2) = 0 by omega,
    show k + 1 - (k + 2) = 0 by omega, show k - (k + 2) = 0 by omega,
    show k + 3 - (k + 3) = 0 by omega, show k + 2 - (k + 3) = 0 by omega,
    show k + 1 - (k + 3) = 0 by omega, show k - (k + 3) = 0 by omega]
  simp only [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  push_cast at hc' ⊢
  linear_combination hc'
