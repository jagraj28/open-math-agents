import Mathlib

/-!
# A general question about strictly non-palindromic numbers

Source: https://mathoverflow.net/questions/66013
Credit: @jagraj28

Source (MathOverflow): For a definition, see the wikipedia page on strictly non-palindromic
numbers. [...] So I have some questions about these numbers. First, what is their relative
density in the primes? Does the sum of their reciprocals converge? If not, then do they contain
arbitrarily long arithmetic progressions? Are they known to be an additive basis of any order?

Interpretation choices:
- Definition (Wikipedia): n is strictly non-palindromic if it is not palindromic in any base b
  with 2 ≤ b ≤ n - 2; n is palindromic in base b when its base-b digit list
  `Nat.digits b n` equals its reverse.
- Of the source's questions, the first is open-ended (what is the density) and the third and
  fourth depend on the answer to the second; this file states the second, precise yes/no
  question: Does the sum of the reciprocals of the strictly non-palindromic numbers converge?
  It is stated affirmatively as summability (in ℝ) of 1/n over that set.
- The vacuous members 0, 1, 2, 3 are included as in the definition; 0 contributes 1/0 = 0
  under Lean's convention, and finitely many terms do not affect convergence.
-/

namespace OMA.S_mo_66013

/-- `n` is palindromic in base `b`: its base-`b` digits read the same in both directions. -/
def IsPalindromicIn (b n : ℕ) : Prop :=
  (Nat.digits b n).reverse = Nat.digits b n

/-- `n` is strictly non-palindromic: not palindromic in any base `b` with `2 ≤ b ≤ n - 2`. -/
def StrictlyNonPalindromic (n : ℕ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ n - 2 → ¬ IsPalindromicIn b n

theorem main : Summable (fun n : {n : ℕ // StrictlyNonPalindromic n} => (1 : ℝ) / (n : ℕ)) := by
  sorry

end OMA.S_mo_66013
