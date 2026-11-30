import Mathlib

/-!
# How many ways are there to pick $n$ points on the finite affine plane $(\Bbb F_q)^2$ such that no three are collinear?

Source: https://mathoverflow.net/questions/438470
Credit: @jagraj28

Akiva Weinberger (MathOverflow): How many ways are there to pick n points on the finite affine
plane (F_q)^2 such that no three are collinear? The points (a_0,b_0), (a_1,b_1), (a_2,b_2) are
collinear iff the determinant of the 3x3 matrix with rows (1,1,1), (a_0,a_1,a_2), (b_0,b_1,b_2)
vanishes. Conjecture: Call this number f_n(q). Then f_n is a polynomial in q for fixed n.
Is this conjecture true?

Interpretation choices:
- A way to pick n points is an n-element subset (a `Finset`) of `K × K`, i.e. unordered and
  without repetition; counting ordered tuples instead only multiplies by n!, which does not
  affect polynomiality over ℚ.
- No three collinear: for any three pairwise distinct points of the set, the source's
  determinant is nonzero (stated literally with `Matrix.det`).
- F_q ranges over all finite fields `K` (every finite field of order q is isomorphic to F_q,
  and the count is invariant under field isomorphism); q is `Nat.card K`.
- f_n is a polynomial in q: there is a single polynomial P with rational coefficients
  (rational, since e.g. f_2(q) = q^2 (q^2 - 1) / 2) such that f_n(q) = P(q) for every finite
  field of order q. The conjecture is asserted for every n.
-/

namespace OMA.S_mo_438470

/-- No three distinct points of `s` are collinear, via the source's determinant criterion. -/
def NoThreeCollinear {K : Type} [Field K] (s : Finset (K × K)) : Prop :=
  ∀ p ∈ s, ∀ r ∈ s, ∀ t ∈ s, p ≠ r → p ≠ t → r ≠ t →
    Matrix.det !![(1 : K), 1, 1; p.1, r.1, t.1; p.2, r.2, t.2] ≠ 0

/-- `f n K` is the number of ways to pick `n` points of `K × K` with no three collinear. -/
noncomputable def f (n : ℕ) (K : Type) [Field K] : ℕ :=
  {s : Finset (K × K) | s.card = n ∧ NoThreeCollinear s}.ncard

theorem main : ∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Finite K],
    ((f n K : ℕ) : ℚ) = P.eval ((Nat.card K : ℕ) : ℚ) := by
  sorry

end OMA.S_mo_438470
