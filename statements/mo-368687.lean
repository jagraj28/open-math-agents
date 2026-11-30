import Mathlib

/-!
# Periodic Coxeter matrices of distributive lattices on 11 points

Source: https://mathoverflow.net/questions/368687
Credit: @jagraj28

Mare (MathOverflow): Let L be a finite distributive lattice and U its incidence matrix with
entries u_{i,j} = 1 iff i <= j and u_{i,j} = 0 else. Then U^{-1} is the Moebius matrix of L and
C_L := - U^{-1} U^T is the Coxeter matrix of L.
[...] Call such a lattice (or its incidence algebra) periodic [C_L^n is the identity matrix for
some n]. For distributive lattices on r >= 2 points, the number of periodic distributive
lattices starts with 1,1,2,3,5,7,11,8,15 for r <= 10 and oeis finds this:
https://oeis.org/A053724 .
Question: Is this still true for r = 11?

A053724 (number of 7-core partitions of n) is 1, 1, 2, 3, 5, 7, 11, 8, 15, 16, 21, ...; the
values for r = 2, ..., 10 are its terms of index 0, ..., 8, so the question asks whether the
number of periodic distributive lattices on r = 11 points is its term of index 9, namely 16.

Interpretation choices:
- Distributive lattices on r points are counted up to isomorphism (as in the counts quoted in
  the source: e.g. 2 for r = 4, the chain and the Boolean lattice of 4 points). A lattice on
  11 points is a distributive lattice structure on Fin 11; two are identified when they are
  order isomorphic. Periodicity is invariant under isomorphism (relabelling the points
  conjugates C_L by a permutation matrix).
- The incidence matrix is indexed by the points of L themselves (any numbering gives a
  conjugate Coxeter matrix). It is computed over ℚ, where U is invertible; U⁻¹ is the
  matrix inverse.
- Periodic means C_L ^ n = 1 for some n >= 1 (n = 0 is excluded, as it would make every
  lattice periodic).
- The question is stated in its affirmative form: the number of isomorphism classes of
  periodic distributive lattices on 11 points is 16.
-/

namespace OMA.S_mo_368687

open Classical in
/-- The incidence matrix `U` of the order of a lattice structure `d` on `Fin r`:
`U i j = 1` iff `i ≤ j`. -/
noncomputable def incidence {r : ℕ} (d : DistribLattice (Fin r)) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => if @LE.le (Fin r) d.toLE i j then 1 else 0

/-- The Coxeter matrix `C_L = - U⁻¹ Uᵀ`. -/
noncomputable def coxeter {r : ℕ} (d : DistribLattice (Fin r)) : Matrix (Fin r) (Fin r) ℚ :=
  -((incidence d)⁻¹ * (incidence d).transpose)

/-- The lattice is periodic: some positive power of its Coxeter matrix is the identity. -/
def IsPeriodic {r : ℕ} (d : DistribLattice (Fin r)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ coxeter d ^ n = 1

/-- Two distributive lattice structures on `Fin r` are isomorphic. -/
def LatIso {r : ℕ} (d e : DistribLattice (Fin r)) : Prop :=
  Nonempty (@OrderIso (Fin r) (Fin r) d.toLE e.toLE)

/-- The number of isomorphism classes of periodic distributive lattices on `r` points. -/
noncomputable def numPeriodic (r : ℕ) : ℕ :=
  Nat.card {S : Set (DistribLattice (Fin r)) |
    ∃ d : DistribLattice (Fin r), IsPeriodic d ∧ S = {e | LatIso d e}}

theorem main : numPeriodic 11 = 16 := by
  sorry

end OMA.S_mo_368687
