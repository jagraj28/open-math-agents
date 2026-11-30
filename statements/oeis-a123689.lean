import Mathlib

/-!
# A123689: Number of points in a square lattice covered by a circle of diameter n if the center of the circle is chosen such that the circle 

Source: https://oeis.org/A123689
Credit: @jagraj28

Source claim (OEIS A123689, comment by Jean-François Alcover, Jan 08 2018):
  Using brute force computation and a step size of 1/1000 (though 1/200 suffices), the
  [conjectured] terms a(21) to a(40) would be: 332, 374, 408, 438, 484, 522, 560, 608, 648,
  698, 740, 794, 846, 894, 952, 1006, 1060, 1124, 1184, 1248.

Interpretation choices:
- The square lattice is ℤ × ℤ in the plane ℝ × ℝ with the Euclidean distance.
- A lattice point is covered by the circle of diameter n centered at c when its distance to c
  is at most n/2 (closed disk). This is the reading forced by the example a(2) = 2 (circle of
  diameter 2 with center (0, eps) covers 2 lattice points): with the open disk, the center
  (0, 1) would cover only 1 lattice point.
- The center ranges over all points of ℝ × ℝ and a(n) is the minimum (infimum, attained since
  the counts are natural numbers) of the number of covered lattice points.
- The claim is that a(21), ..., a(40) are the 20 listed values.
-/

namespace OMA.S_oeis_a123689

/-- The number of lattice points of `ℤ × ℤ` covered by the closed disk of diameter `n`
centered at `c`. -/
noncomputable def covered (n : ℕ) (c : ℝ × ℝ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ ((n : ℝ) / 2) ^ 2}

/-- A123689: the minimum, over all centers, of the number of covered lattice points. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (Set.range (covered n))

theorem main :
    (List.range 20).map (fun i => a (21 + i)) =
      [332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952, 1006, 1060,
        1124, 1184, 1248] := by
  sorry

end OMA.S_oeis_a123689
