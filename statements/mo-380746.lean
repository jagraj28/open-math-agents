import Mathlib

/-!
# When does a subgroup of $\operatorname{GL}(n, \mathbb Q)$ have a bounded fundamental domain on $\mathbb R^n$?

Source: https://mathoverflow.net/questions/380746
Credit: @jagraj28

Li Yutong (MathOverflow): Let G ⊂ M_{n×n}(ℤ) be a finitely generated subgroup of GL(n,ℚ)
(i.e. g ∈ G is an invertible matrix with entries in ℤ). Then G acts on ℝ^n = ℤ^n ⊗ ℝ through
GL(n,ℚ). Suppose that there is a rational affine subspace V ⊂ ℝ^n (a sub-lattice L ⊂ ℤ^n and
a ∈ ℤ^n such that V = a + (L ⊗ ℝ)), and V is invariant under the action of G (for any v ∈ V,
g ∈ G, we have g·v ∈ V). Moreover, there exists v ∈ L (in fact, we can take v = a) such that
G·v = L. Question: is there a bounded subset P ⊂ V such that ⋃_{g ∈ G} g·P = V?
Example (from the source): (0,1) + L := (ℤ,1) ⊂ ℤ^2, G = {[[1,k],[0,1]] : k ∈ ℤ}; for
v = (0,1) we have G·v = (0,1) + L, and P can be the segment from (0,1) to (1,1).

Interpretation choices:
- G is a finitely generated subgroup of GL(n,ℚ) all of whose elements have integer entries.
  It acts on ℝ^n by matrix multiplication, after mapping the entries ℚ → ℝ.
- A sub-lattice L ⊂ ℤ^n is any additive subgroup (ℤ-submodule) of ℤ^n; L ⊗ ℝ is identified
  with its real span inside ℝ^n, so V = a + span_ℝ(L).
- The orbit condition is read as in the source example: there is v ∈ a + L (the integer
  points of V) whose G-orbit is exactly a + L. The literal wording v ∈ L, G·v = L would force
  L = 0 when combined with v ∈ L and 0 ∈ L, contradicting the example, where G·v = (0,1) + L.
  As the source says, one may then take v = a.
- Bounded means bounded for the usual (sup) metric on ℝ^n; all norms on ℝ^n give the same
  bounded sets. The answer yes is stated.
-/

namespace OMA.S_mo_380746

open Matrix

/-- The action of `g ∈ GL(n,ℚ)` on `ℝ^n`. -/
noncomputable def act {n : ℕ} (g : GL (Fin n) ℚ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((g : Matrix (Fin n) (Fin n) ℚ).map (fun q : ℚ => (q : ℝ))) *ᵥ x

/-- The inclusion `ℤ^n → ℝ^n`. -/
def toR {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- The rational affine subspace `a + (L ⊗ ℝ)` of `ℝ^n`. -/
def affSpace {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (a : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∃ w ∈ Submodule.span ℝ (toR '' (L : Set (Fin n → ℤ))), x = toR a + w}

theorem main :
    ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℚ)), G.FG →
      (∀ g ∈ G, ∀ i j, ∃ z : ℤ, (g : Matrix (Fin n) (Fin n) ℚ) i j = z) →
      ∀ (L : Submodule ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
        (∀ g ∈ G, ∀ x ∈ affSpace L a, act g x ∈ affSpace L a) →
        (∃ v : Fin n → ℤ, v - a ∈ L ∧
          {x | ∃ g ∈ G, x = act g (toR v)} = toR '' {w | w - a ∈ L}) →
        ∃ P : Set (Fin n → ℝ), P ⊆ affSpace L a ∧ Bornology.IsBounded P ∧
          {x | ∃ g ∈ G, ∃ p ∈ P, x = act g p} = affSpace L a := by
  sorry

end OMA.S_mo_380746
