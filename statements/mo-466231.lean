import Mathlib

/-!
# Restriction of representations of GL(n,k) to the diagonal subgroup is essentially injective

Source: https://mathoverflow.net/questions/466231
Credit: @jagraj28

John C. Baez (MathOverflow): Let k be a field of characteristic zero. The general linear group
GL(n,k) has a subgroup D(n,k) consisting of invertible diagonal matrices. [...] we can restrict
any algebraic representation of the former group to one of the latter, giving us a functor
r_k : Rep(GL(n,k)) -> Rep(D(n,k)). [...] this functor is essentially injective: i.e., if two
representations of GL(n,k) become isomorphic when restricted to D(n,k), they had to be
isomorphic in the first place.

The question asks for a simple proof of this claim; the claim itself is formalized here.

Interpretation choices:
- Representations are finite-dimensional (the source works with finite-dimensional algebraic
  representations throughout). A d-dimensional representation is a group homomorphism
  GL(n,k) -> GL(d,k) (after choosing a basis); representations of different dimensions are
  never isomorphic, so both representations are taken on k^d with the same d.
- Algebraic means: the morphism of linear algebraic groups GL(n,k) -> GL(d,k) is regular, i.e.
  every matrix entry of rho(g) is a polynomial in the entries of g divided by a power of det g
  (the coordinate ring of GL(n) is k[g_ij, 1/det]). Since k has characteristic zero it is
  infinite, so such a morphism is determined by its values on k-points.
- Two representations rho, sigma on k^d are isomorphic iff some invertible P satisfies
  sigma(g) = P rho(g) P^(-1) for all g; isomorphic after restriction to D(n,k) means this holds
  for all invertible diagonal g.
-/

namespace OMA.S_mo_466231

/-- A group homomorphism `GL(n,k) → GL(d,k)` is algebraic (a morphism of algebraic groups) if
every matrix entry of `ρ g` is a polynomial in the entries of `g` divided by a power of `det g`. -/
def IsAlgebraicRep {k : Type} [Field k] {n d : ℕ}
    (ρ : GL (Fin n) k →* GL (Fin d) k) : Prop :=
  ∃ (N : ℕ) (p : Fin d → Fin d → MvPolynomial (Fin n × Fin n) k),
    ∀ (g : GL (Fin n) k) (i j : Fin d),
      ((ρ g : Matrix (Fin d) (Fin d) k) i j) * ((g : Matrix (Fin n) (Fin n) k).det) ^ N =
        MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) k) ij.1 ij.2)
          (p i j)

/-- `g` lies in the diagonal subgroup `D(n,k)`. -/
def IsDiagonalGL {k : Type} [Field k] {n : ℕ} (g : GL (Fin n) k) : Prop :=
  (g : Matrix (Fin n) (Fin n) k).IsDiag

theorem main : ∀ (k : Type) [Field k] [CharZero k] (n d : ℕ)
    (ρ σ : GL (Fin n) k →* GL (Fin d) k),
    IsAlgebraicRep ρ → IsAlgebraicRep σ →
    (∃ P : GL (Fin d) k, ∀ g : GL (Fin n) k, IsDiagonalGL g → σ g = P * ρ g * P⁻¹) →
    ∃ P : GL (Fin d) k, ∀ g : GL (Fin n) k, σ g = P * ρ g * P⁻¹ := by
  sorry

end OMA.S_mo_466231
