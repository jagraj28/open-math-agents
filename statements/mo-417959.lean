import Mathlib

/-!
# Identity involving Jack polynomials at $x^{-1}$

Source: https://mathoverflow.net/questions/417959
Credit: @jagraj28

Marcel (MathOverflow, 2022): Let J_λ^(α)(x) be the Jack polynomials in N variables, with a
normalization such that the coefficient of the monomial polynomial m_λ is equal to 1. They
satisfy the identity
  det(x)^s J_λ^(α)(x^(-1)) = J_λ̃^(α)(x),
where s is a large enough integer and λ̃ = (s - λ_N, s - λ_(N-1), ..., s - λ_1).
(x is an invertible N × N matrix whose eigenvalues are the arguments of the Jack polynomials.)
Edit: Jack polynomials in N variables are eigenfunctions of the differential operator
  D(α) = (α/2) Σ_i x_i^2 ∂^2/∂x_i^2 + Σ_(j ≠ i) x_i^2/(x_i - x_j) ∂/∂x_i,
the eigenvalue of J_λ^(α) being e_λ = α b(λ') - b(λ) + (N-1)|λ|, with b(λ) = Σ_i (i-1) λ_i.
What are ways to prove this identity? We formalize the identity itself.

Interpretation choices:
- A partition λ with at most N parts is an antitone function lam : Fin N → ℕ
  (λ_1 ≥ ... ≥ λ_N ≥ 0, padded with zeros); index i : Fin N stands for i + 1.
- Jack polynomials are characterized as in the source edit together with the standard
  triangularity (Stanley, Macdonald): J_λ is m_λ plus a real linear combination of m_μ over
  partitions μ of |λ| with at most N parts strictly dominated by λ, and D(α) J_λ = e_λ J_λ.
  Since D(α) J has the denominators x_i - x_j, the eigen-equation is required at every real
  point with pairwise distinct coordinates (equivalent to the polynomial identity).
- The Jack parameter α is a positive real (the standard range); coefficients are real.
- λ' is the conjugate partition: λ'_j = #{i : λ_i ≥ j}, so b(λ') = Σ_(j ≥ 1) (j-1) λ'_j.
- det(x)^s J(x^(-1)) only depends on the eigenvalues x_1, ..., x_N of x, all nonzero, so the
  identity is stated as (x_1 ⋯ x_N)^s J_λ(1/x_1, ..., 1/x_N) = J_λ̃(x_1, ..., x_N) for all
  nonzero real x_i; this is equivalent to the identity of Laurent polynomials.
- Large enough s means s ≥ λ_1, exactly what makes λ̃ a partition.
- So that the statement is not vacuous, it also asserts that J_λ exists for every such λ.
-/

namespace OMA.S_mo_417959

open MvPolynomial

/-- The monomial symmetric polynomial `m_λ` in `N` variables: the sum of the distinct
monomials whose exponent vector is a rearrangement of `lam`. -/
noncomputable def msym {N : ℕ} (lam : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ d ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).image
      (fun σ : Equiv.Perm (Fin N) => fun i => lam (σ i)),
    monomial (Finsupp.equivFunOnFinite.symm d) 1

/-- `μ` is strictly dominated by `lam`: both are partitions of the same integer, `μ ≠ lam`,
and every partial sum of `μ` is at most the corresponding partial sum of `lam`. -/
def StrictlyDominated {N : ℕ} (μ lam : Fin N → ℕ) : Prop :=
  Antitone μ ∧ ∑ i, μ i = ∑ i, lam i ∧ μ ≠ lam ∧
    ∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), lam i

/-- `b(λ) = Σ_i (i - 1) λ_i`. -/
def b {N : ℕ} (lam : Fin N → ℕ) : ℕ := ∑ i, i.val * lam i

/-- `b(λ')` for the conjugate partition `λ'_j = #{i : λ_i ≥ j}`, i.e. `Σ_(j ≥ 1) (j - 1) λ'_j`
(written with `j - 1` as the summation index; terms with `j > |λ|` vanish). -/
def bConj {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (∑ i, lam i + 1),
    j * (Finset.univ.filter (fun i : Fin N => j + 1 ≤ lam i)).card

/-- The eigenvalue `e_λ = α b(λ') - b(λ) + (N - 1) |λ|`. -/
noncomputable def eigenval {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) : ℝ :=
  α * (bConj lam : ℝ) - (b lam : ℝ) + ((N : ℝ) - 1) * ((∑ i, lam i : ℕ) : ℝ)

/-- The operator `D(α)` applied to `f`, evaluated at the point `x`. -/
noncomputable def Dop {N : ℕ} (α : ℝ) (f : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  α / 2 * ∑ i, x i ^ 2 * eval x (pderiv i (pderiv i f)) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      x i ^ 2 / (x i - x j) * eval x (pderiv i f)

/-- `J` is the Jack polynomial `J_λ^(α)` in `N` variables, normalized so that the coefficient
of `m_λ` is 1. -/
def IsJack {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) (J : MvPolynomial (Fin N) ℝ) : Prop :=
  J - msym lam ∈ Submodule.span ℝ (msym '' {μ | StrictlyDominated μ lam}) ∧
    ∀ x : Fin N → ℝ, Function.Injective x → Dop α J x = eigenval α lam * eval x J

/-- `λ̃ = (s - λ_N, s - λ_(N-1), ..., s - λ_1)`. -/
def tilde {N : ℕ} (s : ℕ) (lam : Fin N → ℕ) : Fin N → ℕ := fun i => s - lam (Fin.rev i)

theorem main :
    ∀ (N : ℕ) (α : ℝ), 0 < α → ∀ lam : Fin N → ℕ, Antitone lam →
      (∃ J, IsJack α lam J) ∧
      ∀ s : ℕ, (∀ i, lam i ≤ s) →
        ∀ J J' : MvPolynomial (Fin N) ℝ, IsJack α lam J → IsJack α (tilde s lam) J' →
          ∀ x : Fin N → ℝ, (∀ i, x i ≠ 0) →
            (∏ i, x i) ^ s * eval (fun i => (x i)⁻¹) J = eval x J' := by
  sorry

end OMA.S_mo_417959
