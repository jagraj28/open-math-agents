import Mathlib

/-!
# Cheeger inequality for the maximal eigenvalue

Source: https://mathoverflow.net/questions/176735
Credit: @jagraj28

Paul Siegel (MathOverflow): Let G = (V,E) be an undirected graph and L = I - D^{-1/2} A D^{-1/2}
its normalized Laplacian. The Cheeger inequality Φ_G^2 / 2 ≤ λ_2 ≤ 2 Φ_G is a quantitative
counterpart of the observation that λ_2 = 0 iff G is disconnected. Another elementary observation
is that λ_max = 2 iff G is bipartite. Question: Is there a Cheeger inequality for λ_max?
With Ψ_G = max_S 2 |∂S| / vol(G) one has λ_max ≥ 2 Ψ_G (the analogue of λ_2 ≤ 2 Φ_G), and
Ψ_G = 1 iff G is bipartite; the hard part is an upper bound for λ_max, i.e. the analogue of
the lower bound Φ_G^2 / 2 ≤ λ_2.

Interpretation choices:
- A Cheeger inequality for λ_max in terms of Ψ_G means: λ_max close to 2 forces Ψ_G close to 1,
  uniformly over all graphs (the quantitative counterpart of: λ_max = 2 implies G bipartite).
  We state the weakest such form: for every ε > 0 there is δ > 0 such that every graph G with
  λ_max ≥ 2 - δ has Ψ_G ≥ 1 - ε. Any inequality 2 - λ_max ≥ h(1 - Ψ_G) with h positive on
  (0, 1] (such as the hoped-for analogue (1 - Ψ_G)^2 / 2 ≤ 2 - λ_max) implies this, and
  conversely this statement yields such a function h.
- Graphs are finite simple graphs on Fin n. They are assumed connected, since the observation
  being quantified (λ_max = 2 iff G is bipartite) holds only for connected graphs, and to have
  no isolated vertices, so that D^{-1/2} is defined.
- λ_max ≥ 2 - δ is written as: some real eigenvalue μ of L (an element of spectrum ℝ L)
  satisfies μ ≥ 2 - δ. L is real symmetric, so all its eigenvalues are real.
- |∂S| is the number of edges with exactly one endpoint in S, vol(G) is the sum of all degrees,
  and Ψ_G ≥ 1 - ε is written as: some S has 2 |∂S| / vol(G) ≥ 1 - ε.
-/

namespace OMA.S_mo_176735

open Matrix

/-- The normalized Laplacian `I - D^{-1/2} A D^{-1/2}` of a finite simple graph. -/
noncomputable def normLap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - diagonal (fun i => (Real.sqrt (G.degree i))⁻¹) * G.adjMatrix ℝ *
    diagonal (fun i => (Real.sqrt (G.degree i))⁻¹)

/-- `|∂S|`: the number of edges of `G` with exactly one endpoint in `S`. -/
def boundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card

/-- `vol(G)`: the sum of the degrees of all vertices. -/
def vol {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v, G.degree v

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → (∀ v, 0 < G.degree v) →
        (∃ μ ∈ spectrum ℝ (normLap G), 2 - δ ≤ μ) →
        ∃ S : Finset (Fin n), 1 - ε ≤ 2 * (boundary G S : ℝ) / (vol G : ℝ) := by
  sorry

end OMA.S_mo_176735
