import Mathlib

/-!
# Local concentration of measure on Erdos-Rényi graph

Source: https://mathoverflow.net/questions/126139
Credit: @jagraj28

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source (MathOverflow): Let G_n = (V_n, E_n) be an Erdos-Rényi random graph: V_n = (1,...,n)
and E_n = (ij ∈ P_2(V_n) | ε_ij = 1) where the ε_ij are i.i.d. Bernoulli(c/N). Fix r ∈ ℕ and
(T, o) a finite rooted tree with at most r generations. For v ∈ V_n let B_{G_n}(v, r) be the
rooted subgraph of G_n induced by the vertices at graph-distance ≤ r from v, and
M_n := (1/n) Σ_{v=1}^n χ(B_{G_n}(v, r) ≡ (T, o)). I would like to prove that
|M_n - E[M_n]| → 0 a.s. as n → ∞.

Interpretation choices:
- The edge parameter c/N is read as c/n (the graph G_n has n vertices), with c > 0 a fixed real.
  The Bernoulli(c/n) law is only required for n ≥ c, where c/n is a probability.
- The vertex set {1,...,n} is `Fin n`; for i < j the indicator ε_ij is `ε n i j`, a measurable
  Bool-valued random variable, and the family (ε n i j)_{i<j} is independent for each n with
  P(ε n i j = true) = c/n.
- The source does not specify how the graphs G_n for different n are coupled on one probability
  space (the parameter c/n changes with n), so the almost sure convergence is asserted for every
  probability space and every such family, with no assumption relating different n.
- (T, o) is a finite tree (`SimpleGraph.IsTree` on a `Fintype`) with root o, and at most r
  generations means every vertex is at distance ≤ r from o.
- B(v, r) is the subgraph induced on {w | dist(v, w) ≤ r} (extended distance, so vertices in
  other components are excluded), rooted at v; B(v, r) ≡ (T, o) means there is a bijection from
  this vertex set onto the vertices of T sending v to o and preserving and reflecting adjacency.
- E[M_n] is the expectation `∫ ω, M_n ω ∂P`.
-/

namespace OMA.S_mo_126139

open MeasureTheory ProbabilityTheory Filter

/-- The graph `G_n(ω)` on `Fin n`: `i ~ j` iff `i ≠ j` and `ε_ij = 1` (with `i < j`). -/
def graph (n : ℕ) (e : Fin n → Fin n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => i < j ∧ e i j = true)

/-- The vertices at graph distance at most `r` from `v`. -/
def ball {V : Type} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {w | G.edist v w ≤ r}

/-- The rooted induced subgraph `B_G(v, r)` is isomorphic to the rooted graph `(T, o)`. -/
def BallIso {V β : Type} (G : SimpleGraph V) (v : V) (r : ℕ) (T : SimpleGraph β) (o : β) :
    Prop :=
  ∃ e : ↥(ball G v r) ≃ β, (∀ x : ↥(ball G v r), x.1 = v → e x = o) ∧
    ∀ x y : ↥(ball G v r), G.Adj x.1 y.1 ↔ T.Adj (e x) (e y)

open Classical in
/-- `M_n = (1/n) Σ_v χ(B_{G_n}(v, r) ≡ (T, o))`. -/
noncomputable def M {β : Type} (r : ℕ) (T : SimpleGraph β) (o : β) (n : ℕ)
    (e : Fin n → Fin n → Bool) : ℝ :=
  (1 / (n : ℝ)) * ∑ v : Fin n, if BallIso (graph n e) v r T o then (1 : ℝ) else 0

theorem main : ∀ (c : ℝ), 0 < c → ∀ (r : ℕ) (β : Type) [Fintype β] (T : SimpleGraph β) (o : β),
    T.IsTree → (∀ x : β, T.dist o x ≤ r) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ε : ∀ n : ℕ, Fin n → Fin n → Ω → Bool),
      (∀ n i j, Measurable (ε n i j)) →
      (∀ n : ℕ, c ≤ n →
        iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} => ε n p.1.1 p.1.2) P) →
      (∀ n : ℕ, c ≤ n → ∀ i j : Fin n, i < j →
        P {ω | ε n i j ω = true} = ENNReal.ofReal (c / n)) →
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => |M r T o n (fun i j => ε n i j ω) -
          ∫ ω', M r T o n (fun i j => ε n i j ω') ∂P|)
        atTop (nhds 0) := by
  sorry

end OMA.S_mo_126139
