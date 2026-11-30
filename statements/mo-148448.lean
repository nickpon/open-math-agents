import Mathlib

/-!
# Speed of simple random walk on a recurrent graph
Source: https://mathoverflow.net/questions/148448 .

The graph is the infinite spherically symmetric rooted tree with b(i)+1
children per vertex at level i. The displayed Markov recursion is the radial
simple random walk, hence gives the expected graph distance. For unit edge
resistances, the series of reciprocals of level sizes is the resistance to
infinity (layers in series, their edges in parallel). Unbounded partial sums
are exactly recurrence of this tree.
-/
namespace OMA.S_mo_148448
abbrev Branch := ℕ → ℕ
def level (b : Branch) : ℕ → ℕ
  | 0 => 1
  | n+1 => level b n * (b n + 1)
noncomputable def resistance (b : Branch) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ((level b (i+1) : ℝ))⁻¹
noncomputable def step (b : Branch) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 1
  | r+1 => (((b (r+1):ℝ)+1)*f (r+2) + f r)/((b (r+1):ℝ)+2)
noncomputable def expected (b : Branch) (t : ℕ) := ((step b)^[t] (fun r : ℕ => (r:ℝ))) 0

noncomputable def killed (b : Branch) (f : ℕ → ℝ) (r : ℕ) :=
  if r = 0 then 0 else step b f r
/-- Probability of avoiding the root through time t, starting at radius r. -/
noncomputable def survive (b : Branch) (t r : ℕ) :=
  ((killed b)^[t] (fun i : ℕ => if i = 0 then (0:ℝ) else 1)) r

theorem main : ∃ b : Branch, (∀ M : ℕ, ∃ N, (M:ℝ) ≤ resistance b N) ∧
    Filter.Tendsto (fun t => survive b t 1) Filter.atTop (nhds 0) ∧
    ∀ k : ℕ, ∃ t : ℕ, k < t ∧ (1-1/((k:ℝ)+1))*(t:ℝ) ≤ expected b t := by
  sorry
end OMA.S_mo_148448
