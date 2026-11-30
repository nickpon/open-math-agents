import Mathlib

/-!
# Effects of merging two states on the limiting expected cost

Source: https://mathoverflow.net/questions/191960
Formalization by @nickpon.

We use row-stochastic transition probabilities and a specified initial state.
The limiting cost is represented by normalized discounted expected costs as
the discount tends to one. Abel's limit theorem gives the original limiting
expectation whenever the time-t costs converge. This convention also permits
periodic chains. The redirect map changes both the initial state and each
subsequent transition to a deleted state. On the full state labels this means
copying the surviving state's reward and its outgoing row onto the deleted
label; both labels consequently have the same continuation value.
-/

namespace OMA.S_mo_191960
open Filter Topology

def redirect {n : ℕ} (q s : Fin n) : Fin n → Fin n := fun i => if i = q then s else i

noncomputable def discount (t : ℕ) : ℝ := 1 - (t+2 : ℝ)⁻¹

def HasCost {n : ℕ} (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (r : Fin n → Fin n)
    (i₀ : Fin n) (c : ℝ) : Prop :=
  ∃ V : ℕ → Fin n → ℝ,
    (∀ t i, V t i = (1 - discount t) * w (r i) +
      discount t * ∑ j, P (r i) j * V t j) ∧
    Tendsto (fun t => V t i₀) atTop (𝓝 c)

theorem main : ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℕ) (q s i₀ : Fin n)
    (c cqs csq : ℝ), q ≠ s →
    (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    HasCost P (fun i => (w i : ℝ)) id i₀ c →
    HasCost P (fun i => (w i : ℝ)) (redirect q s) i₀ cqs →
    HasCost P (fun i => (w i : ℝ)) (redirect s q) i₀ csq →
    cqs ≤ c ∨ csq ≤ c := by
  sorry

end OMA.S_mo_191960
