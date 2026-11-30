import Mathlib

/-!
# Smoothness of the Radon transform for arbitrary directions

Source: https://mathoverflow.net/questions/421814
Formalization by @nickpon.

With the delta-function convention in the question, the slice is the density
of the scalar projection. A continuous representative of that density is
equivalently the derivative of its cumulative distribution function. The
source takes the supremum over all vectors w; even removing w=0 leaves a
scaling obstruction. The frequently used unit-vector convention changes the
question.
-/

namespace OMA.S_mo_421814

open MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def cdf {n : ℕ} (f : E n → ℝ) (w : E n) (b : ℝ) :=
  ∫ x in {x : E n | inner ℝ x w ≤ b}, f x

/-- No probability density can have continuously differentiable projected
densities with a derivative bound uniform in all nonzero w. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (f : E n → ℝ), Integrable f →
    (∀ᵐ x ∂volume, 0 ≤ f x) → (∫ x, f x) = 1 →
    ¬ ∃ M : ℝ, ∀ w : E n, w ≠ 0 → ∃ g : ℝ → ℝ,
      (∀ b, HasDerivAt (cdf f w) (g b) b) ∧ ContDiff ℝ 1 g ∧
      ∀ b, |deriv g b| ≤ M := by
  sorry

end OMA.S_mo_421814
