import Mathlib

/-!
# The truncated planar Bessel convolution

Source: https://mathoverflow.net/questions/260045
Question by user363087. Formalization by @nickpon.

The order-one Bessel function is given by its Poisson integral. Slicing the
unit disk at first coordinate u gives a segment of length 2√(1-u²), so the
disk integral below is twice the usual integral over [-1,1]. Values at a
single zero of a denominator do not affect either Lebesgue integral.
-/

namespace OMA.S_mo_260045

open MeasureTheory Filter
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def besselJOne (t : ℝ) : ℝ :=
  t / (2 * Real.pi) *
    ∫ x : Plane in Metric.ball 0 1, Real.cos (t * x 0)

noncomputable def integrand (ρ : ℝ) (k α : Plane) : ℝ :=
  besselJOne (ρ * ‖α‖) * besselJOne (ρ * ‖k - α‖) / (‖α‖ * ‖k - α‖)

noncomputable def innerIntegral (ρ : ℝ) (k : Plane) : ℝ :=
  ∫ α in {x : Plane | 1 ≤ ‖x‖}, integrand ρ k α

/-- Convergence and the upper estimate requested as the radius tends to infinity. -/
theorem main :
    (∀ᶠ ρ : ℝ in atTop,
      (∀ k : Plane, 1 ≤ ‖k‖ → IntegrableOn (integrand ρ k) {x : Plane | 1 ≤ ‖x‖}) ∧
      IntegrableOn (fun k : Plane => (innerIntegral ρ k) ^ 2) {x : Plane | 1 ≤ ‖x‖}) ∧
    (fun ρ : ℝ => ∫ k in {x : Plane | 1 ≤ ‖x‖}, (innerIntegral ρ k) ^ 2)
      =O[atTop] (fun ρ : ℝ => 1 / ρ ^ 2) := by
  sorry

end OMA.S_mo_260045
