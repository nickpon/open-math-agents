import Mathlib

/-!
# A logarithmic guarantee for maxima of weighted independent sums

Source: https://mathoverflow.net/questions/421569
Formalization by @nickpon.

The source asks for sufficient conditions beyond sub-Gaussian input. At each
array size, suppose the weight vectors lie in a subspace of dimension at most
A log M + B. The theorem allows any deterministic factorization through r
unit vectors, with coefficient vectors in the unit ball. An orthonormal basis
of the row space always provides one with r equal to the row rank. The same
constants then work at every size, even with only finite second moments.
The number of rows is m+1 so that the maximum is always nonempty.
-/

namespace OMA.S_mo_421569
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n m r : ℕ) (X : Fin n → Ω → ℝ) (a : Fin (m+1) → Fin n → ℝ)
    (u : Fin r → Fin n → ℝ) (b : Fin (m+1) → Fin r → ℝ)
    (A B : ℝ)
    (hX : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (hcenter : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hvar : ∀ i, (∫ ω, (X i ω)^2 ∂μ) = 1)
    (hu : ∀ k, ∑ i, (u k i)^2 ≤ 1) (hb : ∀ j, ∑ k, (b j k)^2 ≤ 1)
    (hfactor : ∀ j i, a j i = ∑ k, b j k * u k i)
    (hr : (r : ℝ) ≤ A * Real.log (m+1) + B),
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (fun j => (∑ i, a j i * X i ω)^2) ∂μ) ≤ A * Real.log (m+1) + B := by
  sorry

end OMA.S_mo_421569
