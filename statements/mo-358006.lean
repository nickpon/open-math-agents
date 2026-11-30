import Mathlib

/-!
# Mellin transform of the shifted Chebyshev function
Source: https://mathoverflow.net/questions/358006 . Credit: @nickpon.

The transform has an absolutely convergent generalized Dirichlet series for every
real shift exponent k on the full half-plane in the question. The threshold uses
x>1 so that the isolated endpoint x=1 for n=2 and k<−1 has no effect.
-/
namespace OMA.S_mo_358006

open MeasureTheory Set

noncomputable def threshold (k : ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | 1 < x ∧ (n : ℝ) ≤ x + x ^ k}

theorem main :
    (∀ (k : ℝ) (n : ℕ), 2 ≤ n →
      IsGreatest {x : ℝ | 1 ≤ x ∧ x+x^k=n} (threshold k n)) ∧
    (∀ (k : ℝ) (s : ℂ), max 1 k < s.re →
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (threshold k n : ℂ) ^ (-s))
      (s * ∫ x : ℝ in Ioi 1, (Chebyshev.psi (x+x^k) : ℂ) * (x : ℂ)^(-s-1))) ∧
    (∀ (s : ℂ), 1 < s.re →
    (s * ∫ x : ℝ in Ioi 1, (Chebyshev.psi (x+x^(1:ℝ)) : ℂ) * (x : ℂ)^(-s-1)) =
    (2:ℂ)^s * (-deriv riemannZeta s / riemannZeta s)) := by
  sorry
end OMA.S_mo_358006
