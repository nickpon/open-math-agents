import Mathlib

/-!
# Maximizing a trace on the special unitary group

Source: https://mathoverflow.net/questions/259375
Formalization by @nickpon.

Write the given traceless skew-Hermitian matrix as ξ = iH, where H is
traceless Hermitian. The two scalar equations compute the requested maximum
from the eigenvalues of H. The real part extracts the real-valued objective
from its complex matrix trace.
-/

namespace OMA.S_mo_259375

open Matrix
open scoped BigOperators Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

noncomputable def objective {n : ℕ} (H : Mat n) (G U : SU n) : ℝ :=
  let g : Mat n := G
  let u : Mat n := U
  let q := trace (gᴴ * u) • (g * uᴴ) - trace (uᴴ * g) • (u * gᴴ)
  (trace ((Complex.I • H)ᴴ * q)).re

noncomputable def radial (t c eigenvalue : ℝ) : ℝ := Real.sqrt (t^2 + (eigenvalue-c)^2)

/-- The value of the maximum and its attainment for each admissible ξ and G. -/
theorem main : ∀ (n : ℕ) (H : Mat n) (hH : H.IsHermitian), H ≠ 0 → trace H = 0 →
    ∀ G : SU n, ∃ t c : ℝ, 0 < t ∧
      (∑ j, (hH.eigenvalues j - c) / radial t c (hH.eigenvalues j)) = 0 ∧
      (∑ j, (t^2 - (hH.eigenvalues j-c)^2) / radial t c (hH.eigenvalues j)) = 0 ∧
      IsGreatest (Set.range (objective H G))
        ((∑ j, radial t c (hH.eigenvalues j))^2 / (2*t)) := by
  sorry

end OMA.S_mo_259375
