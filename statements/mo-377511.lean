import Mathlib

/-!
# The first tensor power containing a trivial constituent

Source: https://mathoverflow.net/questions/377511
-/

namespace OMA.S_mo_377511

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Coordinates of a tensor in V^{⊗r}, regarded as a multilinear form on r
copies of the dual space. A covector is represented by a row vector. -/
abbrev Tensor (d r : ℕ) := MultilinearMap ℂ (fun _ : Fin r => Fin d → ℂ) ℂ

/-- A nonzero tensor fixed by all of the indicated matrices. -/
def hasSinglet {d : ℕ} (H : Set (Mat d)) (r : ℕ) : Prop :=
  ∃ T : Tensor d r, T ≠ 0 ∧ ∀ A ∈ H, ∀ x, T (fun i => Matrix.vecMul (x i) A) = T x

/-- Test a single matrix on tuples of coordinate covectors. These are linear
equations in the coefficients of the unknown tensor. -/
def basisTest {d r : ℕ} (A : Mat d) (T : Tensor d r) : Prop :=
  ∀ j : Fin r → Fin d,
    T (fun i => Matrix.vecMul (Pi.single (j i) 1) A) = T (fun i => Pi.single (j i) 1)

/-- For determinant-one representations it suffices to test powers from one
through the dimension, and each test uses finitely many linear equations.
For the defining special-unitary representation the bound is exact. -/
theorem main :
    (∀ (d : ℕ) (hd : 0 < d) (H : Set (Mat d)) (_ : ∀ A ∈ H, A.det = 1),
      IsLeast {r : ℕ | 0 < r ∧ hasSinglet H r}
        (sInf {r : ℕ | 0 < r ∧ hasSinglet H r}) ∧
      sInf {r : ℕ | 0 < r ∧ hasSinglet H r} ≤ d ∧
      ∀ r : ℕ, ∃ S : Finset (Mat d), ↑S ⊆ H ∧
        (hasSinglet H r ↔ ∃ T : Tensor d r, T ≠ 0 ∧ ∀ A ∈ S, basisTest A T)) ∧
    (∀ (d r : ℕ) (S : Finset (Mat d)),
      hasSinglet {A : Mat d | A ∈ Submonoid.closure (↑S : Set (Mat d))} r ↔
        ∃ T : Tensor d r, T ≠ 0 ∧ ∀ A ∈ S, basisTest A T) ∧
    (∀ (G : Type) [Group G] [Group.IsPerfect G] (d : ℕ) (ρ : G →* Mat d) (g : G),
      (ρ g).det = 1) ∧
    ∀ (d : ℕ), 0 < d →
      IsLeast {r : ℕ | 0 < r ∧ hasSinglet {A : Mat d | A ∈ Matrix.specialUnitaryGroup (Fin d) ℂ} r} d := by
  sorry

end OMA.S_mo_377511
