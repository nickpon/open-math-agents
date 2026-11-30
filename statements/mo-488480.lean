import Mathlib

/-!
# Integral similarity of p-adic matrices
Source: https://mathoverflow.net/questions/488480 .

The tower of finite similarity classes is a complete invariant. For a
given pair there is also a finite test once the integral linear equations
U*A=B*U have been solved. Reduce a generating family of the solution module
modulo p and look for a linear combination of nonzero determinant.
For a split semisimple spectrum, a single explicitly specified exponent suffices.
-/
namespace OMA.S_mo_488480
open Matrix
abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def similar {n R} [CommRing R] (A B : Sq n R) : Prop :=
  ∃ U V : Sq n R, U*V=1 ∧ V*U=1 ∧ U*A=B*U

def generalTests : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A B : Sq n ℤ_[p]),
    (similar A B ↔ ∀ e : ℕ, similar (A.map (PadicInt.toZModPow e)) (B.map (PadicInt.toZModPow e))) ∧
    ∃ (r : ℕ) (g : Fin r → Sq n ℤ_[p]),
      (∀ U, U*A=B*U ↔ ∃ x : Fin r → ℤ_[p], ∑ i, x i • g i = U) ∧
      (similar A B ↔ ∃ c : Fin r → ZMod p, (∑ i, c i • (g i).map PadicInt.toZMod).det ≠ 0)


variable {p n s : ℕ} [Fact p.Prime]
/-- Rational diagonalization by an eigenbasis; repeated eigenvalues may label multiple columns. -/
def rationalSpectrum {s : ℕ} (X : Sq n (ℤ_[p])) (roots : Fin s → ℤ_[p]) : Prop :=
  ∃ (C J : Sq n ℚ_[p]) (label : Fin n → Fin s), C*J=1 ∧
    X.map (algebraMap (ℤ_[p]) ℚ_[p])*C=C*diagonal (fun j => algebraMap (ℤ_[p]) ℚ_[p] (roots (label j)))

noncomputable def otherRoots (roots : Fin s → ℤ_[p]) (i : Fin s) : List (ℤ_[p]) :=
  ((Finset.univ.erase i).toList).map roots
noncomputable def denominator (roots : Fin s → ℤ_[p]) (i : Fin s) : ℤ_[p] :=
  ((otherRoots roots i).map (fun r => roots i-r)).prod
/-- Maximum valuation of a Lagrange denominator. For the empty set of eigenvalues the maximum is zero. -/
noncomputable def precisionIndex (roots : Fin s → ℤ_[p]) : ℕ :=
  Finset.univ.sup (fun i => (denominator roots i).valuation)

theorem main : generalTests ∧ ∀ (p n s : ℕ) [Fact p.Prime] (roots : Fin s → ℤ_[p]),
    Function.Injective roots → ∀ A B : Sq n ℤ_[p], rationalSpectrum A roots → rationalSpectrum B roots →
    (similar A B ↔ similar (A.map (PadicInt.toZModPow (2*precisionIndex roots+1)))
      (B.map (PadicInt.toZModPow (2*precisionIndex roots+1)))) := by
  sorry
end OMA.S_mo_488480
