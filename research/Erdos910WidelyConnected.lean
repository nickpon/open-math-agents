import Erdos910Partial

/-! # What an Erdős 910(i) counterexample would imply in a widely connected space

If every nontrivial connected subset is dense, a counterexample must have the
strict small-complement property already in ZFC. Under CH, it therefore satisfies
the countable-complement assertion proved for Rudin's particular example.
-/

namespace Erdos910WidelyConnected
open Set Cardinal
open scoped Cardinal

/-- The power set of the relative remainder of each nondegenerate connected
subset in a counterexample has cardinality at most the continuum. -/
theorem power_remainder_le {n : ℕ} {X A : Set (EuclideanSpace ℝ (Fin n))}
    (hAX : A ⊆ X) (ha : IsConnected A) (hna : A.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    2 ^ #↥((X ∩ closure A) \ A) ≤ 𝔠 := by
  by_contra! large
  let B := (X ∩ closure A) \ A
  have hd : Disjoint A B := disjoint_left.mpr (fun _ hA hB => hB.2 hA)
  obtain ⟨Y, hY, hy, hn, hno⟩ := Erdos910Partial.witness_of_many_extensions
    ha hna hAX (fun _ hB => hB.1.1) hd (fun _ hB => hB.1.2) large
  exact hno (copies Y hY hy hn)

/-- In a widely connected counterexample, each nondegenerate connected subset
omits fewer than continuum many points. -/
theorem small_complement {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (widely : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → X ⊆ closure Y)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAX : A ⊆ X)
    (ha : IsConnected A) (hna : A.Nontrivial) :
    #↥(X \ A) < 𝔠 := by
  have bound := power_remainder_le hAX ha hna copies
  rw [inter_eq_left.mpr (widely A hAX ha hna)] at bound
  exact (cantor _).trans_le bound

/-- Under CH, any widely connected counterexample would itself have Rudin's
countable-complement property. -/
theorem countable_complement_under_CH (CH : ℵ₁ = (𝔠 : Cardinal.{0})) {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (widely : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → X ⊆ closure Y)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAX : A ⊆ X)
    (ha : IsConnected A) (hna : A.Nontrivial) : (X \ A).Countable := by
  apply le_aleph0_iff_set_countable.mp
  apply lt_aleph_one_iff.mp
  rw [CH]
  exact small_complement widely copies hAX ha hna

end Erdos910WidelyConnected
