import Erdos910FiniteCut

/-! # Distinguishing connected spaces by a countable deletion

A homeomorphism preserves whether a countable set of individually removable
points can disconnect the space when removed all at once.
-/

namespace Erdos910DeletionInvariant
open Set Erdos910Cut

theorem different_of_countable_separator {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {D : Set A} (hc : D.Countable) (hD : D ⊆ noncutPoints A) (hs : ¬ IsPreconnected Dᶜ)
    (robust : ∀ S : Set B, S.Countable → S ⊆ noncutPoints B → IsPreconnected Sᶜ) :
    ¬ Nonempty (A ≃ₜ B) := by
  rintro ⟨e⟩
  have keep := robust (e '' D) (hc.image e) (by
    rintro _ ⟨x,hx,rfl⟩
    exact noncut_image e (hD hx))
  have recover : e.symm '' (e '' D)ᶜ = Dᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ hx
      exact hy ⟨_,hx,e.apply_symm_apply _⟩
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rintro ⟨y, hy, he⟩
      exact hx (e.injective he ▸ hy)
  exact hs (recover ▸ keep.image e.symm e.symm.continuous.continuousOn)

end Erdos910DeletionInvariant
