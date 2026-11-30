import Mathlib.Data.Finset.Card
import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Filter

namespace DivisorSperner

/-- A rank-selected chain decomposition certifies every antichain bound at once. -/
theorem bound_of_chain_labels {α : Type*} [PartialOrder α] (P : Finset α)
    (rank : α → ℕ) (peak : ℕ) (label : α → α)
    (into_peak : ∀ x ∈ P, label x ∈ P ∧ rank (label x) = peak)
    (comparable : ∀ x ∈ P, ∀ y ∈ P, label x = label y → x ≤ y ∨ y ≤ x)
    (A : Finset α) (hAP : A ⊆ P) (hA : IsAntichain (· ≤ ·) (A : Set α)) :
    A.card ≤ (P.filter (fun x => rank x = peak)).card := by
  refine Finset.card_le_card_of_injOn label (fun x hx => Finset.mem_filter.mpr (into_peak x (hAP hx))) ?_
  intro x hx y hy he
  by_contra hne
  rcases comparable x (hAP hx) y (hAP hy) he with h | h
  · exact hA hx hy hne h
  · exact hA hy hx (Ne.symm hne) h

end DivisorSperner
