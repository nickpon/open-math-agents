import OMAStatements.S_mo_108599

open Finset OMA.S_mo_108599

theorem OMA.solution : type_of% @OMA.S_mo_108599.main := by
  intro N K S _ _
  rw [expectedShared, ← sum_div]
  congr 1
  let r (P : Finset (Fin N → Bool)) (i : Fin N) := ∀ s ∈ P, s i = true
  have count (i : Fin N) : (S.powersetCard 2).bipartiteBelow r i =
      (S.filter fun s => s i = true).powersetCard 2 := by
    ext P
    simp only [bipartiteBelow, mem_filter, mem_powersetCard, subset_iff, r]
    grind
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S.powersetCard 2) (t := univ) r
  simp only [count, card_powersetCard] at e
  exact_mod_cast e
