import Erdos910Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A Borel obstruction to a counterexample to Erdős 910(i). -/

namespace Erdos910BorelRemainder
open Set Cardinal
open scoped Cardinal

/-- For a Borel ambient set, uncountably many omitted relative limit points suffice. -/
theorem witness {n : ℕ} {X A : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) (ha : A ⊆ X) (hc : IsConnected A) (hn : A.Nontrivial)
    (hr : ¬ ((X ∩ closure A) \ A).Countable) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_cases he : Nonempty (A ≃ₜ X)
  · obtain ⟨e⟩ := he
    let _ : StandardBorelSpace X := hX.standardBorel
    let g : X → EuclideanSpace ℝ (Fin n) := fun x => (e.symm x).val
    have hg : Measurable g := (continuous_subtype_val.comp e.symm.continuous).measurable
    have hA : MeasurableSet A := by
      have h := (hg.measurableEmbedding (Subtype.val_injective.comp e.symm.injective)).measurableSet_range
      have eq : range g = A := by
        ext a
        exact ⟨fun ⟨x,hx⟩ => hx ▸ (e.symm x).property, fun h => ⟨e ⟨a,h⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩⟩
      rwa [eq] at h
    let B := (X ∩ closure A) \ A
    let _ : StandardBorelSpace B := ((hX.inter isClosed_closure.measurableSet).diff hA).standardBorel
    have hunc : ¬ Countable B := fun h => hr h
    have card : #B = 𝔠 := Cardinal.mk_congr (PolishSpace.measurableEquivOfNotCountable
      (α := B) (β := ℝ) hunc (not_countable (α := ℝ))).toEquiv |>.trans mk_real
    exact Erdos910Partial.witness_of_many_extensions hc hn ha (fun _ h => h.1.1)
      (Set.disjoint_left.mpr fun _ ha' hb => hb.2 ha') (fun _ h => h.1.2)
      (card ▸ cantor 𝔠 : 𝔠 < 2 ^ #B)
  · exact ⟨A,ha,hc,hn,he⟩

end Erdos910BorelRemainder
