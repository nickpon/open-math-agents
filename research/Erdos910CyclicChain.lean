import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! # Unavoidable points of a pair in a locally connected space

The set of points lying in every connected set containing two given points is
compact, with no local compactness or completeness assumption. In a locally
connected Hausdorff space this is the classical separator chain with endpoints
of Whyburn and Lehman.
-/

namespace Erdos910CyclicChain

open Set Topology Filter

variable {X : Type*} [TopologicalSpace X]

def unavoidable (a b : X) : Set X :=
  {z | ∀ C : Set X, IsPreconnected C → a ∈ C → b ∈ C → z ∈ C}

/-- A local property stable under finite overlapping connected unions can be
realized on a connected set joining a given pair. -/
theorem join_in_good_set {S : Set X} (hS : IsPreconnected S)
    (P : Set X → Prop)
    (hlocal : ∀ x ∈ S, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ P V)
    (hunion : ∀ V W : Set X, (V ∩ W).Nonempty → P V → P W → P (V ∪ W))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ C : Set X, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ P C := by
  let R (x y : X) := ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ y ∈ C ∧ P C
  apply hS.induction₂ R _ _ _ ha hb
  · intro x hx
    obtain ⟨V, hV, hc, hP⟩ := hlocal x hx
    filter_upwards [nhdsWithin_le_nhds hV] with y hy
    exact ⟨V, hc, mem_of_mem_nhds hV, hy, hP⟩
  · rintro x y z _ _ _ ⟨V, hv, hx, hy, hPV⟩ ⟨W, hw, hy', hz, hPW⟩
    exact ⟨V ∪ W, hv.union y hy hy' hw, Or.inl hx, Or.inr hz,
      hunion V W ⟨y, hy, hy'⟩ hPV hPW⟩
  · rintro x y _ _ ⟨V, hv, hx, hy, hp⟩
    exact ⟨V, hv, hy, hx, hp⟩

variable [LocallyConnectedSpace X] [T3Space X]

theorem isClosed_unavoidable (a b : X) : IsClosed (unavoidable a b) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ ∀ C : Set X, IsPreconnected C → a ∈ C → b ∈ C → z ∈ C at hz
  push Not at hz
  obtain ⟨S, hS, ha, hb, hz⟩ := hz
  have localGood (x : X) (hx : x ∈ S) :
      ∃ V ∈ 𝓝 x, IsPreconnected V ∧ z ∉ closure V := by
    have hne : x ≠ z := fun h => hz (h ▸ hx)
    obtain ⟨U, hUx, ho, hzU⟩ := exists_mem_nhds_isClosed_subset
      (isOpen_compl_singleton.mem_nhds hne)
    obtain ⟨V, hvU, hv, hxv, hcv⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace X) x U hUx
    exact ⟨V, hv.mem_nhds hxv, hcv.2, fun h =>
      hzU (ho.closure_subset_iff.mpr hvU h) rfl⟩
  obtain ⟨C, hc, hac, hbc, hzc⟩ := join_in_good_set hS
    (fun V => z ∉ closure V) localGood
    (fun V W _ hV hW => by simpa [closure_union] using not_or.mpr ⟨hV, hW⟩) ha hb
  apply mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hzc)
  intro x hx h
  exact hx (subset_closure (h C hc hac hbc))

theorem isCompact_unavoidable [PreconnectedSpace X] (a b : X) :
    IsCompact (unavoidable a b) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  let K := unavoidable a b
  let P (V : Set X) := ∃ F : Finset ι, K ∩ V ⊆ ⋃ i ∈ F, U i
  have localGood (x : X) (_ : x ∈ (univ : Set X)) :
      ∃ V ∈ 𝓝 x, IsPreconnected V ∧ P V := by
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨V, hVU, ho, hxV, hV⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace X) x (U i) ((hU i).mem_nhds hi)
      refine ⟨V, ho.mem_nhds hxV, hV.2, {i}, ?_⟩
      simpa using (inter_subset_right.trans hVU : K ∩ V ⊆ U i)
    · obtain ⟨V, hVK, ho, hxV, hV⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace X) x Kᶜ
            ((isClosed_unavoidable a b).isOpen_compl.mem_nhds hx)
      exact ⟨V, ho.mem_nhds hxV, hV.2, ∅, fun y hy => (hVK hy.2 hy.1).elim⟩
  have unionGood (V W : Set X) (_ : (V ∩ W).Nonempty) (hV : P V) (hW : P W) :
      P (V ∪ W) := by
    obtain ⟨F, hF⟩ := hV
    obtain ⟨G, hG⟩ := hW
    refine ⟨F ∪ G, ?_⟩
    rintro y ⟨hy, hm | hm⟩
    · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hF ⟨hy, hm⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hi, hiy⟩
    · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hG ⟨hy, hm⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_right _ hi, hiy⟩
  obtain ⟨C, hc, ha, hb, F, hF⟩ := join_in_good_set isPreconnected_univ P localGood
    unionGood (a := a) (b := b) (mem_univ a) (mem_univ b)
  exact ⟨F, fun x hx => hF ⟨hx, hx C hc ha hb⟩⟩

end Erdos910CyclicChain
