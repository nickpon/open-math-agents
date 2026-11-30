import Mathlib

/-! In a locally connected metric space of small inductive dimension greater than one,
some connected open set has a frontier of cardinality at least the continuum. Every subset
of this frontier may be adjoined independently while preserving connectedness. -/

namespace Erdos910LocallyConnected

open Set Cardinal TopologicalSpace Metric
open scoped Cardinal Topology

/-- Below the continuum, every point has a basis of balls with empty sphere. -/
theorem dimension_zero_of_small (E : Type) [MetricSpace E] (h : #E < 𝔠) :
    HasSmallInductiveDimensionLE E 0 := by
  apply hasSmallInductiveDimensionLT_one_iff.mpr
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x U hx ho
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp ho x hx
  have miss : ¬ Ioo 0 r ⊆ range (fun y : E => dist y x) := by
    intro hall
    exact h.not_ge (by simpa [mk_Ioo_real hr] using (mk_le_mk_of_subset hall).trans mk_range_le)
  obtain ⟨s, hs, hmiss⟩ := Set.not_subset.mp miss
  have heq : ball x s = closedBall x s := by
    refine Subset.antisymm ball_subset_closedBall ?_
    intro y hy
    exact (mem_closedBall.mp hy).lt_of_ne fun eq => hmiss ⟨y, eq⟩
  exact ⟨ball x s, ⟨heq ▸ isClosed_closedBall, isOpen_ball⟩,
    mem_ball_self hs.1, (ball_subset_ball hs.2.le).trans hU⟩

theorem large_frontier (E : Type) [MetricSpace E] [LocallyConnectedSpace E]
    (hd : 1 < smallInductiveDimension E) :
    ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ 𝔠 ≤ #(frontier U) := by
  by_contra! h
  apply hd.not_ge
  apply (smallInductiveDimension_le_iff (n := 1)).mpr
  apply HasSmallInductiveDimensionLT.succ 1 {U : Set E | IsOpen U ∧ IsConnected U}
  · apply isTopologicalBasis_of_isOpen_of_nhds fun _ h => h.1
    intro x U hx ho
    obtain ⟨V, hV, hVo, hxV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (inferInstance :
        LocallyConnectedSpace E) x U (ho.mem_nhds hx)
    exact ⟨V, ⟨hVo, hVc⟩, hxV, hV⟩
  · intro U hU
    exact dimension_zero_of_small _ (h U hU.1 hU.2)

/-- The lower bound is the power set of the continuum. -/
theorem many_connected_subsets (E : Type) [MetricSpace E] [LocallyConnectedSpace E]
    (hd : 1 < smallInductiveDimension E) :
    2 ^ 𝔠 ≤ #{Y : Set E // IsConnected Y ∧ Y.Nontrivial} := by
  obtain ⟨U, ho, hc, hsize⟩ := large_frontier E hd
  have hn : U.Nontrivial := by
    by_contra h
    have hf := (show IsClopen U from ⟨(not_nontrivial_iff.mp h).isClosed, ho⟩).frontier_eq
    simp [hf, continuum_ne_zero] at hsize
  let A (s : Set (frontier U)) := U ∪ Subtype.val '' s
  have key (s : Set (frontier U)) (x : frontier U) : x.val ∈ A s ↔ x ∈ s := by
    have hnot : x.val ∉ U := by simpa [ho.interior_eq] using x.property.2
    simp [A, hnot]
  let F (s : Set (frontier U)) : {Y : Set E // IsConnected Y ∧ Y.Nontrivial} :=
    ⟨A s, hc.subset_closure subset_union_left (union_subset subset_closure
      (image_subset_iff.mpr fun x _ => frontier_subset_closure x.property)),
      hn.mono subset_union_left⟩
  have hinj : Function.Injective F := by
    intro s t h
    have he : A s = A t := congrArg Subtype.val h
    ext x
    rw [← key s x, he, key t x]
  calc 2 ^ 𝔠 ≤ 2 ^ #(frontier U) := power_le_power_left (by norm_num) hsize
       _ = #(Set (frontier U)) := mk_set.symm
       _ ≤ _ := mk_le_of_injective hinj

/-- The ambient-subset formulation used by Erdős 910(ii). -/
theorem euclidean_case {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    [LocallyConnectedSpace X] (hd : 1 < smallInductiveDimension X) :
    2 ^ 𝔠 ≤ #{Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} := by
  let F (s : {Y : Set X // IsConnected Y ∧ Y.Nontrivial}) :
      {Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    ⟨Subtype.val '' s.val, image_subset_iff.mpr (fun x _ => x.property),
      s.property.1.image _ continuous_subtype_val.continuousOn,
      s.property.2.image Subtype.val_injective⟩
  exact (many_connected_subsets X hd).trans (mk_le_of_injective (f := F)
    fun _ _ h => Subtype.ext (Set.image_injective.mpr Subtype.val_injective (congrArg Subtype.val h)))

end Erdos910LocallyConnected
