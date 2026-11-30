import Erdos910FiniteCut
import Mathlib.Topology.CantorBendixson
import Mathlib.Topology.MetricSpace.Perfect

/-! # Cantor–Bendixson ranks of the noncut points in Erdős 910(i) -/

namespace Erdos910ScatteredNoncuts
open Set Topology CantorBendixson Erdos910Cut

/-- A continuous injective self-map preserves every relative derived set of the whole space. -/
theorem map_rank {Z : Type} [TopologicalSpace Z] {f : Z → Z} (hc : Continuous f)
    (hi : Function.Injective f) (a : Ordinal) :
    MapsTo f (iteratedDerivedSet univ a) (iteratedDerivedSet univ a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simp [MapsTo]
  | add_one a ih =>
    rw [iteratedDerivedSet_succ]
    rintro x ⟨hx,hm⟩
    exact ⟨derivedSet_mono _ _ ih.image_subset
      (hc.image_derivedSet hi (mem_image_of_mem f hx)),ih hm⟩
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha]
    intro x hx
    exact mem_iInter.mpr (fun i => ih i.val i.property (mem_iInter.mp hx i))

/-- A point in any nonempty finite rank layer that is an entire derived set
cannot be omitted by a continuous injective self-map. -/
theorem hit_finite_rank {Z : Type} [TopologicalSpace Z] {f : Z → Z} (hc : Continuous f)
    (hi : Function.Injective f) {a : Ordinal} (hf : (iteratedDerivedSet (univ : Set Z) a).Finite)
    {p : Z} (hp : p ∈ iteratedDerivedSet (univ : Set Z) a) : p ∈ range f := by
  let A := iteratedDerivedSet (univ : Set Z) a
  let g (x : A) : A := ⟨f x.val,map_rank hc hi a x.property⟩
  have inj : Function.Injective g := fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  let _ : Finite A := hf.to_subtype
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨p,hp⟩
  exact ⟨x.val,congrArg Subtype.val hx⟩

/-- Omitting a noncut point of maximal finite multiplicity changes the connected space. -/
theorem witness_of_finite_rank {X : Type} [TopologicalSpace X] [T1Space X]
    [ConnectedSpace X] [Infinite X] {a : Ordinal}
    (hf : (iteratedDerivedSet (univ : Set (noncutPoints X)) a).Finite)
    (h : (iteratedDerivedSet (univ : Set (noncutPoints X)) a).Nonempty) :
    ∃ W : Set X, IsConnected W ∧ W.Nontrivial ∧ ¬ Nonempty (W ≃ₜ X) := by
  obtain ⟨p,hp⟩ := h
  let W := ({p.val}ᶜ : Set X)
  have infW : W.Infinite := (finite_singleton p.val).infinite_compl
  refine ⟨W,⟨infW.nonempty,p.property⟩,infW.nontrivial,?_⟩
  rintro ⟨e⟩
  let f (q : noncutPoints X) : noncutPoints X :=
    ⟨(e.symm q.val).val,noncut_lift _ (noncut_image e.symm q.property)⟩
  have hc : Continuous f := (continuous_subtype_val.comp
    (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (e.symm.injective (Subtype.ext (congrArg (fun t : noncutPoints X => t.val) h)))
  obtain ⟨q,hq⟩ := hit_finite_rank hc hi hf hp
  exact (e.symm q.val).property (congrArg Subtype.val hq)

/-- A countable nonempty compact metric space has a nonempty finite transfinite derivative. -/
theorem finite_rank_of_countable_compact (Z : Type) [MetricSpace Z] [CompactSpace Z]
    [Countable Z] [Nonempty Z] :
    ∃ a : Ordinal, (iteratedDerivedSet (univ : Set Z) a).Finite ∧
      (iteratedDerivedSet (univ : Set Z) a).Nonempty := by
  classical
  let D := iteratedDerivedSet (univ : Set Z)
  have cl (a : Ordinal) : IsClosed (D a) := isClosed_iteratedDerivedSet isClosed_univ a
  by_contra hn
  have live (a : Ordinal) : (D a).Nonempty := by
    induction a using Ordinal.limitRecOn with
    | zero => simp [D]
    | add_one a ha =>
      have hi : (D a).Infinite := fun hf => hn ⟨a,hf,ha⟩
      obtain ⟨p,hp,hq⟩ := hi.exists_accPt_of_subset_isCompact (cl a).isCompact Subset.rfl
      exact ⟨p,by simpa [D,iteratedDerivedSet_succ,relDerivedSet_apply] using And.intro hq hp⟩
    | limit a ha ih =>
      let I := Set.Iio a
      have nI : Nonempty I := ⟨⟨0,ha.bot_lt⟩⟩
      have dir : Directed (· ⊇ ·) (fun i : I => D i.val) := by
        intro i j
        rcases le_total i.val j.val with h|h
        · exact ⟨j,iteratedDerivedSet_antitone univ h,Subset.rfl⟩
        · exact ⟨i,Subset.rfl,iteratedDerivedSet_antitone univ h⟩
      change (iteratedDerivedSet univ a).Nonempty
      rw [iteratedDerivedSet_limit ha]
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ dir
        (fun i => ih i.val i.property) (fun i => (cl i.val).isCompact) (fun i => cl i.val)
  obtain ⟨a,ha⟩ := iteratedDerivedSet_mem_fixedPoints (univ : Set Z)
  have hK := perfect_perfectKernel (isClosed_univ : IsClosed (univ : Set Z))
  rw [perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha] at hK
  obtain ⟨f,_,_,hi⟩ := hK.exists_nat_bool_injection (live a)
  have incl := Cardinal.mk_le_of_injective hi
  have small : Cardinal.mk Z ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have huge : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    simpa [Cardinal.mk_arrow] using Cardinal.cantor Cardinal.aleph0
  exact huge.not_ge (incl.trans small)

/-- The Euclidean form, including every countable compact noncut locus. -/
theorem euclidean {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) (hk : IsCompact (noncutPoints X))
    (count : (noncutPoints X).Countable) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  rcases (noncutPoints X).eq_empty_or_nonempty with he | ne
  · exact witness_of_finite_noncut Subset.rfl hc hnt (he ▸ finite_empty)
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  have hi : X.Infinite := by
    intro h
    exact hnt.not_subsingleton (h.countable.isTotallyDisconnected X Subset.rfl hc.2)
  let _ : Infinite X := hi.to_subtype
  let _ : CompactSpace (noncutPoints X) := isCompact_iff_compactSpace.mp hk
  let _ : Countable (noncutPoints X) := count.to_subtype
  let _ : Nonempty (noncutPoints X) := ne.to_subtype
  obtain ⟨a,hf,ha⟩ := finite_rank_of_countable_compact (noncutPoints X)
  obtain ⟨W,hW,hN,hD⟩ := witness_of_finite_rank hf ha
  refine ⟨Subtype.val '' W,by rintro _ ⟨x,_,rfl⟩; exact x.property,
    hW.image _ continuous_subtype_val.continuousOn,hN.image Subtype.val_injective,?_⟩
  rintro ⟨e⟩
  exact hD ⟨(IsEmbedding.subtypeVal.homeomorphImage W).trans e⟩

end Erdos910ScatteredNoncuts
