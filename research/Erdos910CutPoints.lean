import Erdos910SmallSeparator
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Finite cut-point sets in Erdős 910(i)

A nondegenerate connected Euclidean space with finitely many cut points and an
uncountable compact subspace contains a nondegenerate connected subset of a
different homeomorphism type. The proof refines a putative countable compact
separator to nested closed separators avoiding each of its points. A separate
selection within the uncountable compact set provides continuum many points
whose deletion preserves connectedness.
-/

namespace Erdos910CutPoints

open Set TopologicalSpace

/-- In a dense complement, a separation lifts to one obtained by removing a
closed subset of the deleted points. -/
theorem closed_separator_subset {X : Type} [TopologicalSpace X] {D : Set X}
    (hd : Dense Dᶜ) (h : ¬ IsPreconnected Dᶜ) :
    ∃ S ⊆ D, IsClosed S ∧ ¬ IsPreconnected Sᶜ := by
  classical
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨U, V, hu, hv, hc, hU, hV, he⟩ := h
  have hdj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hxy, hyd⟩ := hd.inter_open_nonempty (U ∩ V) (hu.inter hv) ⟨x,hx,hy⟩
    exact (Set.not_nonempty_iff_eq_empty.mpr he) ⟨y,hyd,hxy⟩
  refine ⟨(U ∪ V)ᶜ, ?_, (hu.union hv).isClosed_compl, ?_⟩
  · intro x hx
    by_contra hxD
    exact hx (hc hxD)
  · rw [compl_compl]
    intro hp
    obtain ⟨a, -, ha⟩ := hU
    obtain ⟨b, -, hb⟩ := hV
    obtain ⟨z, -, hz, hy⟩ := hp U V hu hv Subset.rfl ⟨a, Or.inl ha, ha⟩ ⟨b, Or.inr hb, hb⟩
    exact Set.disjoint_left.mp hdj hz hy

/-- A family of nonempty relatively closed sets admitting arbitrary single-point
avoidance by refinement cannot contain a countable compact member. -/
theorem not_countable_compact_member {X : Type} [TopologicalSpace X] [T2Space X]
    (J : Set X → Prop) (nonempty : ∀ S, J S → S.Nonempty)
    (refineJ : ∀ S, J S → ∀ x, ∃ T ⊆ S \ {x}, IsClosed T ∧ J T)
    {S : Set X} (hc : IsCompact S) (hn : S.Countable) : ¬ J S := by
  classical
  intro hS
  obtain ⟨f, heq⟩ := hn.exists_eq_range (nonempty S hS)
  let C := {T : Set X // IsClosed T ∧ J T}
  let next (i : ℕ) (T : C) : C :=
    ⟨(refineJ T.1 T.2.2 (f i)).choose, (refineJ T.1 T.2.2 (f i)).choose_spec.2⟩
  let g : ℕ → C := fun i => Nat.rec ⟨S,hc.isClosed,hS⟩ next i
  have hsub (i : ℕ) : (g (i+1)).1 ⊆ (g i).1 \ {f i} :=
    (refineJ (g i).1 (g i).2.2 (f i)).choose_spec.1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (g i).1) (fun i => (hsub i).trans sdiff_subset)
    (fun i => nonempty _ (g i).2.2) hc (fun i => (g i).2.1)
  have hx0 : x ∈ S := mem_iInter.mp hx 0
  obtain ⟨i, hi⟩ := heq ▸ hx0
  exact (hsub i (mem_iInter.mp hx (i+1))).2 hi.symm

/-- If all point deletions within K preserve preconnected complements of
subsets of K, then K contains no countable compact separator. -/
theorem countable_compact_deletion {X : Type} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {K S : Set X} (hk : Dense Kᶜ) (hSK : S ⊆ K) (hc : IsCompact S) (hn : S.Countable)
    (stable : ∀ D ⊆ K, ∀ x ∈ K, IsPreconnected Dᶜ → IsPreconnected (insert x D)ᶜ) :
    IsPreconnected Sᶜ := by
  classical
  let J (D : Set X) := D ⊆ K ∧ ¬ IsPreconnected Dᶜ
  have hne (D : Set X) (hD : J D) : D.Nonempty := by
    by_contra! hem
    exact hD.2 (by simpa [hem] using (isPreconnected_univ : IsPreconnected (univ : Set X)))
  have refn (D : Set X) (hD : J D) (x : X) : ∃ T ⊆ D \ {x}, IsClosed T ∧ J T := by
    have hbad : ¬ IsPreconnected (D \ {x})ᶜ := by
      intro hg
      by_cases hx : x ∈ D
      · apply hD.2
        simpa [insert_sdiff_singleton, hx] using stable (D \ {x}) (sdiff_subset.trans hD.1) x (hD.1 hx) hg
      · apply hD.2
        simpa [sdiff_singleton_eq_self hx] using hg
    have hdk : D \ {x} ⊆ K := sdiff_subset.trans hD.1
    obtain ⟨T, ht, htclosed, htbad⟩ := closed_separator_subset (hk.mono (compl_subset_compl.mpr hdk)) hbad
    exact ⟨T,ht,htclosed,ht.trans hdk,htbad⟩
  by_contra h
  exact not_countable_compact_member J hne refn hc hn ⟨hSK,h⟩


/-- The cut points of a subspace, expressed in its ambient space. -/
def cutPoints {X : Type} [TopologicalSpace X] (A : Set X) : Set X :=
  {x | x ∈ A ∧ ¬ IsPreconnected (A \ {x})}

/-- Embeddings preserve the cut points of a subspace. -/
theorem cutPoints_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) (A : Set X) :
    cutPoints (f '' A) = f '' cutPoints A := by
  have hdel (x : X) : f '' (A \ {x}) = f '' A \ {f x} := by
    rw [image_sdiff hf.injective, image_singleton]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩, hc⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [← hdel, hf.isInducing.isPreconnected_image] at hc
    exact hc
  · rintro ⟨x,⟨hx,hc⟩,rfl⟩
    refine ⟨mem_image_of_mem f hx, ?_⟩
    rwa [← hdel, hf.isInducing.isPreconnected_image]

/-- Every old cut point contained in a dense subspace remains a cut point. -/
theorem cutPoints_univ_subset {X : Type} [TopologicalSpace X] [T1Space X]
    {A : Set X} (ha : Dense A) (hkeep : cutPoints (univ : Set X) ⊆ A) :
    cutPoints (univ : Set X) ⊆ cutPoints A := by
  intro x hx
  refine ⟨hkeep hx, ?_⟩
  intro h
  apply hx.2
  apply h.subset_closure (sdiff_subset_sdiff_left (subset_univ A))
  simpa [sdiff_eq, inter_comm] using ha.open_subset_closure_inter (isClosed_singleton (X := X) (x := x)).isOpen_compl

/-- If a connected dense complement is a copy of the original space and
preserves every original cut point, finiteness prevents new cut points. -/
theorem cutPoints_eq_of_copy {X : Type} [TopologicalSpace X] [T1Space X]
    {A : Set X} (ha : Dense A) (hkeep : cutPoints (univ : Set X) ⊆ A)
    (hf : (cutPoints (univ : Set X)).Finite) (e : X ≃ₜ A) :
    cutPoints (univ : Set X) = cutPoints A := by
  let f : X → X := fun x => (e x).val
  have he : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : f '' univ = A := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x,hx⟩
      exact ⟨y,mem_univ _,congrArg Subtype.val hy⟩
  have himage := cutPoints_image he (univ : Set X)
  rw [hr] at himage
  refine eq_of_subset_of_ncard_le (cutPoints_univ_subset ha hkeep) ?_ ?_
  · rw [himage, ncard_image_of_injective _ he.injective]
  · rw [himage]
    exact hf.image f

/-- A finite cut-point set and the homeomorphism hypothesis of the problem
supply single-point deletion stability away from the cut points. -/
theorem deletion_stable_of_finite_cutPoints {X : Type} [TopologicalSpace X] [T1Space X]
    {K : Set X} (hk : Dense Kᶜ) (hd : Disjoint (cutPoints (univ : Set X)) K)
    (hf : (cutPoints (univ : Set X)).Finite)
    (copies : ∀ D ⊆ K, IsPreconnected Dᶜ → Nonempty (X ≃ₜ ↥(Dᶜ))) :
    ∀ D ⊆ K, ∀ x ∈ K, IsPreconnected Dᶜ → IsPreconnected (insert x D)ᶜ := by
  intro D hDK x hx hpre
  have keep : cutPoints (univ : Set X) ⊆ Dᶜ := fun y hy hyd => Set.disjoint_left.mp hd hy (hDK hyd)
  have heq := cutPoints_eq_of_copy (hk.mono (compl_subset_compl.mpr hDK)) keep hf (copies D hDK hpre).some
  by_cases hxD : x ∈ D
  · simpa [insert_eq_of_mem hxD] using hpre
  · by_contra hn
    have hset : Dᶜ \ {x} = (insert x D)ᶜ := by ext; simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_insert_iff]; tauto
    have hnew : x ∈ cutPoints Dᶜ := ⟨hxD, hset.symm ▸ hn⟩
    exact Set.disjoint_left.mp hd (heq.symm ▸ hnew) hx


open Cardinal
open scoped Cardinal

/-- In a Polish space an uncountable closed set has cardinality at least the continuum. -/
theorem continuum_le_closed {X : Type} [TopologicalSpace X] [PolishSpace X]
    {S : Set X} (hs : IsClosed S) (hn : ¬ S.Countable) : 𝔠 ≤ #S := by
  obtain ⟨f, hS, -, hi⟩ := hs.exists_nat_bool_injection_of_not_countable hn
  let g (a : ℕ → Bool) : S := ⟨f a, hS (mem_range_self a)⟩
  have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  simpa using mk_le_of_injective hg

/-- A compact uncountable subspace contains a set of size continuum avoiding
all prescribed countably many points and all uncountable closed subsets. -/
theorem thin_large_subset {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {K E : Set X} (hk : IsCompact K) (hn : ¬ K.Countable) (he : E.Countable) :
    ∃ D ⊆ K, Disjoint D E ∧ 𝔠 ≤ #D ∧ ∀ T ⊆ D, IsClosed T → T.Countable := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let I := {s : Set K // IsClosed s ∧ ¬s.Countable}
  let code (s : I) : Opens K := ⟨s.valᶜ,s.property.1.isOpen_compl⟩
  have hi : #I ≤ 𝔠 := by
    apply le_trans (mk_le_of_injective (f := code) ?_) Erdos910SmallSeparator.mk_opens_le
    intro s t h
    exact Subtype.ext (compl_injective (congrArg (fun U : Opens K => (U : Set K)) h))
  have hsum : #(ℝ ⊕ I) ≤ 𝔠 := by
    simp only [mk_sum, lift_id, mk_real]
    exact (add_le_add_right hi _).trans_eq continuum_add_self
  let F (i : ℝ ⊕ I) : Set K := Sum.elim (fun _ => univ) Subtype.val i
  have hF (i : ℝ ⊕ I) : 𝔠 ≤ #(F i) := by
    cases i with
    | inl r =>
      apply continuum_le_closed isClosed_univ
      intro h
      apply hn
      simpa using h.image (Subtype.val : K → X)
    | inr s => exact continuum_le_closed s.property.1 s.property.2
  obtain ⟨f, hfi, hfm⟩ := Erdos910SmallSeparator.distinct_representatives F (fun i => hsum.trans (hF i))
  let g (r : ℝ) : X := (f (.inl r)).val
  have hgi : Function.Injective g := fun _ _ h => Sum.inl.inj (hfi (Subtype.ext h))
  let D := range g \ E
  have hDK : D ⊆ K := by
    rintro x ⟨⟨r,rfl⟩,-⟩
    exact (f (.inl r)).property
  refine ⟨D,hDK,Set.disjoint_left.mpr (fun x hx hxE => hx.2 hxE), ?_, ?_⟩
  · have hlarge : 𝔠 ≤ #(range g) := by rw [Cardinal.mk_range_eq g hgi, mk_real]
    by_contra! hlt
    exact (add_lt_of_lt aleph0_le_continuum hlt
      (he.le_aleph0.trans_lt aleph0_lt_continuum)).not_ge (hlarge.trans (le_mk_sdiff_add_mk _ _))
  · intro T hTD hclosed
    by_contra hcount
    let P := (Subtype.val : K → X) ⁻¹' T
    have hP : ¬ P.Countable := by
      intro h
      apply hcount
      have heq : Subtype.val '' P = T := image_preimage_eq_of_subset (by simpa using hTD.trans hDK)
      rw [← heq]
      exact h.image _
    let idx : I := ⟨P,hclosed.preimage continuous_subtype_val,hP⟩
    have hT : (f (.inr idx)).val ∈ T := hfm (.inr idx)
    obtain ⟨r, hr⟩ := (hTD hT).1
    have him : (Sum.inl r : ℝ ⊕ I) = .inr idx := hfi (Subtype.ext hr)
    contradiction


/-- Every connected nondegenerate Euclidean subspace with finitely many cut
points and an uncountable compact subspace satisfies Erdős 910(i). -/
theorem witness_of_finite_cutPoints_of_uncountable_compact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hc : IsConnected X) (hn : X.Nontrivial)
    (hf : (cutPoints (univ : Set X)).Finite) {K : Set X} (hk : IsCompact K)
    (hunc : ¬ K.Countable) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! copies
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial X := hn.coe_sort
  obtain ⟨E,hE,dE⟩ := exists_countable_dense X
  obtain ⟨D,hDK,hdis,hsize,hthin⟩ := thin_large_subset hk hunc (hE.union hf.countable)
  have hdense : Dense Dᶜ := dE.mono fun x hx hxD =>
    Set.disjoint_left.mp hdis hxD (Or.inl hx)
  have hcuts : Disjoint (cutPoints (univ : Set X)) D :=
    Set.disjoint_left.mpr fun x hx hxD => Set.disjoint_left.mp hdis hxD (Or.inr hx)
  have below (A : Set X) : Subtype.val '' A ⊆ X := by
    rintro x ⟨y,-,rfl⟩
    exact y.property
  have local_copies (S : Set X) (hs : S ⊆ D) (hp : IsPreconnected Sᶜ) :
      Nonempty (X ≃ₜ ↥(Sᶜ)) := by
    have hds := hdense.mono (compl_subset_compl.mpr hs)
    have hcs : IsConnected Sᶜ := ⟨hds.nonempty,hp⟩
    have hnS := Erdos910SmallSeparator.dense_nontrivial hds
    obtain ⟨e⟩ := copies (Subtype.val '' Sᶜ) (below _) (hcs.image _ continuous_subtype_val.continuousOn)
      (hnS.image Subtype.val_injective)
    exact ⟨e.symm.trans (Topology.IsEmbedding.subtypeVal.homeomorphImage Sᶜ).symm⟩
  have stable := deletion_stable_of_finite_cutPoints hdense hcuts hf local_copies
  have hpre : IsPreconnected Dᶜ := by
    by_contra hd
    obtain ⟨S,hSD,hSC,hs⟩ := closed_separator_subset hdense hd
    exact hs (countable_compact_deletion hdense hSD (hk.of_isClosed_subset hSC (hSD.trans hDK))
      (hthin S hSD hSC) stable)
  have hconn : IsConnected Dᶜ := ⟨hdense.nonempty,hpre⟩
  have hcl : Subtype.val '' D ⊆ closure (Subtype.val '' Dᶜ) := by
    rintro _ ⟨x,-,rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨x,hdense x,rfl⟩
  have hcard : 𝔠 < 2 ^ #(Subtype.val '' D) := by
    rw [mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn]
    exact hsize.trans_lt (cantor _)
  obtain ⟨Y, hYX, hY, hnY, hdiff⟩ := Erdos910Partial.witness_of_many_extensions
    (hconn.image _ continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial hdense).image Subtype.val_injective)
    (below _) (below _) (disjoint_image_of_injective Subtype.val_injective disjoint_compl_left) hcl hcard
  exact hdiff (copies Y hYX hY hnY)

end Erdos910CutPoints
