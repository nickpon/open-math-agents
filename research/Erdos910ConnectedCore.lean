import Erdos910CutPoints

/-! # Deleting a compact countable set from all connected subspaces -/

namespace Erdos910ConnectedCore
open Set Topology TopologicalSpace Cardinal
open scoped Cardinal

variable {T : Type} [MetricSpace T]

/-- All nondegenerate connected subsets of A remain preconnected after removal
of any one point. This holds in the cut-point-free case of a counterexample. -/
def HereditarilyNoCut (A : Set T) : Prop :=
  ∀ C ⊆ A, IsConnected C → C.Nontrivial → ∀ p : T, IsPreconnected (C \ {p})

private theorem dense_compl_countable {Z : Type} [MetricSpace Z] [ConnectedSpace Z] [Nontrivial Z]
    {D : Set Z} (hd : D.Countable) : Dense Dᶜ := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  by_contra h
  have us : U ⊆ D := by
    intro x hx
    by_contra he
    exact h ⟨x,hx,he⟩
  exact aleph0_lt_continuum.not_ge ((Erdos910SmallSeparator.continuum_le_open ⟨U,ho⟩ hn).trans
    ((mk_le_mk_of_subset us).trans hd.le_aleph0))

private theorem dense_sdiff {C H : Set T} (cc : IsConnected C) (cn : C.Nontrivial)
    (hh : H.Countable) : C ⊆ closure (C \ H) := by
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp cc
  let _ : Nontrivial C := cn.coe_sort
  have dense := dense_compl_countable (hh.preimage (f := (Subtype.val : C → T)) Subtype.val_injective)
  have eq : Subtype.val '' ((Subtype.val ⁻¹' H : Set C)ᶜ) = C \ H := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨hc,hh'⟩
      exact ⟨⟨x,hc⟩,hh',rfl⟩
  intro x hx
  rw [← eq]
  exact image_closure_subset_closure_image continuous_subtype_val
    ⟨⟨x,hx⟩, dense _,rfl⟩

/-- Even when H meets C in a noncompact set, deleting H leaves C connected
and dense in its original closure. -/
theorem compact_deletion {A C H : Set T} (hno : HereditarilyNoCut A)
    (ca : C ⊆ A) (ha : H ⊆ A) (cc : IsConnected C) (cn : C.Nontrivial)
    (hc : IsCompact H) (hh : H.Countable) :
    IsConnected (C \ H) ∧ (C \ H).Nontrivial ∧ closure (C \ H) = closure C := by
  let W := C ∪ (H ∩ closure C)
  have cw : C ⊆ W := subset_union_left
  have wa : W ⊆ A := union_subset ca (inter_subset_left.trans ha)
  have conn : IsConnected W := cc.subset_closure cw (union_subset subset_closure inter_subset_right)
  let _ : ConnectedSpace W := isConnected_iff_connectedSpace.mp conn
  let _ : Nontrivial W := (cn.mono cw).coe_sort
  let inc : W → T := Subtype.val
  let K := inc ⁻¹' H
  have imK : inc '' K = H ∩ closure C := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,(union_subset subset_closure inter_subset_right y.property)⟩
    · intro hx
      exact ⟨⟨x,Or.inr hx⟩,hx.1,rfl⟩
  have compactK : IsCompact K := by
    apply (IsEmbedding.subtypeVal.isCompact_iff).mpr
    change IsCompact (inc '' K)
    rw [imK]
    exact hc.inter_right isClosed_closure
  have countK : K.Countable := hh.preimage Subtype.val_injective
  have denseK := dense_compl_countable countK
  have stable (D : Set W) (dK : D ⊆ K) (x : W) (_ : x ∈ K) (pre : IsPreconnected Dᶜ) :
      IsPreconnected (insert x D)ᶜ := by
    have den := denseK.mono (compl_subset_compl.mpr dK)
    have ccD : IsConnected Dᶜ := ⟨den.nonempty, pre⟩
    have good := hno (inc '' Dᶜ) (by rintro _ ⟨y,_,rfl⟩; exact wa y.property)
      (ccD.image _ continuous_subtype_val.continuousOn)
      ((Erdos910SmallSeparator.dense_nontrivial den).image Subtype.val_injective) (inc x)
    have eq : inc '' (insert x D)ᶜ = (inc '' Dᶜ) \ {inc x} := by
      rw [← image_singleton, ← image_sdiff Subtype.val_injective]
      congr 1
      ext p
      simp [and_comm]
    exact IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp (eq.symm ▸ good)
  have pre := Erdos910CutPoints.countable_compact_deletion denseK Subset.rfl compactK countK stable
  have eq : inc '' Kᶜ = C \ H := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property.resolve_right (fun mem => hy mem.1),hy⟩
    · rintro ⟨hx,hout⟩
      exact ⟨⟨x,Or.inl hx⟩,hout,rfl⟩
  have conK : IsConnected Kᶜ := ⟨denseK.nonempty,pre⟩
  refine ⟨eq ▸ conK.image inc continuous_subtype_val.continuousOn,
    eq ▸ (Erdos910SmallSeparator.dense_nontrivial denseK).image Subtype.val_injective,?_⟩
  exact subset_antisymm (closure_mono sdiff_subset) (closure_minimal (dense_sdiff cc cn hh) isClosed_closure)

/-- The intrinsic common part of the relative closures of all nondegenerate
connected subsets. -/
def core (A : Set T) : Set T :=
  {p ∈ A | ∀ C ⊆ A, IsConnected C → C.Nontrivial → p ∈ closure C}

/-- The common adherence set restricts exactly under compact countable deletions. -/
theorem core_sdiff {A H : Set T} (hno : HereditarilyNoCut A)
    (ha : H ⊆ A) (hc : IsCompact H) (hh : H.Countable) : core (A \ H) = core A \ H := by
  ext p
  constructor
  · rintro ⟨⟨pa,ph⟩,all⟩
    refine ⟨⟨pa,fun C ca cc cn => ?_⟩,ph⟩
    obtain ⟨cc',cn',cl⟩ := compact_deletion hno ca ha cc cn hc hh
    rw [← cl]
    exact all _ (sdiff_subset_sdiff_left ca) cc' cn'
  · rintro ⟨⟨pa,all⟩,ph⟩
    exact ⟨⟨pa,ph⟩,fun C ca => all C (ca.trans sdiff_subset)⟩


/-- Embeddings preserve the intrinsic common adherence set. -/
theorem core_image {Z : Type} [MetricSpace Z] {f : T → Z} (emb : IsEmbedding f) (A : Set T) :
    core (f '' A) = f '' core A := by
  ext y
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,all⟩
    refine ⟨a,⟨ha,fun C ca cc cn => ?_⟩,rfl⟩
    have mem := all _ (image_mono ca) (cc.image _ emb.continuous.continuousOn)
      (cn.image emb.injective)
    rw [emb.closure_eq_preimage_closure_image C]
    exact mem
  · rintro ⟨a,⟨ha,all⟩,rfl⟩
    refine ⟨mem_image_of_mem _ ha,fun C ca cc cn => ?_⟩
    have eq : f '' (f ⁻¹' C) = C := image_preimage_eq_of_subset (ca.trans (image_subset_range _ _))
    have sub : f ⁻¹' C ⊆ A := by
      intro p hp
      obtain ⟨q,hq,e⟩ := ca hp
      exact emb.injective e ▸ hq
    have nt : (f ⁻¹' C).Nontrivial := by
      obtain ⟨b,hb,c,hc,bc⟩ := cn
      obtain ⟨u,hu,eu⟩ := ca hb
      obtain ⟨v,hv,ev⟩ := ca hc
      exact ⟨u,show f u ∈ C from eu.symm ▸ hb,v,show f v ∈ C from ev.symm ▸ hc,fun he => bc (eu.symm.trans ((congrArg _ he).trans ev))⟩
    have conn : IsConnected (f ⁻¹' C) :=
      ⟨nt.nonempty,emb.isInducing.isPreconnected_image.mp (eq.symm ▸ cc.isPreconnected)⟩
    have mem := all _ sub conn nt
    rw [emb.closure_eq_preimage_closure_image,eq] at mem
    exact mem

/-- A space homeomorphic to each nontrivial connected subspace cannot have a
nonempty compact countable core in the hereditary no-cut-point case. -/
theorem empty_core_of_compact {A : Set T} (cc : IsConnected A) (cn : A.Nontrivial)
    (hno : HereditarilyNoCut A) (hc : IsCompact (core A)) (hh : (core A).Countable)
    (copies : ∀ B ⊆ A, IsConnected B → B.Nontrivial → Nonempty (A ≃ₜ B)) :
    core A = ∅ := by
  let K := core A
  have ka : K ⊆ A := fun _ hx => hx.1
  have del := compact_deletion hno Subset.rfl ka cc cn hc hh
  obtain ⟨e⟩ := copies _ sdiff_subset del.1 del.2.1
  let f (a : A) : T := (e a).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have img : f '' univ = A \ K := by
    ext x
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (e a).property
    · intro h
      obtain ⟨a,ha⟩ := e.surjective ⟨x,h⟩
      exact ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  have empty : core (A \ K) = ∅ := (core_sdiff hno ka hc hh).trans Set.sdiff_self
  rw [← img,core_image emb] at empty
  have t : core (univ : Set A) = ∅ := image_eq_empty.mp empty
  have inc : (Subtype.val : A → T) '' univ = A := by simp
  rw [← inc,core_image IsEmbedding.subtypeVal,t,image_empty]


/-- In the exact Euclidean problem the countability assumption on the compact
core follows from the finite cut-point obstruction. -/
theorem no_nonempty_compact_core {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (cc : IsConnected X) (cn : X.Nontrivial)
    (nocut : Erdos910CutPoints.cutPoints (univ : Set X) = ∅)
    (copies : ∀ B ⊆ X, IsConnected B → B.Nontrivial → Nonempty (B ≃ₜ X))
    (hc : IsCompact (core X)) : core X = ∅ := by
  have part : core X ⊆ X := fun _ hx => hx.1
  let K : Set X := Subtype.val ⁻¹' core X
  have imageK : Subtype.val '' K = core X := image_preimage_eq_of_subset (by simpa using part)
  have compK : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr (imageK.symm ▸ hc)
  have countK : K.Countable := by
    by_contra bad
    obtain ⟨B,bs,bc,bn,diff⟩ := Erdos910CutPoints.witness_of_finite_cutPoints_of_uncountable_compact
      cc cn (nocut ▸ finite_empty) compK bad
    exact diff (copies B bs bc bn)
  apply empty_core_of_compact cc cn _ hc (imageK ▸ countK.image _) (fun B bs bc bn =>
    (copies B bs bc bn).map Homeomorph.symm)
  intro B bs bc bn p
  obtain ⟨e⟩ := copies B bs bc bn
  let f (x : X) : EuclideanSpace ℝ (Fin n) := (e.symm x).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have imageB : f '' univ = B := by
    ext x
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (e.symm a).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩
  have fixed := Erdos910CutPoints.cutPoints_image emb univ
  rw [imageB,nocut,image_empty] at fixed
  by_cases hp : p ∈ B
  · by_contra h
    exact (Set.notMem_empty p) (fixed ▸ (show p ∈ Erdos910CutPoints.cutPoints B from ⟨hp,h⟩))
  · simpa [sdiff_singleton_eq_self hp] using bc.isPreconnected

#print axioms no_nonempty_compact_core
#print axioms core_image
#print axioms empty_core_of_compact
#print axioms compact_deletion
#print axioms core_sdiff
end Erdos910ConnectedCore
