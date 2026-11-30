import Erdos910FiniteSlab
import Erdos910FiniteCut
import Mathlib.Topology.Bases

/-! # The canonical finite-boundary topology of a connected space -/

namespace Erdos910FiniteBoundaryCompact

open Set Topology TopologicalSpace

universe u v

/-- The underlying set, carrying the coarser topology of finite-boundary open sets. -/
def Rim (X : Type u) := X

def basic (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {U | IsOpen U ∧ (frontier U).Finite}

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (Rim X) :=
  generateFrom (basic X)

def weakSet {X : Type*} (U : Set X) : Set (Rim X) := U
def weakMap {X Y : Type*} (f : X → Y) : Rim X → Rim Y := f

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem basic_open {U : Set X} (hU : U ∈ basic X) : IsOpen (weakSet U) :=
  GenerateOpen.basic U hU

private theorem basic_closed_inter (X : Type*) [TopologicalSpace X] : FiniteInter (basic X) := by
  constructor
  · exact ⟨isOpen_univ, by simp⟩
  · rintro A ⟨hoA, hfA⟩ B ⟨hoB, hfB⟩
    exact ⟨hoA.inter hoB, (hfA.union hfB).subset ((frontier_inter_subset A B).trans
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_right.trans subset_union_right)))⟩

theorem basic_basis (X : Type*) [TopologicalSpace X] :
    IsTopologicalBasis (weakSet '' basic X) := by
  have eq : (weakSet '' basic X : Set (Set (Rim X))) = basic X := by
    ext V; exact ⟨fun ⟨U, hU, h⟩ => h ▸ hU, fun h => ⟨V, h, rfl⟩⟩
  rw [eq]
  exact isTopologicalBasis_of_subbasis_of_finiteInter rfl (basic_closed_inter X)

private theorem basic_preimage {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    {U : Set Y} (hU : U ∈ basic Y) : f ⁻¹' U ∈ basic X :=
  ⟨hU.1.preimage hf, (hU.2.preimage hi.injOn).subset (hf.frontier_preimage_subset U)⟩

theorem weak_continuous {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) :
    Continuous (weakMap f) :=
  continuous_generateFrom_iff.mpr fun _ hU => basic_open (X := X) (basic_preimage hf hi hU)

theorem fine_to_weak (X : Type*) [TopologicalSpace X] :
    Continuous (show X → Rim X from id) :=
  continuous_generateFrom_iff.mpr fun _ h => h.1

def weakHomeomorph (e : X ≃ₜ Y) : Rim X ≃ₜ Rim Y :=
  { (show Rim X ≃ Rim Y from e.toEquiv) with
    continuous_toFun := weak_continuous (X := X) (Y := Y) e.continuous e.injective
    continuous_invFun := weak_continuous (X := Y) (Y := X) e.symm.continuous e.symm.injective }

theorem weak_closed_of_finite_frontier {C : Set X} (hc : IsClosed C) (hf : (frontier C).Finite) :
    IsClosed (weakSet C) := by
  apply isOpen_compl_iff.mp
  exact basic_open (U := Cᶜ) ⟨hc.isOpen_compl, by rwa [frontier_compl]⟩

theorem frontier_closed_image {C : Set X} (hc : IsClosed C) {S : Set C} (hs : IsClosed S) :
    frontier (Subtype.val '' S) ⊆ frontier C ∪ Subtype.val '' frontier S := by
  let F := Subtype.val '' S
  have hF : IsClosed F := hc.isClosedMap_subtype_val S hs
  intro y hy
  by_cases h : y ∈ frontier C
  · exact Or.inl h
  have hyF : y ∈ F := hF.closure_eq ▸ hy.1
  obtain ⟨v, hv, rfl⟩ := hyF
  have hi : v.val ∈ interior C := by
    by_contra hn
    exact h ⟨subset_closure v.property, hn⟩
  right
  refine ⟨v, ⟨subset_closure hv, ?_⟩, rfl⟩
  intro hvi
  obtain ⟨V, hoV, he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := S))
  have hvV : v.val ∈ V := by change v ∈ Subtype.val ⁻¹' V; rwa [he]
  apply hy.2
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((hoV.inter isOpen_interior).mem_nhds ⟨hvV, hi⟩)
  rintro z ⟨hzV, hzC⟩
  let w : C := ⟨z, interior_subset hzC⟩
  have hw : w ∈ interior S := he ▸ (show w ∈ Subtype.val ⁻¹' V from hzV)
  exact ⟨w, interior_subset hw, rfl⟩

/-- A closed subset with finite frontier has the canonical weak topology induced
from the ambient weak topology. This direction is enough to transfer compactness. -/
theorem retract_topology {C : Set X} (hc : IsClosed C) (hf : (frontier C).Finite) :
    Continuous (show (weakSet C) → Rim C from fun x => ⟨x.val, x.property⟩) := by
  apply continuous_generateFrom_iff.mpr
  intro A hA
  let U : Set C := A
  have hU : U ∈ basic C := hA
  let F : Set X := Subtype.val '' (Uᶜ : Set C)
  have hF : IsClosed F := hc.isClosedMap_subtype_val _ hU.1.isClosed_compl
  have hfront := frontier_closed_image hc hU.1.isClosed_compl
  have finiteF : (frontier F).Finite :=
    (hf.union ((show (frontier (Uᶜ : Set C)).Finite by rw [frontier_compl]; exact hU.2).image Subtype.val)).subset hfront
  have openOutside := (weak_closed_of_finite_frontier hF finiteF).isOpen_compl
  convert! openOutside.preimage (continuous_subtype_val : Continuous (Subtype.val : (weakSet C) → Rim X)) using 1
  ext x
  change (⟨x.val, x.property⟩ : C) ∈ U ↔ x.val ∉ F
  constructor
  · intro h ⟨q, hq, he⟩
    exact hq ((Subtype.ext he : q = ⟨x.val, x.property⟩).symm ▸ h)
  · intro h
    by_contra hn
    exact h ⟨_, hn, rfl⟩

private theorem frontier_clopen_image {D : Set X} (hD : IsClosed D)
    {S : Set D} (hs : IsClopen S) : frontier (Subtype.val '' S) ⊆ frontier D := by
  simpa [isClopen_iff_frontier_eq_empty.mp hs] using frontier_closed_image hD hs.isClosed

theorem closed_cell [PreconnectedSpace X] {U : Set X} (hU : U ∈ basic X) {x : X} (hx : x ∈ U) :
    ∃ C : Set X, IsClosed C ∧ (frontier C).Finite ∧ IsConnected C ∧ C ∈ 𝓝 x ∧ C ⊆ closure U := by
  let D := closure U
  let d : D := ⟨x, subset_closure hx⟩
  let F : Set D := insert d (Subtype.val ⁻¹' frontier U)
  have hf : F.Finite := (hU.2.preimage Subtype.val_injective.injOn).insert d
  have hD : IsClosed D := isClosed_closure
  have hit (S : Set D) (hs : IsClopen S) (hn : S.Nonempty) : (S ∩ F).Nonempty := by
    by_contra miss
    let P := Subtype.val '' S
    have cp : IsClosed P := hD.isClosedMap_subtype_val S hs.isClosed
    have bd : frontier P ⊆ frontier U := (frontier_clopen_image hD hs).trans frontier_closure_subset
    have nofr : frontier P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨w, hw, rfl⟩ : y ∈ P := cp.closure_eq ▸ hy.1
      exact miss ⟨w, hw, Or.inr (bd hy)⟩
    have allP := (isClopen_iff_frontier_eq_empty.mpr nofr).eq_univ (hn.image Subtype.val)
    obtain ⟨w, hw, he⟩ : x ∈ P := by rw [allP]; trivial
    exact miss ⟨w, hw, Or.inl (Subtype.ext he)⟩
  let S := connectedComponent d
  have hs : IsClopen S := Erdos910FiniteSlab.isClopen_components_of_finite_anchor hf hit d
  let C := Subtype.val '' S
  have sub : C ⊆ closure U := by rintro _ ⟨v, _, rfl⟩; exact v.property
  refine ⟨C, hD.isClosedMap_subtype_val _ hs.isClosed, hU.2.subset
    ((frontier_clopen_image hD hs).trans frontier_closure_subset),
    isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn, ?_, sub⟩
  obtain ⟨V, hov, hv⟩ := isOpen_induced_iff.mp hs.isOpen
  have hxV : x ∈ V := by change d ∈ Subtype.val ⁻¹' V; rw [hv]; exact mem_connectedComponent
  apply Filter.mem_of_superset ((hU.1.inter hov).mem_nhds ⟨hx, hxV⟩)
  rintro z ⟨hzU, hzV⟩
  exact ⟨⟨z, subset_closure hzU⟩, hv ▸ (show (⟨z, subset_closure hzU⟩ : D) ∈ Subtype.val ⁻¹' V from hzV), rfl⟩

/-- A compact neighborhood in the canonical weak topology contains a
nondegenerate finely connected cell whose intrinsic weak topology is compact. -/
theorem exists_compact_cell [PreconnectedSpace X] [T1Space X] [Nontrivial X] [T2Space (Rim X)]
    (x : X) {K : Set (Rim X)} (hK : IsCompact K) (hxK : K ∈ 𝓝 (show Rim X from x)) :
    ∃ C : Set X, IsConnected C ∧ C.Nontrivial ∧ CompactSpace (Rim C) := by
  have hu := (basic_basis X).nhds_hasBasis.mem_iff.mp hxK
  obtain ⟨W, ⟨⟨U, hU, rfl⟩, hxU⟩, huK⟩ := hu
  obtain ⟨C, cc, cf, hc, hnear, hCD⟩ := closed_cell hU (x := x) hxU
  have rangeK : weakSet C ⊆ K := hCD.trans
    (closure_minimal huK (hK.isClosed.preimage (fine_to_weak X)))
  have hcc : IsCompact (weakSet C) := hK.of_isClosed_subset (weak_closed_of_finite_frontier cc cf) rangeK
  let _ : CompactSpace (weakSet C) := isCompact_iff_compactSpace.mp hcc
  let f : weakSet C → Rim C := fun c => ⟨c.val, c.property⟩
  have honto : Function.Surjective f := fun c => ⟨⟨(show C from c).val, (show C from c).property⟩, rfl⟩
  have htotal : CompactSpace (Rim C) := honto.compactSpace (retract_topology cc cf)
  refine ⟨C, hc, ?_, htotal⟩
  by_contra! h
  have he : C = {x} := h.eq_singleton_of_mem (mem_of_mem_nhds hnear)
  have op : IsOpen ({x} : Set X) := isOpen_iff_mem_nhds.mpr (fun y hy => (show y = x from hy).symm ▸ (he ▸ hnear))
  have hall := (show IsClopen ({x} : Set X) from ⟨isClosed_singleton, op⟩).eq_univ (singleton_nonempty x)
  have : Subsingleton X := ⟨fun a b => by
    have ha : a ∈ ({x} : Set X) := by rw [hall]; trivial
    have hb : b ∈ ({x} : Set X) := by rw [hall]; trivial
    exact ha.trans hb.symm⟩
  exact false_of_nontrivial_of_subsingleton X

/-- Compactness of the canonical weak topology makes a homeomorphism onto any
connected puncture impossible. -/
theorem different_puncture [CompactSpace (Rim X)] [T2Space (Rim X)]
    [PreconnectedSpace X] [Nontrivial X] (p : X) :
    ¬ Nonempty (↥({p}ᶜ : Set X) ≃ₜ X) := by
  rintro ⟨e⟩
  let Y := ({p}ᶜ : Set X)
  have _ : CompactSpace (Rim Y) := (weakHomeomorph e).symm.surjective.compactSpace
    (weakHomeomorph e).symm.continuous
  let j : Rim Y → Rim X := weakMap Subtype.val
  have hj : Continuous j := weak_continuous continuous_subtype_val Subtype.val_injective
  have he : range j = weakSet Y := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (show Y from y).property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have hclosed : IsClosed (weakSet Y) := he ▸ (isCompact_range hj).isClosed
  have hc : IsClosed Y := hclosed.preimage (fine_to_weak X)
  have hp : IsOpen ({p} : Set X) := isClosed_compl_iff.mp hc
  have ht : T1Space X := t1Space_of_injective_of_continuous (f := (show X → Rim X from id))
    Function.injective_id (fine_to_weak X)
  have all := (show IsClopen ({p} : Set X) from ⟨isClosed_singleton, hp⟩).eq_univ (singleton_nonempty p)
  obtain ⟨q,hq⟩ := exists_ne p
  exact hq (show q ∈ ({p} : Set X) by rw [all]; trivial)


/-- A compact neighborhood in the finite-boundary topology suffices for the
conclusion of Erdős 910(i). The original space need not be locally connected. -/
theorem two_types {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X]
    [SeparableSpace X] [T2Space (Rim X)] (x : X) {K : Set (Rim X)}
    (hK : IsCompact K) (hx : K ∈ 𝓝 (show Rim X from x)) :
    ∃ C S : Set X, IsConnected C ∧ C.Nontrivial ∧ IsConnected S ∧ S.Nontrivial ∧ ¬ Nonempty (C ≃ₜ S) := by
  obtain ⟨C, hc, hn, hcomp⟩ := exists_compact_cell x hK hx
  let _ : CompactSpace (Rim C) := hcomp
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp hc
  let _ : Nontrivial C := hn.coe_sort
  let _ : Uncountable C := by
    by_contra! h
    have hcount : C.Countable := h
    exact hn.not_subsingleton (hcount.isTotallyDisconnected C Subset.rfl hc.2)
  let j : Rim C → Rim X := weakMap Subtype.val
  let _ : T2Space (Rim C) := T2Space.of_injective_continuous (f := j) Subtype.val_injective
    (weak_continuous (X := C) (Y := X) continuous_subtype_val Subtype.val_injective)
  have witness : ∃ S : Set C, IsConnected S ∧ S.Nontrivial ∧ ¬ Nonempty (S ≃ₜ C) := by
    rcases (Erdos910Cut.noncutPoints C).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · apply Erdos910Cut.witness_finite_noncut
      rw [he]
      exact finite_empty
    · have hi : ({p}ᶜ : Set C).Infinite := (finite_singleton p).infinite_compl
      exact ⟨_, ⟨hi.nonempty, hp⟩, hi.nontrivial, different_puncture p⟩
  obtain ⟨S, hS, hSn, hne⟩ := witness
  refine ⟨Subtype.val '' S, C, hS.image _ continuous_subtype_val.continuousOn,
    hSn.image Subtype.val_injective, hc, hn, ?_⟩
  rintro ⟨e⟩
  exact hne ⟨(IsEmbedding.subtypeVal.homeomorphImage S).trans e⟩


theorem witness {n : ℕ} {A Z : Set (EuclideanSpace ℝ (Fin n))} (hzA : Z ⊆ A)
    (hz : IsConnected Z) (hn : Z.Nontrivial) [T2Space (Rim Z)] (x : Z)
    {K : Set (Rim Z)} (hK : IsCompact K) (hx : K ∈ 𝓝 (show Rim Z from x)) :
    ∃ Y ⊆ A, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ A) := by
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hz
  let _ : Nontrivial Z := hn.coe_sort
  obtain ⟨S, C, hs, hsn, hc, hcn, hne⟩ := two_types x hK hx
  by_contra! copies
  have allCopies (P : Set Z) (hp : IsConnected P) (hpN : P.Nontrivial) : Nonempty (P ≃ₜ A) := by
    obtain ⟨e⟩ := copies (Subtype.val '' P) (by rintro _ ⟨z, _, rfl⟩; exact hzA z.property)
      (hp.image _ continuous_subtype_val.continuousOn) (hpN.image Subtype.val_injective)
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage P).trans e⟩
  obtain ⟨e⟩ := allCopies S hs hsn
  obtain ⟨f⟩ := allCopies C hc hcn
  exact hne ⟨e.trans f.symm⟩

end Erdos910FiniteBoundaryCompact
