import Erdos910CutPoints

/-! # Gluing open connected sets at a common boundary point -/

namespace Erdos910LocalCut
open Set Topology TopologicalSpace Erdos910CutPoints

variable {X : Type} [TopologicalSpace X]

/-- In a locally connected regular T₁ space one can choose two disjoint,
nonempty connected open sets which accumulate at a common point. -/
theorem meeting [ConnectedSpace X] [Nontrivial X] [T3Space X] [LocallyConnectedSpace X] :
    ∃ U V : Set X, IsOpen U ∧ IsConnected U ∧ IsOpen V ∧ IsConnected V ∧
      Disjoint U V ∧ (closure U ∩ closure V).Nonempty := by
  classical
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨O,⟨hxO,hO⟩,hOy⟩ := (hasBasis_opens_closure x).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (show x ∈ ({y}ᶜ : Set X) from hxy))
  let U := connectedComponentIn O x
  have hu : IsOpen U := hO.connectedComponentIn
  have cu : IsConnected U := isConnected_connectedComponentIn_iff.mpr hxO
  have hys : y ∈ (closure U)ᶜ := fun h => hOy (closure_mono (connectedComponentIn_subset _ _) h) rfl
  let V := connectedComponentIn (closure U)ᶜ y
  have hv : IsOpen V := isClosed_closure.isOpen_compl.connectedComponentIn
  have cv : IsConnected V := isConnected_connectedComponentIn_iff.mpr hys
  have vext : V ⊆ (closure U)ᶜ := connectedComponentIn_subset _ _
  have dis : Disjoint U V := disjoint_left.mpr (fun _ u v => vext v (subset_closure u))
  have vproper : V ≠ univ := by
    intro h
    exact disjoint_left.mp dis (mem_connectedComponentIn hxO) (h ▸ mem_univ x)
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨cv.nonempty,vproper⟩
  have pv : p ∉ V := fun h => hp.2 (by simpa only [hv.interior_eq] using h)
  refine ⟨U,V,hu,cu,hv,cv,dis,p,?_,hp.1⟩
  by_contra outside
  have ch : IsPreconnected (insert p V) := cv.isPreconnected.subset_closure
    (subset_insert _ _) (insert_subset hp.1 subset_closure)
  have entire : insert p V ⊆ (closure U)ᶜ := insert_subset outside vext
  have yIn : y ∈ insert p V := Or.inr (mem_connectedComponentIn hys)
  exact pv (ch.subset_connectedComponentIn yIn entire (mem_insert _ _))

/-- The enlarged union is a connected subspace with a cut point. -/
theorem glued {U V : Set X} (hu : IsOpen U) (cu : IsConnected U)
    (hv : IsOpen V) (cv : IsConnected V) (dis : Disjoint U V)
    {p : X} (pu : p ∈ closure U) (pv : p ∈ closure V) :
    ∃ Y : Set X, IsConnected Y ∧ Y.Nontrivial ∧ p ∈ cutPoints Y := by
  have hpu : p ∉ U := closure_minimal (fun _ hV hU => disjoint_left.mp dis hU hV) hu.isClosed_compl pv
  have hpv : p ∉ V := closure_minimal (disjoint_left.mp dis) hv.isClosed_compl pu
  let Y := insert p (U ∪ V)
  have cu' := cu.subset_closure (subset_insert p U) (insert_subset pu subset_closure)
  have cv' := cv.subset_closure (subset_insert p V) (insert_subset pv subset_closure)
  have cy : IsConnected Y := by
    have c := cu'.union (s := insert p U) (t := insert p V)
      ⟨p,mem_insert _ _,mem_insert _ _⟩ cv'
    simpa [Y, insert_union] using c
  obtain ⟨u,huu⟩ := cu.nonempty
  obtain ⟨v,hvv⟩ := cv.nonempty
  have um : u ∈ Y := Or.inr (Or.inl huu)
  have vm : v ∈ Y := Or.inr (Or.inr hvv)
  have une : u ≠ p := fun h => hpu (h ▸ huu)
  have vne : v ≠ p := fun h => hpv (h ▸ hvv)
  refine ⟨Y,cy,⟨u,um,p,mem_insert _ _,une⟩,mem_insert _ _,?_⟩
  intro c
  have cov : Y \ {p} ⊆ U ∪ V := by
    intro z hz
    exact hz.1.resolve_left hz.2
  rcases c.subset_or_subset hu hv dis cov with h|h
  · exact disjoint_left.mp dis (h ⟨vm,vne⟩) hvv
  · exact disjoint_left.mp dis huu (h ⟨um,une⟩)

theorem connected_subspace_with_cut [ConnectedSpace X] [Nontrivial X] [T3Space X]
    [LocallyConnectedSpace X] : ∃ Y : Set X, IsConnected Y ∧ Y.Nontrivial ∧ (cutPoints Y).Nonempty := by
  obtain ⟨U,V,hu,cu,hv,cv,dis,p,pu,pv⟩ := meeting (X := X)
  obtain ⟨Y,cY,nY,hp⟩ := glued hu cu hv cv dis pu pv
  exact ⟨Y,cY,nY,p,hp⟩

theorem witness_of_no_cuts [ConnectedSpace X] [Nontrivial X] [T3Space X]
    [LocallyConnectedSpace X] (nc : cutPoints (univ : Set X) = ∅) :
    ∃ Y : Set X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  obtain ⟨Y,cy,ny,p,hp⟩ := connected_subspace_with_cut (X := X)
  refine ⟨Y,cy,ny,?_⟩
  rintro ⟨e⟩
  let f : X → X := fun x => (e.symm x).val
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have im : f '' univ = Y := by
    ext x
    constructor
    · rintro ⟨z,_,rfl⟩
      exact (e.symm z).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩
  have eq := cutPoints_image ef univ
  rw [im,nc,image_empty] at eq
  rw [eq] at hp
  exact hp

end Erdos910LocalCut
