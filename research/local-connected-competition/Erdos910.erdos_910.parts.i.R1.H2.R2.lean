import OMAReductions.R_Erdos910_erdos_910_parts_i_R1
import Mathlib

/-! Erdős 910(i). A connected locally connected metric space has two disjoint
connected open regions meeting at a boundary point. Retain the two regions and
that point alone to construct a connected set with a cut point. This turns
the cyclic-element dichotomy into a geometric reduction to spaces containing
no nondegenerate locally connected connected subspace. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2
open Set Topology TopologicalSpace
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
    ∃ Y : Set X, IsConnected Y ∧ Y.Nontrivial ∧ p ∈ Y ∧ ¬ IsPreconnected (Y \ {p}) := by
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


theorem noncompact_open {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    {U : Set X} (hu : IsOpen U) (hn : U.Nonempty) (hp : U ≠ univ) : ¬ IsCompact U :=
  fun hk => hp (IsClopen.eq_univ ⟨hk.isClosed,hu⟩ hn)

theorem puncture_image {T : Type} {A : Set T} (p : A) :
    Subtype.val '' ({p}ᶜ : Set A) = A \ {p.val} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,fun eq => hy (Subtype.ext eq)⟩
  · rintro ⟨hx,hne⟩
    exact ⟨⟨x,hx⟩,fun eq => hne (congrArg Subtype.val eq),rfl⟩

theorem incompatible {T : Type} [TopologicalSpace T] [T3Space T] [ConnectedSpace T]
    [Nontrivial T] [LocallyConnectedSpace T]
    (copies : ∀ A : Set T, IsConnected A → A.Nontrivial → Nonempty (A ≃ₜ T))
    {A : Set T} (ca : IsConnected A) (na : A.Nontrivial)
    (h : IsCompact A ∨ ∀ p ∈ A, IsPreconnected (A \ {p})) : False := by
  obtain ⟨e⟩ := copies A ca na
  obtain ⟨U,V,hu,cu,hv,cv,dis,p,pu,pv⟩ := meeting (X := T)
  rcases h with hk | free
  · have proper : U ≠ univ := by
      intro eq
      obtain ⟨v,hm⟩ := cv.nonempty
      exact disjoint_left.mp dis (eq ▸ mem_univ v) hm
    have nc := noncompact_open hu cu.nonempty proper
    have nt : U.Nontrivial := by
      by_contra! bad
      exact nc bad.finite.isCompact
    obtain ⟨f⟩ := copies U cu nt
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp hk
    let _ : CompactSpace T := e.compactSpace
    exact nc (isCompact_iff_compactSpace.mpr f.symm.compactSpace)
  · obtain ⟨Y,cy,ny,py,cut⟩ := glued hu cu hv cv dis pu pv
    obtain ⟨f⟩ := copies Y cy ny
    let g := e.trans f.symm
    let t : Y := ⟨p,py⟩
    let q := g.symm t
    have hc : IsPreconnected ({q}ᶜ : Set A) :=
      IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp (puncture_image q ▸ free q q.property)
    have img : g '' ({q}ᶜ : Set A) = {t}ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ h
        exact hx (g.injective ((show g x = t from h).trans (g.apply_symm_apply t).symm))
      · intro hy
        exact ⟨g.symm y,fun eq => hy (g.symm.injective eq),g.apply_symm_apply _⟩
    have hp : IsPreconnected ({t}ᶜ : Set Y) := img ▸ hc.image _ g.continuous.continuousOn
    exact cut (puncture_image t ▸ hp.image _ continuous_subtype_val.continuousOn)

/-- The structural question for locally connected spaces. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Z : Set (EuclideanSpace ℝ (Fin n))), IsConnected Z → Z.Nontrivial →
    LocallyConnectedSpace Z → ∃ A : Set Z, IsConnected A ∧ A.Nontrivial ∧
      (IsCompact A ∨ ∀ p ∈ A, IsPreconnected (A \ {p}))

/-- The remaining spaces contain no nondegenerate locally connected connected subspace. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ¬ LocallyConnectedSpace Z) →
      ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1.H2 := by
  intro one two n X cx nx _
  by_cases has : ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ LocallyConnectedSpace Z
  · obtain ⟨Z,zx,cz,nz,lz⟩ := has
    let _ : LocallyConnectedSpace Z := lz
    let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp cz
    let _ : Nontrivial Z := nz.coe_sort
    obtain ⟨A,ca,na,h⟩ := one n Z cz nz lz
    by_contra! copies
    obtain ⟨e⟩ := copies Z zx cz nz
    apply incompatible (T := Z) _ ca na h
    intro B cb nb
    have inc : Subtype.val '' B ⊆ X := by rintro _ ⟨v,_,rfl⟩; exact zx v.property
    obtain ⟨f⟩ := copies _ inc (cb.image _ continuous_subtype_val.continuousOn)
      (nb.image Subtype.val_injective)
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage B).trans (f.trans e.symm)⟩
  · apply two n X cx nx
    intro Z zx cz nz lz
    exact has ⟨Z,zx,cz,nz,lz⟩

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2
