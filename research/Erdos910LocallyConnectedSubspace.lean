import Erdos910DendriticPair
import Erdos910ConjugatePair
import Erdos910LocalCut

/-! # The locally connected case of Erdős problem 910(i) -/

namespace Erdos910LocallyConnectedSubspace
open Set Topology TopologicalSpace

theorem dichotomy {T : Type} [TopologicalSpace T] [T3Space T]
    [LocallyConnectedSpace T] [ConnectedSpace T] [Nontrivial T] :
    ∃ A : Set T, IsConnected A ∧ A.Nontrivial ∧ (IsCompact A ∨ ∀ p ∈ A, IsPreconnected (A \ {p})) := by
  classical
  by_cases has : ∃ a b : T, a ≠ b ∧ Erdos910ConjugatePair.Conjugate a b
  · obtain ⟨a,b,ne,conj⟩ := has
    obtain ⟨A,ha,hb,ca,free⟩ := Erdos910ConjugatePair.exists_cut_free_block ne conj
    exact ⟨A,ca,⟨a,ha,b,hb,ne⟩,Or.inr free⟩
  · obtain ⟨a,b,ne⟩ := exists_pair_ne T
    have split (p q : T) (neq : p ≠ q) :
        ∃ z : T, p ≠ z ∧ q ≠ z ∧ q ∉ connectedComponentIn {z}ᶜ p := by
      have no : ¬ Erdos910ConjugatePair.Conjugate p q := fun h => has ⟨p,q,neq,h⟩
      unfold Erdos910ConjugatePair.Conjugate at no
      push Not at no
      exact no
    exact ⟨Erdos910CyclicChain.unavoidable a b,
      Erdos910DendriticPair.connected_interval split a b,
      ⟨a,Erdos910DendriticPair.left_mem _ _,b,Erdos910DendriticPair.right_mem _ _,ne⟩,
      Or.inl (Erdos910CyclicChain.isCompact_unavoidable a b)⟩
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
  obtain ⟨U,V,hu,cu,hv,cv,dis,p,pu,pv⟩ := Erdos910LocalCut.meeting (X := T)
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
  · obtain ⟨Y,cy,ny,py,cut⟩ := Erdos910LocalCut.glued hu cu hv cv dis pu pv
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


/-- The part (i) witness exists in any Euclidean set containing a nondegenerate
locally connected connected subspace, with no completeness assumption. -/
theorem witness {n : ℕ} {X Z : Set (EuclideanSpace ℝ (Fin n))}
    (zx : Z ⊆ X) (cz : IsConnected Z) (nz : Z.Nontrivial) (lz : LocallyConnectedSpace Z) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : LocallyConnectedSpace Z := lz
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp cz
  let _ : Nontrivial Z := nz.coe_sort
  obtain ⟨A,ca,na,h⟩ := dichotomy (T := Z)
  by_contra! copies
  obtain ⟨e⟩ := copies Z zx cz nz
  apply incompatible (T := Z) _ ca na h
  intro B cb nb
  have inc : Subtype.val '' B ⊆ X := by rintro _ ⟨v,_,rfl⟩; exact zx v.property
  obtain ⟨f⟩ := copies _ inc (cb.image _ continuous_subtype_val.continuousOn)
    (nb.image Subtype.val_injective)
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage B).trans (f.trans e.symm)⟩

end Erdos910LocallyConnectedSubspace
