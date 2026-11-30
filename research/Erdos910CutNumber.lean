import Erdos910CutPoints
import Erdos910Cut

/-! # Finite sets of cut points with at least two members in Erdős 910(i) -/

namespace Erdos910CutNumber
open Set Topology Erdos910CutPoints

variable {X : Type} [TopologicalSpace X]

/-- Collapsing the other side of a cut to its tip preserves connected punctures
away from that tip, so every cut point of a wing was a cut point of the space. -/
theorem wing_cut_subset {p : X} (hp : p ∈ cutPoints (univ : Set X)) {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (cover : U ∪ V = {p}ᶜ) :
    cutPoints (insert p U) ⊆ cutPoints (univ : Set X) := by
  classical
  have avoid {x : X} (hx : x ∈ U ∪ V) : x ≠ p := by
    rw [cover] at hx
    exact hx
  have boundary : ∀ x ∈ frontier U, x = p := by
    intro x hx
    by_contra h
    have ho : x ∈ U ∪ V := by simpa [cover] using h
    have hnu : x ∉ U := by simpa [frontier,hu.interior_eq] using hx.2
    have hnv : x ∈ Vᶜ := closure_minimal (Set.disjoint_left.mp hd) hv.isClosed_compl hx.1
    exact hnv (ho.resolve_left hnu)
  let r (x : X) := if x ∈ U then x else p
  have cont : Continuous r := Continuous.if boundary continuous_id continuous_const
  rintro q ⟨hq, hcut⟩
  by_cases eq : q = p
  · exact eq ▸ hp
  refine ⟨mem_univ _,fun pre => hcut ?_⟩
  have image : r '' (univ \ {q}) = insert p U \ {q} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases hu' : x ∈ U
      · rw [show r x = x by simp [r,hu']]
        exact ⟨Or.inr hu',hx.2⟩
      · rw [show r x = p by simp [r,hu']]
        exact ⟨Or.inl rfl,Ne.symm eq⟩
    · rintro ⟨hm, hn⟩
      refine ⟨z,⟨mem_univ _,hn⟩,?_⟩
      rcases hm with rfl | hm
      · simp [r]
      · simp [r,hm]
  rw [← image]
  exact pre.image r cont.continuousOn

private theorem wing_witness [PreconnectedSpace X] {p q : X}
    (hp : p ∈ cutPoints (univ : Set X)) (hq : q ∈ cutPoints (univ : Set X)) (ne : q ≠ p)
    (fin : (cutPoints (univ : Set X)).Finite) {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (cover : U ∪ V = {p}ᶜ)
    (un : U.Nonempty) (outside : q ∉ U) :
    ∃ W : Set X, IsConnected W ∧ W.Nontrivial ∧ ¬ Nonempty (W ≃ₜ X) := by
  classical
  let W := insert p U
  obtain ⟨x, hx⟩ := un
  have hit : x ≠ p := by
    have h : x ∈ U ∪ V := Or.inl hx
    rw [cover] at h
    exact h
  refine ⟨W, ⟨⟨p, mem_insert _ _⟩,Erdos910Cut.restore hu hv hd cover⟩,
    ⟨x,Or.inr hx,p,Or.inl rfl,hit⟩,?_⟩
  rintro ⟨e⟩
  have sub : cutPoints W ⊆ cutPoints (univ : Set X) := wing_cut_subset hp hu hv hd cover
  let f (y : X) : X := (e.symm y).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have img : f '' univ = W := by
    ext y
    constructor
    · rintro ⟨t,-,rfl⟩
      exact (e.symm t).property
    · intro hy
      exact ⟨e ⟨y,hy⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩
  have cuts := cutPoints_image emb (univ : Set X)
  rw [img] at cuts
  have same : cutPoints W = cutPoints (univ : Set X) := by
    apply eq_of_subset_of_ncard_le sub _ fin
    rw [cuts,ncard_image_of_injective _ emb.injective]
  have qw : q ∈ W := ((same.symm ▸ hq) : q ∈ cutPoints W).1
  exact outside (qw.resolve_left ne)

/-- A connected T1 space with a finite set of at least two cut points has
a nondegenerate connected subspace of a different homeomorphism type. -/
theorem witness_finite_cuts [T1Space X] [PreconnectedSpace X]
    (fin : (cutPoints (univ : Set X)).Finite) (many : (cutPoints (univ : Set X)).Nontrivial) :
    ∃ W : Set X, IsConnected W ∧ W.Nontrivial ∧ ¬ Nonempty (W ≃ₜ X) := by
  obtain ⟨p,hp,q,hq,ne⟩ := many
  have disc : ¬ IsPreconnected ({p}ᶜ : Set X) := by simpa [sdiff_eq] using hp.2
  obtain ⟨U,V,hu,hv,un,vn,hd,cover⟩ := Erdos910Cut.splitOpen isClosed_singleton.isOpen_compl disc
  by_cases h : q ∈ U
  · exact wing_witness hp hq ne.symm fin hv hu hd.symm (union_comm V U ▸ cover) vn
      (Set.disjoint_left.mp hd h)
  · exact wing_witness hp hq ne.symm fin hu hv hd cover un h

/-- Any Euclidean space containing such a connected subspace satisfies
the conclusion of Erdős 910(i). -/
theorem witness_of_finite_cut_subspace {n : ℕ} {Z X : Set (EuclideanSpace ℝ (Fin n))}
    (sub : Z ⊆ X) (hz : IsConnected Z) (hn : Z.Nontrivial)
    (fin : (cutPoints (univ : Set Z)).Finite) (many : (cutPoints (univ : Set Z)).Nontrivial) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hz
  obtain ⟨W,hw,wn,diff⟩ := witness_finite_cuts fin many
  by_contra! copies
  obtain ⟨eZ⟩ := copies Z sub hz hn
  obtain ⟨eW⟩ := copies (Subtype.val '' W) (by rintro _ ⟨z,_,rfl⟩; exact sub z.property)
    (hw.image _ continuous_subtype_val.continuousOn) (wn.image Subtype.val_injective)
  exact diff ⟨((IsEmbedding.subtypeVal.homeomorphImage W).trans eW).trans eZ.symm⟩

#print axioms witness_finite_cuts
#print axioms witness_of_finite_cut_subspace
end Erdos910CutNumber
