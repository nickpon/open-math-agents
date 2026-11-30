import Erdos910Cut

/-! # Finitely many noncut points in Erdős 910(i) -/
namespace Erdos910Cut
open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X]
def noncutPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {x | IsPreconnected ({x}ᶜ : Set X)}

/-- A homeomorphism takes noncut points to noncut points. -/
theorem noncut_image {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X}
    (hp : p ∈ noncutPoints X) : e p ∈ noncutPoints Y := by
  have h : e '' ({p}ᶜ : Set X) = {e p}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, h, rfl⟩
      exact fun he => h (e.injective he)
    · intro h
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      exact fun he => h ((e.apply_symm_apply y).symm.trans (congrArg e he))
  change IsPreconnected _
  rw [← h]
  exact hp.image _ e.continuous.continuousOn

/-- If a point is noncut after one deletion, it was noncut before the deletion. -/
theorem noncut_lift [T1Space X] [ConnectedSpace X] [Nontrivial X] {p : X}
    (q : ↥({p}ᶜ : Set X)) (h : q ∈ noncutPoints ↥({p}ᶜ : Set X)) :
    q.val ∈ noncutPoints X := by
  let Y := ({p}ᶜ : Set X)
  have he : Subtype.val '' ({q}ᶜ : Set Y) = Y \ {q.val} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, fun hh => hy (Subtype.ext hh)⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x,hx⟩, fun hh => hy (congrArg Subtype.val hh), rfl⟩
  have hconn := h.image Subtype.val continuous_subtype_val.continuousOn
  rw [he] at hconn
  exact hconn.subset_closure (fun x hx => hx.2) (fun x _ => ((dense_compl_singleton p).sdiff_singleton q.val) x)

/-- A nondegenerate uncountable separable connected T1 space with finitely many
noncut points has a nondegenerate connected subspace of a different homeomorphism type. -/
theorem witness_finite_noncut [T1Space X] [ConnectedSpace X] [SeparableSpace X] [Uncountable X]
    (hn : (noncutPoints X).Finite) :
    ∃ S : Set X, IsConnected S ∧ S.Nontrivial ∧ ¬ Nonempty (S ≃ₜ X) := by
  classical
  rcases (noncutPoints X).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · apply witness_all_cut
    intro p h
    have : p ∈ noncutPoints X := h
    simp [he] at this
  let Y := ({p}ᶜ : Set X)
  have hi : Y.Infinite := (finite_singleton p).infinite_compl
  refine ⟨Y, ⟨hi.nonempty, hp⟩, hi.nontrivial, ?_⟩
  rintro ⟨e⟩
  let f (q : noncutPoints X) : noncutPoints X :=
    ⟨(e.symm q.val).val, noncut_lift _ (noncut_image e.symm q.property)⟩
  have hf : Function.Injective f := by
    intro q r hh
    apply Subtype.ext
    apply e.symm.injective
    exact Subtype.ext (congrArg (fun t : noncutPoints X => t.val) hh)
  have : Finite (noncutPoints X) := hn.to_subtype
  obtain ⟨q, he⟩ := Finite.surjective_of_injective hf ⟨p, hp⟩
  exact (e.symm q.val).property (congrArg Subtype.val he)

/-- The same witness exists inside any Euclidean set containing such a subspace. -/
theorem witness_of_finite_noncut {n : ℕ} {Z W : Set (EuclideanSpace ℝ (Fin n))}
    (hZW : Z ⊆ W) (hZ : IsConnected Z) (hN : Z.Nontrivial)
    (hc : (noncutPoints Z).Finite) :
    ∃ Y ⊆ W, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ W) := by
  classical
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hZ
  have : Uncountable Z := by
    by_contra! h
    have hcount : Z.Countable := h
    exact hN.not_subsingleton (hcount.isTotallyDisconnected Z Subset.rfl hZ.isPreconnected)
  obtain ⟨S, hs, hn, hne⟩ := witness_finite_noncut hc
  by_contra! copies
  obtain ⟨eZ⟩ := copies Z hZW hZ hN
  obtain ⟨eS⟩ := copies (Subtype.val '' S) (by rintro _ ⟨z, _, rfl⟩; exact hZW z.property)
    (hs.image _ continuous_subtype_val.continuousOn) (hn.image Subtype.val_injective)
  exact hne ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans eS).trans eZ.symm⟩

end Erdos910Cut
