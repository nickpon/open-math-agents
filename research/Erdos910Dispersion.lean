import Erdos910Cut
import Erdos910Partial
import Mathlib.Topology.MetricSpace.Perfect

/-! # Connected complements of compact sets away from a dispersion point -/

namespace Erdos910Dispersion
open Set Topology Cardinal
open scoped Cardinal

variable {T : Type*} [TopologicalSpace T]

/-- A point outside a compact subset of a totally separated space has a clopen
neighborhood missing that compact set. -/
theorem clopen_avoiding [TotallySeparatedSpace T] {K : Set T} (hk : IsCompact K)
    {x : T} (hx : x ∉ K) : ∃ V : Set T, IsClopen V ∧ x ∈ V ∧ Disjoint V K := by
  classical
  have h (y : K) := exists_isClopen_of_totally_separated
    (show y.val ≠ x from fun e => hx (e ▸ y.property))
  choose C hC hmem hmiss using h
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover C (fun y => (hC y).isOpen)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩)
  let U := ⋃ i ∈ F, C i
  have hu : IsClopen U := F.finite_toSet.isClopen_biUnion (fun i _ => hC i)
  exact ⟨Uᶜ, hu.compl, by simp [U, hmiss], Set.disjoint_left.mpr fun _ hnu hy => hnu (hF hy)⟩

variable [T1Space T] [PreconnectedSpace T] (p : T)


/-- Removing a compact subset away from the apex preserves connectedness
whenever the punctured space is totally separated. -/
theorem complement_connected [TotallySeparatedSpace ↥({p}ᶜ : Set T)] {K : Set T}
    (hk : IsCompact K) (hp : p ∉ K) : IsConnected Kᶜ := by
  classical
  refine ⟨⟨p, hp⟩, isPreconnected_of_forall p ?_⟩
  intro y hy
  by_cases he : y = p
  · subst y
    exact ⟨{p}, singleton_subset_iff.mpr hp, rfl, rfl, isConnected_singleton.2⟩
  let del : ↥({p}ᶜ : Set T) → T := Subtype.val
  let K' := del ⁻¹' K
  have hkc : IsCompact K' := IsInducing.subtypeVal.isCompact_preimage' hk
    (by rw [Subtype.range_coe]; intro z hz eq; exact hp (eq ▸ hz))
  let y' : ↥({p}ᶜ : Set T) := ⟨y, he⟩
  obtain ⟨V, hv, hyv, hd⟩ := clopen_avoiding hkc (x := y') hy
  have ho : IsOpenMap del := isClosed_singleton.isOpen_compl.isOpenMap_subtype_val
  have cd : del '' V ∪ del '' Vᶜ = {p}ᶜ := by rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  have hdv : Disjoint (del '' V) (del '' Vᶜ) :=
    Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  refine ⟨insert p (del '' V), insert_subset hp ?_, mem_insert _ _, Or.inr ⟨y', hyv, rfl⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hk'
    exact Set.disjoint_left.mp hd hz hk'
  · exact Erdos910Cut.restore (ho _ hv.isOpen) (ho _ hv.isClosed.isOpen_compl) hdv cd

/-- The complement is also dense. For any open U, removing K outside U
gives a connected space covered by U and the complement of K. -/
theorem complement_dense [T2Space T] [TotallySeparatedSpace ↥({p}ᶜ : Set T)] {K : Set T}
    (hk : IsCompact K) (hp : p ∉ K) : Dense Kᶜ := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨u, hU⟩
  let S := K \ U
  have hs : IsCompact S := hk.inter_right hu.isClosed_compl
  have hps : p ∉ S := fun h => hp h.1
  have hc := (complement_connected p hs hps).2
  have cover : Sᶜ ⊆ U ∪ Kᶜ := by intro x hx; by_cases h : x ∈ U; exact Or.inl h; exact Or.inr (fun hk => hx ⟨hk,h⟩)
  obtain ⟨z, _, hzu, hzk⟩ := hc U Kᶜ hu hk.isClosed.isOpen_compl cover
    ⟨u, fun h => h.2 hU, hU⟩ ⟨p, hps, hp⟩
  exact ⟨z, hzu, hzk⟩


/-- If the punctured space contains a compact set of continuum size, the exact
Erdős conclusion follows by freely adjoining subsets of that compact set. -/
theorem witness_of_compact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hn : X.Nontrivial) (p : X)
    [TotallySeparatedSpace ↥({p}ᶜ : Set X)] {K : Set X} (hk : IsCompact K)
    (hp : p ∉ K) (hsize : 𝔠 ≤ #K) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let g : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  have hi : Function.Injective g := Subtype.val_injective
  have den := complement_dense p hk hp
  have nt : Kᶜ.Nontrivial := by
    by_contra! h
    have sub : Kᶜ ⊆ {p} := fun x hx => h hx hp
    have all : (univ : Set X) ⊆ {p} := by
      rw [← den.closure_eq]
      exact closure_minimal sub isClosed_singleton
    obtain ⟨a, ha, b, hb, hab⟩ := hn
    exact hab (congrArg Subtype.val ((all (mem_univ (⟨a, ha⟩ : X))).trans
      (all (mem_univ (⟨b, hb⟩ : X))).symm))
  apply Erdos910Partial.witness_of_many_extensions
    ((complement_connected p hk hp).image g continuous_subtype_val.continuousOn) (nt.image hi)
    (fun _ ⟨x, _, eq⟩ => eq ▸ x.property) (B := g '' K) (fun _ ⟨x, _, eq⟩ => eq ▸ x.property)
    (Set.disjoint_image_of_injective hi disjoint_compl_left)
  · rintro _ ⟨x, _, rfl⟩
    exact (image_closure_subset_closure_image continuous_subtype_val) ⟨x, den x, rfl⟩
  · have hcard := Cardinal.mk_image_eq hi (s := K)
    rw [hcard]
    exact hsize.trans_lt (cantor _)


/-- An uncountable Polish punctured space contains a compact Cantor set.
In particular a Polish space with an explosion point gives an Erdős witness. -/
theorem witness_of_polish_puncture {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hn : X.Nontrivial) (p : X)
    [TotallySeparatedSpace ↥({p}ᶜ : Set X)] [PolishSpace ↥({p}ᶜ : Set X)] :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let D := ({p}ᶜ : Set X)
  have hunc : ¬ D.Countable := by
    intro hd
    have hX : (univ : Set X).Countable := by
      apply (hd.union (countable_singleton p)).mono
      intro x _
      by_cases h : x = p
      · exact Or.inr h
      · exact Or.inl h
    have hcount : Countable X := countable_univ_iff.mp hX
    have h' : X.Countable := hcount
    exact hn.not_subsingleton (h'.isTotallyDisconnected X Subset.rfl hc.2)
  have hunc' : ¬ (univ : Set D).Countable := by
    exact fun h => hunc (countable_univ_iff.mp h)
  obtain ⟨f, _, hf, hi⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable hunc'
  let g : (ℕ → Bool) → X := fun b => (f b).val
  have cg : Continuous g := continuous_subtype_val.comp hf
  have ig : Function.Injective g := Subtype.val_injective.comp hi
  apply witness_of_compact hc hn p (isCompact_range cg)
  · rintro ⟨b, he⟩
    exact (f b).property he
  · rw [mk_range_eq g ig]
    simp

end Erdos910Dispersion
