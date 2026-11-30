import Erdos910Cut
import Mathlib

/-! A connected Euclidean space with a σ-compact neighborhood contains a nontrivial continuum. -/

open Set Topology TopologicalSpace

namespace Erdos910SigmaCompact

private structure Sides (X : Type) [TopologicalSpace X] where
  left : Set X
  right : Set X
  closedLeft : IsClosed left
  closedRight : IsClosed right
  apart : Disjoint left right

private lemma enlarge {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    (D : Sides X) (K : Set X) (hK : IsCompact K) [TotallyDisconnectedSpace K] :
    ∃ E : Sides X, D.left ⊆ interior E.left ∧ D.right ⊆ interior E.right ∧
      K ⊆ E.left ∪ E.right := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := ((↑) : K → X) ⁻¹' D.left
  let B := ((↑) : K → X) ⁻¹' D.right
  have hab : A ⊆ Bᶜ := fun _ ha hb => disjoint_left.mp D.apart ha hb
  obtain ⟨C,hC,haC,hCB⟩ := exists_clopen_of_closed_subset_open
    (D.closedLeft.preimage continuous_subtype_val) (D.closedRight.preimage continuous_subtype_val).isOpen_compl hab
  let P := D.left ∪ ((↑) : K → X) '' C
  let Q := D.right ∪ ((↑) : K → X) '' Cᶜ
  have hP : IsClosed P := D.closedLeft.union (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hQ : IsClosed Q := D.closedRight.union (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hPQ : P ⊆ Qᶜ := by
    rintro x (hx | ⟨v,hv,rfl⟩) (hx' | ⟨w,hw,hwx⟩)
    · exact disjoint_left.mp D.apart hx hx'
    · apply hw; apply haC
      change (w : X) ∈ D.left
      rwa [hwx]
    · exact hCB hv hx'
    · exact hw ((Subtype.ext hwx : w = v).symm ▸ hv)
  obtain ⟨L,hL,hPL,hLQ⟩ := normal_exists_closure_subset hP hQ.isOpen_compl hPQ
  have hQL : Q ⊆ (closure L)ᶜ := fun _ hq hl => hLQ hl hq
  obtain ⟨R,hR,hQR,hRL⟩ := normal_exists_closure_subset hQ isClosed_closure.isOpen_compl hQL
  let E : Sides X := ⟨closure L, closure R, isClosed_closure, isClosed_closure,
    disjoint_left.mpr (fun _ hl hr => hRL hr hl)⟩
  refine ⟨E, subset_union_left.trans (hPL.trans (interior_maximal subset_closure hL)),
    subset_union_left.trans (hQR.trans (interior_maximal subset_closure hR)), ?_⟩
  intro x hx
  let v : K := ⟨x,hx⟩
  by_cases hv : v ∈ C
  · exact Or.inl (subset_closure (hPL (Or.inr ⟨v,hv,rfl⟩)))
  · exact Or.inr (subset_closure (hQR (Or.inr ⟨v,hv,rfl⟩)))

private lemma separate {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    (D : Sides X) (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hzero : ∀ n, TotallyDisconnectedSpace (K n))
    (cover : ∀ x, x ∈ D.left ∨ x ∈ D.right ∨ ∃ n, x ∈ K n) :
    ∃ U : Set X, IsClopen U ∧ D.left ⊆ U ∧ D.right ⊆ Uᶜ := by
  classical
  have step (n : ℕ) (p : Sides X) := @enlarge X _ _ _ p (K n) (hK n) (hzero n)
  let P : ℕ → Sides X := Nat.rec D (fun n p => (step n p).choose)
  have hp (n : ℕ) : (P n).left ⊆ interior (P (n+1)).left ∧
      (P n).right ⊆ interior (P (n+1)).right ∧ K n ⊆ (P (n+1)).left ∪ (P (n+1)).right :=
    (step n (P n)).choose_spec
  have hL : Monotone (fun n => (P n).left) :=
    monotone_nat_of_le_succ (fun n => (hp n).1.trans interior_subset)
  have hR : Monotone (fun n => (P n).right) :=
    monotone_nat_of_le_succ (fun n => (hp n).2.1.trans interior_subset)
  let U := ⋃ n, (P n).left
  let V := ⋃ n, (P n).right
  have openSide (S : ℕ → Set X) (hS : ∀ n, S n ⊆ interior (S (n+1))) : IsOpen (⋃ n, S n) := by
    have eq : (⋃ n, S n) = ⋃ n, interior (S n) := by
      apply Subset.antisymm
      · exact iUnion_subset (fun n => (hS n).trans (subset_iUnion (fun k => interior (S k)) (n+1)))
      · exact iUnion_mono (fun n => interior_subset)
    rw [eq]
    exact isOpen_iUnion fun _ => isOpen_interior
  have hu : IsOpen U := openSide _ (fun n => (hp n).1)
  have hv : IsOpen V := openSide _ (fun n => (hp n).2.1)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (P (max i j)).apart (hL (le_max_left _ _) hi) (hR (le_max_right _ _) hj)
  have hcov : ∀ x, x ∈ U ∨ x ∈ V := by
    intro x
    rcases cover x with h | h | ⟨n,hn⟩
    · exact Or.inl (mem_iUnion.mpr ⟨0,h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨0,h⟩)
    · rcases (hp n).2.2 hn with h|h
      · exact Or.inl (mem_iUnion.mpr ⟨n+1,h⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨n+1,h⟩)
  have heq : Uᶜ = V := Set.ext (fun x => ⟨fun hx => (hcov x).resolve_left hx,
    fun hx hy => disjoint_left.mp dis hy hx⟩)
  exact ⟨U, ⟨isOpen_compl_iff.mp (heq ▸ hv), hu⟩, subset_iUnion (fun n => (P n).left) 0,
    fun _ h => disjoint_left.mp dis.symm (mem_iUnion.mpr ⟨0,h⟩)⟩


/-- Every σ-compact neighborhood in a nondegenerate connected metrizable space
contains a nondegenerate compact connected set. -/
theorem compact_connected_subset {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X]
    {U : Set X} (hint : (interior U).Nonempty) (hs : IsSigmaCompact U) :
    ∃ A ⊆ U, IsCompact A ∧ IsConnected A ∧ A.Nontrivial := by
  classical
  obtain ⟨K,hK,hcover⟩ := hs
  by_contra! fail
  have hzero (n : ℕ) : TotallyDisconnectedSpace (K n) := by
    apply totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr
    intro x
    by_contra! hnt
    let A := ((↑) : K n → X) '' connectedComponent x
    have hKU : K n ⊆ U := (subset_iUnion K n).trans hcover.le
    have hAU : A ⊆ U := by rintro _ ⟨y,hy,rfl⟩; exact hKU y.property
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n)
    have hAc : IsCompact A := isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hsA : A.Subsingleton := fail A hAU hAc (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
    exact (hnt.image Subtype.val_injective).not_subsingleton hsA
  obtain ⟨p,hp⟩ := hint
  obtain ⟨q,hq⟩ := exists_ne p
  let D : Sides X := ⟨{p}, (interior U)ᶜ ∪ {q}, isClosed_singleton,
    isOpen_interior.isClosed_compl.union isClosed_singleton,
    disjoint_left.mpr (by rintro x (rfl : x = p) (hn | he); exact hn hp; exact hq he.symm)⟩
  have cover (x : X) : x ∈ D.left ∨ x ∈ D.right ∨ ∃ n, x ∈ K n := by
    by_cases hx : x ∈ interior U
    · right; right
      exact mem_iUnion.mp (hcover.symm ▸ interior_subset hx)
    · exact Or.inr (Or.inl (Or.inl hx))
  obtain ⟨V,hV,hpV,hqV⟩ := separate D K hK hzero cover
  have hp' : p ∈ V := hpV rfl
  have hq' : q ∉ V := hqV (Or.inr rfl)
  exact hq' (hV.eq_univ ⟨p,hp'⟩ ▸ mem_univ q)

/-- A compact connected nontrivial subset already implies the exact Erdős witness. -/
theorem witness_of_continuum {n : ℕ} {X A : Set (EuclideanSpace ℝ (Fin n))}
    (hAX : A ⊆ X) (hc : IsCompact A) (ha : IsConnected A) (hnt : A.Nontrivial) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_cases hall : ∀ p : A, ¬ IsPreconnected ({p}ᶜ : Set A)
  · exact Erdos910Cut.witness_of_cut_point_subspace hAX ha hnt hall
  push Not at hall
  obtain ⟨p,hp⟩ := hall
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp ha
  let : Nontrivial A := hnt.coe_sort
  let D : Set A := {p}ᶜ
  obtain ⟨q,hq⟩ := exists_ne p
  have hnc : ¬ IsClosed D := by
    intro h
    have hu := (show IsClopen D from ⟨h, isClosed_singleton.isOpen_compl⟩).eq_univ ⟨q,hq⟩
    exact (show p ∉ D from fun hp' => hp' rfl) (hu ▸ mem_univ p)
  have hdnt : D.Nontrivial := by
    by_contra h
    exact hnc (not_nontrivial_iff.mp h).isClosed
  let B := ((↑) : A → EuclideanSpace ℝ (Fin n)) '' D
  have hBX : B ⊆ X := by rintro _ ⟨v,hv,rfl⟩; exact hAX v.property
  have hb : IsConnected B := (show IsConnected D from ⟨⟨q,hq⟩,hp⟩).image _ continuous_subtype_val.continuousOn
  by_contra! copies
  obtain ⟨eA⟩ := copies A hAX ha hnt
  obtain ⟨eB⟩ := copies B hBX hb (hdnt.image Subtype.val_injective)
  let e : D ≃ₜ A := ((Topology.IsEmbedding.subtypeVal.homeomorphImage D).trans eB).trans eA.symm
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let : CompactSpace D := e.symm.compactSpace
  exact hnc (isCompact_iff_compactSpace.mpr inferInstance).isClosed

/-- Erdős 910(i) holds whenever any nonempty open part of X has a σ-compact
neighborhood in X. This includes all σ-compact Euclidean subsets. -/
theorem witness_of_sigmaCompact_neighborhood {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) {U : Set X}
    (hint : (interior U).Nonempty) (hs : IsSigmaCompact U) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial X := hnt.coe_sort
  obtain ⟨A,_,hK,ha,hn⟩ := compact_connected_subset hint hs
  exact witness_of_continuum (A := ((↑) : X → _) '' A)
    (by rintro _ ⟨v,_,rfl⟩; exact v.property)
    (hK.image continuous_subtype_val) (ha.image _ continuous_subtype_val.continuousOn)
    (hn.image Subtype.val_injective)

/-- Every nondegenerate connected Fσ subset of Euclidean space satisfies Erdős 910(i). -/
theorem witness_of_fsigma {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) (hX : IsGδ Xᶜ) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  obtain ⟨C,hopen,hinter⟩ := hX.eq_iInter_nat
  have hunion : X = ⋃ i, (C i)ᶜ := by rw [← compl_iInter, ← hinter, compl_compl]
  have hs : IsSigmaCompact X := by
    rw [hunion]
    exact isSigmaCompact_iUnion (fun i => (C i)ᶜ) fun i => isSigmaCompact_univ.of_isClosed_subset
      (hopen i).isClosed_compl (subset_univ _)
  obtain ⟨x,hx⟩ := hc.nonempty
  exact witness_of_sigmaCompact_neighborhood hc hnt (U := univ)
    ⟨⟨x,hx⟩, by simp⟩ (isSigmaCompact_iff_isSigmaCompact_univ.mp hs)

end Erdos910SigmaCompact
