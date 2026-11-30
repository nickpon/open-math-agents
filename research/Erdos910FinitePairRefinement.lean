import Erdos910FiniteBoundaryCompact
import Erdos910ConnectivityModel

/-! # Finite refinements of separators and the finite-boundary topology

E. D. Tymchatyn and C.-C. Yang, *Characterizing spaces by disconnection
properties*, Houston J. Math. 30 (2004), Proposition 3.7 and Lemma 3.8.
-/

namespace Erdos910FinitePairRefinement

open Set Topology TopologicalSpace Erdos910FiniteBoundaryCompact

variable {X : Type} [TopologicalSpace X]

/-- An ambient separation of the indicated subspace, with marked points on
opposite sides. The opens may intersect outside the subspace. -/
def SplitsWithin (S : Set X) (a b : X) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
     S ⊆ U ∪ V ∧ S ∩ (U ∩ V) = ∅ ∧ a ∈ U ∧ b ∈ V

/-- The classical Fsω property, in terms of the complement of the separator.
Whenever removing X minus S separates the marked points, a finite subset of
X minus S already separates them. -/
def FiniteRefinement (X : Type) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, ∀ a b : X, SplitsWithin S a b →
    ∃ F : Set X, F.Finite ∧ Disjoint F S ∧ SplitsWithin Fᶜ a b

private theorem split_opens [T1Space X] {F : Set X} (hf : F.Finite) {a b : X}
    (hs : SplitsWithin Fᶜ a b) : ∃ U V : Set X, U ∈ basic X ∧ V ∈ basic X ∧
      Disjoint U V ∧ Fᶜ ⊆ U ∪ V ∧ a ∈ U ∧ b ∈ V := by
  obtain ⟨ha, hb, L, R, hoL, hoR, cov, dis, haL, hbR⟩ := hs
  let U := Fᶜ ∩ L
  let V := Fᶜ ∩ R
  have hU : IsOpen U := hf.isClosed.isOpen_compl.inter hoL
  have hV : IsOpen V := hf.isClosed.isOpen_compl.inter hoR
  have d : Disjoint U V := by
    apply disjoint_left.mpr
    rintro x ⟨hn, hx⟩ ⟨_, hy⟩
    exact Set.notMem_empty _ (dis ▸ (show x ∈ Fᶜ ∩ (L ∩ R) from ⟨hn,hx,hy⟩))
  have hcov : Fᶜ ⊆ U ∪ V := by
    intro x hx
    exact (cov hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  have frontier_small (W Z : Set X) (ho : IsOpen W) (hz : IsOpen Z)
      (hd : Disjoint W Z) (hh : Fᶜ ⊆ W ∪ Z) : (frontier W).Finite := by
    apply hf.subset
    intro y hy
    by_contra hn
    have hw : y ∉ W := by simpa [ho.interior_eq] using hy.2
    have hz' : y ∈ Z := (hh hn).resolve_left hw
    have cl := closure_minimal (disjoint_left.mp hd) hz.isClosed_compl hy.1
    exact cl hz'
  exact ⟨U,V,⟨hU,frontier_small U V hU hV d hcov⟩, ⟨hV,frontier_small V U hV hU d.symm
    (union_comm _ _ ▸ hcov)⟩, d,hcov,⟨ha,haL⟩,⟨hb,hbR⟩⟩

theorem t2_of_finite_refinement [T1Space X] (h : FiniteRefinement X) : T2Space (Rim X) := by
  constructor
  intro x y hne
  let a : X := x
  let b : X := y
  have ne : a ≠ b := hne
  have hs : SplitsWithin {a,b} a b := by
    refine ⟨by simp, by simp, {b}ᶜ, {a}ᶜ, isOpen_compl_singleton, isOpen_compl_singleton, ?_, ?_, ne, ne.symm⟩
    · rintro z (rfl | h)
      · exact Or.inl ne
      · exact Or.inr (show z ≠ a from (show z = b from h).trans_ne ne.symm)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨rfl | h, hb, ha⟩
      · exact ha rfl
      · exact hb h
  obtain ⟨F, hf, _, hab⟩ := h _ _ _ hs
  obtain ⟨U,V,hU,hV,hd,_,ha,hb⟩ := split_opens hf hab
  exact ⟨weakSet U, weakSet V, basic_open hU,basic_open hV,ha,hb,hd⟩

private theorem fine_pre {C : Set X} (h : IsPreconnected C) : IsPreconnected (weakSet C) := by
  let f : X → Rim X := id
  have eq : f '' C = weakSet C := by
    ext z
    exact ⟨fun ⟨x,hx,he⟩ => he ▸ hx, fun hz => ⟨z,hz,rfl⟩⟩
  exact eq ▸ h.image f (fine_to_weak X).continuousOn

theorem same_preconnected [T1Space X] (h : FiniteRefinement X) (S : Set X) :
    IsPreconnected S ↔ IsPreconnected (weakSet S) := by
  constructor
  · intro hs
    exact fine_pre hs
  · intro hs
    by_contra fail
    unfold IsPreconnected at fail
    push Not at fail
    obtain ⟨U,V,hu,hv,hcov,⟨a,ha,haU⟩,⟨b,hb,hbV⟩,hnot⟩ := fail
    have hab : SplitsWithin S a b := ⟨ha,hb,U,V,hu,hv,hcov,hnot,haU,hbV⟩
    obtain ⟨F,hF,hdF,sep⟩ := h _ _ _ hab
    obtain ⟨L,R,hL,hR,hd,hLR,haL,hbR⟩ := split_opens hF sep
    have sub : S ⊆ Fᶜ := fun _ hx hF => disjoint_left.mp hdF hF hx
    obtain ⟨z,_,hzL,hzR⟩ := hs (weakSet L) (weakSet R) (basic_open hL) (basic_open hR)
      (sub.trans hLR) ⟨a,ha,haL⟩ ⟨b,hb,hbR⟩
    exact disjoint_left.mp hd hzL hzR

private theorem shrink_basic [T2Space (Rim X)] (x : X) {O : Set (Rim X)}
    (hO : O ∈ 𝓝 (show Rim X from x)) :
    ∃ U : Set X, U ∈ basic X ∧ x ∈ U ∧ weakSet (closure U) ⊆ O := by
  obtain ⟨_, ⟨⟨V, hV, rfl⟩, hxV⟩, hVO⟩ := (basic_basis X).nhds_hasBasis.mem_iff.mp hO
  have hn : x ∉ frontier V := fun hx => hx.2 (hV.1.interior_eq.symm ▸ hxV)
  have hf : (weakSet (frontier V)).Finite := hV.2
  obtain ⟨A,B,hoA,hoB,sub,hxB,hd⟩ := hf.isCompact.separation_of_notMem hn
  obtain ⟨_, ⟨⟨U, hU, rfl⟩, hxU⟩, hUV⟩ := (basic_basis X).nhds_hasBasis.mem_iff.mp
    ((hoB.inter (basic_open hV)).mem_nhds ⟨hxB,hxV⟩)
  refine ⟨U, hU, hxU, (show closure U ⊆ V from ?_).trans hVO⟩
  intro z hz
  have hsub : U ⊆ V := fun _ h => (hUV h).2
  have hzV := closure_mono hsub hz
  rw [closure_eq_self_union_frontier] at hzV
  apply hzV.resolve_right
  intro h
  have out : U ⊆ (show Set X from Aᶜ) :=
    fun _ hu hA => disjoint_left.mp hd hA (hUV hu).1
  have hAc : IsClosed (show Set X from Aᶜ) := hoA.isClosed_compl.preimage (fine_to_weak X)
  exact closure_minimal out hAc hz (sub h)

theorem weak_regular [T2Space (Rim X)] : RegularSpace (Rim X) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x O hO
  obtain ⟨U,hU,hx,sub⟩ := shrink_basic (show X from x) hO
  exact ⟨weakSet (closure U), Filter.mem_of_superset ((basic_open hU).mem_nhds hx) (show U ⊆ closure U from subset_closure),
    weak_closed_of_finite_frontier isClosed_closure (hU.2.subset frontier_closure_subset),sub⟩

theorem weak_locally_connected [PreconnectedSpace X] [T2Space (Rim X)] :
    LocallyConnectedSpace (Rim X) := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x O hO
  obtain ⟨U,hU,hx,sub⟩ := shrink_basic (show X from x) hO
  obtain ⟨C,_,hF,hC,hnear,hCU⟩ := closed_cell hU hx
  have hbasic : interior C ∈ basic X := ⟨isOpen_interior,hF.subset frontier_interior_subset⟩
  refine ⟨weakSet C, Filter.mem_of_superset ((basic_open hbasic).mem_nhds
    (show (show X from x) ∈ interior C from mem_interior_iff_mem_nhds.mpr hnear)) (show interior C ⊆ C from interior_subset), ?_, hCU.trans sub⟩
  exact fine_pre hC.2


theorem witness {n : ℕ} {A Z : Set (EuclideanSpace ℝ (Fin n))}
    (hzA : Z ⊆ A) (hz : IsConnected Z) (hn : Z.Nontrivial) (refine : FiniteRefinement Z) :
    ∃ Y ⊆ A, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ A) := by
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hz
  let _ : T2Space (Rim Z) := t2_of_finite_refinement refine
  let _ : RegularSpace (Rim Z) := weak_regular
  let _ : T3Space (Rim Z) := ⟨⟩
  let _ : LocallyConnectedSpace (Rim Z) := weak_locally_connected
  let _ : Nontrivial (Rim Z) := hn.coe_sort
  let _ : PreconnectedSpace (Rim Z) := ⟨fine_pre (X := Z) isPreconnected_univ⟩
  let _ : ConnectedSpace (Rim Z) := ⟨inferInstance⟩
  let f : Rim Z → EuclideanSpace ℝ (Fin n) := fun z => (show Z from z).val
  apply Erdos910ConnectivityModel.witness (f := f) (by exact Subtype.val_injective)
    (by rintro _ ⟨z, rfl⟩; exact hzA (show Z from z).property)
  intro S
  let P : Set Z := S
  have eq : Subtype.val '' P = f '' S := rfl
  rw [← eq, IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
  exact same_preconnected refine P

end Erdos910FinitePairRefinement
