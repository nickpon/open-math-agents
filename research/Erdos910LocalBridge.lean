import Erdos910InfiniteSeparator
import Erdos910ScatteredCuts

/-! Pointwise local connectedness at countable compact separators. -/

namespace Erdos910LocalBridge
open Set Topology TopologicalSpace Filter Function Erdos910CutPoints

/-- Every neighborhood of a point contains a connected neighborhood of that point.
The smaller neighborhood need not be open. -/
def ConnectedImKleinen {T : Type} [TopologicalSpace T] (x : T) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected V

/-- A countable compact separator with dense complement has a point that locally
separates every sufficiently small neighborhood containing it in its interior. -/
theorem local_bridge {T : Type} [MetricSpace T] [ConnectedSpace T] {S : Set T}
    (sc : IsCompact S) (count : S.Countable) (dense : Dense Sᶜ)
    (bad : ¬ IsPreconnected Sᶜ) :
    ∃ z ∈ S, ∃ W ∈ 𝓝 z, ∀ C ⊆ W, C ∈ 𝓝 z → ¬ IsPreconnected (C \ {z}) := by
  classical
  obtain ⟨U,V,uo,vo,un,vn,uv,cov⟩ := Erdos910Cut.splitOpen sc.isClosed.isOpen_compl bad
  have all : closure U ∪ closure V = univ := by rw [← closure_union,cov,dense.closure_eq]
  let F := closure U ∩ closure V
  have fnon : F.Nonempty := by
    obtain ⟨z,_,zu,zv⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_univ : IsPreconnected (univ : Set T)) (closure U) (closure V)
      isClosed_closure isClosed_closure (by rw [all]) (by simpa using un.closure) (by simpa using vn.closure)
    exact ⟨z,zu,zv⟩
  have uaway : U ⊆ (closure V)ᶜ := by
    intro x xu xc
    obtain ⟨y,yu,yv⟩ := mem_closure_iff.mp xc U uo xu
    exact disjoint_left.mp uv yu yv
  have vaway : V ⊆ (closure U)ᶜ := by
    intro x xv xc
    obtain ⟨y,yv,yu⟩ := mem_closure_iff.mp xc V vo xv
    exact disjoint_left.mp uv yu yv
  have fs : F ⊆ S := by
    rintro x ⟨xu,xv⟩
    by_contra xs
    rcases (cov.symm ▸ (show x ∈ Sᶜ from xs) : x ∈ U ∪ V) with h | h
    · exact uaway h xv
    · exact vaway h xu
  have fc : IsCompact F := sc.of_isClosed_subset (isClosed_closure.inter isClosed_closure) fs
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp fc
  have np := Erdos910ScatteredCuts.scattered_of_countable_completelyMetrizable
    (count.mono fs) F Subset.rfl fnon
  rw [preperfect_iff_nhds] at np
  push Not at np
  obtain ⟨z,zf,W,wn,isol⟩ := np
  refine ⟨z,fs zf,W,wn,?_⟩
  intro C cw cn good
  let A := (closure V)ᶜ
  let B := (closure U)ᶜ
  have cover : C \ {z} ⊆ A ∪ B := by
    rintro x ⟨xc,xz⟩
    by_contra no
    have xu : x ∈ closure U := by by_contra h; exact no (Or.inr h)
    have xv : x ∈ closure V := by by_contra h; exact no (Or.inl h)
    exact xz (isol x ⟨cw xc,by exact ⟨xu,xv⟩⟩)
  obtain ⟨u,uc,uu⟩ := mem_closure_iff_nhds.mp zf.1 C cn
  obtain ⟨v,vc,vv⟩ := mem_closure_iff_nhds.mp zf.2 C cn
  obtain ⟨w,_,wa,wb⟩ := good A B isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl cover
    ⟨u,⟨uc,fun e => uaway uu (e.symm ▸ zf.2)⟩,uaway uu⟩
    ⟨v,⟨vc,fun e => vaway vv (e.symm ▸ zf.1)⟩,vaway vv⟩
  have hw : w ∈ closure U ∪ closure V := all.symm ▸ mem_univ w
  exact hw.elim wb wa

/-- A countable set of cuts of basic components detects all the above local
separations at points where the space is connected im kleinen. -/
theorem countable_detectors {T : Type} [TopologicalSpace T] [SecondCountableTopology T]
    (cc : ∀ C : Set T, IsPreconnected C → (cutPoints C).Countable) :
    ∃ P : Set T, P.Countable ∧ ∀ z : T, ConnectedImKleinen z →
      (∃ W ∈ 𝓝 z, ∀ C ⊆ W, C ∈ 𝓝 z → ¬ IsPreconnected (C \ {z})) → z ∈ P := by
  classical
  obtain ⟨b,bc,_,basis⟩ := exists_countable_basis T
  obtain ⟨D,dc,dd⟩ := exists_countable_dense T
  let P := ⋃ U ∈ b, ⋃ d ∈ D, cutPoints (connectedComponentIn U d)
  refine ⟨P,bc.biUnion (fun U _ => dc.biUnion (fun d _ => cc _ isPreconnected_connectedComponentIn)),?_⟩
  rintro z lc ⟨W,wn,bridge⟩
  obtain ⟨U,ub,zu,uw⟩ := basis.mem_nhds_iff.mp wn
  obtain ⟨V,vn,vu,vp⟩ := lc U ((basis.isOpen ub).mem_nhds zu)
  have zv : z ∈ V := mem_of_mem_nhds vn
  have sub := vp.subset_connectedComponentIn zv vu
  have cn : connectedComponentIn U z ∈ 𝓝 z := mem_of_superset vn sub
  obtain ⟨d,dcpt,dd'⟩ := mem_closure_iff_nhds.mp (dd z) _ cn
  have eq := connectedComponentIn_eq dcpt
  have cut : z ∈ cutPoints (connectedComponentIn U z) :=
    ⟨mem_connectedComponentIn zu,bridge _ ((connectedComponentIn_subset U z).trans uw) cn⟩
  exact mem_biUnion ub (mem_biUnion dd' (eq ▸ cut))

/-- The pointwise local-connectedness case when the original cut locus is countable. -/
theorem witness {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) (small : (cutPoints (univ : Set X)).Countable)
    {K : Set X} (kc : IsCompact K) (ku : ¬ K.Countable) (good : ∀ x ∈ K, ConnectedImKleinen x) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! copies
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp xc
  have cc (C : Set X) (cp : IsPreconnected C) : (cutPoints C).Countable := by
    by_cases non : C.Nontrivial
    · obtain ⟨e₀⟩ := copies (Subtype.val '' C) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
        ((show IsConnected C from ⟨non.nonempty,cp⟩).image _ continuous_subtype_val.continuousOn)
        (non.image Subtype.val_injective)
      let e : X ≃ₜ C := e₀.symm.trans (IsEmbedding.subtypeVal.homeomorphImage C).symm
      let f (x : X) : X := (e x).val
      have fe : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
      have all : f '' univ = C := by
        ext y
        constructor
        · rintro ⟨x,_,rfl⟩
          exact (e x).property
        · intro hy
          exact ⟨e.symm ⟨y,hy⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
      rw [← all,cutPoints_image fe]
      exact small.image _
    · exact (not_nontrivial_iff.mp non).countable.mono (fun _ h => h.1)
  obtain ⟨P,pc,det⟩ := countable_detectors cc
  obtain ⟨Q,qc,qd⟩ := exists_countable_dense X
  obtain ⟨S,sk,avoid,sc,sz,_,sb,_⟩ := Erdos910InfiniteSeparator.necessary xc xn copies
    (small.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum) kc ku (pc.union qc)
  have sd : Dense Sᶜ := qd.mono (fun _ hq hs => disjoint_left.mp avoid hs (Or.inr hq))
  obtain ⟨z,zs,zw⟩ := local_bridge sc sz sd sb
  exact disjoint_left.mp avoid zs (Or.inl (det z (good z (sk zs)) zw))

end Erdos910LocalBridge
