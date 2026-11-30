import Erdos910SigmaCompact

/-! Continuum-wise connectedness of connected locally connected completely metrizable spaces. -/

open Set Metric Filter TopologicalSpace
open scoped Topology

namespace Erdos910LocalPolish

private def Net {X : Type} [MetricSpace X] (S : Set X) (r : ℝ) :=
  ∃ T : Set X, T.Finite ∧ S ⊆ ⋃ t ∈ T, ball t r

private lemma net_union {X : Type} [MetricSpace X] {S T : Set X} {r : ℝ}
    (hS : Net S r) (hT : Net T r) : Net (S ∪ T) r := by
  obtain ⟨A,hA,ha⟩ := hS
  obtain ⟨B,hB,hb⟩ := hT
  refine ⟨A ∪ B, hA.union hB, ?_⟩
  intro z hz
  rcases hz with hs | ht
  · obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp (ha hs)
    exact mem_iUnion₂.mpr ⟨c,Or.inl hc,hz⟩
  · obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp (hb ht)
    exact mem_iUnion₂.mpr ⟨c,Or.inr hc,hz⟩

private lemma finite_patch {X : Type} [MetricSpace X] [LocallyConnectedSpace X]
    {V : Set X} (hv : IsOpen V) (hc : IsConnected V) {x y : X} (hx : x ∈ V) (hy : y ∈ V)
    (r : ℝ) (hr : 0 < r) :
    ∃ W ⊆ V, IsOpen W ∧ IsConnected W ∧ x ∈ W ∧ y ∈ W ∧ Net (closure W) r := by
  classical
  let good (W : Set X) := W ⊆ V ∧ IsOpen W ∧ IsConnected W ∧ Net (closure W) r
  have small (z : X) (hz : z ∈ V) : ∃ W, good W ∧ z ∈ W := by
    have hn : V ∩ ball z (r/2) ∈ 𝓝 z :=
      inter_mem (hv.mem_nhds hz) (ball_mem_nhds _ (half_pos hr))
    obtain ⟨W,hw,ho,hzW,hconn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (inferInstance : LocallyConnectedSpace X) z _ hn
    refine ⟨W,⟨hw.trans inter_subset_left,ho,hconn,⟨{z},finite_singleton z,?_⟩⟩,hzW⟩
    rw [biUnion_singleton]
    exact (closure_minimal ((hw.trans inter_subset_right).trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (half_lt_self hr))
  have glue (U W : Set X) (hU : good U) (hW : good W) (hi : (U ∩ W).Nonempty) : good (U ∪ W) := by
    refine ⟨union_subset hU.1 hW.1, hU.2.1.union hW.2.1,hU.2.2.1.union hi hW.2.2.1, ?_⟩
    rw [closure_union]
    exact net_union hU.2.2.2 hW.2.2.2
  let R := ⋃₀ {W : Set X | good W ∧ x ∈ W}
  have ro : IsOpen R := isOpen_sUnion fun W hw => hw.1.2.1
  obtain ⟨Q,hQ,hxQ⟩ := small x hx
  have xr : x ∈ R := mem_sUnion.mpr ⟨Q,⟨hQ,hxQ⟩,hxQ⟩
  have inc : V ⊆ R := hc.2.subset_of_closure_inter_subset ro ⟨x,hx,xr⟩ (by
    rintro z ⟨hz,hzV⟩
    obtain ⟨W,hW,hzW⟩ := small z hzV
    obtain ⟨a,haW,haR⟩ := mem_closure_iff.mp hz W hW.2.1 hzW
    obtain ⟨U,⟨hU,hxU⟩,haU⟩ := mem_sUnion.mp haR
    exact mem_sUnion.mpr ⟨U ∪ W,⟨glue U W hU hW ⟨a,haU,haW⟩,Or.inl hxU⟩,Or.inr hzW⟩)
  obtain ⟨W,⟨hW,hxW⟩,hyW⟩ := mem_sUnion.mp (inc hy)
  exact ⟨W,hW.1,hW.2.1,hW.2.2.1,hxW,hyW,hW.2.2.2⟩

private theorem compact_limit {X : Type} [MetricSpace X] [CompleteSpace X]
    (F : ℕ → Set X) (hd : Antitone F) (hcl : ∀ n, IsClosed (F n))
    (mesh : ∀ r > 0, ∃ n, Net (F n) r) :
    IsCompact (⋂ n, F n) ∧ ∀ O : Set X, IsOpen O → (⋂ n, F n) ⊆ O → ∃ n, F n ⊆ O := by
  classical
  have ht : TotallyBounded (⋂ n, F n) := Metric.totallyBounded_iff.mpr (by
    intro r hr
    obtain ⟨n,T,hT,hinc⟩ := mesh r hr
    exact ⟨T,hT,(iInter_subset F n).trans hinc⟩)
  refine ⟨ht.isCompact_of_isComplete (isClosed_iInter hcl).isComplete, ?_⟩
  intro O hO hcov
  by_contra hall
  have bad (n : ℕ) : ∃ z ∈ F n, z ∉ O := not_subset.mp fun h => hall ⟨n,h⟩
  choose w hw hnot using bad
  have htw : TotallyBounded (range w) := Metric.totallyBounded_iff.mpr (by
    intro r hr
    obtain ⟨n,T,hT,hinc⟩ := mesh r hr
    refine ⟨T ∪ w '' Iio n,hT.union ((finite_Iio n).image w),?_⟩
    rintro _ ⟨i,rfl⟩
    by_cases h : i < n
    · exact mem_iUnion₂.mpr ⟨w i,Or.inr ⟨i,h,rfl⟩,mem_ball_self hr⟩
    · obtain ⟨c,hc,hwc⟩ := mem_iUnion₂.mp (hinc (hd (Nat.le_of_not_gt h) (hw i)))
      exact mem_iUnion₂.mpr ⟨c,Or.inl hc,hwc⟩)
  have hcomp : IsCompact (closure (range w)) := htw.closure.isCompact_of_isComplete isClosed_closure.isComplete
  obtain ⟨z,_,φ,hφ,htend⟩ := hcomp.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  have hz : z ∈ ⋂ n, F n := mem_iInter.mpr (fun n => (hcl n).mem_of_tendsto htend
    (eventually_atTop.mpr ⟨n,fun i hi => hd (hi.trans (hφ.id_le i)) (hw (φ i))⟩))
  exact (hO.isClosed_compl.mem_of_tendsto htend (Eventually.of_forall (fun i => hnot (φ i)))) (hcov hz)


/-- Any two points of a connected locally connected completely metrizable space
lie in a common compact connected subset. -/
theorem continuum_between {X : Type} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    [LocallyConnectedSpace X] [ConnectedSpace X] (x y : X) :
    ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ x ∈ A ∧ y ∈ A := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  let Space := {W : Set X // IsOpen W ∧ IsConnected W ∧ x ∈ W ∧ y ∈ W}
  have next (n : ℕ) (W : Space) :=
    finite_patch W.property.1 W.property.2.1 W.property.2.2.1 W.property.2.2.2
      (1/(n+1 : ℝ)) (by positivity)
  let stage (n : ℕ) (W : Space) : Space := ⟨(next n W).choose, (next n W).choose_spec.2.1,
    (next n W).choose_spec.2.2.1,(next n W).choose_spec.2.2.2.1,(next n W).choose_spec.2.2.2.2.1⟩
  let W : ℕ → Space := Nat.rec ⟨univ,isOpen_univ,isConnected_univ,mem_univ x,mem_univ y⟩ stage
  let F (n : ℕ) := closure (W n).val
  have hd : Antitone F := antitone_nat_of_succ_le (fun n => closure_mono (next n (W n)).choose_spec.1)
  have hmesh (r : ℝ) (hr : 0 < r) : ∃ n, Net (F n) r := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨T,hT,hcov⟩ := (next n (W n)).choose_spec.2.2.2.2.2
    refine ⟨n+1,T,hT,hcov.trans ?_⟩
    exact iUnion₂_mono fun t _ => ball_subset_ball hn.le
  have hcl (n : ℕ) : IsClosed (F n) := isClosed_closure
  let K := ⋂ n, F n
  have hx : x ∈ K := mem_iInter.mpr fun n => subset_closure (W n).property.2.2.1
  have hy : y ∈ K := mem_iInter.mpr fun n => subset_closure (W n).property.2.2.2
  obtain ⟨hk,shrink⟩ := compact_limit F hd hcl hmesh
  refine ⟨K,hk,⟨⟨x,hx⟩,?_⟩,hx,hy⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hcl)).mpr
  intro U V hu hv hcov dis
  by_cases h : K ⊆ U
  · exact Or.inl h
  right
  obtain ⟨p,hp,hpu⟩ := not_subset.mp h
  have hpv := (hcov hp).resolve_left hpu
  obtain ⟨L,R,hL,hR,hUL,hVR,hdis⟩ := normal_separation hu hv dis
  obtain ⟨n,hn⟩ := shrink (L ∪ R) (hL.union hR) (hcov.trans (union_subset_union hUL hVR))
  have hpre : IsPreconnected (F n) := (W n).property.2.1.2.closure
  have hFR := hpre.subset_right_of_subset_union hL hR hdis hn ⟨p,mem_iInter.mp hp n,hVR hpv⟩
  exact fun a ha => (hcov ha).resolve_left (fun hU => disjoint_left.mp hdis
    (hUL hU) (hFR (mem_iInter.mp ha n)))

/-- A nondegenerate connected locally connected Polish subspace of any Euclidean
set is sufficient for the exact Erdős witness. -/
theorem witness_of_polish_subspace {n : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin n))}
    (hYX : Y ⊆ X) (hc : IsConnected Y) (hnt : Y.Nontrivial)
    [PolishSpace Y] [LocallyConnectedSpace Y] :
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X) := by
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial Y := hnt.coe_sort
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  obtain ⟨C,hcomp,hconn,hx,hy⟩ := continuum_between x y
  have hntC : C.Nontrivial := ⟨x,hx,y,hy,hxy⟩
  exact Erdos910SigmaCompact.witness_of_continuum (A := ((↑) : Y → _) '' C)
    (by rintro _ ⟨v,_,rfl⟩; exact hYX v.property)
    (hcomp.image continuous_subtype_val) (hconn.image _ continuous_subtype_val.continuousOn)
    (hntC.image Subtype.val_injective)

/-- A Polish candidate cannot even have a nonempty relatively open locally
connected region. -/
theorem witness_of_polish_locallyConnected_open {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) [PolishSpace X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) [LocallyConnectedSpace U] :
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X) := by
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial X := hnt.coe_sort
  let : PolishSpace U := hU.polishSpace
  let p : U := ⟨hne.choose,hne.choose_spec⟩
  let C := connectedComponent p
  have ho : IsOpen C := isOpen_connectedComponent
  let : PolishSpace C := ho.polishSpace
  let : LocallyConnectedSpace C := ho.locallyConnectedSpace
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let e : C → X := fun c => c.val.val
  have he : Topology.IsOpenEmbedding e :=
    hU.isOpenEmbedding_subtypeVal.comp ho.isOpenEmbedding_subtypeVal
  let p' : C := ⟨p,mem_connectedComponent⟩
  have hn : (range e).Nontrivial := by
    by_contra h
    have hsin := not_nontrivial_iff.mp h
    have hall := (show IsClopen (range e) from ⟨hsin.isClosed,he.isOpen_range⟩).eq_univ
      ⟨e p',mem_range_self _⟩
    exact (Set.nontrivial_univ (α := X)).not_subsingleton (hall ▸ hsin)
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,hxy⟩ := hn
  obtain ⟨K,hk,hconn,hx,hy⟩ := continuum_between x y
  let f : C → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp he.isEmbedding
  have hnK : K.Nontrivial := ⟨x,hx,y,hy,fun eq => hxy (congrArg e eq)⟩
  exact Erdos910SigmaCompact.witness_of_continuum (A := f '' K)
    (by rintro _ ⟨v,_,rfl⟩; exact (e v).property)
    (hk.image hf.continuous) (hconn.image _ hf.continuous.continuousOn) (hnK.image hf.injective)

end Erdos910LocalPolish
