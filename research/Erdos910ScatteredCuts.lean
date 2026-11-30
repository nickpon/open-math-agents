import Erdos910CutGate
import Erdos910CutOracle
import Erdos910CutFusion
import Erdos910CutParameter
import Erdos910AnalyticCuts

/-! A dense-in-itself set of cut points with compact closure in every putative
counterexample to 910(i) containing an uncountable compact subspace. -/

namespace Erdos910ScatteredCuts
open Set Topology TopologicalSpace Function Cardinal MeasureTheory
open scoped Cardinal

private theorem preperfect_lift {K : Type} [TopologicalSpace K] {Z H : Set K} (sub : Z ⊆ H) (pp : Preperfect Z) :
    Preperfect (Subtype.val ⁻¹' Z : Set H) := by
  rw [preperfect_iff_nhds] at pp ⊢
  intro x xz U ux
  obtain ⟨W,wu,wo,xw⟩ := mem_nhds_iff.mp ux
  obtain ⟨V,vo,eq⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp wo
  have xv : x.val ∈ V := (show x ∈ Subtype.val ⁻¹' V by rwa [eq])
  obtain ⟨y,⟨yv,yz⟩,ne⟩ := pp x.val xz V (vo.mem_nhds xv)
  let t : H := ⟨y,sub yz⟩
  exact ⟨t,⟨wu (eq ▸ (show t ∈ Subtype.val ⁻¹' V from yv)),yz⟩,fun e => ne (congrArg Subtype.val e)⟩

private theorem preperfect_image {K T : Type} [TopologicalSpace K] [TopologicalSpace T]
    {g : K → T} (cg : Continuous g) (ig : Injective g) {Z : Set K} (pp : Preperfect Z) :
    Preperfect (g '' Z) := by
  rw [preperfect_iff_nhds] at pp ⊢
  rintro _ ⟨x,xz,rfl⟩ U ux
  obtain ⟨y,⟨yu,yz⟩,ne⟩ := pp x xz (g ⁻¹' U) (cg.continuousAt ux)
  exact ⟨g y,⟨yu,mem_image_of_mem _ yz⟩,fun eq => ne (ig eq)⟩

/-- A putative counterexample containing an uncountable compact subset has a
nonempty countable dense-in-itself set of cut points with compact closure. -/
theorem necessary {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {L : Set X} (lc : IsCompact L) (lu : ¬ L.Countable)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∃ S : Set X, S.Nonempty ∧ S.Countable ∧ Preperfect S ∧ IsCompact (closure S) ∧
      S ⊆ Erdos910CutPoints.cutPoints univ := by
  classical
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp xc
  let _ : Nontrivial X := xn.coe_sort
  let _ : MetricSpace Erdos910CutParameter.Cantor := PiNat.metricSpace (E := fun _ : ℕ => Bool)
  obtain ⟨i,hi,_,outside⟩ := Erdos910CutParameter.exists_thin_embedding lc lu
  obtain ⟨A,ac,ad,Z,zn,zc,pp,retain,cuts⟩ :=
    Erdos910CutFusion.fuse i hi outside (Erdos910CutOracle.local_oracle xc xn copies i hi outside)
      Erdos910CutParameter.rich (fun _ _ uo lc sub thin _ zt => Erdos910CutGate.exists_gate uo lc sub thin zt)
  obtain ⟨copy⟩ := copies (Subtype.val '' A) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    (ac.image _ continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial ad).image Subtype.val_injective)
  let e : A ≃ₜ X := (IsEmbedding.subtypeVal.homeomorphImage A).trans copy
  let C := closure Z
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let g (t : C) := e ⟨i t,retain (mem_image_of_mem i t.property)⟩
  have gc : Continuous g := e.continuous.comp ((hi.continuous.comp continuous_subtype_val).subtype_mk _)
  have gi : Injective g := fun a b eq => Subtype.ext (hi.injective (congrArg Subtype.val (e.injective eq)))
  let B : Set C := Subtype.val ⁻¹' Z
  have bn : B.Nonempty := by obtain ⟨x,xz⟩ := zn; exact ⟨⟨x,subset_closure xz⟩,xz⟩
  have comp : IsCompact (closure (g '' B)) := (isCompact_range gc).of_isClosed_subset
    isClosed_closure (closure_minimal (image_subset_range _ _) (isCompact_range gc).isClosed)
  refine ⟨g '' B,bn.image _,(zc.preimage Subtype.val_injective).image g,
    preperfect_image gc gi (preperfect_lift subset_closure pp),comp,?_⟩
  rintro _ ⟨t,tb,rfl⟩
  let w : A := ⟨i t,retain (mem_image_of_mem i t.property)⟩
  have sw : w ∈ Erdos910CutPoints.cutPoints univ := by
    have h : i t ∈ Erdos910CutPoints.cutPoints A := cuts (mem_image_of_mem i tb)
    have all : Subtype.val '' (univ : Set A) = A := by simp
    rw [← all,Erdos910CutPoints.cutPoints_image IsEmbedding.subtypeVal] at h
    obtain ⟨u,hu,eq⟩ := h
    exact (Subtype.ext eq : u = w) ▸ hu
  have h : e w ∈ e '' Erdos910CutPoints.cutPoints (univ : Set A) := mem_image_of_mem e sw
  rw [← Erdos910CutPoints.cutPoints_image e.isEmbedding,image_univ,e.surjective.range_eq] at h
  exact h

/-- If every nonempty subset of the cut locus has an isolated point, then
a nondegenerate connected Euclidean space with an uncountable compact
subset has a connected subspace of a different homeomorphism type. -/
theorem witness_scattered {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {L : Set X} (lc : IsCompact L) (lu : ¬ L.Countable)
    (scattered : ∀ S : Set X, S ⊆ Erdos910CutPoints.cutPoints univ →
      S.Nonempty → ¬ Preperfect S) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_contra! copies
  obtain ⟨S,sn,_,pp,_,sub⟩ := necessary xc xn lc lu copies
  exact scattered S sub sn pp

/-- Analytic spaces supply the required uncountable compact subset. -/
theorem witness_scattered_analytic {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (ha : AnalyticSet X) (xc : IsConnected X) (xn : X.Nontrivial)
    (scattered : ∀ S : Set X, S ⊆ Erdos910CutPoints.cutPoints univ →
      S.Nonempty → ¬ Preperfect S) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  have unc : ¬ X.Countable := fun h => aleph0_lt_continuum.not_ge
    ((Erdos910Partial.continuum_le_of_connected xc xn).trans h.le_aleph0)
  obtain ⟨f,sub,cf,inj⟩ := Erdos910AnalyticPerfect.cantor_of_analytic ha unc
  let g (a : ℕ → Bool) : X := ⟨f a,sub (mem_range_self a)⟩
  have cg : Continuous g := cf.subtype_mk _
  have ig : Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  apply witness_scattered xc xn (isCompact_range cg) _ scattered
  intro small
  have low : 𝔠 ≤ #(range g) := by rw [Cardinal.mk_range_eq g ig]; simp
  exact aleph0_lt_continuum.not_ge (low.trans small.le_aleph0)

/-- Every countable, completely metrizable subspace is scattered. -/
theorem scattered_of_countable_completelyMetrizable {T : Type} [TopologicalSpace T] {C : Set T}
    [IsCompletelyMetrizableSpace C] (cc : C.Countable) (S : Set T) (sub : S ⊆ C)
    (sn : S.Nonempty) : ¬ Preperfect S := by
  intro pp
  let _ := upgradeIsCompletelyMetrizable C
  have pre := preperfect_lift sub pp
  have non : (Subtype.val ⁻¹' S : Set C).Nonempty := by obtain ⟨x,xs⟩ := sn; exact ⟨⟨x,sub xs⟩,xs⟩
  obtain ⟨g,_,_,gi⟩ := pre.perfect_closure.exists_nat_bool_injection non.closure
  have low : 𝔠 ≤ #(range g) := by rw [Cardinal.mk_range_eq g gi]; simp
  let _ : Countable C := cc
  exact aleph0_lt_continuum.not_ge (low.trans (to_countable (range g)).le_aleph0)

/-- A countable cut locus with countable relative closure is also excluded, even
when the entire ambient Euclidean subspace is incomplete. -/
theorem witness_countable_cutClosure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {L : Set X} (lc : IsCompact L) (lu : ¬ L.Countable)
    (small : (closure (Erdos910CutPoints.cutPoints (univ : Set X))).Countable) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_contra! copies
  obtain ⟨S,sn,_,pp,sc,sub⟩ := necessary xc xn lc lu copies
  let inc : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  have cl := preperfect_image continuous_subtype_val Subtype.val_injective pp
  obtain ⟨g,gs,_,gi⟩ := cl.perfect_closure.exists_nat_bool_injection (sn.image inc).closure
  have within : closure (inc '' S) ⊆ inc '' closure S := closure_minimal (image_mono subset_closure)
    (sc.image continuous_subtype_val).isClosed
  have count := (small.image inc).mono ((gs.trans within).trans (image_mono (closure_mono sub)))
  have low : 𝔠 ≤ #(range g) := by rw [Cardinal.mk_range_eq g gi]; simp
  exact aleph0_lt_continuum.not_ge (low.trans count.le_aleph0)

end Erdos910ScatteredCuts
