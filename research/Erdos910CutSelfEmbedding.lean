import Erdos910CutFusion
import Erdos910CutParameter
import Erdos910CutGate
import Erdos910CutOracle

/-! A self-embedding of the cut locus forced by compact sets of noncut points. -/

namespace Erdos910CutSelfEmbedding
open Set Function Topology TopologicalSpace Erdos910CutPoints

private theorem preperfect_range {K T : Type} [TopologicalSpace K] [TopologicalSpace T]
    {Z : Set K} (pp : Preperfect Z) {g : Z → T} (cg : Continuous g) (ig : Injective g) :
    Preperfect (range g) := by
  rw [preperfect_iff_nhds] at pp ⊢
  rintro _ ⟨x,rfl⟩ U ux
  obtain ⟨W,wu,wo,xw⟩ := mem_nhds_iff.mp (cg.continuousAt ux)
  obtain ⟨V,vo,eq⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp wo
  have xv : x.val ∈ V := (show x ∈ Subtype.val ⁻¹' V by rwa [eq])
  obtain ⟨y,⟨yv,yz⟩,ne⟩ := pp x.val x.property V (vo.mem_nhds xv)
  let t : Z := ⟨y,yz⟩
  exact ⟨g t,⟨wu (eq ▸ (show t ∈ Subtype.val ⁻¹' V from yv)),mem_range_self t⟩,
    fun e => ne (congrArg Subtype.val (ig e))⟩

private theorem transport {T : Type} [TopologicalSpace T] {A : Set T} (e : A ≃ₜ T)
    (x : A) (cut : x.val ∈ cutPoints A) : e x ∈ cutPoints (univ : Set T) := by
  have all : Subtype.val '' (univ : Set A) = A := by simp
  have cutset : cutPoints A = Subtype.val '' cutPoints (univ : Set A) :=
    (congrArg cutPoints all.symm).trans (cutPoints_image IsEmbedding.subtypeVal (univ : Set A))
  obtain ⟨y,hy,eq⟩ := cutset ▸ cut
  have h : e x ∈ e '' cutPoints (univ : Set A) := ⟨y,hy,congrArg e (Subtype.ext eq)⟩
  rwa [← cutPoints_image e.isEmbedding,image_univ,e.surjective.range_eq] at h

/-- In a putative counterexample, an uncountable compact set of noncut points
forces a self-embedding of the intrinsic cut locus whose omitted set contains
a nonempty countable subspace with no isolated points. -/
theorem necessary {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {L : Set X}
    (lc : IsCompact L) (lu : ¬ L.Countable) (avoid : Disjoint L (cutPoints univ))
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∃ j : cutPoints (univ : Set X) → cutPoints (univ : Set X), IsEmbedding j ∧
      ∃ S : Set (cutPoints (univ : Set X)), S.Nonempty ∧ S.Countable ∧ Preperfect S ∧
        Disjoint S (range j) := by
  classical
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp xc
  let _ : Nontrivial X := xn.coe_sort
  let _ : MetricSpace Erdos910CutParameter.Cantor := PiNat.metricSpace (E := fun _ : ℕ => Bool)
  let C := cutPoints (univ : Set X)
  obtain ⟨i,hi,sub,outside⟩ := Erdos910CutParameter.exists_thin_embedding lc lu
  obtain ⟨A,ac,ad,keep,Z,zn,zc,pp,retain,cuts⟩ :=
    Erdos910CutFusion.fuse_preserving i hi outside (Erdos910CutOracle.local_oracle xc xn copies i hi outside)
      Erdos910CutParameter.rich (fun _ _ uo lk sb thin _ zt => Erdos910CutGate.exists_gate uo lk sb thin zt)
  have ca : C ⊆ A := fun p hp => keep (fun pr => disjoint_left.mp avoid (sub pr) hp)
  have old := cutPoints_univ_subset ad ca
  obtain ⟨copy⟩ := copies (Subtype.val '' A) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    (ac.image _ continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial ad).image Subtype.val_injective)
  let e : A ≃ₜ X := (IsEmbedding.subtypeVal.homeomorphImage A).trans copy
  let j : C → C := fun p => ⟨e (inclusion ca p),transport e _ (old p.property)⟩
  have je : IsEmbedding j :=
    (e.isEmbedding.comp (IsEmbedding.inclusion ca)).codRestrict C _
  let a (t : Z) : A := ⟨i t,retain (mem_image_of_mem i (subset_closure t.property))⟩
  let g (t : Z) : C := ⟨e (a t),transport e _ (cuts (mem_image_of_mem i t.property))⟩
  have ae : IsEmbedding a := (hi.comp IsEmbedding.subtypeVal).codRestrict A _
  have ge : IsEmbedding g := (e.isEmbedding.comp ae).codRestrict C _
  let _ : Nonempty Z := zn.to_subtype
  let _ : Countable Z := zc
  refine ⟨j,je,range g,range_nonempty _,countable_range _,preperfect_range pp ge.continuous ge.injective,?_⟩
  rw [disjoint_left]
  rintro _ ⟨t,rfl⟩ ⟨p,eq⟩
  have pe : inclusion ca p = a t := e.injective (congrArg Subtype.val eq)
  have val : p.val = i t := congrArg Subtype.val pe
  exact disjoint_left.mp avoid (sub (mem_range_self t.val)) (val ▸ p.property)

/-- In particular it suffices that every self-embedding of the cut locus be onto. -/
theorem witness {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {L : Set X}
    (lc : IsCompact L) (lu : ¬ L.Countable) (avoid : Disjoint L (cutPoints univ))
    (onto : ∀ j : cutPoints (univ : Set X) → cutPoints (univ : Set X), IsEmbedding j → Surjective j) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_contra! copies
  obtain ⟨j,je,S,⟨s,ss⟩,_,_,dis⟩ := necessary xc xn lc lu avoid copies
  exact disjoint_left.mp dis ss (onto j je s)

end Erdos910CutSelfEmbedding
