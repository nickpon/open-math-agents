import Erdos910LocalCutCreation

/-! Transport compactly supported deletions to a partially deleted connected copy. -/

namespace Erdos910CutOracle
open Set Function Topology TopologicalSpace Erdos910CutPoints

theorem local_oracle {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {K : Type} [MetricSpace K] (i : K → X) (hi : IsEmbedding i) (outside : Dense (range i)ᶜ) :
    ∀ H L : Set K, IsConnected (i '' H)ᶜ → IsCompact L → ¬ L.Countable → Disjoint L H →
      ∃ D ⊆ L, IsConnected (i '' (H ∪ D))ᶜ ∧
        ∃ z ∈ L, i z ∈ cutPoints (i '' (H ∪ D))ᶜ := by
  classical
  intro H L cA cL uL dis
  let _ : Nontrivial X := xn.coe_sort
  let A := (i '' H)ᶜ
  have aDense : Dense A := outside.mono (compl_subset_compl.mpr (image_subset_range _ _))
  obtain ⟨copy⟩ := copies (Subtype.val '' A) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    (cA.image _ continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial aDense).image Subtype.val_injective)
  let e : X ≃ₜ A := copy.symm.trans (IsEmbedding.subtypeVal.homeomorphImage A).symm
  let f : X → X := fun x => (e x).val
  have fe : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have fAll : f '' univ = A := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (e x).property
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have keep (t : L) : i t ∈ A := by
    rintro ⟨h,hH,eq⟩
    exact disjoint_left.mp dis t.property ((hi.injective eq) ▸ hH)
  let g : L → X := fun t => e.symm ⟨i t,keep t⟩
  have fg (t : L) : f (g t) = i t := congrArg Subtype.val (e.apply_symm_apply _)
  have cg : Continuous g :=
    e.symm.continuous.comp ((hi.continuous.comp continuous_subtype_val).subtype_mk keep)
  have gi : Injective g := fun u v eq => Subtype.ext (hi.injective ((fg u).symm.trans ((congrArg f eq).trans (fg v))))
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp cL
  have ug : ¬ (range g).Countable := by
    intro h
    have sub : (univ : Set L) ⊆ g ⁻¹' range g := fun t _ => mem_range_self t
    have count := (h.preimage gi).mono sub
    let _ : Countable L := countable_univ_iff.mp count
    exact uL (to_countable L)
  obtain ⟨P,pc,pd⟩ := exists_countable_dense X
  obtain ⟨D₀,sD,_,cd,z,zK,zcut⟩ := Erdos910LocalCutCreation.exists_deletion xc xn pd pc (isCompact_range cg) ug copies
  let D : Set K := Subtype.val '' (g ⁻¹' D₀)
  have dSub : D ⊆ L := by rintro _ ⟨t,_,rfl⟩; exact t.property
  have imgD : f '' D₀ = i '' D := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨t,ht⟩ := sD hv
      exact ⟨t.val,⟨t,(show g t ∈ D₀ from ht.symm ▸ hv),rfl⟩,(fg t).symm.trans (congrArg f ht)⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨g t,ht,fg t⟩
  have imgC : f '' D₀ᶜ = (i '' (H ∪ D))ᶜ := by
    calc f '' D₀ᶜ = f '' ((univ : Set X) \ D₀) := congrArg (fun s : Set X => f '' s) (by ext; simp)
         _ = f '' univ \ f '' D₀ := image_sdiff fe.injective _ _
         _ = (i '' (H ∪ D))ᶜ := by rw [fAll,imgD,image_union]; ext; simp [A]
  obtain ⟨t,ht⟩ := zK
  refine ⟨D,dSub,imgC ▸ cd.image f fe.continuous.continuousOn,t.val,t.property,?_⟩
  rw [← imgC,cutPoints_image fe]
  exact ⟨z,zcut,(congrArg f ht).symm.trans (fg t)⟩

end Erdos910CutOracle
