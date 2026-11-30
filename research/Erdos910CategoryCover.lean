import Erdos910SkeletalCoding
import Erdos910WidelyConnected

/-! # A category-cover obstruction for every Euclidean explosion-point candidate

The cardinal conclusion is quantified over all closed nowhere dense covers of Cantor
space. Thus the size of such a cover is at least the cofinality of the continuum.
-/

namespace Erdos910CategoryCover
open Set Function Topology TopologicalSpace Cardinal
open scoped Cardinal
open Erdos910SkeletalCoding

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}

private theorem preimage_bound (hX : IsConnected X) (hn : X.Nontrivial) (p : X)
    (g : ↥({p}ᶜ : Set X) → C) (cg : Continuous g)
    (skel : ∀ U : Set C, IsOpen U → Dense U → Dense (g ⁻¹' U))
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {K : Set C} (hc : IsClosed K) (hd : Dense Kᶜ) : 2 ^ #↥(g ⁻¹' K) ≤ 𝔠 := by
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX
  let _ : Nontrivial X := hn.coe_sort
  let inc : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  let del : ↥({p}ᶜ : Set X) → X := Subtype.val
  let W := insert p (del '' (g ⁻¹' Kᶜ))
  have conn : IsConnected W := Erdos910Angular.sector_connected p g cg
    isTopologicalBasis_isClopen hc.isOpen_compl
  have den : Dense W := by
    intro x
    by_cases hx : x = p
    · exact subset_closure (hx ▸ mem_insert _ _)
    · apply closure_mono (subset_insert p _)
      exact image_closure_subset_closure_image continuous_subtype_val
        ⟨⟨x,hx⟩, skel _ hc.isOpen_compl hd _, rfl⟩
  let A := inc '' W
  have ax : A ⊆ X := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have bound := Erdos910WidelyConnected.power_remainder_le ax
    (conn.image inc continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial den).image Subtype.val_injective) copies
  let j (k : g ⁻¹' K) : ↥((X ∩ closure A) \ A) :=
    ⟨inc (del k.val),⟨(del k.val).property,
      image_closure_subset_closure_image continuous_subtype_val ⟨del k.val,den _,rfl⟩⟩,by
      rintro ⟨x,hx,he⟩
      have eq : x = del k.val := Subtype.val_injective he
      subst x
      rcases hx with he | ⟨w,hw,he⟩
      · exact k.val.property he
      · exact hw ((Subtype.val_injective he : w = k.val) ▸ k.property)⟩
  have inj : Injective j := by
    intro a b he
    have eq : inc (del a.val) = inc (del b.val) := congrArg (fun w : ↥((X ∩ closure A) \ A) => w.val) he
    exact Subtype.ext (Subtype.ext (Subtype.ext eq))
  exact (power_le_power_left (by norm_num) (mk_le_of_injective inj)).trans bound

/-- It suffices that every nonempty open subset of the punctured space contain
uncountably many points that clopens can distinguish pairwise. -/
theorem cofinality_le_cover_of_local_separation (hX : IsConnected X) (hn : X.Nontrivial) (p : X)
    (rich : ∀ U : Set ↥({p}ᶜ : Set X), IsOpen U → U.Nonempty →
      ∃ S ⊆ U, ¬ S.Countable ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ V : Set ↥({p}ᶜ : Set X), IsClopen V ∧ x ∈ V ∧ y ∉ V)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {I : Type} (F : I → Set C) (hF : ∀ i, IsClosed (F i)) (hN : ∀ i, Dense (F i)ᶜ)
    (cover : ∀ x, ∃ i, x ∈ F i) : (𝔠 : Cardinal.{0}).ord.cof ≤ #I := by
  classical
  let D := ↥({p}ᶜ : Set X)
  have hcard := Erdos910Partial.continuum_le_of_connected hX hn
  let _ : Infinite X := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans hcard)
  have single : #↥({p} : Set X) < #X := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le (aleph0_le_continuum.trans hcard)
  have hD : 𝔠 ≤ #D := by change 𝔠 ≤ #↥({p}ᶜ : Set X); rwa [mk_compl_of_infinite _ single]
  let _ : Infinite D := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans hD)
  obtain ⟨q,cq,distinguish⟩ := clopen_quotient_map D
  have richq (U : Set D) (hu : IsOpen U) (hne : U.Nonempty) : ¬ (q '' U).Countable := by
    obtain ⟨S,hs,unc,sep⟩ := rich U hu hne
    have inj : InjOn q S := by
      intro x hx y hy he
      by_contra diff
      obtain ⟨V,hv,hxv,hyv⟩ := sep _ hx _ hy diff
      exact hyv (((distinguish x y).mp he V hv).mp hxv)
    intro hc
    apply unc
    apply le_aleph0_iff_set_countable.mp
    rw [← mk_image_eq_of_injOn _ _ inj]
    exact le_aleph0_iff_set_countable.mpr (hc.mono (image_mono hs))
  obtain ⟨g,cg,skel⟩ := skeletal_of_locally_uncountable q cq richq
  choose tag mem using fun x : D => cover (g x)
  by_contra! lt
  obtain ⟨i,hl⟩ := infinite_pigeonhole_card tag 𝔠 hD aleph0_le_continuum lt
  have sub : tag ⁻¹' {i} ⊆ g ⁻¹' F i := fun x hx => (show tag x = i from hx) ▸ mem x
  have bound := preimage_bound hX hn p g cg skel copies (hF i) (hN i)
  exact ((hl.trans (mk_le_mk_of_subset sub)).trans_lt (cantor _)).not_ge bound

/-- The cofinality obstruction applies in particular when deleting a point leaves
a totally separated space (an explosion point). -/
theorem cofinality_le_cover_of_explosion_point (hX : IsConnected X) (hn : X.Nontrivial) (p : X)
    [TotallySeparatedSpace ↥({p}ᶜ : Set X)]
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {I : Type} (F : I → Set C) (hF : ∀ i, IsClosed (F i)) (hN : ∀ i, Dense (F i)ᶜ)
    (cover : ∀ x, ∃ i, x ∈ F i) : (𝔠 : Cardinal.{0}).ord.cof ≤ #I := by
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX
  let _ : Nontrivial X := hn.coe_sort
  apply cofinality_le_cover_of_local_separation hX hn p _ copies F hF hN cover
  intro U hu hne
  refine ⟨U,Subset.rfl,?_,fun _ _ _ _ ne => exists_isClopen_of_totally_separated ne⟩
  let del : ↥({p}ᶜ : Set X) → X := Subtype.val
  have hop : IsOpenMap del := isClosed_singleton.isOpen_compl.isOpenMap_subtype_val
  have card := Erdos910SmallSeparator.continuum_le_open ⟨del '' U,hop _ hu⟩ (hne.image del)
  change 𝔠 ≤ #(del '' U) at card
  rw [mk_image_eq_of_injOn del U Subtype.val_injective.injOn] at card
  exact fun hc => aleph0_lt_continuum.not_ge (card.trans (le_aleph0_iff_set_countable.mpr hc))

#print axioms cofinality_le_cover_of_local_separation
#print axioms cofinality_le_cover_of_explosion_point
end Erdos910CategoryCover
