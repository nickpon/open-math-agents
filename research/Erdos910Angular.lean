import Erdos910Cut
import Erdos910Partial
import Erdos910SmallSeparator

/-! # The angular restriction on a point-dispersion candidate

In a radial space with dense angular rows, retaining an open dense set of directions
leaves a dense connected subspace. In a hypothetical Erdős counterexample the power
set of each relatively closed nowhere-dense set of occupied directions therefore
has cardinality at most the continuum.
-/

namespace Erdos910Angular
open Set Topology TopologicalSpace Cardinal
open scoped Cardinal

variable {T A : Type} [TopologicalSpace T] [TopologicalSpace A]

/-- Restore the apex to the preimage of an open set of directions. Each retained
point belongs to a clopen angular neighborhood whose restored wing is connected. -/
theorem sector_connected [T1Space T] [PreconnectedSpace T] (p : T)
    (θ : ↥({p}ᶜ : Set T) → A) (hθ : Continuous θ)
    (basis : IsTopologicalBasis {C : Set A | IsClopen C}) {U : Set A} (hu : IsOpen U) :
    IsConnected (insert p (Subtype.val '' (θ ⁻¹' U))) := by
  let f : ↥({p}ᶜ : Set T) → T := Subtype.val
  have ho : IsOpenMap f := isClosed_singleton.isOpen_compl.isOpenMap_subtype_val
  refine ⟨⟨p,mem_insert _ _⟩, isPreconnected_of_forall p ?_⟩
  intro y hy
  rcases hy with he | ⟨w,hw,rfl⟩
  · subst y
    exact ⟨{p},singleton_subset_iff.mpr (mem_insert _ _), rfl, rfl, isConnected_singleton.2⟩
  · obtain ⟨C,hC,hx,hCU⟩ := basis.exists_subset_of_mem_open hw hu
    let V := θ ⁻¹' C
    have hv : IsClopen V := hC.preimage hθ
    have cover : f '' V ∪ f '' Vᶜ = {p}ᶜ := by
      rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
    have disj : Disjoint (f '' V) (f '' Vᶜ) :=
      disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
    refine ⟨insert p (f '' V),insert_subset_insert (image_mono (preimage_mono hCU)),
      mem_insert _ _,Or.inr ⟨w,hx,rfl⟩,?_⟩
    exact Erdos910Cut.restore (ho _ hv.isOpen) (ho _ hv.isClosed.isOpen_compl) disj cover

/-- For a densely embedded polar chart, an open dense set of angles has dense
preimage. Dense rows suffice for the dense-range hypothesis of the chart. -/
theorem dense_chart_preimage {D R : Type} [TopologicalSpace D] [TopologicalSpace R]
    (chart : D → A × R) (hi : IsInducing chart) (hd : DenseRange chart)
    {U : Set A} (hu : IsOpen U) (hdu : Dense U) :
    Dense ((fun x => (chart x).1) ⁻¹' U) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨W,hW,rfl⟩ := hi.isOpen_iff.mp hV
  let Z : Set (A × R) := Prod.fst ⁻¹' U
  have hz : IsOpen Z := hu.preimage continuous_fst
  have hdz : Dense Z := hdu.preimage isOpenMap_fst
  obtain ⟨d,hdw⟩ := hne
  obtain ⟨z,hzw,hzu⟩ := hdz.inter_open_nonempty W hW ⟨chart d,hdw⟩
  obtain ⟨x,hxw,hxu⟩ := hd.exists_mem_open (hW.inter hz) ⟨z,hzw,hzu⟩
  exact ⟨x,hxw,hxu⟩

/-- Every radius containing a dense set of angles implies density of the polar
chart when the radius type records the occupied radii. -/
theorem dense_chart_of_rows {D R : Type} [TopologicalSpace R] (chart : D → A × R)
    (rows : ∀ r : R, Dense ((fun x => (chart x).1) '' {x | (chart x).2 = r})) :
    DenseRange chart := by
  intro ar
  rw [mem_closure_iff]
  intro U hU hu
  obtain ⟨u,v,huo,hvo,hau,hrv,sub⟩ := isOpen_prod_iff.mp hU _ _ hu
  obtain ⟨z,hzu,x,hxr,he⟩ := (rows ar.2).inter_open_nonempty u huo ⟨ar.1,hau⟩
  change (chart x).1 = z at he
  change (chart x).2 = ar.2 at hxr
  exact ⟨chart x, sub ⟨by rwa [he],by rwa [hxr]⟩, x,rfl⟩

/-- Cardinal obstruction to a counterexample with a clopen angular basis.
The direction type A consists of occupied directions, as expressed by surjectivity. -/
theorem power_nowhere_dense_le {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsConnected X) (hn : X.Nontrivial) (p : X)
    (θ : ↥({p}ᶜ : Set X) → A) (hθ : Continuous θ) (onto : Function.Surjective θ)
    (basis : IsTopologicalBasis {C : Set A | IsClopen C})
    (open_dense : ∀ U : Set A, IsOpen U → Dense U → Dense (θ ⁻¹' U))
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {K : Set A} (hk : IsClosed K) (hnw : Dense Kᶜ) : 2 ^ #K ≤ 𝔠 := by
  classical
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX
  let _ : Nontrivial X := hn.coe_sort
  let inc : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  let del : ↥({p}ᶜ : Set X) → X := Subtype.val
  let W := insert p (del '' (θ ⁻¹' Kᶜ))
  have conn : IsConnected W := sector_connected p θ hθ basis hk.isOpen_compl
  have den : Dense W := by
    intro x
    by_cases hx : x = p
    · exact subset_closure (hx ▸ mem_insert _ _)
    · apply closure_mono (subset_insert p _)
      apply image_closure_subset_closure_image continuous_subtype_val
      exact ⟨⟨x,hx⟩,open_dense _ hk.isOpen_compl hnw _,rfl⟩
  have nt := Erdos910SmallSeparator.dense_nontrivial den
  choose witness hw using onto
  let lift (k : K) : X := del (witness k.val)
  let j (k : K) := inc (lift k)
  have hj : Function.Injective j := by
    intro k l h
    have eq : witness k.val = witness l.val := Subtype.ext (Subtype.val_injective h)
    exact Subtype.ext ((hw _).symm.trans ((congrArg θ eq).trans (hw _)))
  have miss (k : K) : lift k ∉ W := by
    rintro (he | ⟨v,hv,he⟩)
    · exact (witness k.val).property he
    · have eq : v = witness k.val := Subtype.ext he
      exact hv (eq ▸ hw _ ▸ k.property)
  have disj : Disjoint (inc '' W) (range j) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨k,he⟩
    exact miss k (Subtype.val_injective he ▸ hx)
  by_contra! large
  have card : 𝔠 < 2 ^ #(range j) := by rwa [mk_range_eq j hj]
  obtain ⟨Y,hy,hyc,hyn,hno⟩ := Erdos910Partial.witness_of_many_extensions
    (conn.image inc continuous_subtype_val.continuousOn) (nt.image Subtype.val_injective)
    (by rintro _ ⟨x,_,rfl⟩; exact x.property) (B := range j) (by rintro _ ⟨k,rfl⟩; exact (lift k).property)
    disj (by rintro _ ⟨k,rfl⟩; exact image_closure_subset_closure_image continuous_subtype_val ⟨lift k,den _,rfl⟩) card
  exact hno (copies Y hy hyc hyn)


/-- Combined obstruction for a densely populated polar chart. -/
theorem power_nowhere_dense_le_of_rows {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsConnected X) (hn : X.Nontrivial) (p : X) {R : Type} [TopologicalSpace R]
    (chart : ↥({p}ᶜ : Set X) → A × R) (hi : IsInducing chart)
    (rows : ∀ r : R, Dense ((fun x => (chart x).1) '' {x | (chart x).2 = r}))
    (onto : Function.Surjective (fun x => (chart x).1))
    (basis : IsTopologicalBasis {C : Set A | IsClopen C})
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {K : Set A} (hk : IsClosed K) (hnw : Dense Kᶜ) : 2 ^ #K ≤ 𝔠 :=
  power_nowhere_dense_le hX hn p _ (continuous_fst.comp hi.continuous) onto basis
    (fun _ h d => dense_chart_preimage chart hi (dense_chart_of_rows chart rows) h d) copies hk hnw

/-- Any closed nowhere-dense cover of the occupied directions in a radial
counterexample requires at least cf(continuum) members. -/
theorem cofinality_le_angular_cover {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsConnected X) (hn : X.Nontrivial) (p : X) {R : Type} [TopologicalSpace R]
    (chart : ↥({p}ᶜ : Set X) → A × R) (hi : IsInducing chart)
    (rows : ∀ r : R, Dense ((fun x => (chart x).1) '' {x | (chart x).2 = r}))
    (angles : Function.Bijective (fun x => (chart x).1))
    (basis : IsTopologicalBasis {C : Set A | IsClopen C})
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {I : Type} (F : I → Set A) (hF : ∀ i, IsClosed (F i)) (hN : ∀ i, Dense (F i)ᶜ)
    (cover : ∀ x, ∃ i, x ∈ F i) : (𝔠 : Cardinal.{0}).ord.cof ≤ #I := by
  classical
  have hcard := Erdos910Partial.continuum_le_of_connected hX hn
  have hinf : Infinite X := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans hcard)
  have single : #↥({p} : Set X) < #X := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le (aleph0_le_continuum.trans hcard)
  have hAng : 𝔠 ≤ #A := by
    have c := mk_le_of_injective angles.1
    rw [mk_compl_of_infinite _ single] at c
    exact hcard.trans c
  choose tag mem using cover
  by_contra! lt
  obtain ⟨i,hl⟩ := infinite_pigeonhole_card tag 𝔠 hAng aleph0_le_continuum lt
  have sub : tag ⁻¹' {i} ⊆ F i := fun x hx => (show tag x = i from hx) ▸ mem x
  have bound := power_nowhere_dense_le_of_rows hX hn p chart hi rows angles.2 basis copies
    (hF i) (hN i)
  exact ((hl.trans (mk_le_mk_of_subset sub)).trans_lt (cantor _)).not_ge bound

#print axioms cofinality_le_angular_cover
#print axioms power_nowhere_dense_le_of_rows

end Erdos910Angular
