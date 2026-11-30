import Erdos910Partial

/-!
# A small-separator obstruction for Erdős 910(i)

A transfinite system of distinct representatives constructs two disjoint dense
connected subsets whenever every open set and every closed separator is large.
This separation argument also occurs in David Lipham, *Compactifications of
indecomposable topological spaces* (2017), Proposition 2.21 and Lemma 2.22.
-/

namespace Erdos910SmallSeparator

open Set Cardinal TopologicalSpace
open scoped Cardinal

/-- An indexed family with at least as many choices in each fiber as there are
indices admits distinct representatives, without regularity assumptions. -/
theorem distinct_representatives {I X : Type} (F : I → Set X) (h : ∀ i, #I ≤ #(F i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ F i := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt I
  have available (i : I) (g : ∀ j, j < i → X) :
      ∃ x ∈ F i, x ∉ range (fun j : Iio i => g j.1 j.2) := by
    by_contra! hall
    have hle := mk_le_mk_of_subset (show F i ⊆ range (fun j : Iio i => g j.1 j.2) from hall)
    exact ((mk_Iio_lt i hord).trans_le ((h i).trans (hle.trans mk_range_le))).false
  let step (i : I) (g : ∀ j, j < i → X) := (available i g).choose
  let f : I → X := wellFounded_lt.fix step
  have step_eq (i : I) : f i = step i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have properties (i : I) : f i ∈ F i ∧ f i ∉ range (fun j : Iio i => f j.1) := by
    have hx := (available i (fun j _ => f j)).choose_spec
    change step i (fun j _ => f j) ∈ _ ∧ step i (fun j _ => f j) ∉ _ at hx
    rwa [← step_eq i] at hx
  refine ⟨f, ?_, fun i => (properties i).1⟩
  intro i j he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((properties j).2 ⟨⟨i, hlt⟩, he⟩)
  · exact heq
  · exact False.elim ((properties i).2 ⟨⟨j, hgt⟩, he.symm⟩)

/-- Cardinal bound on the family of open sets of a second-countable space. -/
theorem mk_opens_le {X : Type} [TopologicalSpace X] [SecondCountableTopology X] :
    #(Opens X) ≤ 𝔠 := by
  let code (U : Opens X) : Set (countableBasis X) := {b | (b : Set X) ⊆ U}
  have inj : Function.Injective code := by
    intro U V h
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb, hbU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx U.isOpen
      have hm : (⟨b, hb⟩ : countableBasis X) ∈ code U := hbU
      rw [h] at hm
      exact hm hxb
    · intro hx
      obtain ⟨b, hb, hxb, hbV⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx V.isOpen
      have hm : (⟨b, hb⟩ : countableBasis X) ∈ code V := hbV
      rw [← h] at hm
      exact hm hxb
  apply (mk_le_of_injective inj).trans
  rw [mk_set]
  exact power_le_power_left (by norm_num) mk_le_aleph0

/-- Disjoint dense connected sets in the absence of any small barrier. -/
theorem disjoint_dense_connected {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [Nonempty X] (ho : ∀ U : Opens X, (U : Set X).Nonempty → 𝔠 ≤ #(U : Set X))
    (hs : ∀ U V : Opens X, (U : Set X).Nonempty → (V : Set X).Nonempty →
      Disjoint (U : Set X) V → 𝔠 ≤ #↥((↑U ∪ ↑V : Set X)ᶜ)) :
    ∃ A B : Set X, Disjoint A B ∧ Dense A ∧ Dense B ∧ IsConnected A ∧ IsConnected B := by
  classical
  let F (p : Opens X × Opens X) : Set X :=
    if (p.1 : Set X).Nonempty ∧ (p.2 : Set X).Nonempty ∧ Disjoint (p.1 : Set X) p.2 then
      (↑p.1 ∪ ↑p.2 : Set X)ᶜ
    else if (p.1 : Set X).Nonempty then p.1 else univ
  have hsize (p : Opens X × Opens X) : 𝔠 ≤ #(F p) := by
    dsimp only [F]
    split_ifs with h k
    · exact hs _ _ h.1 h.2.1 h.2.2
    · exact ho _ k
    · exact ho ⊤ univ_nonempty
  have hi : #((Opens X × Opens X) × Bool) ≤ 𝔠 := by
    simp only [mk_prod, lift_id]
    grw [mk_opens_le (X := X), show #Bool ≤ 𝔠 by exact mk_le_aleph0.trans aleph0_le_continuum]
    simp [mul_eq_self aleph0_le_continuum]
  obtain ⟨f, hinj, hmem⟩ := distinct_representatives
    (fun i : (Opens X × Opens X) × Bool => F i.1) (fun i => hi.trans (hsize i.1))
  let color (b : Bool) := range (fun p => f (p, b))
  have hdis : Disjoint (color true) (color false) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨p, rfl⟩ ⟨q, he⟩
    have := congrArg Prod.snd (hinj he)
    contradiction
  have hits (b : Bool) (p : Opens X × Opens X) : (F p ∩ color b).Nonempty :=
    ⟨f (p,b), hmem (p,b), ⟨p, rfl⟩⟩
  have dense (b : Bool) : Dense (color b) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    let u : Opens X := ⟨U, hU⟩
    simpa [F, u, hne] using hits b (u, ⊥)
  have conn (b : Bool) : IsConnected (color b) := by
    refine ⟨(dense b).nonempty, ?_⟩
    intro U V hU hV hcov hR hS
    by_contra he
    have hd : Disjoint U V := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨z, hz, hzr⟩ := (dense b).inter_open_nonempty (U ∩ V) (hU.inter hV) ⟨x,hx,hy⟩
      exact he ⟨z,hzr,hz⟩
    have hUn := hR.mono inter_subset_right
    have hVn := hS.mono inter_subset_right
    let u : Opens X := ⟨U,hU⟩
    let v : Opens X := ⟨V,hV⟩
    have hb : ((U ∪ V)ᶜ ∩ color b).Nonempty := by
      have heq : F (u,v) = (U ∪ V)ᶜ := if_pos ⟨hUn,hVn,hd⟩
      rw [← heq]
      exact hits b (u,v)
    obtain ⟨x, hx, hc⟩ := hb
    exact hx (hcov hc)
  exact ⟨_, _, hdis, dense _, dense _, conn _, conn _⟩

/-- Every nonempty open set in a nontrivial connected metric space has at
least continuum many points. -/
theorem continuum_le_open {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X]
    (U : Opens X) (hu : (U : Set X).Nonempty) : 𝔠 ≤ #(U : Set X) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hba⟩ := exists_ne a
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen a ha
  let f (x : X) := dist x a
  have hfb : 0 < f b := dist_pos.mpr hba
  obtain ⟨t, ht, htm⟩ := exists_between (lt_min hr hfb)
  have interval : Icc 0 (f b) ⊆ f '' (univ : Set X) := by
    apply (isConnected_univ.image f (continuous_id.dist continuous_const).continuousOn).isPreconnected.ordConnected.out
    · exact ⟨a, mem_univ _, dist_self a⟩
    · exact ⟨b, mem_univ _, rfl⟩
  have small : Icc 0 t ⊆ f '' (U : Set X) := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := interval ⟨hz.1, hz.2.trans (htm.le.trans (min_le_right _ _))⟩
    exact ⟨x, hball (show f x < r from hz.2.trans_lt (htm.trans_le (min_le_left _ _))), rfl⟩
  rw [← mk_Icc_real ht]
  exact (mk_le_mk_of_subset small).trans mk_image_le

/-- In a nondegenerate Hausdorff space a dense set contains at least two points. -/
theorem dense_nontrivial {X : Type} [TopologicalSpace X] [T1Space X] [Nontrivial X]
    {A : Set X} (ha : Dense A) : A.Nontrivial := by
  apply Set.not_subsingleton_iff.mp
  intro hs
  have hc := hs.closure
  rw [ha.closure_eq] at hc
  exact Set.not_subsingleton_iff.mpr nontrivial_univ hc

/-- Any Euclidean counterexample to Erdős 910(i) has a relatively closed
separator of cardinality strictly below the continuum. -/
theorem small_separator {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∃ S : Set X, IsClosed S ∧ ¬ IsPreconnected Sᶜ ∧ #S < 𝔠 := by
  classical
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial X := hn.coe_sort
  by_contra no_small
  have large (U V : Opens X) (hu : (U : Set X).Nonempty) (hv : (V : Set X).Nonempty)
      (hd : Disjoint (U : Set X) V) : 𝔠 ≤ #↥((↑U ∪ ↑V : Set X)ᶜ) := by
    by_contra! hlt
    apply no_small
    refine ⟨_, (U.isOpen.union V.isOpen).isClosed_compl, ?_, hlt⟩
    rw [compl_compl]
    intro hpre
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    obtain ⟨x, -, hx, hy⟩ := hpre U V U.isOpen V.isOpen Subset.rfl
      ⟨a, Or.inl ha, ha⟩ ⟨b, Or.inr hb, hb⟩
    exact Set.disjoint_left.mp hd hx hy
  obtain ⟨A, B, hd, da, db, ca, cb⟩ := disjoint_dense_connected continuum_le_open large
  have lift_subset (s : Set X) : Subtype.val '' s ⊆ X := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have adherent : Subtype.val '' B ⊆ closure (Subtype.val '' A) := by
    rintro _ ⟨x, -, rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨x, da x, rfl⟩
  obtain ⟨Y, hYX, hY, hnY, hdiff⟩ := Erdos910Partial.witness_of_disjoint_adherent
    (ca.image _ continuous_subtype_val.continuousOn) ((dense_nontrivial da).image Subtype.val_injective)
    (cb.image _ continuous_subtype_val.continuousOn) ((dense_nontrivial db).image Subtype.val_injective)
    (lift_subset A) (lift_subset B) (disjoint_image_of_injective Subtype.val_injective hd) adherent
  exact hdiff (copies Y hYX hY hnY)

end Erdos910SmallSeparator
