import Mathlib

namespace Erdos910Jones
open Set Cardinal TopologicalSpace Topology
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

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane
def graphOf (f : ℝ → Plane) : Set Space := {p | p.2 = f p.1}
def Hits (f : ℝ → Plane) : Prop :=
  ∀ F : Set Space, IsClosed F → 𝔠 ≤ #(Prod.fst '' F) → ∃ x, (x, f x) ∈ F

theorem exists_graph : ∃ f : ℝ → Plane, Hits f := by
  classical
  let S := {F : Set Space | IsClosed F ∧ 𝔠 ≤ #(Prod.fst '' F)}
  let code (F : S) : Opens Space := ⟨F.1ᶜ, F.2.1.isOpen_compl⟩
  have hc : Function.Injective code := fun _ _ h => Subtype.ext (compl_injective (congrArg SetLike.coe h))
  have hs : #S ≤ 𝔠 := (mk_le_of_injective hc).trans mk_opens_le
  obtain ⟨t, ht, hm⟩ := distinct_representatives (fun F : S => Prod.fst '' F.1) (fun F => hs.trans F.2.2)
  have key (F : S) : ∃ y : Plane, (t F, y) ∈ F.1 := by
    obtain ⟨⟨x,y⟩,h,rfl'⟩ := hm F
    exact ⟨y, by simpa only [← rfl'] using h⟩
  choose v hv using key
  let f : ℝ → Plane := Function.extend t v (fun _ => 0)
  exact ⟨f, fun F hF hcard => by
    let i : S := ⟨F,hF,hcard⟩
    exact ⟨t i, by simpa [f, ht.extend_apply] using hv i⟩⟩

theorem intervals_le : #{s : Set ℝ | IsPreconnected s} ≤ 𝔠 := by
  have join {A B : Set (Set ℝ)} (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A ∪ B : Set (Set ℝ)) ≤ 𝔠 :=
    (mk_union_le _ _).trans ((add_le_add ha hb).trans (add_eq_self aleph0_le_continuum).le)
  have unary (g : ℝ → Set ℝ) : #(range g) ≤ 𝔠 := mk_range_le.trans (by rw [mk_real])
  have binary (g : ℝ × ℝ → Set ℝ) : #(range g) ≤ 𝔠 :=
    mk_range_le.trans (by simp [mk_prod, mk_real, mul_eq_self aleph0_le_continuum])
  rw [setOfPred_isPreconnected_eq_of_ordered]
  repeat' first | apply join | apply unary | apply binary
  all_goals exact (mk_singleton _).le.trans (one_le_aleph0.trans aleph0_le_continuum)

theorem count_graph (f : ℝ → Plane) :
    #{s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial} ≤ 𝔠 := by
  let P (s : {s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial}) :
      {s : Set ℝ | IsPreconnected s} :=
    ⟨Prod.fst '' s.1, s.2.2.1.2.image _ continuous_fst.continuousOn⟩
  apply (mk_le_of_injective (f := P) ?_).trans intervals_le
  intro A B he
  have e : Prod.fst '' A.1 = Prod.fst '' B.1 := congrArg Subtype.val he
  have liftset (s t : Set Space) (hs : s ⊆ graphOf f) (ht : t ⊆ graphOf f)
      (hh : Prod.fst '' s ⊆ Prod.fst '' t) : s ⊆ t := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨z,w⟩, hp, hz⟩ := hh ⟨(x,y),h,rfl⟩
    change z = x at hz
    subst z
    have eq : w = y := (ht hp : w = f x).trans (hs h : y = f x).symm
    simpa [eq] using hp
  exact Subtype.ext (Subset.antisymm (liftset _ _ A.2.1 B.2.1 e.le) (liftset _ _ B.2.1 A.2.1 e.ge))

theorem hits_interval {f : ℝ → Plane} (hf : Hits f) (F : Set Space) (hF : IsClosed F)
    {U : Set ℝ} (hU : IsOpen U) (hn : U.Nonempty) (hsub : U ⊆ Prod.fst '' F) :
    ∃ x, (x,f x) ∈ F := by
  obtain ⟨a,b,hab,hi⟩ := hU.exists_Ioo_subset hn
  apply hf F hF
  exact (mk_Ioo_real hab).ge.trans (mk_le_mk_of_subset (hi.trans hsub))

theorem graph_dense {f : ℝ → Plane} (hf : Hits f) : Dense (graphOf f) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨x,y⟩,hp⟩ := hne
  let g (t : ℝ) : Space := (t,y)
  have hcont : Continuous g := continuous_id.prodMk continuous_const
  obtain ⟨a,b,hab,hs⟩ := (hU.preimage hcont).exists_Ioo_subset ⟨x,hp⟩
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  let F : Set Space := Icc c d ×ˢ {y}
  have hcF : IsClosed F := isClosed_Icc.prod isClosed_singleton
  obtain ⟨q,hq⟩ := hits_interval hf F hcF isOpen_Ioo (nonempty_Ioo.mpr hcd)
    (show Ioo c d ⊆ Prod.fst '' F from fun t ht => ⟨(t,y),⟨Ioo_subset_Icc_self ht,rfl⟩,rfl⟩)
  have eq : f q = y := hq.2
  have inU : (q,y) ∈ U := hs ⟨hac.trans_le hq.1.1,hq.1.2.trans_lt hdb⟩
  exact ⟨(q,y),inU,eq.symm⟩

theorem graph_connected {f : ℝ → Plane} (hf : Hits f) : IsConnected (graphOf f) := by
  refine ⟨⟨(0,f 0),rfl⟩, ?_⟩
  intro U V hU hV hcover hmeetU hmeetV
  by_contra hn
  have hd := graph_dense hf
  have disj : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra he
    obtain ⟨q,hq,hX⟩ := hd.inter_open_nonempty _ (hU.inter hV) (nonempty_iff_ne_empty.mpr he)
    exact hn ⟨q,hX,hq⟩
  let A := Prod.fst '' U
  let B := Prod.fst '' V
  have ha : IsOpen A := isOpenMap_fst _ hU
  have hb : IsOpen B := isOpenMap_fst _ hV
  have cover : (univ : Set ℝ) ⊆ A ∪ B := by
    intro t _
    rcases hcover (show (t,f t) ∈ graphOf f from rfl) with h|h
    · exact Or.inl ⟨_,h,rfl⟩
    · exact Or.inr ⟨_,h,rfl⟩
  have neA : (Set.univ ∩ A).Nonempty := by
    obtain ⟨q,_,h⟩ := hmeetU
    exact ⟨q.1,trivial,⟨_,h,rfl⟩⟩
  have neB : (Set.univ ∩ B).Nonempty := by
    obtain ⟨q,_,h⟩ := hmeetV
    exact ⟨q.1,trivial,⟨_,h,rfl⟩⟩
  obtain ⟨q,_,hqab⟩ := isPreconnected_univ A B ha hb cover neA neB
  let F := (U ∪ V)ᶜ
  have sub : A ∩ B ⊆ Prod.fst '' F := by
    rintro t ⟨⟨⟨t₁,u⟩,hu,ht₁⟩,⟨⟨t₂,v⟩,hv,ht₂⟩⟩
    change t₁ = t at ht₁
    change t₂ = t at ht₂
    subst t₁
    subst t₂
    let g (p : Plane) : Space := (t,p)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    by_contra hx
    have cov : Set.univ ⊆ (g ⁻¹' U) ∪ (g ⁻¹' V) := by
      intro p _
      by_contra nc
      exact hx ⟨(t,p),nc,rfl⟩
    obtain ⟨p,_,hpu,hpv⟩ := isPreconnected_univ _ _ (hU.preimage hg) (hV.preimage hg) cov
      ⟨u,trivial,hu⟩ ⟨v,trivial,hv⟩
    exact Set.disjoint_left.mp disj hpu hpv
  obtain ⟨t,ht⟩ := hits_interval hf F (hU.union hV).isClosed_compl (ha.inter hb) ⟨q,hqab⟩ sub
  exact ht (hcover (show (t,f t) ∈ graphOf f from rfl))

end Erdos910Jones
