import Erdos910SmallSeparator

/-! # A small separator avoiding any prescribed small set in a counterexample -/

namespace Erdos910AvoidingSeparator
open Set Cardinal TopologicalSpace
open scoped Cardinal

variable {T : Type}

theorem large_sdiff {A P : Set T} (ha : 𝔠 ≤ #A) (hp : #P < 𝔠) :
    𝔠 ≤ #↥(A \ P) := by
  by_contra! h
  exact (Cardinal.add_lt_of_lt aleph0_le_continuum h hp).not_ge
    (ha.trans (le_mk_sdiff_add_mk A P))

/-- A connected set containing P can leave continuum many points unused when
every closed separator disjoint from P and every nonempty open set is large. -/
theorem dense_with_large_remainder [TopologicalSpace T] [SecondCountableTopology T] [Nonempty T]
    (P : Set T) (hp : #P < 𝔠)
    (ho : ∀ U : Opens T, (U : Set T).Nonempty → 𝔠 ≤ #(U : Set T))
    (hs : ∀ U V : Opens T, (U : Set T).Nonempty → (V : Set T).Nonempty →
      Disjoint (U : Set T) V → P ⊆ (U : Set T) ∪ V → 𝔠 ≤ #↥((↑U ∪ ↑V : Set T)ᶜ)) :
    ∃ A : Set T, P ⊆ A ∧ Dense A ∧ IsConnected A ∧ 𝔠 ≤ #↥(Aᶜ) := by
  classical
  let I := Opens T × Opens T
  let F (p : I) : Set T :=
    if (p.1 : Set T).Nonempty ∧ (p.2 : Set T).Nonempty ∧ Disjoint (p.1 : Set T) p.2 ∧
      P ⊆ (p.1 : Set T) ∪ p.2 then (↑p.1 ∪ ↑p.2 : Set T)ᶜ
    else if (p.1 : Set T).Nonempty then p.1 else univ
  have hF (p : I) : 𝔠 ≤ #(F p) := by
    dsimp only [F]
    split_ifs with h k
    · exact hs _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact ho _ k
    · exact ho ⊤ univ_nonempty
  have hi : #(I ⊕ ℝ) ≤ 𝔠 := by
    dsimp only [I]
    simp only [mk_sum, mk_prod, lift_id, mk_real]
    grw [Erdos910SmallSeparator.mk_opens_le (X := T)]
    simp [mul_eq_self aleph0_le_continuum, add_eq_self aleph0_le_continuum]
  let V : I ⊕ ℝ → Set T := Sum.elim F (fun _ => univ \ P)
  obtain ⟨f, inj, mem⟩ := Erdos910SmallSeparator.distinct_representatives V (by
    rintro (i | r)
    · exact hi.trans (hF i)
    · exact hi.trans (large_sdiff (ho ⊤ univ_nonempty) hp))
  let A := P ∪ range (fun i : I => f (Sum.inl i))
  have reaches (u v : Opens T) : (F (u,v) ∩ A).Nonempty :=
    ⟨f (Sum.inl (u,v)), mem (Sum.inl (u,v)), Or.inr ⟨_,rfl⟩⟩
  have da : Dense A := by
    apply dense_iff_inter_open.mpr
    intro U hu hne
    let u : Opens T := ⟨U,hu⟩
    simpa [F,u,hne] using reaches u ⊥
  refine ⟨A, subset_union_left, da, ⟨da.nonempty, ?_⟩, ?_⟩
  · intro U V hu hv hc hU hV
    by_contra e
    have hd : Disjoint U V := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨y, hm, ha⟩ := da.inter_open_nonempty _ (hu.inter hv) ⟨x,hx,hy⟩
      exact e ⟨y,ha,hm⟩
    have hP : P ⊆ U ∪ V := subset_union_left.trans hc
    let u : Opens T := ⟨U,hu⟩
    let v : Opens T := ⟨V,hv⟩
    obtain ⟨z, hz, ha⟩ := reaches u v
    have eq : F (u,v) = (U ∪ V)ᶜ := if_pos ⟨hU.mono inter_subset_right,
      hV.mono inter_subset_right,hd,hP⟩
    exact (eq ▸ hz) (hc ha)
  · let reserve (r : ℝ) : ↥(Aᶜ) := ⟨f (Sum.inr r), by
      rintro (h | ⟨i,he⟩)
      · exact (show f (Sum.inr r) ∈ (Set.univ \ P) from mem (Sum.inr r)).2 h
      · cases inj he⟩
    rw [← mk_real]
    exact mk_le_of_injective (f := reserve) fun r s h => Sum.inr.inj (inj (congrArg Subtype.val h))

/-- In any Euclidean counterexample to Erdős 910(i), every set of size strictly
less than the continuum is disjoint from some relatively closed separator of
size strictly less than the continuum. -/
theorem small_separator_avoiding {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    (P : Set X) (hp : #P < 𝔠) :
    ∃ S : Set X, IsClosed S ∧ Disjoint S P ∧ ¬ IsPreconnected Sᶜ ∧ #S < 𝔠 := by
  classical
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  let : Nontrivial X := hn.coe_sort
  by_contra small
  have large (U V : Opens X) (hu : (U : Set X).Nonempty) (hv : (V : Set X).Nonempty)
      (hd : Disjoint (U : Set X) V) (hP : P ⊆ (U : Set X) ∪ V) :
      𝔠 ≤ #↥((↑U ∪ ↑V : Set X)ᶜ) := by
    by_contra! hlt
    apply small
    refine ⟨_, (U.isOpen.union V.isOpen).isClosed_compl, disjoint_left.mpr
      (fun _ hx hy => hx (hP hy)), ?_, hlt⟩
    rw [compl_compl]
    intro hpre
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    obtain ⟨x, -, hx, hy⟩ := hpre U V U.isOpen V.isOpen Subset.rfl
      ⟨a, Or.inl ha, ha⟩ ⟨b, Or.inr hb, hb⟩
    exact Set.disjoint_left.mp hd hx hy
  obtain ⟨A, _, da, ca, size⟩ := dense_with_large_remainder P hp Erdos910SmallSeparator.continuum_le_open large
  let g : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  have gi : Function.Injective g := Subtype.val_injective
  have sub (C : Set X) : g '' C ⊆ X := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have adherent : g '' Aᶜ ⊆ closure (g '' A) := by
    rintro _ ⟨z,_,rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨z,da z,rfl⟩
  have pow : 𝔠 < 2 ^ #↥(g '' Aᶜ) := by
    rw [mk_image_eq gi]
    exact size.trans_lt (cantor _)
  obtain ⟨Y, hYX, hY, hnY, hncopy⟩ := Erdos910Partial.witness_of_many_extensions
    (ca.image g continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial da).image gi) (sub A) (sub Aᶜ)
    (disjoint_image_of_injective gi disjoint_compl_right) adherent pow
  exact hncopy (copies Y hYX hY hnY)


/-- Under CH, preserving connectedness after every countable deletion away from
a fixed countable set forces a witness to Erdős 910(i). -/
theorem witness_of_countable_deletions_under_CH (CH : ℵ₁ = (𝔠 : Cardinal.{0}))
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hc : IsConnected X) (hn : X.Nontrivial)
    (P : Set X) (hp : P.Countable)
    (keep : ∀ D : Set X, Disjoint D P → D.Countable → IsPreconnected Dᶜ) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! copies
  have smallP : #P < 𝔠 := (le_aleph0_iff_set_countable.mpr hp).trans_lt aleph0_lt_continuum
  obtain ⟨S, _, hd, cut, size⟩ := small_separator_avoiding hc hn copies P smallP
  rw [← CH] at size
  exact cut (keep S hd (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp size)))

end Erdos910AvoidingSeparator
