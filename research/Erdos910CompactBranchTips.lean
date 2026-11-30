import Mathlib

/-! # Collapsing one-point-boundary branches without local connectedness -/

namespace Erdos910CompactBranchTips

open Set Topology Filter

variable {X ι : Type*} [TopologicalSpace X] [T1Space X]

/-- Each pair can be put on opposite sides of some finite separator. -/
def FinitePairSeparation (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ L R : Set X, IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧
    x ∈ L ∧ y ∈ R ∧ (L ∪ R)ᶜ.Finite

/-- Collapsing disjoint branches to their unique boundary points has closed graph
even without local connectedness. -/
theorem closed_graph (hX : FinitePairSeparation X) (U : ι → Set X) (tip : ι → X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsPreconnected (U i))
    (ht : ∀ i, frontier (U i) = {tip i})
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (r : X → X) (hr : ∀ i, EqOn r (fun _ => tip i) (U i))
    (hfix : ∀ x, (∀ i, x ∉ U i) → r x = x) :
    IsClosed {z : X × X | r z.1 = z.2} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  change r x ≠ y at hxy
  by_cases hex : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hex
    rw [hr i hi] at hxy
    refine mem_of_superset (prod_mem_nhds ((ho i).mem_nhds hi)
      (isOpen_compl_singleton.mem_nhds hxy.symm)) ?_
    rintro ⟨w, z⟩ ⟨hw, hz⟩ he
    exact hz (he.symm.trans (hr i hw))
  · push Not at hex
    rw [hfix x hex] at hxy
    obtain ⟨L, R, hL, hR, hdis, hx, hy, hfin⟩ := hX x y hxy
    let B : Set ι := {i | (U i ∩ (L ∪ R)ᶜ).Nonempty ∧ tip i ∈ R}
    have bf : B.Finite := by
      let f (i : B) : ↥((L ∪ R)ᶜ) := ⟨i.property.1.choose, i.property.1.choose_spec.2⟩
      let _ : Finite ↥((L ∪ R)ᶜ) := hfin.to_subtype
      apply finite_coe_iff.mp (Finite.of_injective f ?_)
      intro i j hij
      apply Subtype.ext
      by_contra ne
      have eq : i.property.1.choose = j.property.1.choose := congrArg Subtype.val hij
      exact Set.disjoint_left.mp (hd ne) i.property.1.choose_spec.1
        (eq.symm ▸ j.property.1.choose_spec.1)
    let D := ⋃ i ∈ B, closure (U i)
    have hD : IsClosed D := bf.isClosed_biUnion fun _ _ => isClosed_closure
    have hnD : x ∉ D := by
      intro h
      obtain ⟨i, hi, hxU⟩ := mem_iUnion₂.mp h
      rw [closure_eq_self_union_frontier, ht] at hxU
      have eq : x = tip i := hxU.resolve_left (hex i)
      exact Set.disjoint_left.mp hdis hx (eq.symm ▸ hi.2)
    apply mem_of_superset (prod_mem_nhds ((hL.sdiff hD).mem_nhds ⟨hx, hnD⟩)
      (hR.mem_nhds hy))
    rintro ⟨w, z⟩ ⟨⟨hwL, hwD⟩, hzR⟩ he
    change r w = z at he
    by_cases hw : ∃ i, w ∈ U i
    · obtain ⟨i, hi⟩ := hw
      have htz : tip i = z := (hr i hi).symm.trans he
      have htR : tip i ∈ R := htz.symm ▸ hzR
      have hit : (U i ∩ (L ∪ R)ᶜ).Nonempty := by
        by_contra miss
        have cover : closure (U i) ⊆ L ∪ R := by
          rw [closure_eq_self_union_frontier, ht]
          refine union_subset (fun q hq => ?_) (singleton_subset_iff.mpr (Or.inr htR))
          by_contra hn
          exact miss ⟨q, hq, hn⟩
        have tipMem : tip i ∈ closure (U i) := by
          rw [closure_eq_self_union_frontier, ht]
          exact Or.inr rfl
        have left := (hc i).closure.subset_left_of_subset_union hL hR hdis cover
          ⟨w, subset_closure hi, hwL⟩
        exact Set.disjoint_left.mp hdis (left tipMem) htR
      exact hwD (mem_iUnion₂.mpr ⟨i, ⟨hit, htR⟩, subset_closure hi⟩)
    · push Not at hw
      exact Set.disjoint_left.mp hdis hwL ((hfix w hw).symm.trans he ▸ hzR)

omit [T1Space X] in
/-- A closed-graph self-map is continuous if all values at moved points belong
to one compact set. The fixed points themselves need not be in that set. -/
theorem continuous_of_compact_moved_values (r : X → X)
    (hg : IsClosed {z : X × X | r z.1 = z.2}) {T : Set X} (hT : IsCompact T)
    (hm : ∀ x, r x ≠ x → r x ∈ T) : Continuous r := by
  have hf : IsClosed {z : X | r z = z} :=
    hg.preimage (show Continuous (fun z : X => (z, z)) from continuous_id.prodMk continuous_id)
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hK : IsCompact (T \ O) := hT.inter_right hO.isClosed_compl
  have tube : ({x} : Set X) ×ˢ (T \ O) ⊆ {z : X × X | r z.1 = z.2}ᶜ := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩ he
    exact hy.2 (he ▸ hx)
  obtain ⟨A, V, hoA, _, hxA, hKV, hAV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hg.isOpen_compl tube
  let D := {z : X | r z = z} \ O
  have hd : IsClosed D := hf.sdiff hO
  have hxD : x ∉ D := fun h => h.2 (h.1 ▸ hx)
  apply mem_of_superset ((hoA.sdiff hd).mem_nhds ⟨hxA rfl, hxD⟩)
  rintro y ⟨hyA, hyD⟩
  by_contra h
  have ne : r y ≠ y := fun he => hyD ⟨he, he ▸ h⟩
  exact hAV (show (y, r y) ∈ A ×ˢ V from ⟨hyA, hKV ⟨hm y ne, h⟩⟩) rfl

/-- In a space with finite pair separators, deleting disjoint open connected
branches leaves a preconnected space when their retained tips belong to a
compact set. -/
theorem preconnected_remainder [PreconnectedSpace X] (hX : FinitePairSeparation X)
    (U : ι → Set X) (tip : ι → X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, IsPreconnected (U i)) (ht : ∀ i, frontier (U i) = {tip i})
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (remain : ∀ i j, tip i ∉ U j)
    {T : Set X} (hT : IsCompact T) (inT : ∀ i, tip i ∈ T) :
    IsPreconnected (⋃ i, U i)ᶜ := by
  classical
  let r (x : X) := if h : ∃ i, x ∈ U i then tip h.choose else x
  have branch (i : ι) : EqOn r (fun _ => tip i) (U i) := by
    intro x hx
    have h : ∃ j, x ∈ U j := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (hd ne) h.choose_spec hx
    simp [r, h, he]
  have fix (x : X) (h : ∀ i, x ∉ U i) : r x = x := by simp [r, not_exists.mpr h]
  have hg := closed_graph hX U tip ho hc ht hd r branch fix
  have hr := continuous_of_compact_moved_values r hg hT fun x h => by
    by_contra hn
    by_cases hm : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hm
      exact hn ((branch i hi).symm ▸ inT i)
    · push Not at hm
      exact h (fix x hm)
  have image : range r = (⋃ i, U i)ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩ hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases h : ∃ i, x ∈ U i
      · obtain ⟨i, hi⟩ := h
        have eq : r x = tip i := branch i hi
        exact remain i j (eq ▸ hj)
      · push Not at h
        exact h j (fix x h ▸ hj)
    · intro x hx
      exact ⟨x, fix x (fun i hi => hx (mem_iUnion.mpr ⟨i, hi⟩))⟩
  exact image ▸ isPreconnected_range hr

end Erdos910CompactBranchTips
