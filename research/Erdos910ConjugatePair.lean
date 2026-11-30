import Erdos910CyclicChain

/-! # A connected block with no cut points through two conjugate points -/

namespace Erdos910ConjugatePair

open Set Topology Filter

variable {X : Type*} [TopologicalSpace X]

/-- No third point separates the two marked points. -/
def Conjugate (a b : X) : Prop :=
  ∀ p : X, a ≠ p → b ≠ p → b ∈ connectedComponentIn ({p}ᶜ) a

private structure Branch (a b : X) (U : Set X) : Prop where
  isOpen : IsOpen U
  isConnected : IsConnected U
  oneTip : ∃ p : X, frontier U = {p}
  omitLeft : a ∉ U
  omitRight : b ∉ U

private theorem absorb {S U : Set X} {p : X} (hs : IsPreconnected S)
    (ho : IsOpen U) (hf : frontier U = {p}) (hm : (S ∩ U).Nonempty) (hp : p ∉ S) :
    S ⊆ U := by
  apply hs.subset_of_closure_inter_subset ho hm
  rintro x ⟨hc, hx⟩
  rw [closure_eq_self_union_frontier, hf] at hc
  exact hc.resolve_right (fun h => hp (h ▸ hx))

private theorem tip_mem {S U : Set X} {p : X} (hs : IsPreconnected S)
    (ho : IsOpen U) (hf : frontier U = {p}) (hm : (S ∩ U).Nonempty)
    (hne : ¬ S ⊆ U) : p ∈ S := by
  by_contra h
  exact hne (absorb hs ho hf hm h)

private theorem nested [PreconnectedSpace X] {a b : X} {U V : Set X}
    (hU : Branch a b U) (hV : Branch a b V) (hm : (U ∩ V).Nonempty) :
    U ⊆ V ∨ V ⊆ U := by
  by_contra! h
  obtain ⟨p, hp⟩ := hU.oneTip
  obtain ⟨q, hq⟩ := hV.oneTip
  have hqU := tip_mem hU.isConnected.2 hV.isOpen hq hm h.1
  have hpV := tip_mem hV.isConnected.2 hU.isOpen hp (by rwa [inter_comm]) h.2
  have hh : IsClosed (U ∪ V) := by
    apply closure_subset_iff_isClosed.mp
    rw [closure_union, closure_eq_self_union_frontier U, closure_eq_self_union_frontier V, hp, hq]
    exact union_subset (union_subset subset_union_left
      (singleton_subset_iff.mpr (Or.inr hpV))) (union_subset subset_union_right
      (singleton_subset_iff.mpr (Or.inl hqU)))
  have hall := (show IsClopen (U ∪ V) from ⟨hh, hU.isOpen.union hV.isOpen⟩).eq_univ
    (hU.isConnected.1.mono subset_union_left)
  exact (not_or.mpr ⟨hU.omitLeft, hV.omitLeft⟩) (show a ∈ U ∪ V by rw [hall]; trivial)

private def cell (a b x : X) : Set X := ⋃₀ {U | Branch a b U ∧ x ∈ U}

private theorem mem_cell {a b x z : X} :
    z ∈ cell a b x ↔ ∃ U : Set X, Branch a b U ∧ x ∈ U ∧ z ∈ U := by
  change (∃ U, (_ ∧ _) ∧ _) ↔ _
  aesop

private theorem branch_subset_cell {a b x : X} {U : Set X}
    (hU : Branch a b U) (hx : x ∈ U) : U ⊆ cell a b x :=
  fun _ hy => mem_cell.mpr ⟨U, hU, hx, hy⟩

private theorem cell_absorb [PreconnectedSpace X] {a b x : X} {W : Set X}
    (hw : Branch a b W) (hm : (W ∩ cell a b x).Nonempty) : W ⊆ cell a b x := by
  obtain ⟨z, hz, hzc⟩ := hm
  obtain ⟨V, hv, hxv, hzv⟩ := mem_cell.mp hzc
  rcases nested hw hv ⟨z, hz, hzv⟩ with h | h
  · exact h.trans (branch_subset_cell hv hxv)
  · exact branch_subset_cell hw (h hxv)

private theorem cell_omitLeft (a b x : X) : a ∉ cell a b x := by
  intro h
  obtain ⟨_, hv, _, ha⟩ := mem_cell.mp h
  exact hv.omitLeft ha

private theorem cell_omitRight (a b x : X) : b ∉ cell a b x := by
  intro h
  obtain ⟨_, hv, _, hb⟩ := mem_cell.mp h
  exact hv.omitRight hb

variable [PreconnectedSpace X] [LocallyConnectedSpace X] [T2Space X]

private theorem cell_branch {a b x : X} (hx : x ∈ cell a b x) : Branch a b (cell a b x) := by
  let D := cell a b x
  have hopen : IsOpen D := isOpen_sUnion fun _ h => h.1.isOpen
  have hconn : IsConnected D := ⟨⟨x, hx⟩, isPreconnected_sUnion x _ (fun _ h => h.2)
    (fun _ h => h.1.isConnected.2)⟩
  have hn : D ≠ univ := fun h => cell_omitLeft a b x (show a ∈ D by rw [h]; trivial)
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hconn.1, hn⟩
  have hits (z : X) (hz : z ∈ frontier D) (V : Set X) (hv : IsOpen V) (hzv : z ∈ V) :
      ∃ B : Set X, Branch a b B ∧ x ∈ B ∧ (V ∩ B).Nonempty := by
    obtain ⟨w, hwv, hwd⟩ := mem_closure_iff.mp hz.1 V hv hzv
    obtain ⟨B, hB, hxB, hwB⟩ := mem_cell.mp hwd
    exact ⟨B, hB, hxB, w, hwv, hwB⟩
  have tipUnique (s : X) (hs : s ∈ frontier D) : s = t := by
    by_contra hst
    obtain ⟨U, V, hu, hv, hsu, htv, hd⟩ := t2_separation hst
    obtain ⟨U', hU'U, hoU, hsU, hcU⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) s U (hu.mem_nhds hsu)
    obtain ⟨V', hV'V, hoV, htV, hcV⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) t V (hv.mem_nhds htv)
    obtain ⟨A, hA, hxA, hmeetA⟩ := hits s hs U' hoU hsU
    obtain ⟨B, hB, hxB, hmeetB⟩ := hits t ht V' hoV htV
    have common : ∃ W : Set X, Branch a b W ∧ x ∈ W ∧ A ⊆ W ∧ B ⊆ W := by
      rcases nested hA hB ⟨x, hxA, hxB⟩ with h | h
      · exact ⟨B, hB, hxB, h, Subset.rfl⟩
      · exact ⟨A, hA, hxA, Subset.rfl, h⟩
    obtain ⟨W, hW, hxW, hAW, hBW⟩ := common
    obtain ⟨p, hp⟩ := hW.oneTip
    have miss (z : X) (hz : z ∈ frontier D) : z ∉ W := by
      intro h
      exact hz.2 (hopen.interior_eq.symm ▸ (show z ∈ D from branch_subset_cell hW hxW h))
    have h₁ := tip_mem hcU.2 hW.isOpen hp (hmeetA.mono (inter_subset_inter_right _ hAW))
      (fun h => miss s hs (h hsU))
    have h₂ := tip_mem hcV.2 hW.isOpen hp (hmeetB.mono (inter_subset_inter_right _ hBW))
      (fun h => miss t ht (h htV))
    exact Set.disjoint_left.mp hd (hU'U h₁) (hV'V h₂)
  exact ⟨hopen, hconn, ⟨t, Set.Subset.antisymm (fun s hs => tipUnique s hs)
    (singleton_subset_iff.mpr ht)⟩, cell_omitLeft a b x, cell_omitRight a b x⟩

private def block (a b : X) : Set X := {x | x ∉ cell a b x}

omit [PreconnectedSpace X] [LocallyConnectedSpace X] [T2Space X] in
private theorem block_avoids {a b x y : X} (hx : x ∈ block a b) : x ∉ cell a b y := by
  intro h
  obtain ⟨U, hU, _, hxU⟩ := mem_cell.mp h
  exact hx (branch_subset_cell hU hxU hxU)

private noncomputable def collapse (a b x : X) : X := by
  classical
  exact if h : x ∈ cell a b x then (cell_branch h).oneTip.choose else x

private theorem collapse_eq {a b x : X} (hx : x ∈ block a b) : collapse a b x = x := by
  classical
  simp [collapse, show x ∉ cell a b x from hx]

private theorem frontier_cell {a b x : X} (hx : x ∈ cell a b x) :
    frontier (cell a b x) = {collapse a b x} := by
  classical
  simpa [collapse, hx] using (cell_branch hx).oneTip.choose_spec

private theorem collapse_cell {a b x y : X} (hx : x ∈ cell a b x)
    (hy : y ∈ cell a b x) : collapse a b y = collapse a b x := by
  obtain ⟨U, hU, hxU, hyU⟩ := mem_cell.mp hy
  have hy' := branch_subset_cell hU hyU hyU
  have subxy := cell_absorb (cell_branch hx) ⟨y, hy, hy'⟩
  have subyx := cell_absorb (cell_branch hy') ⟨y, hy', hy⟩
  have he := Subset.antisymm subyx subxy
  exact singleton_injective ((frontier_cell hy').symm.trans
    ((congrArg frontier he).trans (frontier_cell hx)))

private theorem collapse_mem (a b x : X) : collapse a b x ∈ block a b := by
  by_cases hx : x ∈ cell a b x
  · let t := collapse a b x
    have ht : t ∈ frontier (cell a b x) := by rw [frontier_cell hx]; rfl
    intro hbad
    have hB := cell_branch hx
    have hD := cell_branch hbad
    obtain ⟨y, hyD, hyB⟩ := mem_closure_iff.mp ht.1 _ hD.isOpen hbad
    have incl := cell_absorb hD ⟨y, hyD, hyB⟩
    exact ht.2 (hB.isOpen.interior_eq.symm ▸ incl hbad)
  · rwa [collapse_eq (show x ∈ block a b from hx)]

private theorem continuous_collapse (a b : X) : Continuous (collapse a b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ cell a b x
  · apply ContinuousAt.congr (f := fun _ => collapse a b x) continuousAt_const
    filter_upwards [(cell_branch hx).isOpen.mem_nhds hx] with y hy
    exact (collapse_cell hx hy).symm
  · rw [ContinuousAt, collapse_eq (show x ∈ block a b from hx), tendsto_nhds]
    intro U hU hxU
    obtain ⟨V, hVU, ho, hxV, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) x U (hU.mem_nhds hxU)
    filter_upwards [ho.mem_nhds hxV] with y hy
    change collapse a b y ∈ U
    by_cases hy' : y ∈ cell a b y
    · exact hVU (tip_mem hc.2 (cell_branch hy').isOpen (frontier_cell hy')
        ⟨y, hy, hy'⟩ (fun h => block_avoids (show x ∈ block a b from hx) (h hxV)))
    · rw [collapse_eq (show y ∈ block a b from hy')]
      exact hVU hy

private theorem component_tip {p y : X} (h : y ≠ p) :
    frontier (connectedComponentIn ({p}ᶜ) y) = {p} := by
  let U := connectedComponentIn ({p}ᶜ) y
  have ho : IsOpen U := isOpen_compl_singleton.connectedComponentIn
  have hn : U ≠ univ := by
    intro he
    have hm : p ∈ U := by rw [he]; trivial
    exact connectedComponentIn_subset _ y hm rfl
  have hu := nonempty_frontier_iff.mpr ⟨⟨y, mem_connectedComponentIn h⟩, hn⟩
  have sub : frontier U ⊆ {p} := by
    intro z hz
    by_contra hzp
    let V := connectedComponentIn ({p}ᶜ) z
    have hV : IsOpen V := isOpen_compl_singleton.connectedComponentIn
    have hzV : z ∈ V := mem_connectedComponentIn hzp
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hz.1 V hV hzV
    have eq : U = V := (connectedComponentIn_eq hwU).trans (connectedComponentIn_eq hwV).symm
    exact hz.2 (ho.interior_eq.symm ▸ (eq.symm ▸ hzV))
  exact hu.subset_singleton_iff.mp sub

/-- Both marked points lie in a connected subspace with no cut points of its own. -/
theorem exists_cut_free_block {a b : X} (hne : a ≠ b) (hab : Conjugate a b) :
    ∃ C : Set X, a ∈ C ∧ b ∈ C ∧ IsConnected C ∧
      ∀ p ∈ C, IsPreconnected (C \ {p}) := by
  let K := block a b
  have ha : a ∈ K := cell_omitLeft _ _ _
  have hb : b ∈ K := cell_omitRight _ _ _
  have hrange : range (collapse a b) = K := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact collapse_mem a b x
    · intro x hx
      exact ⟨x, collapse_eq hx⟩
  refine ⟨K, ha, hb, ⟨⟨a, ha⟩, hrange ▸ isPreconnected_range (continuous_collapse a b)⟩, ?_⟩
  intro p hp
  obtain ⟨t, ht, htK, ham, hbm⟩ :
      ∃ t : X, t ≠ p ∧ t ∈ K ∧
        (a ≠ p → a ∈ connectedComponentIn ({p}ᶜ) t) ∧
        (b ≠ p → b ∈ connectedComponentIn ({p}ᶜ) t) := by
    by_cases hap : a = p
    · subst p
      exact ⟨b, hne.symm, hb, fun h => (h rfl).elim, fun h => mem_connectedComponentIn h⟩
    · exact ⟨a, hap, ha, fun h => mem_connectedComponentIn h, hab p hap⟩
  let W := connectedComponentIn ({p}ᶜ) t
  have htW : t ∈ W := mem_connectedComponentIn ht
  have hsub : K \ {p} ⊆ W := by
    rintro y ⟨hyK, hyp⟩
    by_contra hyW
    let V := connectedComponentIn ({p}ᶜ) y
    have hyV : y ∈ V := mem_connectedComponentIn hyp
    have excl (z : X) (hz : z ≠ p → z ∈ W) : z ∉ V := by
      intro hzV
      have hn : z ≠ p := connectedComponentIn_subset _ _ hzV
      have eq : V = W := (connectedComponentIn_eq hzV).trans (connectedComponentIn_eq (hz hn)).symm
      exact hyW (eq ▸ hyV)
    have hv : Branch a b V := ⟨isOpen_compl_singleton.connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr hyp, ⟨p, component_tip hyp⟩, excl a ham, excl b hbm⟩
    exact hyK (branch_subset_cell hv hyV hyV)
  have image_eq : collapse a b '' W = K \ {p} := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨collapse_mem a b y, ?_⟩
      have hyn : y ≠ p := connectedComponentIn_subset _ _ hy
      by_cases hy' : y ∈ cell a b y
      · intro hyp
        have hf : frontier (cell a b y) = {p} := (frontier_cell hy').trans (congrArg singleton hyp)
        have hW := absorb isPreconnected_connectedComponentIn (cell_branch hy').isOpen hf
          ⟨y, hy, hy'⟩ (fun hm => connectedComponentIn_subset _ _ hm rfl)
        exact block_avoids htK (hW htW)
      · rwa [collapse_eq (show y ∈ K from hy')]
    · intro y hy
      exact ⟨y, hsub hy, collapse_eq hy.1⟩
  rw [← image_eq]
  exact isPreconnected_connectedComponentIn.image _ (continuous_collapse a b).continuousOn

end Erdos910ConjugatePair
