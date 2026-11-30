import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R2
import Mathlib



/-! # Unavoidable points of a pair in a locally connected space

The set of points lying in every connected set containing two given points is
compact, with no local compactness or completeness assumption. In a locally
connected Hausdorff space this is the classical separator chain with endpoints
of Whyburn and Lehman.
-/

namespace Erdos910CyclicChain

open Set Topology Filter

variable {X : Type*} [TopologicalSpace X]

def unavoidable (a b : X) : Set X :=
  {z | ∀ C : Set X, IsPreconnected C → a ∈ C → b ∈ C → z ∈ C}

/-- A local property stable under finite overlapping connected unions can be
realized on a connected set joining a given pair. -/
theorem join_in_good_set {S : Set X} (hS : IsPreconnected S)
    (P : Set X → Prop)
    (hlocal : ∀ x ∈ S, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ P V)
    (hunion : ∀ V W : Set X, (V ∩ W).Nonempty → P V → P W → P (V ∪ W))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ C : Set X, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ P C := by
  let R (x y : X) := ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ y ∈ C ∧ P C
  apply hS.induction₂ R _ _ _ ha hb
  · intro x hx
    obtain ⟨V, hV, hc, hP⟩ := hlocal x hx
    filter_upwards [nhdsWithin_le_nhds hV] with y hy
    exact ⟨V, hc, mem_of_mem_nhds hV, hy, hP⟩
  · rintro x y z _ _ _ ⟨V, hv, hx, hy, hPV⟩ ⟨W, hw, hy', hz, hPW⟩
    exact ⟨V ∪ W, hv.union y hy hy' hw, Or.inl hx, Or.inr hz,
      hunion V W ⟨y, hy, hy'⟩ hPV hPW⟩
  · rintro x y _ _ ⟨V, hv, hx, hy, hp⟩
    exact ⟨V, hv, hy, hx, hp⟩

variable [LocallyConnectedSpace X] [T3Space X]

theorem isClosed_unavoidable (a b : X) : IsClosed (unavoidable a b) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ ∀ C : Set X, IsPreconnected C → a ∈ C → b ∈ C → z ∈ C at hz
  push Not at hz
  obtain ⟨S, hS, ha, hb, hz⟩ := hz
  have localGood (x : X) (hx : x ∈ S) :
      ∃ V ∈ 𝓝 x, IsPreconnected V ∧ z ∉ closure V := by
    have hne : x ≠ z := fun h => hz (h ▸ hx)
    obtain ⟨U, hUx, ho, hzU⟩ := exists_mem_nhds_isClosed_subset
      (isOpen_compl_singleton.mem_nhds hne)
    obtain ⟨V, hvU, hv, hxv, hcv⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace X) x U hUx
    exact ⟨V, hv.mem_nhds hxv, hcv.2, fun h =>
      hzU (ho.closure_subset_iff.mpr hvU h) rfl⟩
  obtain ⟨C, hc, hac, hbc, hzc⟩ := join_in_good_set hS
    (fun V => z ∉ closure V) localGood
    (fun V W _ hV hW => by simpa [closure_union] using not_or.mpr ⟨hV, hW⟩) ha hb
  apply mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hzc)
  intro x hx h
  exact hx (subset_closure (h C hc hac hbc))

theorem isCompact_unavoidable [PreconnectedSpace X] (a b : X) :
    IsCompact (unavoidable a b) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  let K := unavoidable a b
  let P (V : Set X) := ∃ F : Finset ι, K ∩ V ⊆ ⋃ i ∈ F, U i
  have localGood (x : X) (_ : x ∈ (univ : Set X)) :
      ∃ V ∈ 𝓝 x, IsPreconnected V ∧ P V := by
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨V, hVU, ho, hxV, hV⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace X) x (U i) ((hU i).mem_nhds hi)
      refine ⟨V, ho.mem_nhds hxV, hV.2, {i}, ?_⟩
      simpa using (inter_subset_right.trans hVU : K ∩ V ⊆ U i)
    · obtain ⟨V, hVK, ho, hxV, hV⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace X) x Kᶜ
            ((isClosed_unavoidable a b).isOpen_compl.mem_nhds hx)
      exact ⟨V, ho.mem_nhds hxV, hV.2, ∅, fun y hy => (hVK hy.2 hy.1).elim⟩
  have unionGood (V W : Set X) (_ : (V ∩ W).Nonempty) (hV : P V) (hW : P W) :
      P (V ∪ W) := by
    obtain ⟨F, hF⟩ := hV
    obtain ⟨G, hG⟩ := hW
    refine ⟨F ∪ G, ?_⟩
    rintro y ⟨hy, hm | hm⟩
    · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hF ⟨hy, hm⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hi, hiy⟩
    · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hG ⟨hy, hm⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_right _ hi, hiy⟩
  obtain ⟨C, hc, ha, hb, F, hF⟩ := join_in_good_set isPreconnected_univ P localGood
    unionGood (a := a) (b := b) (mem_univ a) (mem_univ b)
  exact ⟨F, fun x hx => hF ⟨hx, hx C hc ha hb⟩⟩

end Erdos910CyclicChain


/- # Compact intervals of unavoidable points when every pair can be separated

A minimal interval crossing a proposed separation cannot have an interior
separator. This proves connectedness without constructing an order on it. -/

namespace Erdos910DendriticPair
open Set Topology Erdos910CyclicChain
variable {X : Type*} [TopologicalSpace X]

theorem left_mem (a b : X) : a ∈ unavoidable a b := fun _ _ ha _ => ha
theorem right_mem (a b : X) : b ∈ unavoidable a b := fun _ _ _ hb => hb
theorem interval_mono {a b p q : X} (hp : p ∈ unavoidable a b) (hq : q ∈ unavoidable a b) :
    unavoidable p q ⊆ unavoidable a b :=
  fun _ hz C hc ha hb => hz C hc (hp C hc ha hb) (hq C hc ha hb)

variable [LocallyConnectedSpace X] [T3Space X] [PreconnectedSpace X]

/-- Every component of a puncture accumulates at the removed point. -/
theorem tip_mem {p z : X} (hne : p ≠ z) : z ∈ closure (connectedComponentIn {z}ᶜ p) := by
  let V := connectedComponentIn ({z}ᶜ : Set X) p
  have hv : IsOpen V := isOpen_compl_singleton.connectedComponentIn
  have cv : IsConnected V := isConnected_connectedComponentIn_iff.mpr hne
  have vext : V ⊆ {z}ᶜ := connectedComponentIn_subset _ _
  have vproper : V ≠ univ := fun h => vext (h ▸ mem_univ z) rfl
  obtain ⟨w,hw⟩ := nonempty_frontier_iff.mpr ⟨cv.nonempty,vproper⟩
  have outside : w ∉ V := fun h => hw.2 (by simpa only [hv.interior_eq] using h)
  change z ∈ closure V
  suffices w = z from (congrArg (fun s => s ∈ closure V) this).mp hw.1
  by_contra neq
  have ch := cv.isPreconnected.subset_closure (subset_insert w V)
    (insert_subset hw.1 subset_closure)
  exact outside (ch.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hne))
    (insert_subset neq vext) (mem_insert _ _))

/-- A point separating p and q is strictly between them for the interval operator. -/
theorem strict_separator {p q z : X} (hp : p ≠ z) (hq : q ≠ z)
    (sep : q ∉ connectedComponentIn {z}ᶜ p) :
    z ∈ unavoidable p q ∧ p ∉ unavoidable z q ∧ q ∉ unavoidable p z := by
  have other : p ∉ connectedComponentIn {z}ᶜ q := by
    intro h
    exact sep ((connectedComponentIn_eq h) ▸ mem_connectedComponentIn hq)
  have wing (v : X) (hv : v ≠ z) : IsPreconnected (insert z (connectedComponentIn {z}ᶜ v)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset (tip_mem hv) subset_closure)
  refine ⟨?_,?_,?_⟩
  · intro C hc pC qC
    by_contra bad
    have sub : C ⊆ {z}ᶜ := by
      intro t ht eq
      exact bad ((show t = z from eq) ▸ ht)
    exact sep (hc.subset_connectedComponentIn pC sub qC)
  · intro no
    exact (no _ (wing q hq) (mem_insert _ _) (Or.inr (mem_connectedComponentIn hq))).elim hp other
  · intro no
    exact (no _ (wing p hp) (Or.inr (mem_connectedComponentIn hp)) (mem_insert _ _)).elim hq sep

/-- If every pair admits a third point separating it, its unavoidable set is connected. -/
theorem connected_interval
    (splits : ∀ p q : X, p ≠ q → ∃ z : X, p ≠ z ∧ q ≠ z ∧ q ∉ connectedComponentIn {z}ᶜ p)
    (a b : X) : IsConnected (unavoidable a b) := by
  classical
  refine ⟨⟨a,left_mem _ _⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro P Q cP cQ cover meetP meetQ
  by_contra none
  let K := unavoidable a b
  let S : Set (Set X) := {t | t ⊆ K ∧ ∃ p ∈ P, ∃ q ∈ Q, t = unavoidable p q}
  have interval {t : Set X} (ht : t ∈ S) {p q : X} (hp : p ∈ t) (hq : q ∈ t) :
      unavoidable p q ⊆ t := by
    obtain ⟨_,u,_,v,_,rfl⟩ := ht
    exact interval_mono hp hq
  have bound (C : Set (Set X)) (hC : C ⊆ S) (ch : IsChain (· ⊆ ·) C) (hn : C.Nonempty) :
      ∃ t ∈ S, ∀ v ∈ C, t ⊆ v := by
    let _ : Nonempty C := hn.to_subtype
    have chooseIn (T : Set X) (cl : IsClosed T) (hit : ∀ v ∈ C, (v ∩ T).Nonempty) :
        ∃ p ∈ T, ∀ v ∈ C, p ∈ v := by
      let F (v : C) := v.val ∩ T
      have dir : Directed (· ⊇ ·) F := by
        intro u v
        rcases ch.total u.property v.property with h|h
        · exact ⟨u,Subset.rfl,inter_subset_inter_left _ h⟩
        · exact ⟨v,inter_subset_inter_left _ h,Subset.rfl⟩
      have compact (v : C) : IsCompact (F v) := by
        obtain ⟨_,x,_,y,_,eq⟩ := hC v.property
        exact (eq ▸ isCompact_unavoidable x y).inter_right cl
      obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F dir (fun i => hit _ i.property) compact (fun i => (compact i).isClosed)
      have allF := mem_iInter.mp hw
      exact ⟨w,(allF (Classical.choice (inferInstance : Nonempty C))).2,fun v hv => (allF ⟨v,hv⟩).1⟩
    obtain ⟨p,hp,allP⟩ := chooseIn P cP (by
      intro v hv; obtain ⟨_,x,hx,y,_,rfl⟩ := hC hv; exact ⟨x,left_mem _ _,hx⟩)
    obtain ⟨q,hq,allQ⟩ := chooseIn Q cQ (by
      intro v hv; obtain ⟨_,x,_,y,hy,rfl⟩ := hC hv; exact ⟨y,right_mem _ _,hy⟩)
    have sub (v : Set X) (hv : v ∈ C) := interval (hC hv) (allP v hv) (allQ v hv)
    obtain ⟨v,hv⟩ := hn
    exact ⟨unavoidable p q,⟨(sub v hv).trans (hC hv).1,p,hp,q,hq,rfl⟩,sub⟩
  obtain ⟨p,pK,pP⟩ := meetP
  obtain ⟨q,qK,qQ⟩ := meetQ
  have start : unavoidable p q ∈ S := ⟨interval_mono pK qK,p,pP,q,qQ,rfl⟩
  obtain ⟨m,_,hm⟩ := zorn_superset_nonempty S bound _ start
  obtain ⟨sub,x,hx,y,hy,eq⟩ := hm.prop
  have xK := sub (eq ▸ left_mem x y)
  have yK := sub (eq ▸ right_mem x y)
  have ne : x ≠ y := fun e => none ⟨x,xK,hx,e ▸ hy⟩
  obtain ⟨z,xz,yz,sep⟩ := splits x y ne
  obtain ⟨zm,xx,yy⟩ := strict_separator xz yz sep
  have zK := sub (eq ▸ zm)
  rcases cover zK with h|h
  · have le : unavoidable z y ⊆ m := eq ▸ interval_mono zm (right_mem _ _)
    have back := hm.le_of_le (show unavoidable z y ∈ S from ⟨le.trans sub,z,h,y,hy,rfl⟩) le
    exact xx (back (eq ▸ left_mem _ _))
  · have le : unavoidable x z ⊆ m := eq ▸ interval_mono (left_mem _ _) zm
    have back := hm.le_of_le (show unavoidable x z ∈ S from ⟨le.trans sub,x,hx,z,h,rfl⟩) le
    exact yy (back (eq ▸ right_mem _ _))

end Erdos910DendriticPair


/- # A connected block with no cut points through two conjugate points -/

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

namespace OMA.LocalStructure
open Set Topology TopologicalSpace

theorem dichotomy {T : Type} [TopologicalSpace T] [T3Space T]
    [LocallyConnectedSpace T] [ConnectedSpace T] [Nontrivial T] :
    ∃ A : Set T, IsConnected A ∧ A.Nontrivial ∧ (IsCompact A ∨ ∀ p ∈ A, IsPreconnected (A \ {p})) := by
  classical
  by_cases has : ∃ a b : T, a ≠ b ∧ Erdos910ConjugatePair.Conjugate a b
  · obtain ⟨a,b,ne,conj⟩ := has
    obtain ⟨A,ha,hb,ca,free⟩ := Erdos910ConjugatePair.exists_cut_free_block ne conj
    exact ⟨A,ca,⟨a,ha,b,hb,ne⟩,Or.inr free⟩
  · obtain ⟨a,b,ne⟩ := exists_pair_ne T
    have split (p q : T) (neq : p ≠ q) :
        ∃ z : T, p ≠ z ∧ q ≠ z ∧ q ∉ connectedComponentIn {z}ᶜ p := by
      have no : ¬ Erdos910ConjugatePair.Conjugate p q := fun h => has ⟨p,q,neq,h⟩
      unfold Erdos910ConjugatePair.Conjugate at no
      push Not at no
      exact no
    exact ⟨Erdos910CyclicChain.unavoidable a b,
      Erdos910DendriticPair.connected_interval split a b,
      ⟨a,Erdos910DendriticPair.left_mem _ _,b,Erdos910DendriticPair.right_mem _ _,ne⟩,
      Or.inl (Erdos910CyclicChain.isCompact_unavoidable a b)⟩

end OMA.LocalStructure


theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2.H1 := by
  intro n Z cz nz lz
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp cz
  let _ : Nontrivial Z := nz.coe_sort
  let _ : LocallyConnectedSpace Z := lz
  exact OMA.LocalStructure.dichotomy
