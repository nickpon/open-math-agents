import Erdos910CyclicChain

/-! # Compact intervals of unavoidable points when every pair can be separated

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
