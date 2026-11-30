import Erdos910Angular
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Separation.Profinite

/-! # A simultaneous Cantor-space coding for a countable family of perfect sets -/

namespace Erdos910SkeletalCoding
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal

abbrev C := ℕ → Bool

/-- At one binary stage, finitely many currently occupied perfect pieces can
all be split by the same clopen Boolean coordinate. -/
private theorem new_bit (P : ℕ → Set C) (hp : ∀ i, Perfect (P i))
    (n : ℕ) (old : Fin n → C(C,Bool)) :
    ∃ f : C(C,Bool), ∀ i ≤ n, ∀ x ∈ P i, ∀ b : Bool,
      ∃ y ∈ P i, (∀ j, old j y = old j x) ∧ f y = b := by
  classical
  let wordMap (x : C) : Fin n → Bool := fun j => old j x
  have cwordMap : Continuous wordMap := continuous_pi (fun i => (old i).continuous)
  let I := {u : Fin (n+1) × (Fin n → Bool) // (wordMap ⁻¹' {u.2} ∩ P u.1).Nonempty}
  let F (u : I × Bool) := wordMap ⁻¹' {u.1.val.2} ∩ P u.1.val.1
  have hinf (u : I × Bool) : (F u).Infinite := by
    obtain ⟨x,hx⟩ := u.1.property
    have ho : IsOpen (wordMap ⁻¹' {u.1.val.2}) := (isOpen_discrete _).preimage cwordMap
    exact Set.Infinite.of_accPt ((hp _).acc.open_inter ho x hx)
  obtain ⟨s,hs,hsF⟩ := Erdos910SmallSeparator.distinct_representatives F (fun u => by
    have _ : Infinite (F u) := (hinf u).to_subtype
    exact (lt_aleph0_of_finite _).le.trans (aleph0_le_mk _))
  let T := range (fun i : I => s (i,true))
  let N := range (fun i : I => s (i,false))
  have hTN : T ⊆ Nᶜ := by
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact Bool.noConfusion (congrArg Prod.snd (hs h))
  obtain ⟨U,hU,hTU,hUN⟩ := exists_clopen_of_closed_subset_open
    (finite_range (fun i : I => s (i,true))).isClosed
    (finite_range (fun i : I => s (i,false))).isClosed.isOpen_compl hTN
  let f : C(C,Bool) := ⟨U.boolIndicator,(continuous_boolIndicator_iff_isClopen _).mpr hU⟩
  refine ⟨f,?_⟩
  intro i hi x hx b
  let k : I := ⟨(⟨i,by omega⟩,wordMap x), ⟨x,rfl,hx⟩⟩
  have hy := hsF (k,b)
  refine ⟨s (k,b), hy.2,fun j => congrFun hy.1 j,?_⟩
  cases b
  · have hnot : s (k,false) ∉ U := fun h => hUN h (mem_range_self k)
    exact (U.notMem_iff_boolIndicator _).mp hnot
  · have hyes : s (k,true) ∈ U := hTU (mem_range_self k)
    exact (U.mem_iff_boolIndicator _).mp hyes

/-- A single continuous Cantor-space map makes every member of a countable
family of nonempty perfect subsets have image with nonempty interior. -/
theorem simultaneous_coding (P : ℕ → Set C) (hp : ∀ i, Perfect (P i))
    (hne : ∀ i, (P i).Nonempty) :
    ∃ h : C → C, Continuous h ∧ ∀ i, (interior (h '' P i)).Nonempty := by
  classical
  let step (n : ℕ) (prev : ∀ j, j < n → C(C,Bool)) : C(C,Bool) :=
    (new_bit P hp n (fun j : Fin n => prev j.val j.isLt)).choose
  let bits : ℕ → C(C,Bool) := Nat.lt_wfRel.wf.fix step
  have bits_eq (n : ℕ) : bits n = step n (fun j _ => bits j) := WellFounded.fix_eq _ _ _
  have split_bit (n i : ℕ) (hi : i ≤ n) (x : C) (hx : x ∈ P i) (b : Bool) :
      ∃ z ∈ P i, (∀ j < n, bits j z = bits j x) ∧ bits n z = b := by
    obtain ⟨z,hz,hprev,hnew⟩ := (new_bit P hp n (fun j : Fin n => bits j)).choose_spec i hi x hx b
    refine ⟨z,hz,fun j hj => hprev ⟨j,hj⟩,?_⟩
    rw [bits_eq n]
    exact hnew
  let h (x : C) (n : ℕ) := bits n x
  have ch : Continuous h := continuous_pi (fun n => (bits n).continuous)
  refine ⟨h,ch,?_⟩
  intro i
  obtain ⟨x0,h0⟩ := hne i
  let V := PiNat.cylinder (h x0) i
  have hv : IsOpen V := PiNat.isOpen_cylinder _ _ _
  have hvsub : V ⊆ h '' P i := by
    intro y hy
    let B (m : ℕ) := P i ∩ h ⁻¹' PiNat.cylinder y m
    have upto (m : ℕ) (hm : m ≤ i) : (B m).Nonempty :=
      ⟨x0,h0,fun j hj => (hy j (hj.trans_le hm)).symm⟩
    have above (m : ℕ) (hm : i ≤ m) : (B m).Nonempty := by
      induction m,hm using Nat.le_induction with
      | base => exact upto i le_rfl
      | succ n hn ih =>
        obtain ⟨x,hx,hmatch⟩ := ih
        obtain ⟨z,hz,hold,hnew⟩ := split_bit n i hn x hx (y n)
        refine ⟨z,hz,?_⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact (hold j hlt).trans (hmatch j hlt)
        · exact hnew
    have nonempty_B (m : ℕ) : (B m).Nonempty := (le_total m i).elim (upto m) (above m)
    have closed_B (m : ℕ) : IsClosed (B m) := by
      apply (hp i).closed.inter
      apply IsClosed.preimage ch
      rw [PiNat.cylinder_eq_pi]
      exact isClosed_set_pi (fun _ _ => isClosed_singleton)
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
      (fun n => inter_subset_inter_right _ (preimage_mono (PiNat.cylinder_anti _ (Nat.le_succ n))))
      nonempty_B (closed_B 0).isCompact closed_B
    have hzB := mem_iInter.mp hz
    refine ⟨z,(hzB 0).1,funext fun n => (hzB (n+1)).2 n (Nat.lt_succ_self n)⟩
  exact ⟨h x0, interior_maximal hvsub hv (PiNat.self_mem_cylinder _ _)⟩

/-- A countable choice of clopen subsets distinguishes all pairs of points
which can be distinguished by any clopen subset. -/
theorem clopen_quotient_map (D : Type) [TopologicalSpace D] [SecondCountableTopology D] :
    ∃ q : D → C, Continuous q ∧ ∀ x y, q x = q y ↔
      ∀ U : Set D, IsClopen U → (x ∈ U ↔ y ∈ U) := by
  classical
  let I := {U : Set D // IsClopen U}
  let _ : Nonempty I := ⟨⟨univ,isClopen_univ⟩⟩
  let box (u : I) : Set (D × D) := u.val ×ˢ u.valᶜ
  let S := ⋃ u, box u
  obtain ⟨v,hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover box
    (fun i => i.property.isOpen.prod i.property.isClosed.isOpen_compl) (by rfl)
  let q (x : D) (n : ℕ) := (v n).val.boolIndicator x
  refine ⟨q,continuous_pi (fun n => (continuous_boolIndicator_iff_isClopen _).mpr (v n).property),?_⟩
  intro x y
  have sep (a b : D) (he : q a = q b) (U : Set D) (hu : IsClopen U) (ha : a ∈ U) : b ∈ U := by
    by_contra hb
    have hs : (a,b) ∈ S := mem_iUnion.mpr ⟨⟨U,hu⟩,ha,hb⟩
    obtain ⟨n,han,hbn⟩ := mem_iUnion.mp (hv hs)
    have eq := congrFun he n
    have ht := ((v n).val.mem_iff_boolIndicator a).mp han
    have hf := ((v n).val.notMem_iff_boolIndicator b).mp hbn
    exact Bool.noConfusion (ht.symm.trans (eq.trans hf))
  constructor
  · exact fun he U hu => ⟨sep x y he U hu,sep y x he.symm U hu⟩
  · intro same
    funext n
    have equiv := same (v n).val (v n).property
    by_cases hx : x ∈ (v n).val
    · exact (((v n).val.mem_iff_boolIndicator _).mp hx).trans
        (((v n).val.mem_iff_boolIndicator _).mp (equiv.mp hx)).symm
    · exact (((v n).val.notMem_iff_boolIndicator _).mp hx).trans
        (((v n).val.notMem_iff_boolIndicator _).mp (fun h => hx (equiv.mpr h))).symm

/-- The simultaneous coding makes the pullback of each dense open set dense
as soon as the original map has uncountable image on each nonempty open set. -/
theorem skeletal_of_locally_uncountable {D : Type} [TopologicalSpace D] [SecondCountableTopology D]
    [Nonempty D] (q : D → C) (hq : Continuous q)
    (rich : ∀ U : Set D, IsOpen U → U.Nonempty → ¬ (q '' U).Countable) :
    ∃ g : D → C, Continuous g ∧ ∀ V : Set C, IsOpen V → Dense V → Dense (g ⁻¹' V) := by
  classical
  have baseNonempty : (countableBasis D).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty D)
    obtain ⟨U,hu,_,_⟩ := (isBasis_countableBasis D).exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨U,hu⟩
  obtain ⟨u,hu⟩ := Set.Countable.exists_surjective baseNonempty (countable_countableBasis D)
  let U (i : ℕ) := (u i).val
  have perfectPiece (i : ℕ) : ∃ P : Set C, Perfect P ∧ P.Nonempty ∧ P ⊆ closure (q '' U i) :=
    exists_perfect_nonempty_of_isClosed_of_not_countable isClosed_closure (fun hc =>
      rich _ (isOpen_of_mem_countableBasis (u i).property)
        (nonempty_of_mem_countableBasis (u i).property) (hc.mono subset_closure))
  choose P hp hne hsub using perfectPiece
  obtain ⟨h,ch,hinter⟩ := simultaneous_coding P hp hne
  refine ⟨h ∘ q,ch.comp hq,?_⟩
  intro V hV dV
  rw [dense_iff_inter_open]
  intro W hW hneW
  obtain ⟨x,hx⟩ := hneW
  obtain ⟨B,hB,_,hBW⟩ := (isBasis_countableBasis D).exists_subset_of_mem_open hx hW
  obtain ⟨i,hi⟩ := hu ⟨B,hB⟩
  have lui : U i = B := congrArg Subtype.val hi
  obtain ⟨y,hy,hVmem⟩ := dV.inter_open_nonempty (interior (h '' P i)) isOpen_interior (hinter i)
  obtain ⟨z,hz,rfl⟩ := interior_subset hy
  obtain ⟨_,hVw,w,hw,rfl⟩ := mem_closure_iff.mp (hsub i hz) (h ⁻¹' V) (hV.preimage ch) hVmem
  exact ⟨w,hBW (lui ▸ hw),hVw⟩

#print axioms simultaneous_coding
#print axioms clopen_quotient_map
#print axioms skeletal_of_locally_uncountable
end Erdos910SkeletalCoding
