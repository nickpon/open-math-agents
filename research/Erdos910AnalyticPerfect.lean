import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Perfect

/-! A compact Cantor subset of every uncountable analytic set. -/

open Set Function Filter Topology
open scoped ENNReal
namespace Erdos910AnalyticPerfect

private theorem supported_piece {S M : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    (f : S → M) (unc : ¬ (range f).Countable) :
    ∃ Z : Set S, IsClosed Z ∧ Z.Nonempty ∧ ∀ V : Set Z, IsOpen V → V.Nonempty →
      ((fun z : Z => f z.val) '' V).Nontrivial := by
  classical
  obtain ⟨b,bc,_,base⟩ := TopologicalSpace.exists_countable_basis S
  let a := {U ∈ b | (f '' U).Countable}
  let W := ⋃ U ∈ a, U
  have wo : IsOpen W := isOpen_biUnion fun U (h : U ∈ a) => base.isOpen h.1
  have wc : (f '' W).Countable := by
    change (f '' (⋃ U ∈ a, U)).Countable
    simp only [image_iUnion]
    exact (bc.mono (sep_subset _ _)).biUnion (fun U (h : U ∈ a) => h.2)
  have znon : Wᶜ.Nonempty := by
    by_contra! nh
    have eq : W = univ := by simpa using nh
    exact unc (by simpa [eq] using wc)
  refine ⟨Wᶜ,wo.isClosed_compl,znon,?_⟩
  intro V vo vn
  obtain ⟨U,uo,eq⟩ := isOpen_induced_iff.mp vo
  obtain ⟨z,zv⟩ := vn
  have zu : z.val ∈ U := by rwa [← eq] at zv
  obtain ⟨J,jb,zj,ju⟩ := base.mem_nhds_iff.mp (uo.mem_nhds zu)
  by_contra bad
  have imgcount := (not_nontrivial_iff.mp bad).countable
  have jc : (f '' J).Countable := by
    apply (wc.union imgcount).mono
    rintro _ ⟨w,wj,rfl⟩
    by_cases h : w ∈ W
    · exact Or.inl (mem_image_of_mem f h)
    · exact Or.inr ⟨⟨w,h⟩,eq ▸ ju wj,rfl⟩
  exact z.property (mem_biUnion (show J ∈ a from ⟨jb,jc⟩) zj)

private theorem tiny_neighborhood {S : Type*} [MetricSpace S] {x : S} {U : Set S}
    (hu : U ∈ 𝓝 x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧ Metric.ediam V ≤ ε := by
  have pos : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  let W := U ∩ Metric.eball x (ε / 2)
  have hW : W ∈ 𝓝 x := inter_mem hu (Metric.eball_mem_nhds x pos)
  obtain ⟨V,vn,vc,vs⟩ := exists_mem_nhds_isClosed_subset hW
  refine ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr vn,
    (vc.closure_subset_iff.mpr interior_subset).trans (vs.trans inter_subset_left),?_⟩
  calc
    Metric.ediam (interior V) ≤ Metric.ediam (Metric.eball x (ε / 2)) :=
      Metric.ediam_mono (interior_subset.trans (vs.trans inter_subset_right))
    _ ≤ 2 * (ε / 2) := Metric.ediam_eball_le
    _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel] <;> norm_num

private theorem split {S M : Type*} [MetricSpace S] [TopologicalSpace M] [T2Space M]
    {f : S → M} (cf : Continuous f)
    (varies : ∀ U : Set S, IsOpen U → U.Nonempty → (f '' U).Nontrivial)
    {U : Set S} (uo : IsOpen U) (un : U.Nonempty) {ε : ℝ≥0∞} (hp : 0 < ε) :
    ∃ V W : Set S, (IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U ∧ Metric.ediam V ≤ ε) ∧
      (IsOpen W ∧ W.Nonempty ∧ closure W ⊆ U ∧ Metric.ediam W ≤ ε) ∧
      Disjoint (f '' V) (f '' W) := by
  obtain ⟨_,⟨x,xu,rfl⟩,_,⟨y,yu,rfl⟩,ne⟩ := varies U uo un
  obtain ⟨A,B,ao,bo,xa,yb,ab⟩ := t2_separation ne
  obtain ⟨V,vo,xv,vsub,vd⟩ := tiny_neighborhood
    ((uo.inter (ao.preimage cf)).mem_nhds ⟨xu,xa⟩) hp
  obtain ⟨W,wo,yw,wsub,wd⟩ := tiny_neighborhood
    ((uo.inter (bo.preimage cf)).mem_nhds ⟨yu,yb⟩) hp
  refine ⟨V,W,⟨vo,⟨x,xv⟩,vsub.trans inter_subset_left,vd⟩,
    ⟨wo,⟨y,yw⟩,wsub.trans inter_subset_left,wd⟩,ab.mono ?_ ?_⟩
  · rintro _ ⟨s,sv,rfl⟩
    exact (vsub (subset_closure sv)).2
  · rintro _ ⟨s,sw,rfl⟩
    exact (wsub (subset_closure sw)).2

private theorem cantor_image {S M : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]
    [TopologicalSpace M] [T2Space M] {f : S → M} (cf : Continuous f)
    (varies : ∀ U : Set S, IsOpen U → U.Nonempty → (f '' U).Nontrivial) :
    ∃ k : (ℕ → Bool) → S, Continuous k ∧ Injective (f ∘ k) := by
  classical
  obtain ⟨u, -, positive, converges⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  let P := {E : Set S // IsOpen E ∧ E.Nonempty}
  choose L R left right disj using fun (E : P) (n : ℕ) =>
    split cf varies E.property.1 E.property.2 (positive n).1
  let nodes : List Bool → P := fun l => by
    induction l with
    | nil => exact ⟨univ,isOpen_univ,univ_nonempty⟩
    | cons b l child =>
      cases b
      · exact ⟨L child (l.length+1), (left _ _).1, (left _ _).2.1⟩
      · exact ⟨R child (l.length+1), (right _ _).1, (right _ _).2.1⟩
  let D := fun l => (nodes l).val
  have nested : CantorScheme.ClosureAntitone D := by
    rintro l (b | b)
    · exact (left _ _).2.2.1
    · exact (right _ _).2.2.1
  have small : CantorScheme.VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds converges
    · simp
    rw [eventually_atTop]
    refine ⟨1,fun n nh => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp nh)
    rw [PiNat.res_succ]
    cases x n
    · convert! (left (nodes (PiNat.res x n)) ((PiNat.res x n).length + 1)).2.2.2 using 1
      rw [PiNat.res_length]
    · convert! (right (nodes (PiNat.res x n)) ((PiNat.res x n).length + 1)).2.2.2 using 1
      rw [PiNat.res_length]
  have total (x : ℕ → Bool) : x ∈ (CantorScheme.inducedMap D).1 := by
    rw [nested.map_of_vanishingDiam small fun l => (nodes l).property.2]
    exact mem_univ _
  let k (x : ℕ → Bool) := (CantorScheme.inducedMap D).2 ⟨x,total x⟩
  have km (x : ℕ → Bool) (n : ℕ) : k x ∈ D (PiNat.res x n) := CantorScheme.map_mem ⟨x,total x⟩ n
  refine ⟨k,small.map_continuous.comp (by fun_prop),?_⟩
  intro x y eq
  change f (k x) = f (k y) at eq
  apply PiNat.res_injective
  ext n : 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [PiNat.res_succ, List.cons.injEq]
    refine ⟨?_,ih⟩
    have xm := km x (n+1)
    have ym := km y (n+1)
    rw [PiNat.res_succ] at xm ym
    rw [← ih] at ym
    have sep := disj (nodes (PiNat.res x n)) ((PiNat.res x n).length+1)
    cases vx : x n <;> cases vy : y n <;> try rfl
    · rw [vx] at xm
      rw [vy] at ym
      exact False.elim (Set.disjoint_left.mp sep (mem_image_of_mem f xm) (eq ▸ mem_image_of_mem f ym))
    · rw [vx] at xm
      rw [vy] at ym
      exact False.elim (Set.disjoint_left.mp sep (mem_image_of_mem f ym) (eq ▸ mem_image_of_mem f xm))

/-- The perfect set theorem for analytic subsets of Hausdorff spaces. -/
theorem cantor_of_analytic {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M}
    (ha : MeasureTheory.AnalyticSet A) (unc : ¬ A.Countable) :
    ∃ h : (ℕ → Bool) → M, range h ⊆ A ∧ Continuous h ∧ Injective h := by
  classical
  obtain ⟨S,_,_,f,cf,rfl⟩ := MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp ha
  obtain ⟨Z,zc,zn,varies⟩ := supported_piece f unc
  let _ : PolishSpace Z := zc.polishSpace
  let _ : Nonempty Z := zn.to_subtype
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  let F : Z → M := fun z => f z.val
  have fc : Continuous F := cf.comp continuous_subtype_val
  obtain ⟨k,kc,inj⟩ := cantor_image fc varies
  exact ⟨F ∘ k,fun _ ⟨a,ha⟩ => ⟨(k a).val,ha⟩,fc.comp kc,inj⟩

end Erdos910AnalyticPerfect
