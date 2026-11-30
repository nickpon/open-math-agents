import Mathlib

/-! A closed neighborhood of all but one point of a compact nowhere dense set. -/

namespace Erdos910CutGate
open Set Topology Filter Metric

/-- Inside an arbitrary open neighborhood of a compact set with empty interior,
one can keep the whole set while leaving one prescribed point on the frontier. -/
theorem exists_gate {K : Type} [MetricSpace K] {U T : Set K} (uo : IsOpen U)
    (tc : IsCompact T) (tu : T ⊆ U) (thin : interior T = ∅) {z : K} (zt : z ∈ T) :
    ∃ F : Set K, IsClosed F ∧ F ⊆ U ∧ T ⊆ F ∧ T \ {z} ⊆ interior F ∧ z ∉ interior F := by
  have hcl : z ∈ closure Tᶜ := by simp [closure_compl,thin]
  obtain ⟨x,xout,xt⟩ := mem_closure_iff_seq_limit.mp hcl
  let L := insert z (range x)
  have lc : IsClosed L := xt.isCompact_insert_range.isClosed
  have ln : L.Nonempty := ⟨z,mem_insert _ _⟩
  obtain ⟨O,oo,tO,oU⟩ := tc.exists_isOpen_closure_subset (uo.mem_nhdsSet.mpr tu)
  let F := closure O ∩ {y | infDist y T ≤ infDist y L}
  have strictOpen : IsOpen {y | infDist y T < infDist y L} :=
    isOpen_lt (continuous_infDist_pt T) (continuous_infDist_pt L)
  refine ⟨F,isClosed_closure.inter (isClosed_le (continuous_infDist_pt T) (continuous_infDist_pt L)),
    fun _ h => oU h.1,?_,?_,?_⟩
  · intro y hy
    refine ⟨subset_closure (tO hy),?_⟩
    change infDist y T ≤ infDist y L
    rw [infDist_zero_of_mem hy]
    exact infDist_nonneg
  · intro y hy
    have yl : y ∉ L := by
      rintro (he|⟨i,rfl⟩)
      · exact hy.2 he
      · exact xout i hy.1
    have strict : infDist y T < infDist y L := by
      rw [infDist_zero_of_mem hy.1]
      exact (lc.notMem_iff_infDist_pos ln).mp yl
    have sub : O ∩ {y | infDist y T < infDist y L} ⊆ F := by
      intro w hw
      exact ⟨subset_closure hw.1,(show infDist w T < infDist w L from hw.2).le⟩
    exact interior_maximal sub (oo.inter strictOpen) ⟨tO hy.1,strict⟩
  · intro hi
    have ev : ∀ᶠ i : ℕ in atTop, x i ∈ interior F := xt (isOpen_interior.mem_nhds hi)
    obtain ⟨i,hi'⟩ := ev.exists
    have bound : infDist (x i) T ≤ infDist (x i) L := (show x i ∈ F from interior_subset hi').2
    have pos := (tc.isClosed.notMem_iff_infDist_pos ⟨z,zt⟩).mp (xout i)
    have mem : x i ∈ L := Or.inr (mem_range_self i)
    rw [infDist_zero_of_mem mem] at bound
    exact pos.not_ge bound

end Erdos910CutGate
