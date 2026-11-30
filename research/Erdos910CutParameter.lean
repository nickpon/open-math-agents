import Erdos910BorelCodes
import Erdos910AnalyticPerfect

/-! Thin Cantor parameter spaces for constructing dense-in-themselves cut loci. -/

open Set Topology Function Cardinal TopologicalSpace
open scoped Cardinal
namespace Erdos910CutParameter
abbrev Cantor := ℕ → Bool

/-- A nonempty open part of Cantor space contains a compact uncountable set
with empty interior, even relative to the entire Cantor space. -/
theorem rich (U : Set Cantor) (uo : IsOpen U) (un : U.Nonempty) :
    ∃ L ⊆ U, IsCompact L ∧ ¬ L.Countable ∧ interior L = ∅ := by
  classical
  let _ : IsCompletelyMetrizableSpace Cantor :=
    ⟨⟨PiNat.metricSpace (E := fun _ : ℕ => Bool),rfl,PiNat.completeSpace (E := fun _ : ℕ => Bool)⟩⟩
  let _ : MeasurableSpace Cantor := borel Cantor
  let _ : BorelSpace Cantor := ⟨rfl⟩
  obtain ⟨x,xu⟩ := un
  obtain ⟨_,⟨y,n,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open xu uo
  let f (z : Cantor) (j : ℕ) : Bool := if j < n then y j else z (j-n)
  have fs : range f ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact sub (PiNat.mem_cylinder_iff.mpr (fun j hj => by simp [f,hj]))
  have fi : Injective f := by
    intro v w eq
    funext j
    simpa [f] using congrFun eq (j+n)
  have unc : ¬ U.Countable := by
    intro small
    have low : 𝔠 ≤ #(range f) := by rw [Cardinal.mk_range_eq f fi]; simp [Cantor]
    exact aleph0_lt_continuum.not_ge (low.trans (small.mono fs).le_aleph0)
  obtain ⟨P,pc,pd⟩ := exists_countable_dense Cantor
  have unc' : ¬ (U \ P).Countable := fun h => unc ((h.union pc).mono
    (fun a ha => by by_cases ap : a ∈ P; exact Or.inr ap; exact Or.inl ⟨ha,ap⟩))
  obtain ⟨L,ls,lc,lu⟩ := Erdos910BorelCodes.compact_subset_of_borel
    (uo.measurableSet.diff pc.measurableSet) unc'
  refine ⟨L,ls.trans sdiff_subset,lc,lu,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨v,vi,vp⟩ := pd.inter_open_nonempty _ isOpen_interior ⟨z,hz⟩
  exact (ls (interior_subset vi)).2 vp

/-- An uncountable compact set in a separable metric space contains
an embedded Cantor space whose complement is dense in the ambient space. -/
theorem exists_thin_embedding {T : Type} [MetricSpace T] [SecondCountableTopology T]
    {L : Set T} (lc : IsCompact L) (lu : ¬ L.Countable) :
    ∃ i : Cantor → T, IsEmbedding i ∧ range i ⊆ L ∧ Dense (range i)ᶜ := by
  classical
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp lc
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  obtain ⟨P,pc,pd⟩ := exists_countable_dense T
  let B : Set L := Subtype.val ⁻¹' P
  have bc : B.Countable := pc.preimage Subtype.val_injective
  have unc : ¬ Bᶜ.Countable := by
    intro h
    have u : (univ : Set L).Countable := by simpa using bc.union h
    let _ : Countable L := countable_univ_iff.mp u
    exact lu (to_countable L)
  obtain ⟨g,gs,gc,gi⟩ := Erdos910AnalyticPerfect.cantor_of_analytic bc.measurableSet.compl.analyticSet unc
  let i (a : Cantor) : T := (g a).val
  have ie : IsEmbedding i := IsEmbedding.subtypeVal.comp (gc.isClosedEmbedding gi).isEmbedding
  refine ⟨i,ie,?_,pd.mono ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (g x).property
  · rintro _ hp ⟨x,rfl⟩
    exact gs (mem_range_self x) hp

end Erdos910CutParameter
