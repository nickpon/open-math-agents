import FormalConjectures.ErdosProblems.«910»

/-! # Simultaneous deletions in disjoint open sectors of a connected space -/

namespace Erdos910QuasiMerge
open Set Topology
variable {X : Type*} [TopologicalSpace X]

/-- Retaining the connected boundary and one side of a relative open split
of a connected subspace preserves connectedness. -/
theorem restore {S W Z : Set X} (hs : IsPreconnected S)
    (hw : IsOpen W) (hz : IsOpen Z) (dj : S ∩ (W ∩ Z) = ∅)
    (anc : IsConnected (S \ (W ∪ Z))) : IsConnected (S \ Z) := by
  obtain ⟨p,hp⟩ := anc.nonempty
  have hS : p ∈ S := hp.1
  have hW : p ∉ W := fun h => hp.2 (Or.inl h)
  have hZ : p ∉ Z := fun h => hp.2 (Or.inr h)
  refine ⟨⟨p,hS,hZ⟩, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V opU opV cov dis
  have one {u v : Set X} (ou : IsOpen u) (ov : IsOpen v)
      (cover : S \ Z ⊆ u ∪ v) (away : S \ Z ∩ (u ∩ v) = ∅)
      (anchor : S \ (W ∪ Z) ⊆ u) : S \ Z ⊆ u := by
    have cv : S ⊆ (u ∪ Z) ∪ (v ∩ W) := by
      intro x xs
      by_cases xz : x ∈ Z
      · exact Or.inl (Or.inr xz)
      have xsz : x ∈ S \ Z := ⟨xs,xz⟩
      rcases cover xsz with xu | xv
      · exact Or.inl (Or.inl xu)
      by_cases xw : x ∈ W
      · exact Or.inr ⟨xv,xw⟩
      exact Or.inl (Or.inl (anchor ⟨xs,not_or_intro xw xz⟩))
    have ds : S ∩ ((u ∪ Z) ∩ (v ∩ W)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨xs,xuz,xv,xw⟩
      have xz : x ∉ Z := fun z => eq_empty_iff_forall_notMem.mp dj x ⟨xs,xw,z⟩
      exact eq_empty_iff_forall_notMem.mp away x ⟨⟨xs,xz⟩,xuz.resolve_right xz,xv⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hs _ _ (ou.union hz)
        (ov.inter hw) cv ds with left | right
    · exact fun x hx => (left hx.1).resolve_right hx.2
    · exact (hW (right hS).2).elim
  have sub : S \ (W ∪ Z) ⊆ S \ Z := fun x hx => ⟨hx.1,fun z => hx.2 (Or.inr z)⟩
  have no : S \ (W ∪ Z) ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => eq_empty_iff_forall_notMem.mp dis x ⟨sub hx.1,hx.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp anc.isPreconnected U V opU opV
      (sub.trans cov) no with a | b
  · exact Or.inl (one opU opV cov dis a)
  · exact Or.inr (one opV opU (union_comm U V ▸ cov) (inter_comm U V ▸ dis) b)

/-- When a connected core is removed, partition its exterior into disjoint
open sectors. Deletions from the individual sectors with connected complements
can be carried out simultaneously. -/
theorem merge {ι : Type*} [Nonempty ι]
    (W D : ι → Set X) (openW : ∀ i, IsOpen (W i))
    (dis : Pairwise fun i j => Disjoint (W i) (W j))
    (sub : ∀ i, D i ⊆ W i) (anc : IsConnected (⋃ i, W i)ᶜ)
    (keep : ∀ i, IsPreconnected (D i)ᶜ) :
    IsConnected (⋃ i, D i)ᶜ := by
  classical
  let H := (⋃ i, W i)ᶜ
  let Z := fun i : ι => ⋃ j, ⋃ (_ : j ≠ i), W j
  let retained := fun i => (D i)ᶜ \ Z i
  have rest (i : ι) : IsConnected (retained i) := by
    apply restore (keep i) (openW i) (isOpen_iUnion fun j => isOpen_iUnion fun _ => openW j)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_,xw,hx⟩
      obtain ⟨j,ne,xj⟩ := mem_iUnion₂.mp hx
      exact disjoint_left.mp (dis ne) xj xw
    · have eq : (D i)ᶜ \ (W i ∪ Z i) = H := by
        ext x
        constructor
        · rintro ⟨_,hn⟩ hx
          obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          by_cases eq : j = i
          · exact hn (Or.inl (eq ▸ hj))
          · exact hn (Or.inr (mem_iUnion₂.mpr ⟨j,eq,hj⟩))
        · intro hx
          have out (j : ι) : x ∉ W j := fun h => hx (mem_iUnion_of_mem j h)
          refine ⟨fun xd => out i (sub i xd),?_⟩
          rintro (wi|zz)
          · exact out i wi
          · obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp zz
            exact out j hj
      exact eq ▸ anc
  obtain ⟨p,hp⟩ := anc.nonempty
  have each (i : ι) : p ∈ retained i := by
    have out (j : ι) : p ∉ W j := fun h => hp (mem_iUnion_of_mem j h)
    refine ⟨fun xd => out i (sub i xd),?_⟩
    rintro zz
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp zz
    exact out j hj
  have eq : ⋃ i, retained i = (⋃ i, D i)ᶜ := by
    ext x
    constructor
    · intro h any
      obtain ⟨i,di,zi⟩ := mem_iUnion.mp h
      obtain ⟨j,xj⟩ := mem_iUnion.mp any
      by_cases e : j = i
      · exact di (e ▸ xj)
      · exact zi (mem_iUnion₂.mpr ⟨j,e,sub j xj⟩)
    · intro h
      by_cases yes : ∃ i, x ∈ W i
      · obtain ⟨i,wi⟩ := yes
        refine mem_iUnion_of_mem i ⟨fun xd => h (mem_iUnion_of_mem i xd),?_⟩
        intro zz
        obtain ⟨j,ne,wj⟩ := mem_iUnion₂.mp zz
        exact disjoint_left.mp (dis ne) wj wi
      · let i : ι := Classical.choice inferInstance
        refine mem_iUnion_of_mem i ⟨fun xd => h (mem_iUnion_of_mem i xd),?_⟩
        intro zz
        obtain ⟨j,_,wj⟩ := mem_iUnion₂.mp zz
        exact yes ⟨j,wj⟩
  rw [← eq]
  exact ⟨⟨p,mem_iUnion_of_mem (Classical.choice inferInstance : ι) (each _)⟩,
    isPreconnected_iUnion ⟨p,mem_iInter.mpr each⟩ (fun i => (rest i).isPreconnected)⟩

#print axioms merge
end Erdos910QuasiMerge
