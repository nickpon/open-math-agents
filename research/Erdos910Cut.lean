import FormalConjectures.ErdosProblems.«910»

/-! # Cut-point spaces in the homeomorphism question of Erdős 910(i)

For the dense-triple argument see Pitz and Suabedissen, *A topological variation
of the reconstruction conjecture*, Theorem 7.3, DOI 10.1017/S0017089516000124. -/

namespace Erdos910Cut
open Set TopologicalSpace
variable {X : Type*} [TopologicalSpace X]

/-- In a connected space restoring the removed point to one side of a separation
gives a connected set (Honari and Bahrampour, Lemma 3.4). -/
theorem restore [PreconnectedSpace X] {p : X} {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (he : U ∪ V = {p}ᶜ) :
    IsPreconnected (insert p U) := by
  classical
  have hp : p ∉ U := by
    intro h
    have : p ∈ U ∪ V := Or.inl h
    simp [he] at this
  have eqc : Vᶜ = insert p U := by
    ext x
    have := Set.ext_iff.mp he x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff] at *
    have hh : x ∈ U → x ∉ V := fun h => Set.disjoint_left.mp hd h
    simp only [mem_insert_iff]
    grind
  have hb : ∀ x ∈ frontier U, x = p := by
    intro x hx
    have hxu : x ∉ U := by
      simpa [frontier, hu.interior_eq] using hx.2
    have hxv : x ∈ Vᶜ :=
      closure_minimal (Set.disjoint_left.mp hd) hv.isClosed_compl hx.1
    rw [eqc] at hxv
    exact hxv.resolve_right hxu
  let f := fun x : X => if x ∈ U then x else p
  have hf : Continuous f := Continuous.if hb continuous_id continuous_const
  have hr : range f = insert p U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y ∈ U <;> simp [f, hy]
    · rintro (rfl | hx)
      · exact ⟨x, by simp [f]⟩
      · exact ⟨x, by simp [f, hx]⟩
  rw [← hr]
  exact isPreconnected_range hf

/-- An open set that is disconnected splits into two disjoint nonempty open sets. -/
theorem splitOpen {A : Set X} (ho : IsOpen A) (h : ¬ IsPreconnected A) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = A := by
  classical
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨U, V, hu, hv, hc, h1, h2, h3⟩ := h
  refine ⟨A ∩ U, A ∩ V, ho.inter hu, ho.inter hv, h1, h2,
    Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    exact Set.not_nonempty_empty (h3 ▸ (show (A ∩ (U ∩ V)).Nonempty from ⟨x, hx.1, hx.2, hy.2⟩))
  · ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      exact (hc hx).elim (fun hu => Or.inl ⟨hx, hu⟩) (fun hv => Or.inr ⟨hx, hv⟩)

/-- Three mutually separated open arms of a punctured space. -/
structure Tricut (p : X) where
  arm : Fin 3 → Set X
  isOpen_arm : ∀ i, IsOpen (arm i)
  nonempty_arm : ∀ i, (arm i).Nonempty
  disjoint_arm : ∀ i j, i ≠ j → Disjoint (arm i) (arm j)
  cover : ∀ x, x ≠ p ↔ ∃ i, x ∈ arm i

namespace Tricut
variable {p : X} (P : Tricut p)
def other (i : Fin 3) : Set X := ⋃ j, ⋃ (_ : j ≠ i), P.arm j

theorem mem_other {i : Fin 3} {x : X} : x ∈ P.other i ↔ ∃ j ≠ i, x ∈ P.arm j := by
  simp [other]

theorem other_open (i) : IsOpen (P.other i) :=
  isOpen_iUnion fun j => isOpen_iUnion fun _ => P.isOpen_arm j

theorem arm_disj_other (i) : Disjoint (P.arm i) (P.other i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, hji, hj⟩ := P.mem_other.mp hy
  exact Set.disjoint_left.mp (P.disjoint_arm i j hji.symm) hx hj

theorem arm_union_other (i) : P.arm i ∪ P.other i = {p}ᶜ := by
  ext x
  change (_ ∨ _) ↔ x ≠ p
  rw [P.cover, P.mem_other]
  constructor
  · rintro (hi | ⟨j, _, hj⟩)
    exacts [⟨i, hi⟩, ⟨j, hj⟩]
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr ⟨j, h, hj⟩

/-- A connected set avoiding the branch point cannot meet two different arms. -/
theorem cannot_cross {C : Set X} (hc : IsPreconnected C) (hp : p ∉ C) {j k : Fin 3}
    (hjk : j ≠ k) (hj : (C ∩ P.arm j).Nonempty) (hk : (C ∩ P.arm k).Nonempty) : False := by
  obtain ⟨x, hxc, hxk⟩ := hk
  have w := hc (P.arm j) (P.other j) (P.isOpen_arm j) (P.other_open j)
    (by rw [P.arm_union_other]; intro y hy; exact fun he => hp (he ▸ hy)) hj
    ⟨x, hxc, P.mem_other.mpr ⟨k, hjk.symm, hxk⟩⟩
  obtain ⟨y, _, hy, hz⟩ := w
  exact Set.disjoint_left.mp (P.arm_disj_other j) hy hz

/-- A fixed triple of points in specified arms determines its branch point uniquely. -/
theorem unique [PreconnectedSpace X] {q : X} (Q : Tricut q) (d : Fin 3 → X)
    (hP : ∀ i, d i ∈ P.arm i) (hQ : ∀ i, d i ∈ Q.arm i) : p = q := by
  by_contra hpq
  obtain ⟨i, hi⟩ := (P.cover q).mp (Ne.symm hpq)
  have e : P.other i ∪ P.arm i = {p}ᶜ := by rw [union_comm, P.arm_union_other]
  have hc := restore (P.other_open i) (P.isOpen_arm i) (P.arm_disj_other i).symm e
  have hqc : q ∉ insert p (P.other i) := by
    rintro (he | hm)
    · exact hpq he.symm
    · exact Set.disjoint_left.mp (P.arm_disj_other i) hi hm
  have ex : ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
    fin_cases i <;> decide
  obtain ⟨j, k, hjk, hj, hk⟩ := ex
  apply Q.cannot_cross hc hqc hjk
  · exact ⟨d j, Or.inr (P.mem_other.mpr ⟨j, hj, hP j⟩), hQ j⟩
  · exact ⟨d k, Or.inr (P.mem_other.mpr ⟨k, hk, hP k⟩), hQ k⟩
end Tricut

/-- A connected separable T1 space has at most countably many points whose removal
admits a three-way open separation. -/
theorem countable_tricuts [PreconnectedSpace X] [SeparableSpace X] [Nonempty X] :
    {p : X | Nonempty (Tricut p)}.Countable := by
  classical
  let I := {p : X // Nonempty (Tricut p)}
  let P (p : I) := p.property.some
  have ex (p : I) (i) : ∃ n : ℕ, denseSeq X n ∈ (P p).arm i := by
    exact (denseRange_denseSeq X).exists_mem_open ((P p).isOpen_arm i) ((P p).nonempty_arm i)
  choose sample hs using ex
  apply Function.Injective.countable (f := sample)
  intro p q he
  apply Subtype.ext
  apply (P p).unique (P q) (fun i => denseSeq X (sample p i)) (hs p)
  rw [he]
  exact hs q


/-- A three-way open partition is a tricut. -/
theorem exists_tricut (p : X) (A B C : Set X) (ha : IsOpen A) (hb : IsOpen B) (hc : IsOpen C)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hnc : C.Nonempty)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (he : A ∪ B ∪ C = {p}ᶜ) : Nonempty (Tricut p) := by
  let arm : Fin 3 → Set X := ![A, B, C]
  refine ⟨⟨arm, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i j hn
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hn | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  · intro x
    have hx := Set.ext_iff.mp he x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff] at hx
    refine hx.symm.trans ?_
    constructor
    · rintro ((a | b) | c)
      exacts [⟨0, a⟩, ⟨1, b⟩, ⟨2, c⟩]
    · rintro ⟨i, h⟩
      fin_cases i
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

/-- A non-triple cut point splits off a connected side. -/
theorem connected_side [T1Space X] {p : X}
    (hcut : ¬ IsPreconnected ({p}ᶜ : Set X)) (hn : ¬ Nonempty (Tricut p)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ Disjoint U V ∧
      U ∪ V = {p}ᶜ ∧ IsPreconnected U := by
  obtain ⟨U, V, hu, hv, hnu, hnv, hd, he⟩ := splitOpen isClosed_singleton.isOpen_compl hcut
  refine ⟨U, V, hu, hv, hnu, hd, he, ?_⟩
  by_contra h
  obtain ⟨A, B, ha, hb, hna, hnb, hab, he'⟩ := splitOpen hu h
  have hav : Disjoint A V := hd.mono_left (he' ▸ subset_union_left)
  have hbv : Disjoint B V := hd.mono_left (he' ▸ subset_union_right)
  exact hn (exists_tricut p A B V ha hb hv hna hnb hnv hab hav hbv (by rwa [he']))

/-- If every point cuts an uncountable separable connected T1 space, the space contains
a nondegenerate connected subspace having a noncut point. -/
theorem witness_all_cut [ConnectedSpace X] [SeparableSpace X] [Uncountable X] [T1Space X]
    (hc : ∀ p : X, ¬ IsPreconnected ({p}ᶜ : Set X)) :
    ∃ S : Set X, IsConnected S ∧ S.Nontrivial ∧ ¬ Nonempty (S ≃ₜ X) := by
  classical
  have ex : ∃ p : X, ¬ Nonempty (Tricut p) := by
    by_contra! h
    apply Set.not_countable_univ (α := X)
    exact countable_tricuts.mono (fun p _ => h p)
  obtain ⟨p, hp⟩ := ex
  obtain ⟨U, V, hu, hv, hnu, hd, he, hU⟩ := connected_side (hc p) hp
  have hpu : p ∉ U := by
    intro h
    have : p ∈ U ∪ V := Or.inl h
    simp [he] at this
  let S := insert p U
  let tip : S := ⟨p, mem_insert p U⟩
  obtain ⟨u, hmu⟩ := hnu
  refine ⟨S, ⟨⟨p, tip.property⟩, restore hu hv hd he⟩,
    ⟨u, Or.inr hmu, p, tip.property, fun h => hpu (h ▸ hmu)⟩, ?_⟩
  rintro ⟨e⟩
  let T : Set S := {tip}ᶜ
  have him : Subtype.val '' T = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact y.property.resolve_left (fun h => hy (Subtype.ext h))
    · intro hx
      exact ⟨⟨x, Or.inr hx⟩, fun h => hpu ((show x = p from congrArg Subtype.val h) ▸ hx), rfl⟩
  have ht : IsPreconnected T := Topology.IsInducing.subtypeVal.isPreconnected_image.mp (him ▸ hU)
  apply hc (e tip)
  have hImage : e '' T = {e tip}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy (e.injective h)
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      intro h
      exact hx ((e.apply_symm_apply x).symm.trans (congrArg e h))
  rw [← hImage]
  exact ht.image _ e.continuous.continuousOn


/-- It already suffices that a Euclidean set contain a nondegenerate connected
subspace all of whose points are cut points. -/
theorem witness_of_cut_point_subspace {n : ℕ} {Z W : Set (EuclideanSpace ℝ (Fin n))}
    (hZW : Z ⊆ W) (hZ : IsConnected Z) (hN : Z.Nontrivial)
    (hc : ∀ p : Z, ¬ IsPreconnected ({p}ᶜ : Set Z)) :
    ∃ Y ⊆ W, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ W) := by
  classical
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hZ
  have : Uncountable Z := by
    by_contra! h
    have hcount : Z.Countable := h
    exact hN.not_subsingleton (hcount.isTotallyDisconnected Z Subset.rfl hZ.isPreconnected)
  obtain ⟨S, hs, hn, hne⟩ := witness_all_cut hc
  by_contra! copies
  obtain ⟨eZ⟩ := copies Z hZW hZ hN
  obtain ⟨eS⟩ := copies (Subtype.val '' S) (by rintro _ ⟨z, _, rfl⟩; exact hZW z.property)
    (hs.image _ continuous_subtype_val.continuousOn) (hn.image Subtype.val_injective)
  exact hne ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans eS).trans eZ.symm⟩

end Erdos910Cut
