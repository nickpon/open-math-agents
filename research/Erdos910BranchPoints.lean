import Erdos910CompactCuts

/-! # Compact sets of points with high finite branching order in Erdős 910(i) -/

namespace Erdos910BranchPoints
open Set Topology Erdos910CutPoints Erdos910CompactCuts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Punct {T : Type} (p : T) := {x : T // x ≠ p}

/-- The complement of the point admits a partition into k nonempty relatively clopen sets. -/
def branches (k : ℕ) (T : Type) [TopologicalSpace T] : Set T :=
  {p | ∃ f : Punct p → Fin k, Continuous f ∧ Function.Surjective f}

theorem preserve {k : ℕ} {p : X} {q : Y} (f : Punct q → Punct p) (hf : Continuous f)
    (hs : Function.Surjective f) (b : p ∈ branches k X) : q ∈ branches k Y := by
  obtain ⟨g,hg,sg⟩ := b
  exact ⟨g ∘ f,hg.comp hf,sg.comp hs⟩

theorem homeo {k : ℕ} (e : X ≃ₜ Y) {x : X} (h : x ∈ branches k X) : e x ∈ branches k Y := by
  let g (y : Punct (e x)) : Punct x := ⟨e.symm y.val,fun hh => y.property ((e.apply_symm_apply _).symm.trans (congrArg e hh))⟩
  refine preserve g ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _) ?_ h
  intro z
  exact ⟨⟨e z.val,fun he => z.property (e.injective he)⟩,Subtype.ext (e.symm_apply_apply _)⟩

theorem subset_cuts (k : ℕ) : branches (k+2) X ⊆ cutPoints (univ : Set X) := by
  rintro p ⟨f,hc,hs⟩
  refine ⟨trivial,fun hp => ?_⟩
  have pre : IsPreconnected ({p}ᶜ : Set X) := by simpa [sdiff_eq] using hp
  let _ : PreconnectedSpace (Punct p) := isPreconnected_iff_preconnectedSpace.mp pre
  have u : IsPreconnected (univ : Set (Fin (k+2))) := hs.range_eq ▸ isPreconnected_range hc
  exact (Set.nontrivial_univ (α := Fin (k+2))).not_subsingleton
    (IsPreconnected.subsingleton u)

/-- Merging the last part into the first forgets a nonempty part. -/
theorem lower (k : ℕ) : branches (k+2) X ⊆ branches (k+1) X := by
  rintro p ⟨f,hf,hs⟩
  let g (i : Fin (k+2)) : Fin (k+1) := Fin.lastCases 0 id i
  have surj : Function.Surjective g := fun i => ⟨i.castSucc,by simp [g]⟩
  exact ⟨g ∘ f,continuous_of_discreteTopology.comp hf,surj.comp hs⟩

namespace Wing
variable {r : X} (w : Wing r)

private theorem collapse_data : ∃ R : X → w.body, Continuous R ∧
    (∀ x : w.body, R x.val = x) ∧
    (∀ x : X, x ∉ w.U → (R x).val = w.tip) := by
  classical
  let R (x : X) := if x ∈ w.U then x else w.tip
  have boundary (x : X) (hx : x ∈ frontier w.U) : x = w.tip := by
    have hnot : x ∉ w.U := by simpa [frontier,w.openU.interior_eq] using hx.2
    have hnv : x ∈ w.Vᶜ := closure_minimal (Set.disjoint_left.mp w.disj) w.openV.isClosed_compl hx.1
    have mem := w.body_eq.symm ▸ hnv
    exact (show x = w.tip ∨ x ∈ w.U from mem).resolve_right hnot
  have hR : Continuous R := Continuous.if boundary continuous_id continuous_const
  have into (x : X) : R x ∈ w.body := by
    by_cases h : x ∈ w.U
    · rw [show R x = x by simp [R,h]]
      exact Or.inr h
    · simp [R,h,Erdos910CompactCuts.Wing.body]
  refine ⟨fun x => ⟨R x,into x⟩,hR.subtype_mk _,?_,fun x hx => by simp [R,hx]⟩
  rintro ⟨x,hx⟩
  apply Subtype.ext
  rcases hx with rfl|hx
  · simp [R]
  · simp [R,hx]

private theorem from_interior {k : ℕ} (q : w.body) (hne : q.val ≠ w.tip)
    (b : q ∈ branches k w.body) : q.val ∈ branches k X := by
  obtain ⟨R,hR,keeps,outside⟩ := collapse_data w
  have avoids (y : Punct q.val) : R y.val ≠ q := by
    intro he
    by_cases h : y.val ∈ w.U
    · have ke := keeps (⟨y.val,Or.inr h⟩ : w.body)
      exact y.property (congrArg Subtype.val (ke.symm.trans he))
    · exact hne ((congrArg Subtype.val he).symm.trans (outside y.val h))
  let F (y : Punct q.val) : Punct q := ⟨R y.val,avoids y⟩
  refine preserve F ((hR.comp continuous_subtype_val).subtype_mk _) ?_ b
  intro x
  exact ⟨⟨x.val.val,fun he => x.property (Subtype.ext he)⟩,Subtype.ext (keeps x.val)⟩

/-- At its tip each partition of a closed side extends by a whole extra open part. -/
theorem tip_succ {k : ℕ} (tip : w.body) (he : tip.val = w.tip)
    (b : tip ∈ branches k w.body) : w.tip ∈ branches (k+1) X := by
  classical
  obtain ⟨f,hf,onto⟩ := b
  let A : Set (Punct w.tip) := Subtype.val ⁻¹' w.U
  have hc : IsClopen A := by
    refine ⟨?_,w.openU.preimage continuous_subtype_val⟩
    have e : Aᶜ = Subtype.val ⁻¹' w.V := by
      ext x
      have hx : x.val ∈ w.U ∪ w.V := w.cover.symm ▸ x.property
      exact ⟨fun h => hx.resolve_left h,fun h => Set.disjoint_right.mp w.disj h⟩
    exact isOpen_compl_iff.mp (e ▸ w.openV.preimage continuous_subtype_val)
  let embed (x : A) : Punct tip := ⟨⟨x.val.val,Or.inr x.property⟩,fun h => x.val.property ((congrArg Subtype.val h).trans he)⟩
  have hsub : Continuous embed := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  let F (x : Punct w.tip) : Fin (k+1) := if hx : x ∈ A then (f (embed ⟨x,hx⟩)).castSucc else Fin.last k
  have continuousF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ A
    · have inside : Continuous (fun y : A => F y.val) := by
        have eq : (fun y : A => F y.val) = (Fin.castSucc ∘ f ∘ embed) := by
          funext y
          exact dif_pos y.property
        rw [eq]
        exact (continuous_of_discreteTopology : Continuous (@Fin.castSucc k)).comp (hf.comp hsub)
      exact (continuousOn_iff_continuous_domRestrict.mpr inside x hx).continuousAt (hc.isOpen.mem_nhds hx)
    · apply ContinuousAt.congr_of_eventuallyEq (f := fun _ : Punct w.tip => Fin.last k) continuousAt_const
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact dif_neg (show y ∉ A from hy)
  refine ⟨F,continuousF,fun j => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hr : r ≠ w.tip := fun e => by
      have h : r ∈ w.U ∪ w.V := Or.inr w.root_mem
      exact (w.cover ▸ h) e
    refine ⟨⟨r,hr⟩,dif_neg (show (⟨r,hr⟩ : Punct w.tip) ∉ A from Set.disjoint_right.mp w.disj w.root_mem)⟩
  · obtain ⟨z,hz⟩ := onto i
    have hne : z.val.val ≠ w.tip := fun hn => z.property (Subtype.ext (hn.trans he.symm))
    let u : Punct w.tip := ⟨z.val.val,hne⟩
    have hu : u ∈ A := z.val.property.resolve_left hne
    refine ⟨u,?_⟩
    have ez : embed ⟨u,hu⟩ = z := Subtype.ext (Subtype.ext rfl)
    simp [F,hu,ez,hz]

theorem mono (k : ℕ) (q : w.body) (b : q ∈ branches (k+2) w.body) :
    q.val ∈ branches (k+2) X := by
  by_cases h : q.val = w.tip
  · rw [h]
    exact lower (k+1) (tip_succ w q h b)
  · exact from_interior w q h b

end Wing

/-- A compact nonempty set of k-fold branch points is enough if it contains two
members, or if no point branches into k+1 parts. -/
theorem witness [T1Space X] [PreconnectedSpace X] [Nontrivial X] (k : ℕ)
    (hk : IsCompact (branches (k+2) X)) (hn : (branches (k+2) X).Nonempty)
    (hsize : (branches (k+2) X).Nontrivial ∨ branches (k+3) X = ∅) :
    ∃ W : Set X, IsConnected W ∧ W.Nontrivial ∧ ¬ Nonempty (W ≃ₜ X) := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨r,hr⟩ := exists_ne p
  obtain ⟨a,_⟩ := oriented r (subset_cuts k hp) hr
  obtain ⟨w,_,outside⟩ := terminal_or_escape a (branches (k+2) X) hk (subset_cuts k)
  refine ⟨w.body,w.connected,w.nontrivial,?_⟩
  rintro ⟨e⟩
  have B (x : X) (hx : x ∈ branches (k+2) X) : e.symm x ∈ branches (k+2) w.body :=
    homeo e.symm hx
  rcases outside with h | h
  · exact Set.disjoint_left.mp h (Wing.mono w k _ (B p hp)) (e.symm p).property
  have only (x : X) (hx : x ∈ branches (k+2) X) : (e.symm x).val = w.tip := by
    refine (e.symm x).property.resolve_right ?_
    intro hu
    apply Set.disjoint_left.mp h hu
    exact subset_cuts k (Wing.mono w k _ (B x hx))
  rcases hsize with ⟨u,hu,v,hv,ne⟩ | empty
  · exact ne (e.symm.injective (Subtype.ext ((only u hu).trans (only v hv).symm)))
  · have high := Wing.tip_succ w (e.symm p) (only p hp) (B p hp)
    exact (show w.tip ∉ branches (k+3) X by simp [empty]) high

/-- The corresponding case of Erdős 910(i) for Euclidean subspaces. -/
theorem euclidean {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) (k : ℕ)
    (hk : IsCompact (branches (k+2) X)) (hn : (branches (k+2) X).Nonempty)
    (hsize : (branches (k+2) X).Nontrivial ∨ branches (k+3) X = ∅) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hc.2
  let _ : Nontrivial X := hnt.coe_sort
  obtain ⟨W,hW,hnW,hd⟩ := witness k hk hn hsize
  refine ⟨Subtype.val '' W,by rintro _ ⟨x,_,rfl⟩; exact x.property,
    hW.image _ continuous_subtype_val.continuousOn,hnW.image Subtype.val_injective,?_⟩
  rintro ⟨e⟩
  exact hd ⟨(IsEmbedding.subtypeVal.homeomorphImage W).trans e⟩

end Erdos910BranchPoints
