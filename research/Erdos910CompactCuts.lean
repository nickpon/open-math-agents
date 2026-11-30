import Erdos910CutNumber

/-! Terminal sides of cut points when the cut-point set is compact. -/

namespace Erdos910CompactCuts
open Set Topology Erdos910CutPoints

variable {X : Type} [TopologicalSpace X]

/-- A separation of a puncture, oriented away from a fixed root. -/
structure Wing (r : X) where
  tip : X
  U : Set X
  V : Set X
  openU : IsOpen U
  openV : IsOpen V
  disj : Disjoint U V
  cover : U ∪ V = {tip}ᶜ
  inhabitedU : U.Nonempty
  root_mem : r ∈ V
  is_cut : tip ∈ cutPoints (univ : Set X)

namespace Wing
variable {r : X}

def body (w : Wing r) := insert w.tip w.U

theorem body_eq (w : Wing r) : w.body = w.Vᶜ := by
  ext x
  have h := Set.ext_iff.mp w.cover x
  have d : x ∈ w.U → x ∉ w.V := fun h => Set.disjoint_left.mp w.disj h
  simp only [body, mem_insert_iff, mem_union, mem_compl_iff, mem_singleton_iff] at *
  grind

theorem tip_not_mem (w : Wing r) : w.tip ∉ w.U := by
  intro h
  have hx : w.tip ∈ w.U ∪ w.V := Or.inl h
  simp [w.cover] at hx

theorem other_eq (w : Wing r) : w.Uᶜ = insert w.tip w.V := by
  ext x
  have h := Set.ext_iff.mp w.cover x
  have d : x ∈ w.U → x ∉ w.V := fun h => Set.disjoint_left.mp w.disj h
  simp only [mem_insert_iff, mem_union, mem_compl_iff, mem_singleton_iff] at *
  grind

theorem shrink [PreconnectedSpace X] (w w' : Wing r) (h : w'.tip ∈ w.U) :
    w'.body ⊆ w.U := by
  have pre : IsPreconnected w.Uᶜ := w.other_eq ▸ Erdos910Cut.restore w.openV w.openU
    w.disj.symm (union_comm w.V w.U ▸ w.cover)
  have cov : w.Uᶜ ⊆ w'.U ∪ w'.V := by
    rw [w'.cover]
    intro x hx he
    exact hx (show x ∈ w.U from he ▸ h)
  have side : w.Uᶜ ⊆ w'.V := by
    refine (pre.subset_or_subset w'.openU w'.openV w'.disj cov).resolve_left ?_
    intro bad
    exact Set.disjoint_left.mp w'.disj (bad (Set.disjoint_right.mp w.disj w.root_mem)) w'.root_mem
  rw [w'.body_eq]
  exact fun x hx => by by_contra hn; exact hx (side hn)

theorem connected [PreconnectedSpace X] (w : Wing r) : IsConnected w.body :=
  ⟨⟨w.tip,mem_insert _ _⟩, Erdos910Cut.restore w.openU w.openV w.disj w.cover⟩

theorem nontrivial (w : Wing r) : w.body.Nontrivial := by
  obtain ⟨x,hx⟩ := w.inhabitedU
  exact ⟨w.tip,mem_insert _ _,x,Or.inr hx,fun e => w.tip_not_mem (e.symm ▸ hx)⟩

end Wing

theorem oriented [T1Space X] (r : X) {q : X} (hq : q ∈ cutPoints (univ : Set X))
    (hne : r ≠ q) : ∃ w : Wing r, w.tip = q := by
  have hd : ¬ IsPreconnected ({q}ᶜ : Set X) := by simpa [sdiff_eq] using hq.2
  obtain ⟨U,V,hu,hv,hnU,hnV,hD,he⟩ := Erdos910Cut.splitOpen isClosed_singleton.isOpen_compl hd
  have rr : r ∈ U ∪ V := he.symm ▸ hne
  rcases rr with hr | hr
  · exact ⟨⟨q,V,U,hv,hu,hD.symm,union_comm V U ▸ he,hnV,hr,hq⟩,rfl⟩
  · exact ⟨⟨q,U,V,hu,hv,hD,he,hnU,hr,hq⟩,rfl⟩

/-- In every rooted wing, either a smaller closed side misses the prescribed compact
set of cuts, or a smaller side has no cut point at all in its open part. -/
theorem terminal_or_escape [T1Space X] [PreconnectedSpace X] {r : X} (start : Wing r)
    (S : Set X) (hk : IsCompact S) (cuts : S ⊆ cutPoints (univ : Set X)) :
    ∃ w : Wing r, (w = start ∨ w.body ⊆ start.U) ∧
      (Disjoint S w.body ∨ Disjoint w.U (cutPoints (univ : Set X))) := by
  classical
  let InCone (w : Wing r) := w = start ∨ w.body ⊆ start.U
  let A := {w : Wing r // InCone w}
  let _ : Nonempty A := ⟨⟨start,Or.inl rfl⟩⟩
  by_cases avoids : ∃ w : A, Disjoint S w.val.body
  · obtain ⟨w,h⟩ := avoids
    exact ⟨w.val,w.property,Or.inl h⟩
  have hits (w : A) : (S ∩ w.val.body).Nonempty := by
    by_contra he
    exact avoids ⟨w,Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp he)⟩
  have desc {a : A} {b : Wing r} (h : b.body ⊆ a.val.U) : InCone b := by
    have h' := a.property
    rcases h' with e|s
    · exact Or.inr (e ▸ h)
    · exact Or.inr (h.trans ((subset_insert _ _).trans s))
  let Rel (a b : A) := a = b ∨ b.val.body ⊆ a.val.U
  have nested {a b : A} (h : Rel a b) : b.val.body ⊆ a.val.body := by
    rcases h with h|h
    · exact h ▸ Subset.rfl
    · exact h.trans (subset_insert _ _)
  have tr {a b c : A} (hab : Rel a b) (hbc : Rel b c) : Rel a c := by
    rcases hab with rfl|h
    · exact hbc
    · exact Or.inr ((nested hbc).trans h)
  have bound (C : Set A) (chain : IsChain Rel C) (ne : C.Nonempty) :
      ∃ w : A, ∀ a ∈ C, Rel a w := by
    by_cases top : ∃ w ∈ C, ∀ a ∈ C, Rel a w
    · obtain ⟨w,_,hw⟩ := top
      exact ⟨w,hw⟩
    let _ : Nonempty C := ne.to_subtype
    let K (a : C) := S ∩ a.val.val.body
    have compare (a b : C) : Rel a.val b.val ∨ Rel b.val a.val :=
      by by_cases eq : a.val = b.val; exact Or.inl (Or.inl eq); exact chain a.property b.property eq
    have mono {a b : C} (h : Rel a.val b.val) : K b ⊆ K a :=
      inter_subset_inter_right _ (nested h)
    have d : Directed (· ⊇ ·) K := by
      intro a b
      rcases compare a b with h|h
      · exact ⟨b,mono h,Subset.rfl⟩
      · exact ⟨a,Subset.rfl,mono h⟩
    have closed (a : C) : IsClosed a.val.val.body := a.val.val.body_eq ▸ a.val.val.openV.isClosed_compl
    let L (a : C) : Set S := Subtype.val ⁻¹' a.val.val.body
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hk
    have dL : Directed (· ⊇ ·) L := by
      intro a b
      obtain ⟨c,ha,hb⟩ := d a b
      exact ⟨c,fun x hx => (ha ⟨x.property,hx⟩).2,fun x hx => (hb ⟨x.property,hx⟩).2⟩
    have hL (a : C) : IsClosed (L a) := (closed a).preimage continuous_subtype_val
    obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed L dL
      (fun a => by obtain ⟨x,hx,hb⟩ := hits a.val; exact ⟨⟨x,hx⟩,hb⟩) (fun a => (hL a).isCompact) hL
    have inner (a : C) : q.val ∈ a.val.val.U := by
      by_contra hn
      apply top
      refine ⟨a.val,a.property,?_⟩
      intro b hb
      rcases compare a ⟨b,hb⟩ with h | h
      · rcases h with eq|h
        · exact Or.inl eq.symm
        · exact (hn (h (mem_iInter.mp hq ⟨b,hb⟩))).elim
      · exact h
    have hne : r ≠ q.val := by
      intro eq
      obtain ⟨a,ha⟩ := ne
      exact Set.disjoint_left.mp a.val.disj (eq ▸ inner ⟨a,ha⟩) a.val.root_mem
    obtain ⟨w,hw⟩ := oriented r (cuts q.property) hne
    have inside (a : C) : w.body ⊆ a.val.val.U := a.val.val.shrink w (hw.symm ▸ inner a)
    obtain ⟨a,ha⟩ := ne
    exact ⟨⟨w,desc (a := a) (inside ⟨a,ha⟩)⟩,fun b hb => Or.inr (inside ⟨b,hb⟩)⟩
  obtain ⟨w,hw⟩ := exists_maximal_of_nonempty_chains_bounded bound (fun a b => tr a b)
  refine ⟨w.val,w.property,Or.inr (Set.disjoint_left.mpr ?_)⟩
  intro q hq hc
  have hne : r ≠ q := fun e => Set.disjoint_left.mp w.val.disj (e.symm ▸ hq) w.val.root_mem
  obtain ⟨b,hb⟩ := oriented r hc hne
  have inc := w.val.shrink b (hb.symm ▸ hq)
  have backwards := nested (hw ⟨b,desc (a := w) inc⟩ (Or.inr inc))
  exact w.val.tip_not_mem (inc (backwards (mem_insert _ _)))

/-- Compactness of the entire cut set ensures some wing has no further cut in its open part. -/
theorem terminal [T1Space X] [PreconnectedSpace X] (r : X) [Nonempty (Wing r)]
    (hk : IsCompact (cutPoints (univ : Set X))) :
    ∃ w : Wing r, Disjoint w.U (cutPoints (univ : Set X)) := by
  obtain ⟨w,_,h | h⟩ := terminal_or_escape (Classical.choice (inferInstance : Nonempty (Wing r)))
    (cutPoints (univ : Set X)) hk Subset.rfl
  · exact (Set.disjoint_left.mp h w.is_cut (mem_insert _ _)).elim
  · exact ⟨w,h⟩

/-- At least two compactly collected cut points force a connected subspace of another type. -/
theorem witness [T1Space X] [PreconnectedSpace X]
    (hk : IsCompact (cutPoints (univ : Set X))) (h2 : (cutPoints (univ : Set X)).Nontrivial) :
    ∃ W : Set X, IsConnected W ∧ W.Nontrivial ∧ ¬ Nonempty (W ≃ₜ X) := by
  obtain ⟨r,hr,q,hq,hrq⟩ := h2
  obtain ⟨w₀,_⟩ := oriented r hq hrq
  let _ : Nonempty (Wing r) := ⟨w₀⟩
  obtain ⟨w,hw⟩ := terminal r hk
  refine ⟨w.body,w.connected,w.nontrivial,?_⟩
  rintro ⟨e⟩
  let f (x : X) := (e.symm x).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have image : f '' univ = w.body := by
    ext z
    refine ⟨fun ⟨a,_,ha⟩ => ha ▸ (e.symm a).property,fun hz => ?_⟩
    exact ⟨e ⟨z,hz⟩,trivial,congrArg Subtype.val (e.symm_apply_apply _)⟩
  have eq := cutPoints_image emb (univ : Set X)
  rw [image] at eq
  have tip {x : X} (hx : x ∈ cutPoints w.body) : x = w.tip := by
    have sub := Erdos910CutNumber.wing_cut_subset w.is_cut w.openU w.openV w.disj w.cover hx
    exact hx.1.resolve_right (fun h => Set.disjoint_left.mp hw h sub)
  have fr := tip (eq.symm ▸ mem_image_of_mem f hr)
  have fq := tip (eq.symm ▸ mem_image_of_mem f hq)
  exact hrq (emb.injective (fr.trans fq.symm))

/-- The ambient-set formulation of Erdős 910(i). -/
theorem euclidean {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hk : IsCompact (cutPoints (univ : Set X)))
    (hm : (cutPoints (univ : Set X)).Nontrivial) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hc.2
  obtain ⟨W,hw,hnt,hd⟩ := witness hk hm
  refine ⟨Subtype.val '' W,by rintro _ ⟨x,_,rfl⟩; exact x.property,
    hw.image _ continuous_subtype_val.continuousOn,hnt.image Subtype.val_injective,?_⟩
  rintro ⟨e⟩
  exact hd ⟨(IsEmbedding.subtypeVal.homeomorphImage W).trans e⟩

end Erdos910CompactCuts
