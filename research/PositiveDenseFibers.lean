import FormalConjectures.ErdosProblems.«910»

/-! # Connected sets with a dense set of singleton fibers of a real coordinate
A coordinate may have large exceptional fibers. Dense singleton fibers suffice for
closed slabs to be irreducible between their endpoints and for an interior open
slab to fail that homeomorphism invariant.
-/
namespace PositiveDenseFibers
open Set Function

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {f : T → ℝ}

def UniqueAt (f : T → ℝ) (x : T) := ∀ y, f y = f x → y = x

theorem slab (hf : Continuous f) {a b : T} (ha : UniqueAt f a) (hb : UniqueAt f b)
    (hab : f a ≤ f b) : IsPreconnected (f ⁻¹' Icc (f a) (f b)) := by
  let lo (x : T) := if f a ≤ f x then x else a
  let hi (x : T) := if f x ≤ f b then x else b
  have hlo : Continuous lo := continuous_id.if_le continuous_const continuous_const hf
    (fun x h => ha x h.symm)
  have hhi : Continuous hi := continuous_id.if_le continuous_const hf continuous_const
    (fun x h => hb x h)
  have hr : range (hi ∘ lo) = f ⁻¹' Icc (f a) (f b) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change f a ≤ f (hi (lo y)) ∧ f (hi (lo y)) ≤ f b
      dsimp [hi, lo]
      split_ifs <;> simp_all
    · intro hx
      exact ⟨x, by simp [hi, lo, hx.1, hx.2]⟩
  rw [← hr]
  exact isPreconnected_range (hhi.comp hlo)

theorem point_between (hf : Continuous f) (hd : Dense {x | UniqueAt f x})
    {a b : T} (hab : f a < f b) : ∃ x, f a < f x ∧ f x < f b ∧ UniqueAt f x := by
  obtain ⟨t, at', tb⟩ := exists_between hab
  obtain ⟨v, hv⟩ := (isPreconnected_range hf).Icc_subset (mem_range_self a) (mem_range_self b)
    (show t ∈ Icc (f a) (f b) from ⟨at'.le,tb.le⟩)
  have op : IsOpen (f ⁻¹' Ioo (f a) (f b)) := isOpen_Ioo.preimage hf
  obtain ⟨x, hx, hu⟩ := hd.inter_open_nonempty _ op ⟨v, by change f a < f v ∧ f v < f b; rw [hv]; exact ⟨at',tb⟩⟩
  exact ⟨x, hx.1, hx.2, hu⟩

theorem inner_slab (hf : Continuous f) (hd : Dense {x | UniqueAt f x})
    {a b x y : T} (hx : f x ∈ Ioo (f a) (f b)) (hy : f y ∈ Ioo (f a) (f b)) :
    ∃ p q, UniqueAt f p ∧ UniqueAt f q ∧ f a < f p ∧ f q < f b ∧
      f x ∈ Icc (f p) (f q) ∧ f y ∈ Icc (f p) (f q) := by
  wlog hxy : f x ≤ f y generalizing x y
  · obtain ⟨p,q,hp,hq,ap,qb,hyp,hxp⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨p,q,hp,hq,ap,qb,hxp,hyp⟩
  obtain ⟨p, ap, px, hp⟩ := point_between hf hd hx.1
  obtain ⟨q, yq, qb, hq⟩ := point_between hf hd hy.2
  exact ⟨p,q,hp,hq,ap,qb,⟨px.le,hxy.trans yq.le⟩,⟨px.le.trans hxy,yq.le⟩⟩

theorem open_slab (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) (a b : T) :
    IsPreconnected (f ⁻¹' Ioo (f a) (f b)) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨p,q,hp,hq,ap,qb,hxp,hyp⟩ := inner_slab hf hd hx hy
  exact ⟨_, (fun z hz => ⟨ap.trans_le hz.1, hz.2.trans_lt qb⟩), hxp, hyp,
    slab hf hp hq (hxp.1.trans hxp.2)⟩

omit [PreconnectedSpace T] in
/-- An intrinsically defined obstruction: a closed connected subset containing both
extremal points must contain all singleton fibers and hence the whole space. -/
theorem spans (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) {a b : T}
    (bounds : ∀ x, f x ∈ Icc (f a) (f b)) {S : Set T}
    (hs : IsClosed S) (hc : IsPreconnected S) (ha : a ∈ S) (hb : b ∈ S) : S = univ := by
  have hsub : {x | UniqueAt f x} ⊆ S := by
    intro x hx
    obtain ⟨y, hy, he⟩ := (hc.image f hf.continuousOn).Icc_subset
      (mem_image_of_mem f ha) (mem_image_of_mem f hb) (bounds x)
    exact hx y he ▸ hy
  simpa [hd.closure_eq] using closure_minimal hsub hs

theorem no_puncture_homeomorph (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) {a b : T}
    (bounds : ∀ x, f x ∈ Icc (f a) (f b)) :
    ¬ Nonempty (T ≃ₜ ↥(f ⁻¹' Ioo (f a) (f b))) := by
  rintro ⟨e⟩
  let U := f ⁻¹' Ioo (f a) (f b)
  let g : T → ℝ := f ∘ Subtype.val ∘ e
  have hg : Continuous g := hf.comp (continuous_subtype_val.comp e.continuous)
  obtain ⟨p,q,hp,hq,ap,qb,h1,h2⟩ := inner_slab hf hd (e a).property (e b).property
  let K := f ⁻¹' Icc (f p) (f q)
  have hKU : K ⊆ U := fun z hz => ⟨ap.trans_le hz.1,hz.2.trans_lt qb⟩
  let k : K → U := fun x => ⟨x.val,hKU x.property⟩
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp
    (slab hf hp hq (h1.1.trans h1.2))
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have hr : range (e.symm ∘ k) = g ⁻¹' Icc (f p) (f q) := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      change f ((e (e.symm (k v))).val) ∈ Icc (f p) (f q)
      rw [e.apply_symm_apply]
      exact v.property
    · intro hx
      exact ⟨⟨(e x).val,hx⟩, e.symm_apply_apply x⟩
  have hc : IsPreconnected (g ⁻¹' Icc (f p) (f q)) := hr ▸ isPreconnected_range (e.symm.continuous.comp hk)
  have all := spans hf hd bounds (isClosed_Icc.preimage hg) hc h1 h2
  obtain ⟨w,aw,wp,_⟩ := point_between hf hd ap
  let u : U := ⟨w,aw,wp.trans_le (h1.1.trans (h1.2.trans qb.le))⟩
  have mem : e.symm u ∈ g ⁻¹' Icc (f p) (f q) := all.symm ▸ mem_univ _
  have le' : f p ≤ f w := by simpa [g,u,Function.comp] using mem.1
  exact wp.not_ge le'

omit [PreconnectedSpace T] in
theorem dense_on_slab (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) {a b : T}
    (ha : UniqueAt f a) (hb : UniqueAt f b) :
    Dense {x : ↥(f ⁻¹' Icc (f a) (f b)) | UniqueAt (f ∘ Subtype.val) x} := by
  rw [dense_iff_inter_open]
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hW
  have lift (v : ↥(f ⁻¹' Icc (f a) (f b))) (hv : UniqueAt f v.val) :
      UniqueAt (f ∘ Subtype.val) v := fun y e => Subtype.ext (hv y.val e)
  rcases eq_or_lt_of_le x.property.1 with h | hxlo
  · have he : x.val = a := ha _ h.symm
    exact ⟨x,hx,lift x (by simpa only [he] using ha)⟩
  rcases eq_or_lt_of_le x.property.2 with h | hxhi
  · have he : x.val = b := hb _ h
    exact ⟨x,hx,lift x (by simpa only [he] using hb)⟩
  obtain ⟨z,⟨hzO,hl,hr⟩,hz⟩ := hd.inter_open_nonempty (O ∩ f ⁻¹' Ioo (f a) (f b))
    (hO.inter (isOpen_Ioo.preimage hf)) ⟨x.val,hx,hxlo,hxhi⟩
  let v : ↥(f ⁻¹' Icc (f a) (f b)) := ⟨z,hl.le,hr.le⟩
  exact ⟨v,hzO,lift v hz⟩

theorem different_slices (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) {a b : T}
    (ha : UniqueAt f a) (hb : UniqueAt f b) (h : f a ≤ f b) :
    ¬ Nonempty (↥(f ⁻¹' Icc (f a) (f b)) ≃ₜ ↥(f ⁻¹' Ioo (f a) (f b))) := by
  let L := f ⁻¹' Icc (f a) (f b)
  let U := f ⁻¹' Ioo (f a) (f b)
  let g : L → ℝ := f ∘ Subtype.val
  let l : L := ⟨a,le_rfl,h⟩
  let r : L := ⟨b,h,le_rfl⟩
  let V := g ⁻¹' Ioo (g l) (g r)
  let _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp (slab hf ha hb h)
  have hn := no_puncture_homeomorph (hf.comp continuous_subtype_val) (dense_on_slab hf hd ha hb)
    (a := l) (b := r) (fun x => x.property)
  let equiv : U ≃ₜ V := {
    toFun := fun x => ⟨⟨x.val,x.property.1.le,x.property.2.le⟩,x.property⟩
    invFun := fun y => ⟨y.val.val,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  rintro ⟨e⟩
  exact hn ⟨e.trans equiv⟩

/-- A coordinate with densely many singleton-fiber points forces two distinct
homeomorphism types, even if the other fibers have arbitrary cardinality. -/
theorem two_types [Nontrivial T] (hf : Continuous f) (hd : Dense {x | UniqueAt f x}) :
    ∃ S U : Set T, IsConnected S ∧ S.Nontrivial ∧ IsConnected U ∧ U.Nontrivial ∧
      ¬ Nonempty (S ≃ₜ U) := by
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨y,hy⟩ := exists_ne x
  have hxy : f y ≠ f x := fun h => hy (hx y h)
  obtain ⟨m,n,hmn⟩ : ∃ m n : T, f m < f n := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y,x,h⟩
    · exact ⟨x,y,h⟩
  obtain ⟨a,_,han,ha⟩ := point_between hf hd hmn
  obtain ⟨b,hab,_,hb⟩ := point_between hf hd han
  obtain ⟨u,hau,hub,_⟩ := point_between hf hd hab
  obtain ⟨v,huv,hvb,_⟩ := point_between hf hd hub
  have huc : u ∈ f ⁻¹' Ioo (f a) (f b) := ⟨hau,hub⟩
  have hvc : v ∈ f ⁻¹' Ioo (f a) (f b) := ⟨hau.trans huv,hvb⟩
  have hac : a ∈ f ⁻¹' Icc (f a) (f b) := ⟨le_rfl,hab.le⟩
  exact ⟨_,_,⟨⟨a,hac⟩,slab hf ha hb hab.le⟩,
    ⟨a,hac,b,⟨hab.le,le_rfl⟩, fun h => hab.ne (congrArg f h)⟩,
    ⟨⟨u,huc⟩,open_slab hf hd a b⟩,⟨u,huc,v,hvc,fun h => huv.ne (congrArg f h)⟩,
    different_slices hf hd ha hb hab.le⟩

/-- An arbitrary Euclidean X already has an Erdős witness if it contains
a nondegenerate connected Z with a continuous real coordinate whose singleton-fiber points are dense. -/
theorem witness_of_dense_singleton_fibers {n : ℕ} {X Z : Set (EuclideanSpace ℝ (Fin n))}
    (hzx : Z ⊆ X) (hc : IsConnected Z) (hn : Z.Nontrivial)
    (g : Z → ℝ) (hg : Continuous g) (hd : Dense {x | UniqueAt g x}) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp hc.2
  let _ : Nontrivial Z := hn.coe_sort
  obtain ⟨S, U, hs, hsn, hu, hun, hne⟩ := two_types hg hd
  by_contra! copies
  have allCopies (P : Set Z) (hp : IsConnected P) (hpn : P.Nontrivial) : Nonempty (P ≃ₜ X) := by
    obtain ⟨e⟩ := copies (Subtype.val '' P) (by rintro _ ⟨z, _, rfl⟩; exact hzx z.property)
      (hp.image _ continuous_subtype_val.continuousOn) (hpn.image Subtype.val_injective)
    exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage P).trans e⟩
  obtain ⟨es⟩ := allCopies S hs hsn
  obtain ⟨eu⟩ := allCopies U hu hun
  exact hne ⟨es.trans eu.symm⟩

#print axioms witness_of_dense_singleton_fibers

end PositiveDenseFibers
