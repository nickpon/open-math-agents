import FormalConjectures.ErdosProblems.«910»

/-! # Connected Euclidean subspaces admitting an injective real coordinate
This includes graphs whose projection to the line is continuous and injective,
even if the inverse projection is discontinuous.
-/

namespace Erdos910Order
open Set Function

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {f : T → ℝ}

/-- Clamping the coordinate to two attained values gives a continuous retraction
onto the part between the corresponding points. -/
theorem closed_slice (hf : Continuous f) (hi : Injective f) {a b : T} (hab : f a ≤ f b) :
    IsPreconnected (f ⁻¹' Icc (f a) (f b)) := by
  let lo (x : T) := if f a ≤ f x then x else a
  let up (x : T) := if f x ≤ f b then x else b
  have hlo : Continuous lo := continuous_id.if_le continuous_const continuous_const hf
    (fun x h => (hi h).symm)
  have hup : Continuous up := continuous_id.if_le continuous_const hf continuous_const
    (fun x h => hi h)
  have hr : range (up ∘ lo) = f ⁻¹' Icc (f a) (f b) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change f a ≤ f (up (lo y)) ∧ f (up (lo y)) ≤ f b
      dsimp [up, lo]
      split_ifs <;> simp_all
    · intro hx
      exact ⟨x, by simp [up, lo, hx.1, hx.2]⟩
  rw [← hr]
  exact isPreconnected_range (hup.comp hlo)

/-- Pulling back any order interval preserves preconnectedness here. -/
theorem slice (hf : Continuous f) (hi : Injective f) (J : Set ℝ) [OrdConnected J] :
    IsPreconnected (f ⁻¹' J) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  wlog hxy : f x ≤ f y generalizing x y
  · obtain ⟨s, sub, hys, hxs, hs⟩ := this y hy x hx (le_of_not_ge hxy)
    exact ⟨s, sub, hxs, hys, hs⟩
  exact ⟨f ⁻¹' Icc (f x) (f y), fun _ h => (inferInstance : OrdConnected J).out (show f x ∈ J from hx) (show f y ∈ J from hy) h,
    ⟨le_rfl, hxy⟩, ⟨hxy, le_rfl⟩, closed_slice hf hi hxy⟩

theorem different_slices (hf : Continuous f) (hi : Injective f) {a b : T} (hab : f a < f b) :
    ¬ Nonempty (↥(f ⁻¹' Icc (f a) (f b)) ≃ₜ ↥(f ⁻¹' Ioo (f a) (f b))) := by
  rintro ⟨e⟩
  let L := f ⁻¹' Icc (f a) (f b)
  let U := f ⁻¹' Ioo (f a) (f b)
  let D := f ⁻¹' Ioc (f a) (f b)
  let left : L := ⟨a, le_rfl, hab.le⟩
  let inc : D → L := fun x => ⟨x.val, x.property.1.le, x.property.2⟩
  let g (x : D) := f (e (inc x)).val
  let t := f (e left).val
  have ht : f a < t ∧ t < f b := (e left).property
  have _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp (slice hf hi _)
  have hg : Continuous g := hf.comp (continuous_subtype_val.comp
    (e.continuous.comp (continuous_subtype_val.subtype_mk _)))
  have miss : t ∉ range g := by
    rintro ⟨x, hx⟩
    have he : e (inc x) = e left := Subtype.ext (hi hx)
    have hx' : x.val = a := congrArg Subtype.val (e.injective he)
    exact (ne_of_gt x.property.1) (congrArg f hx')
  have covers {z : ℝ} (hz : z ∈ Ioo (f a) (f b)) (hne : z ≠ t) : z ∈ range g := by
    obtain ⟨y, hy⟩ := (isPreconnected_range hf).Icc_subset (mem_range_self a) (mem_range_self b)
      (show z ∈ Icc (f a) (f b) from ⟨hz.1.le, hz.2.le⟩)
    let v : U := ⟨y, by change f y ∈ Ioo _ _; rwa [hy]⟩
    let u : L := e.symm v
    have hleft : f a < f u.val := lt_of_le_of_ne u.property.1 (by
      intro h
      have eq : left = u := Subtype.ext (hi h)
      have : e left = v := eq ▸ e.apply_symm_apply v
      exact hne (hy.symm.trans (congrArg (fun w : U => f w.val) this).symm))
    let d : D := ⟨u.val, hleft, u.property.2⟩
    exact ⟨d, (congrArg (fun w : U => f w.val) (e.apply_symm_apply v)).trans hy⟩
  obtain ⟨s, has, hst⟩ := exists_between ht.1
  obtain ⟨u, htu, hub⟩ := exists_between ht.2
  exact miss ((isPreconnected_range hg).Icc_subset
    (covers ⟨has, hst.trans ht.2⟩ hst.ne) (covers ⟨ht.1.trans htu, hub⟩ htu.ne')
    ⟨hst.le, htu.le⟩)

/-- Such a space contains two nonhomeomorphic, nondegenerate connected subspaces. -/
theorem two_types [Nontrivial T] (hf : Continuous f) (hi : Injective f) :
    ∃ S U : Set T, IsConnected S ∧ S.Nontrivial ∧ IsConnected U ∧ U.Nontrivial ∧
      ¬ Nonempty (S ≃ₜ U) := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne T
  obtain ⟨a,b,hab⟩ : ∃ a b : T, f a < f b := by
    rcases lt_or_gt_of_ne (hi.ne hne) with h | h
    · exact ⟨x,y,h⟩
    · exact ⟨y,x,h⟩
  obtain ⟨s,has,hsb⟩ := exists_between hab
  obtain ⟨t,hst,htb⟩ := exists_between hsb
  have range_interval := (isPreconnected_range hf).Icc_subset (mem_range_self a) (mem_range_self b)
  obtain ⟨u, hu⟩ := range_interval (show s ∈ Icc (f a) (f b) from ⟨has.le, hsb.le⟩)
  obtain ⟨v, hv⟩ := range_interval (show t ∈ Icc (f a) (f b) from ⟨(has.trans hst).le, htb.le⟩)
  have hu' : u ∈ f ⁻¹' Ioo (f a) (f b) := by change f u ∈ Ioo _ _; rw [hu]; exact ⟨has,hsb⟩
  have hv' : v ∈ f ⁻¹' Ioo (f a) (f b) := by change f v ∈ Ioo _ _; rw [hv]; exact ⟨has.trans hst,htb⟩
  have huv : u ≠ v := fun he => hst.ne (hu ▸ hv ▸ congrArg f he)
  have ha : a ∈ f ⁻¹' Icc (f a) (f b) := ⟨le_rfl, hab.le⟩
  exact ⟨_, _, ⟨⟨a,ha⟩, closed_slice hf hi hab.le⟩,
    ⟨a,ha,b,⟨hab.le,le_rfl⟩, fun he => hab.ne (congrArg f he)⟩,
    ⟨⟨u,hu'⟩, slice hf hi _⟩, ⟨u,hu',v,hv',huv⟩, different_slices hf hi hab⟩

/-- An arbitrary Euclidean X already has an Erdős witness if it contains
a nondegenerate connected Z with an injective continuous real coordinate. -/
theorem witness_of_real_coordinate {n : ℕ} {X Z : Set (EuclideanSpace ℝ (Fin n))}
    (hzx : Z ⊆ X) (hc : IsConnected Z) (hn : Z.Nontrivial)
    (g : Z → ℝ) (hg : Continuous g) (hinj : Injective g) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp hc.2
  let _ : Nontrivial Z := hn.coe_sort
  obtain ⟨S, U, hs, hsn, hu, hun, hne⟩ := two_types hg hinj
  by_contra! copies
  have allCopies (P : Set Z) (hp : IsConnected P) (hpn : P.Nontrivial) : Nonempty (P ≃ₜ X) := by
    obtain ⟨e⟩ := copies (Subtype.val '' P) (by rintro _ ⟨z, _, rfl⟩; exact hzx z.property)
      (hp.image _ continuous_subtype_val.continuousOn) (hpn.image Subtype.val_injective)
    exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage P).trans e⟩
  obtain ⟨es⟩ := allCopies S hs hsn
  obtain ⟨eu⟩ := allCopies U hu hun
  exact hne ⟨es.trans eu.symm⟩

end Erdos910Order
