import JonesGraph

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

end Erdos910Order

namespace Erdos910Jones
open Set Cardinal
open scoped Cardinal

/-- Exactly continuum many nondegenerate connected subspaces occur on the witness. -/
theorem count_graph_eq {f : ℝ → Plane} (hf : Hits f) :
    #{s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial} = 𝔠 := by
  apply (count_graph f).antisymm
  let g (x : graphOf f) : ℝ := x.val.1
  let pt (t : ℝ) : graphOf f := ⟨(t,f t),rfl⟩
  have cg : Continuous g := continuous_fst.comp continuous_subtype_val
  have ig : Function.Injective g := by
    rintro ⟨⟨s,p⟩,hp⟩ ⟨⟨t,q⟩,hq⟩ h
    change s = t at h
    subst t
    exact Subtype.ext (Prod.ext rfl ((hp : p = f s).trans (hq : q = f s).symm))
  let _ : PreconnectedSpace (graphOf f) := isPreconnected_iff_preconnectedSpace.mp (graph_connected hf).2
  let S (r : ℝ) := g ⁻¹' Iic r
  have conn (r : ℝ) : IsConnected (S r) :=
    ⟨⟨pt r,(show r ≤ r from le_rfl)⟩,Erdos910Order.slice cg ig _⟩
  have nt (r : ℝ) : (S r).Nontrivial := by
    refine ⟨pt r,(show r ≤ r from le_rfl),pt (r-1),show r-1 ≤ r by linarith,?_⟩
    intro e
    have he : r = r-1 := congrArg g e
    linarith
  let T (r : ℝ) : {s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial} :=
    ⟨Subtype.val '' S r, by rintro _ ⟨z,_,rfl⟩; exact z.property,
      (conn r).image _ continuous_subtype_val.continuousOn, (nt r).image Subtype.val_injective⟩
  have inj : Function.Injective T := by
    intro a b he
    have hss : S a = S b :=
      (Set.image_injective.mpr Subtype.val_injective) (congrArg Subtype.val he)
    exact le_antisymm (show pt a ∈ S b from hss ▸ (show pt a ∈ S a from (show a ≤ a from le_rfl)))
      (show pt b ∈ S a from hss.symm ▸ (show pt b ∈ S b from (show b ≤ b from le_rfl)))
  exact mk_real ▸ mk_le_of_injective inj

end Erdos910Jones
