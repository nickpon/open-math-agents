import Erdos910SeparateInterpolation

/-! # Extending a puncture homeomorphism over the vertex of a Euclidean wedge -/

namespace Erdos910RationalWedge
open Set Topology Filter

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- A homeomorphism on punctured metric spaces that preserves distances to the
missing points extends to a homeomorphism sending one missing point to the other. -/
noncomputable def restoreVertex (p : X) (q : Y)
    (e : ↥({p}ᶜ : Set X) ≃ₜ ↥({q}ᶜ : Set Y))
    (hr : ∀ x, dist (e x).val q = dist x.val p) : X ≃ₜ Y := by
  classical
  let fill {A B : Type} (u : A) (v : B) (h : ↥({u}ᶜ : Set A) → ↥({v}ᶜ : Set B)) :=
    fun x => if hxu : x = u then v else (h ⟨x,hxu⟩).val
  have ct {A B : Type} [MetricSpace A] [MetricSpace B] (u : A) (v : B)
      (h : ↥({u}ᶜ : Set A) → ↥({v}ᶜ : Set B)) (hc : Continuous h)
      (hd : ∀ x, dist (h x).val v = dist x.val u) : Continuous (fill u v h) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = u
    · subst x
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε,hε,?_⟩
      intro y hy
      by_cases hyeq : y = u
      · simp [hyeq,hε]
      · simpa only [fill, dif_pos rfl, dif_neg hyeq, hd] using hy
    · apply ContinuousOn.continuousAt (s := {u}ᶜ) _ (isClosed_singleton.isOpen_compl.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtype_val.comp hc using 1
      funext y
      exact dif_neg y.property
  have inv {A B : Type} (u : A) (v : B)
      (f : ↥({u}ᶜ : Set A) → ↥({v}ᶜ : Set B))
      (g : ↥({v}ᶜ : Set B) → ↥({u}ᶜ : Set A)) (hi : Function.LeftInverse g f) :
      Function.LeftInverse (fill v u g) (fill u v f) := by
    intro x
    by_cases hx : x = u
    · simp [fill,hx]
    · let w : ↥({u}ᶜ : Set A) := ⟨x,hx⟩
      have hn : (f w).val ≠ v := (f w).property
      change (if h : (if h' : x = u then v else (f ⟨x,h'⟩).val) = v then u else
        (g ⟨_,h⟩).val) = x
      simp only [dif_neg hx]
      exact (dif_neg hn).trans (congrArg Subtype.val (hi w))
  exact ⟨⟨fill p q e, fill q p e.symm, inv p q e e.symm e.symm_apply_apply,
    inv q p e.symm e e.apply_symm_apply⟩, ct p q e e.continuous hr,
    ct q p e.symm e.symm.continuous (fun y => by simpa using (hr (e.symm y)).symm)⟩

/-- Bounded-height sheets over X glued at p. -/
def Wedge (p : X) (S : Set ℝ) := {z : X × ℝ | ∃ t ∈ S, z.2 = t * dist z.1 p}

def vertex (p : X) {S : Set ℝ} (hne : S.Nonempty) : Wedge p S :=
  ⟨(p,0), hne.imp fun t ht => ⟨ht, by simp⟩⟩

/-- Away from the vertex the sheet coordinate is recovered by division by the
distance to p. -/
noncomputable def parameters (p : X) (S : Set ℝ) :
    (↥({p}ᶜ : Set X) × S) ≃ₜ ↥{z : Wedge p S | z.val.1 ≠ p} := by
  let away := {z : Wedge p S | z.val.1 ≠ p}
  let F (w : ↥({p}ᶜ : Set X) × S) : away :=
    ⟨⟨(w.1.val, w.2.val * dist w.1.val p), w.2.val, w.2.property, rfl⟩, w.1.property⟩
  have val_mem (z : away) : z.val.val.2 / dist z.val.val.1 p ∈ S := by
    obtain ⟨t,ht,he⟩ := z.val.property
    rw [he,mul_div_cancel_right₀ _ (dist_ne_zero.mpr z.property)]
    exact ht
  let G (z : away) : ↥({p}ᶜ : Set X) × S :=
    (⟨z.val.val.1,z.property⟩,⟨z.val.val.2 / dist z.val.val.1 p,val_mem z⟩)
  refine ⟨⟨F,G, ?_, ?_⟩,?_,?_⟩
  · intro w
    exact Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ _ (dist_ne_zero.mpr w.1.property)))
  · intro z
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ (dist_ne_zero.mpr z.property))))
  · dsimp [F]
    fun_prop
  · dsimp [G]
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro z
        exact dist_ne_zero.mpr z.property


private def deleteCongr (e : X ≃ₜ Y) (x : X) :
    ↥({x}ᶜ : Set X) ≃ₜ ↥({e x}ᶜ : Set Y) where
  toFun w := ⟨e w.val, fun h => w.property (e.injective h)⟩
  invFun w := ⟨e.symm w.val, fun h => w.property ((e.apply_symm_apply _).symm.trans (congrArg e h))⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def swapDeletions (x : X) (y : ↥({x}ᶜ : Set X)) :
    ↥({y}ᶜ : Set ↥({x}ᶜ : Set X)) ≃ₜ
      ↥({(⟨x, Ne.symm y.property⟩ : ↥({y.val}ᶜ : Set X))}ᶜ : Set ↥({y.val}ᶜ : Set X)) where
  toFun w := ⟨⟨w.val.val, fun h => w.property (Subtype.ext h)⟩,
    fun h => w.val.property (congrArg Subtype.val h)⟩
  invFun w := ⟨⟨w.val.val, fun h => w.property (Subtype.ext h)⟩,
    fun h => w.val.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private theorem ne_vertex_iff (p : X) {S : Set ℝ} (hn : S.Nonempty) (z : Wedge p S) :
    z ≠ vertex p hn ↔ z.val.1 ≠ p := by
  constructor
  · intro hz hx
    apply hz
    obtain ⟨t, -, ht⟩ := z.property
    exact Subtype.ext (Prod.ext hx (by change z.val.2 = 0; simp [ht,hx]))
  · intro hx hz
    exact hx (congrArg (fun w : Wedge p S => w.val.1) hz)

private noncomputable def chart (p : X) {S : Set ℝ} (hn : S.Nonempty) :
    (↥({p}ᶜ : Set X) × S) ≃ₜ ↥({vertex p hn}ᶜ : Set (Wedge p S)) :=
  (parameters p S).trans (Homeomorph.setCongr (Set.ext fun z => (ne_vertex_iff p hn z).symm))

private theorem radius (p : X) {S : Set ℝ} (hn : S.Nonempty) (hs : S ⊆ Icc 0 1)
    (w : Wedge p S) : dist w (vertex p hn) = dist w.val.1 p := by
  change max (dist w.val.1 p) (dist w.val.2 0) = _
  apply max_eq_left
  obtain ⟨t,ht,he⟩ := w.property
  have ht' := hs ht
  rw [he, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht'.1 dist_nonneg)]
  exact mul_le_of_le_one_left dist_nonneg ht'.2

/-- All nonvertex punctures of this Euclidean wedge are homeomorphic to the whole
space. The rational sheet parameter can be any countable, densely ordered subset
of the unit interval, without endpoints, carrying its order topology. -/
theorem wedge_puncture (p : X) {S : Set ℝ} (hn : S.Nonempty) (hs : S ⊆ Icc 0 1)
    [TotallySeparatedSpace ↥({p}ᶜ : Set X)] [SecondCountableTopology ↥({p}ᶜ : Set X)]
    [Countable S] [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S] [OrderTopology S]
    (z : Wedge p S) (hz : z ≠ vertex p hn) :
    Nonempty (Wedge p S ≃ₜ ↥({z}ᶜ : Set (Wedge p S))) := by
  let o := vertex p hn
  let m := chart p hn
  let u := m.symm ⟨z,hz⟩
  obtain ⟨H, hH⟩ := Erdos910SeparateInterpolation.product_puncture u.1 u.2
  let y := m u
  have hy : y.val = z := congrArg Subtype.val (m.apply_symm_apply ⟨z,hz⟩)
  suffices res : Nonempty (Wedge p S ≃ₜ ↥({y.val}ᶜ : Set (Wedge p S))) by rwa [hy] at res
  let v : ↥({y.val}ᶜ : Set (Wedge p S)) := ⟨o, Ne.symm y.property⟩
  let E := ((m.symm.trans H).trans (deleteCongr m u)).trans (swapDeletions o y)
  apply Nonempty.intro (restoreVertex o v E ?_)
  intro w
  change dist (m (H (m.symm w)).val).val o = dist w.val o
  rw [radius p hn hs, radius p hn hs]
  change dist (H (m.symm w)).val.1.val p = _
  rw [hH]
  have back := congrArg (fun q : ↥({o}ᶜ : Set (Wedge p S)) => q.val.val.1) (m.apply_symm_apply w)
  exact congrArg (fun x => dist x p) back


/-- Removing a sheet except for its common vertex leaves a dense connected set.
The omitted part contains an injective image of the entire punctured base. -/
theorem dense_connected_missing_sheet [PreconnectedSpace X] (p : X) {S : Set ℝ}
    (b : S) (hd : Dense ({b}ᶜ : Set S)) :
    ∃ A : Set (Wedge p S), Dense A ∧ IsConnected A ∧
      Nonempty (↥({p}ᶜ : Set X) ↪ ↥(Aᶜ)) := by
  let sheet (t : S) (x : X) : Wedge p S :=
    ⟨(x, t.val * dist x p),t.val,t.property,rfl⟩
  let A : Set (Wedge p S) := ⋃ t : ↥({b}ᶜ : Set S), range (sheet t.val)
  let o := vertex p (show S.Nonempty from ⟨b.val,b.property⟩)
  have zero (t : S) : sheet t p = o :=
    Subtype.ext (Prod.ext rfl (by change _ * dist p p = 0; simp))
  let _ : Nonempty S := ⟨b⟩
  obtain ⟨t,ht⟩ := hd.nonempty
  have hp (u : ↥({b}ᶜ : Set S)) : o ∈ range (sheet u.val) := ⟨p,zero _⟩
  have conn : IsConnected A := by
    refine ⟨⟨o,mem_iUnion.mpr ⟨⟨t,ht⟩,hp _⟩⟩, ?_⟩
    apply isPreconnected_iUnion ⟨o,mem_iInter.mpr hp⟩
    intro u
    apply isPreconnected_range
    dsimp [sheet]
    fun_prop
  refine ⟨A, ?_, conn, ?_⟩
  · rintro ⟨⟨x,r⟩,t,ht,he⟩
    let g (u : S) := sheet u x
    have hg : Continuous g := by dsimp [g,sheet]; fun_prop
    have hi : g '' {b}ᶜ ⊆ A := by
      rintro _ ⟨u,hu,rfl⟩
      exact mem_iUnion.mpr ⟨⟨u,hu⟩,x,rfl⟩
    apply closure_mono hi
    apply image_closure_subset_closure_image hg
    exact ⟨⟨t,ht⟩,hd _,Subtype.ext (Prod.ext rfl he.symm)⟩
  · have excluded (x : ↥({p}ᶜ : Set X)) : sheet b x.val ∉ A := by
      intro h
      obtain ⟨u,y,he⟩ := mem_iUnion.mp h
      have eq : y = x.val := congrArg (fun q : Wedge p S => q.val.1) he
      subst y
      have height := congrArg (fun q : Wedge p S => q.val.2) he
      change u.val.val * dist x.val p = b.val * dist x.val p at height
      exact u.property (Subtype.ext (mul_right_cancel₀ (dist_ne_zero.mpr x.property) height))
    exact ⟨⟨fun x => ⟨sheet b x.val,excluded x⟩,fun x y h =>
      Subtype.ext (congrArg (fun w : ↥(Aᶜ) => w.val.val.1) h)⟩⟩

#print axioms dense_connected_missing_sheet
#print axioms wedge_puncture

end Erdos910RationalWedge
