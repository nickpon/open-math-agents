import FormalConjectures.ErdosProblems.«910»
import Mathlib.Order.CountableDenseLinearOrder

/-! # Deleting a point from a product by interpolating increasing maps of its fibers

An increasing family of order embeddings gives a homeomorphism onto the punctured
product when the first-coordinate sections vary continuously and the images have
the prescribed one-point defect.
-/

namespace Erdos910SeparateInterpolation
open Set Filter Function Topology

variable {D S : Type*} [TopologicalSpace D] [TopologicalSpace S] [LinearOrder S]
    [OrderTopology S] [DenselyOrdered S]

/-- A strictly increasing map with dense range, continuous in its parameter for each
fixed argument, is jointly continuous. -/
theorem continuous_family {f : D → S → S} (hm : ∀ x, StrictMono (f x))
    (hd : ∀ x, DenseRange (f x)) (hc : ∀ t, Continuous (fun x => f x t)) :
    Continuous (fun z : D × S => f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨s, hbs, hst⟩ := (hd x).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
    have hs : s < t := (hm x).lt_iff_lt.mp hst
    have h1 : ∀ᶠ z : D × S in 𝓝 (x,t), b < f z.1 s :=
      ((hc s).comp continuous_fst).continuousAt.eventually (Ioi_mem_nhds hbs)
    have h2 : ∀ᶠ z : D × S in 𝓝 (x,t), s < z.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hs)
    filter_upwards [h1,h2] with z hz1 hz2 using hz1.trans ((hm _ ) hz2)
  · intro b hb
    obtain ⟨s, hts, hsb⟩ := (hd x).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
    have hs : t < s := (hm x).lt_iff_lt.mp hts
    have h1 : ∀ᶠ z : D × S in 𝓝 (x,t), f z.1 s < b :=
      ((hc s).comp continuous_fst).continuousAt.eventually (Iio_mem_nhds hsb)
    have h2 : ∀ᶠ z : D × S in 𝓝 (x,t), z.2 < s :=
      continuous_snd.continuousAt.eventually (Iio_mem_nhds hs)
    filter_upwards [h1,h2] with z hz1 hz2 using ((hm _) hz2).trans hz1

/-- The family yields a homeomorphism onto its actual fiberwise range, even when
that range is a punctured product. -/
noncomputable def homeomorphRange {f : D → S → S} (hm : ∀ x, StrictMono (f x))
    (hd : ∀ x, DenseRange (f x)) (hc : ∀ t, Continuous (fun x => f x t)) :
    (D × S) ≃ₜ ↥{z : D × S | z.2 ∈ range (f z.1)} := by
  let Y := {z : D × S | z.2 ∈ range (f z.1)}
  let F (z : D × S) : Y := ⟨(z.1,f z.1 z.2), mem_range_self _⟩
  have hF : Bijective F := by
    constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ h
      have he : x = y := congrArg (fun w : Y => w.val.1) h
      subst y
      exact Prod.ext rfl ((hm x).injective (congrArg (fun w : Y => w.val.2) h))
    · rintro ⟨⟨x,t⟩,s,hs⟩
      exact ⟨(x,s), Subtype.ext (Prod.ext rfl hs)⟩
  let e := Equiv.ofBijective F hF
  have first (z : Y) : (e.symm z).1 = z.val.1 :=
    congrArg (fun w : Y => w.val.1) (e.apply_symm_apply z)
  have second (z : Y) : f z.val.1 (e.symm z).2 = z.val.2 := by
    have h := congrArg (fun w : Y => w.val.2) (e.apply_symm_apply z)
    change f (e.symm z).1 (e.symm z).2 = _ at h
    rwa [first] at h
  refine ⟨e, (continuous_fst.prodMk (continuous_family hm hd hc)).subtype_mk _, ?_⟩
  apply Continuous.prodMk
  · change Continuous (fun z : Y => (e.symm z).1)
    simp_rw [first]
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have hlt : f z.val.1 b < z.val.2 := second z ▸ (hm _ hb)
      have hevt : ∀ᶠ w : Y in 𝓝 z, f w.val.1 b < w.val.2 :=
        (isOpen_lt ((hc b).comp (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val)).mem_nhds hlt
      filter_upwards [hevt] with w hw
      change f w.val.1 b < w.val.2 at hw
      rw [← second w] at hw
      exact (hm _).lt_iff_lt.mp hw
    · intro b hb
      have hlt : z.val.2 < f z.val.1 b := second z ▸ (hm _ hb)
      have hevt : ∀ᶠ w : Y in 𝓝 z, w.val.2 < f w.val.1 b :=
        (isOpen_lt (continuous_snd.comp continuous_subtype_val)
          ((hc b).comp (continuous_fst.comp continuous_subtype_val))).mem_nhds hlt
      filter_upwards [hevt] with w hw
      change w.val.2 < f w.val.1 b at hw
      rw [← second w] at hw
      exact (hm _).lt_iff_lt.mp hw


open Order Order.PartialIso

/-- The back-and-forth argument for countable dense orders can start with a
specified finite partial matching. -/
theorem extend_finite {A : Type*} [LinearOrder A] [DenselyOrdered A]
    [NoMinOrder A] [NoMaxOrder A] [Nonempty A] [Countable A]
    (c : PartialIso A A) : ∃ e : A ≃o A, ∀ xy ∈ c.val, e xy.1 = xy.2 := by
  classical
  cases nonempty_encodable A
  let req : A ⊕ A → Cofinal (PartialIso A A) := Sum.elim (definedAtLeft A) (definedAtRight A)
  let I : Ideal (PartialIso A A) := idealOfCofinals c req
  let F a := funOfIdeal a I (cofinal_meets_idealOfCofinals c req (Sum.inl a))
  let G b := invOfIdeal b I (cofinal_meets_idealOfCofinals c req (Sum.inr b))
  let e := OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) fun a b => by
    obtain ⟨u, hu, h1⟩ := (F a).property
    obtain ⟨v, hv, h2⟩ := (G b).property
    obtain ⟨w, -, uw, vw⟩ := I.directed u hu v hv
    exact w.property (a, _) (uw h1) (_, b) (vw h2)
  refine ⟨e, ?_⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨u, hu, h1⟩ := (F a).property
  obtain ⟨w, -, uw, cw⟩ := I.directed u hu c (mem_idealOfCofinals c req)
  have h := w.property (a, (F a).val) (uw h1) (a,b) (cw hab)
  exact (eq_iff_eq_of_cmp_eq_cmp h).mp rfl

/-- Every increasing self-embedding of a countable dense order is a pointwise
eventually equal limit of order automorphisms. -/
theorem aut_approximation {A : Type*} [LinearOrder A] [DenselyOrdered A]
    [NoMinOrder A] [NoMaxOrder A] [Nonempty A] [Countable A]
    (h : A → A) (hh : StrictMono h) :
    ∃ e : ℕ → (A ≃o A), ∀ t, ∃ N, ∀ n ≥ N, e n t = h t := by
  classical
  obtain ⟨idx, hi⟩ := exists_surjective_nat A
  let F (n : ℕ) := (Finset.range (n+1)).image (fun i => (idx i,h (idx i)))
  have ok (n : ℕ) : ∀ p ∈ F n, ∀ q ∈ F n, cmp p.1 q.1 = cmp p.2 q.2 := by
    intro p hp q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact (hh.cmp_map_eq _ _).symm
  choose e he using fun n => extend_finite (⟨F n, ok n⟩ : PartialIso A A)
  refine ⟨e, ?_⟩
  intro t
  obtain ⟨i, rfl⟩ := hi t
  refine ⟨i, fun n hn => he n (idx i, h (idx i)) ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩


/-- Clopen tests detect a chosen point of a totally separated second-countable
space. No local compactness or zero-dimensionality is required. -/
theorem clopen_tests [TotallySeparatedSpace D] [SecondCountableTopology D]
    (a : D) : ∃ C : ℕ → Set D, (∀ i, IsClopen (C i)) ∧ (∀ i, a ∈ C i) ∧
      ∀ x, x ≠ a → ∃ i, x ∉ C i := by
  classical
  let _ : Nonempty D := ⟨a⟩
  have separate (x : D) : ∃ U : Set D, IsClopen U ∧ a ∈ U ∧ (x ≠ a → x ∉ U) := by
    by_cases he : x = a
    · exact ⟨univ, isClopen_univ, mem_univ _, fun h => False.elim (h he)⟩
    obtain ⟨U, hu, ha, hx⟩ := exists_isClopen_of_totally_separated (Ne.symm he)
    exact ⟨U, hu, ha, fun _ => hx⟩
  choose U hu ha hx using separate
  have cover : ({a}ᶜ : Set D) ⊆ ⋃ x, (U x)ᶜ :=
    fun x h => mem_iUnion.mpr ⟨x, hx x h⟩
  obtain ⟨s, hs⟩ := (HereditarilyLindelofSpace.isLindelof ({a}ᶜ : Set D)).indexed_countable_subcover
    (fun x => (U x)ᶜ) (fun x => (hu x).isClosed.isOpen_compl) cover
  exact ⟨fun i => U (s i), fun i => hu (s i), fun i => ha (s i), fun x h => mem_iUnion.mp (hs h)⟩

omit [LinearOrder S] [OrderTopology S] [DenselyOrdered S] in
/-- A family of rapidly stabilized approximations on clopen shells. -/
private theorem patched_family {A : Type*} (a : D) (C : ℕ → Set D)
    (hc : ∀ i, IsClopen (C i)) (ha : ∀ i, a ∈ C i) (sep : ∀ x, x ≠ a → ∃ i, x ∉ C i)
    (e : ℕ → A → S) (h : A → S) (stable : ∀ t, ∃ N, ∀ n ≥ N, e n t = h t) :
    ∃ f : D → A → S, f a = h ∧ (∀ x, x ≠ a → ∃ n, f x = e n) ∧
      ∀ t, Continuous (fun x => f x t) := by
  classical
  let k (x : D) (hx : x ≠ a) := Nat.find (sep x hx)
  let f (x : D) := if hx : x = a then h else e (k x hx)
  have fin (x : D) (n : ℕ) :
      ∀ᶠ y in 𝓝 x, ∀ i ≤ n, (y ∈ C i ↔ x ∈ C i) := by
    have one (i : ℕ) : ∀ᶠ y in 𝓝 x, (y ∈ C i ↔ x ∈ C i) := by
      by_cases hx : x ∈ C i
      · filter_upwards [(hc i).isOpen.mem_nhds hx] with y hy using iff_of_true hy hx
      · filter_upwards [(hc i).isClosed.isOpen_compl.mem_nhds hx] with y hy using iff_of_false hy hx
    induction n with
    | zero => filter_upwards [one 0] with y hy i hi using (Nat.le_zero.mp hi) ▸ hy
    | succ n ih =>
      filter_upwards [ih,one (n+1)] with y hy hy' i hi
      exact (Nat.lt_or_eq_of_le hi).elim (fun hlt => hy i (Nat.le_of_lt_succ hlt)) (fun he => he ▸ hy')
  refine ⟨f, by simp [f], fun x hx => ⟨k x hx, by simp [f,hx]⟩, ?_⟩
  intro t
  rw [continuous_iff_continuousAt]
  intro x
  apply (continuousAt_const : ContinuousAt (fun _ : D => f x t) x).congr
  by_cases he : x = a
  · subst x
    obtain ⟨N, hN⟩ := stable t
    filter_upwards [fin a N] with y hy
    by_cases hya : y = a
    · subst y; rfl
    have nk : N ≤ k y hya := by
      by_contra! hlt
      exact Nat.find_spec (sep y hya) ((hy _ hlt.le).mpr (ha _))
    simp [f, hya, hN _ nk]
  · filter_upwards [fin x (k x he)] with y hy
    have miss : y ∉ C (k x he) := fun h => Nat.find_spec (sep x he) ((hy _ le_rfl).mp h)
    have hya : y ≠ a := fun h => miss (h ▸ ha _)
    have eq : k y hya = k x he := by
      apply le_antisymm (Nat.find_min' (sep y hya) miss)
      by_contra! lt
      have hxm : x ∈ C (k y hya) := not_not.mp (Nat.find_min (sep x he) lt)
      exact Nat.find_spec (sep y hya) ((hy _ lt.le).mpr hxm)
    simp [f,he,hya,eq]


/-- A product of a totally separated second-countable space and a countable dense
linear order without endpoints is homeomorphic to each of its one-point
deletions. The homeomorphism preserves the first coordinate. -/
theorem product_puncture [TotallySeparatedSpace D] [SecondCountableTopology D]
    [Countable S] [NoMinOrder S] [NoMaxOrder S] (a : D) (b : S) :
    ∃ H : (D × S) ≃ₜ ↥({(a,b)}ᶜ : Set (D × S)), ∀ z, (H z).val.1 = z.1 := by
  classical
  let B := ({b}ᶜ : Set S)
  have between {r t : S} (hr : r < t) : ∃ u : B, r < u.val ∧ u.val < t := by
    obtain ⟨s, hrs, hst⟩ := exists_between hr
    by_cases hsb : s = b
    · obtain ⟨u, hru, hus⟩ := exists_between hrs
      exact ⟨⟨u, hus.ne.trans_eq hsb⟩, hru, hus.trans hst⟩
    · exact ⟨⟨s,hsb⟩,hrs,hst⟩
  let _ : Nonempty S := ⟨b⟩
  let _ : Nonempty B := by
    obtain ⟨s, hsb⟩ := exists_lt b
    exact ⟨⟨s,hsb.ne⟩⟩
  let _ : DenselyOrdered B := ⟨fun x y hxy => between hxy⟩
  let _ : NoMinOrder B := ⟨fun x => by
    obtain ⟨t,ht⟩ := exists_lt x.val
    obtain ⟨u,-,hu⟩ := between ht
    exact ⟨u,hu⟩⟩
  let _ : NoMaxOrder B := ⟨fun x => by
    obtain ⟨t,ht⟩ := exists_gt x.val
    obtain ⟨u,hu,-⟩ := between ht
    exact ⟨u,hu⟩⟩
  obtain ⟨punct⟩ := Order.iso_of_countable_dense S B
  let h (s : S) := (punct s).val
  have hm : StrictMono h := fun x y hxy => punct.strictMono hxy
  have hr : range h = B := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩; exact (punct s).property
    · intro hx
      refine ⟨punct.symm ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (punct.apply_symm_apply ⟨x,hx⟩)
  obtain ⟨e, he⟩ := aut_approximation h hm
  obtain ⟨C, hC, hCa, hCx⟩ := clopen_tests a
  obtain ⟨f, hfa, hfx, hfc⟩ := patched_family a C hC hCa hCx (fun n => e n) h he
  have mon (x : D) : StrictMono (f x) := by
    by_cases hx : x = a
    · simpa [hx,hfa] using hm
    · obtain ⟨n, hfn⟩ := hfx x hx
      rw [hfn]; exact (e n).strictMono
  have den (x : D) : DenseRange (f x) := by
    by_cases hx : x = a
    · change Dense (range (f x))
      rw [hx,hfa,hr]; exact dense_compl_singleton b
    · obtain ⟨n, hfn⟩ := hfx x hx
      rw [hfn]; exact (e n).surjective.denseRange
  have eq : {z : D × S | z.2 ∈ range (f z.1)} = {(a,b)}ᶜ := by
    ext ⟨x,t⟩
    change t ∈ range (f x) ↔ (x,t) ≠ (a,b)
    by_cases hx : x = a
    · subst x
      simp [hfa,hr,B]
    · obtain ⟨n, hfn⟩ := hfx x hx
      simp [hfn,(e n).surjective.range_eq,hx]
  exact ⟨(homeomorphRange mon den hfc).trans (Homeomorph.setCongr eq), fun z => rfl⟩

#print axioms product_puncture

end Erdos910SeparateInterpolation
