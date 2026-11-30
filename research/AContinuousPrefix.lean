import Mathlib

/-! MathOverflow 323713, a counterexample for James Baxter's
pointwise summable family of single-point spikes. -/

namespace SpikeCutoffs

open Set MeasureTheory TopologicalSpace

theorem exists_cutoffs :
    ∃ (a b : ℕ → ℝ) (R : Set ℝ),
      (∀ n, 0 ≤ a n ∧ a n < b n ∧ b n ≤ 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ U : Set ℝ, IsOpen U → x ∈ U → ∃ n, Ioo (a n) (b n) ⊆ U) ∧
      MeasurableSet R ∧ R ⊆ Icc 0 1 ∧ 0 < volume R ∧
      ∀ r ∈ R, ∀ n, r ≤ a n ∨ b n ≤ r := by
  classical
  let Q := range (fun q : ℚ => (q : ℝ))
  have hQ : volume Q = 0 := (countable_range _).measure_zero _
  obtain ⟨D, hQD, hDo, hDsmall⟩ := Q.exists_isOpen_lt_of_lt (μ := volume) 1 (by simp [hQ])
  have hdense : Dense D := (Rat.denseRange_cast : Dense Q).mono hQD
  let R := Icc (0 : ℝ) 1 \ D
  have hpos : 0 < volume R := by
    apply lt_of_lt_of_le _ (le_measure_sdiff (μ := volume) (s₁ := Icc (0 : ℝ) 1) (s₂ := D))
    rw [tsub_pos_iff_lt]
    simpa [Real.volume_Icc] using hDsmall
  let B := {U : Set ℝ | U ∈ countableBasis ℝ ∧ (U ∩ Ioo 0 1).Nonempty}
  let _ : Countable B := ((countable_countableBasis ℝ).mono (fun _ h => h.1 : B ⊆ _)).to_subtype
  have mid : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨V, hV, hm, _⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open mid isOpen_Ioo
  let _ : Nonempty B := ⟨⟨V,hV,1/2,hm,mid⟩⟩
  obtain ⟨N, hN⟩ := exists_surjective_nat B
  have make (n : ℕ) :
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ ((N n).val ∩ Ioo 0 1) ∩ D := by
    have hopen : IsOpen ((N n).val ∩ Ioo (0 : ℝ) 1) := ((isBasis_countableBasis ℝ).isOpen (N n).2.1).inter isOpen_Ioo
    exact (hopen.inter hDo).exists_Ioo_subset (hdense.inter_open_nonempty _ hopen (N n).2.2)
  choose a b hab hsub using make
  have bounds (n : ℕ) : (0 : ℝ) ≤ a n ∧ b n ≤ 1 :=
    (Ioo_subset_Ioo_iff (hab n)).mp ((hsub n).trans (inter_subset_left.trans inter_subset_right))
  refine ⟨a,b,R,(fun n => ⟨(bounds n).1, hab n, (bounds n).2⟩), ?_,
    measurableSet_Icc.diff hDo.measurableSet, sdiff_subset, hpos, ?_⟩
  · intro x hx U hU hxU
    obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hxU hU
    obtain ⟨n, hn⟩ := hN ⟨V,hV,x,hxV,hx⟩
    refine ⟨n, (hsub n).trans (inter_subset_left.trans (inter_subset_left.trans ?_))⟩
    simpa [hn] using hVU
  · intro r hr n
    by_contra! h
    exact hr.2 ((hsub n ⟨h.1, h.2⟩).2)

end SpikeCutoffs

open Set Cardinal MeasureTheory
open scoped Cardinal
namespace OMA.SpikeWitness

abbrev I := ↥(Set.Icc (0:ℝ) 1)

theorem distinct_representatives{I X : Type} (F : I → Set X) (h : ∀ i, #I ≤ #(F i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ F i := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt I
  have available (i : I) (g : ∀ j, j < i → X) :
      ∃ x ∈ F i, x ∉ range (fun j : Iio i => g j.1 j.2) := by
    by_contra! hall
    have hle := mk_le_mk_of_subset (show F i ⊆ range (fun j : Iio i => g j.1 j.2) from hall)
    exact ((mk_Iio_lt i hord).trans_le ((h i).trans (hle.trans mk_range_le))).false
  let step (i : I) (g : ∀ j, j < i → X) := (available i g).choose
  let f : I → X := wellFounded_lt.fix step
  have step_eq (i : I) : f i = step i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have properties (i : I) : f i ∈ F i ∧ f i ∉ range (fun j : Iio i => f j.1) := by
    have hx := (available i (fun j _ => f j)).choose_spec
    change step i (fun j _ => f j) ∈ _ ∧ step i (fun j _ => f j) ∉ _ at hx
    rwa [← step_eq i] at hx
  refine ⟨f, ?_, fun i => (properties i).1⟩
  intro i j he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((properties j).2 ⟨⟨i, hlt⟩, he⟩)
  · exact heq
  · exact False.elim ((properties i).2 ⟨⟨j, hgt⟩, he.symm⟩)

theorem spike_maps_from_cutoffs (a b : ℕ → ℝ) (R : Set ℝ)
    (h : ∀ n, 0 ≤ a n ∧ a n < b n ∧ b n ≤ 1)
    (hbase : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ U : Set ℝ, IsOpen U → x ∈ U →
      ∃ n, Ioo (a n) (b n) ⊆ U)
    (hRm : MeasurableSet R) (hRs : R ⊆ Icc 0 1) (hR : 0 < volume R)
    (hside : ∀ r ∈ R, ∀ n, r ≤ a n ∨ b n ≤ r) :
    ∃ t : ℕ × I → I, Function.Injective t ∧
      (∀ x : I, Icc (0:ℝ) 1 ⊆ closure (range (fun n : ℕ => (t (n,x) : ℝ)))) ∧
      ∃ R : Set ℝ, 0 < (volume.restrict (Icc (0:ℝ) 1)) R ∧
        ∀ r ∈ R, ∀ n, ∀ x y : I, ((t (n,x) : ℝ) ≤ r ↔ (t (n,y) : ℝ) ≤ r) := by
  have hsize (p : ℕ × I) : #(ℕ × I) ≤ #(Ioo (a p.1) (b p.1)) := by
    rw [mk_prod, lift_id, lift_id, mk_nat, mk_Icc_real zero_lt_one, mk_Ioo_real (h p.1).2.1]
    grw [aleph0_le_continuum]
    exact (mul_eq_self aleph0_le_continuum).le
  obtain ⟨f, hf, hmem⟩ := distinct_representatives (fun p : ℕ × I => Ioo (a p.1) (b p.1)) hsize
  let t (p : ℕ × I) : I := ⟨f p, ((h p.1).1.trans (hmem p).1.le), ((hmem p).2.le.trans (h p.1).2.2)⟩
  refine ⟨t, fun p q hpq => hf (congrArg Subtype.val hpq), ?_, R, ?_, ?_⟩
  · intro x
    nth_rw 1 [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    apply closure_minimal _ isClosed_closure
    intro y hy
    rw [mem_closure_iff]
    intro U hU hyU
    obtain ⟨n, hn⟩ := hbase y hy U hU hyU
    exact ⟨t (n,x), hn (hmem (n,x)), ⟨n, rfl⟩⟩
  · rwa [Measure.restrict_apply hRm, inter_eq_left.mpr hRs]
  · intro r hr n x y
    rcases hside r hr n with hr' | hr'
    · exact iff_of_false (not_le_of_gt (hr'.trans_lt (hmem (n,x)).1))
        (not_le_of_gt (hr'.trans_lt (hmem (n,y)).1))
    · exact iff_of_true ((hmem (n,x)).2.le.trans hr') ((hmem (n,y)).2.le.trans hr')
end OMA.SpikeWitness

open Set Function MeasureTheory Filter
open scoped Topology

namespace OMA.SpikeWitness


private noncomputable def wt (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

private theorem injSlice {t : ℕ × I → I} (hinj : Injective t) (x : I) :
    Injective (fun n : ℕ => t (n, x)) := fun _ _ h => congrArg Prod.fst (hinj h)

private noncomputable def extra (t : ℕ × I → I) (j : I) (x : ℝ) : ℝ := by
  classical exact if j ∉ range t ∧ x = (1 + (j : ℝ)) / 2 then 1 else 0

private noncomputable def spikes (t : ℕ × I → I) (j : I) (x : ℝ) : ℝ := by
  classical exact (if hx : x ∈ Icc (0 : ℝ) 1 then
    extend (fun n : ℕ => t (n, ⟨x, hx⟩)) wt 0 j else 0) + extra t j x

private lemma spikes_on (t : ℕ × I → I) (j x : I) :
    spikes t j x = extend (fun n : ℕ => t (n, x)) wt 0 j + extra t j x := by
  simp [spikes, x.property]

private lemma section_zero {t : ℕ × I → I} {j : I} (x : I)
    (hj : ¬ ∃ n : ℕ, t (n, x) = j) :
    extend (fun n : ℕ => t (n, x)) wt 0 j = 0 :=
  extend_apply' _ _ _ hj

private lemma spikes_hit {t : ℕ × I → I} (hinj : Injective t) (n : ℕ) (x : I) :
    spikes t (t (n, x)) x = wt n := by
  rw [spikes_on, (injSlice hinj x).extend_apply]
  simp [extra]

private lemma oneSpike {t : ℕ × I → I} (hinj : Injective t) (j : I) :
    ∃ x ∈ Icc (0:ℝ) 1, 0 < spikes t j x ∧
      ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → spikes t j y = 0 := by
  classical
  by_cases hj : j ∈ range t
  · obtain ⟨⟨n, x⟩, rfl⟩ := hj
    refine ⟨x, x.property, (spikes_hit hinj n x).symm ▸ wt_pos n, ?_⟩
    intro y hy hxy
    let z : I := ⟨y, hy⟩
    change spikes t (t (n, x)) z = 0
    rw [spikes_on, section_zero]
    · simp [extra]
    · rintro ⟨m, e⟩
      exact hxy (congrArg (fun p : ℕ × I => (p.2 : ℝ)) (hinj e))
  · let z : ℝ := (1 + (j : ℝ)) / 2
    have hz : z ∈ Icc (0:ℝ) 1 := by
      have := j.property
      exact ⟨by dsimp [z]; linarith [this.1], by dsimp [z]; linarith [this.2]⟩
    have allZero (x : I) : extend (fun n : ℕ => t (n, x)) wt 0 j = 0 := by
      apply section_zero
      rintro ⟨n, h⟩
      exact hj ⟨(n, x), h⟩
    refine ⟨z, hz, ?_, ?_⟩
    · change 0 < spikes t j (⟨z, hz⟩ : I)
      rw [spikes_on, allZero]
      simp [extra, hj, z]
    · intro y hy hne
      change spikes t j (⟨y, hy⟩ : I) = 0
      rw [spikes_on, allZero]
      simpa [extra, hj, z] using hne

private lemma sumsAt {t : ℕ × I → I} (hinj : Injective t) (x : I) :
    Summable (fun j => spikes t j x) := by
  classical
  have he : Summable (fun j => extra t j x) := by
    apply summable_of_hasFiniteSupport
    apply Set.Subsingleton.finite
    intro j hj k hk
    have aux (i : I) (h : i ∈ support (fun j => extra t j (x : ℝ))) :
        (x : ℝ) = (1 + (i : ℝ)) / 2 := by
      change extra t i x ≠ 0 at h
      by_contra hn
      simp [extra, hn] at h
    apply Subtype.ext
    linarith [aux j hj, aux k hk]
  have hm := (summable_extend_zero (injSlice hinj x)).2 (show Summable wt from summable_geometric_two)
  exact (hm.add he).congr (fun j => (spikes_on t j x).symm)

private lemma denseAt {t : ℕ × I → I} (hinj : Injective t) (x : I)
    (h : Icc (0 : ℝ) 1 ⊆ closure (range (fun n : ℕ => (t (n, x) : ℝ)))) :
    Icc (0 : ℝ) 1 ⊆ closure {r : ℝ | ∃ j : I, (j : ℝ) = r ∧ 0 < spikes t j x} := by
  apply h.trans (closure_mono ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨t (n,x), rfl, (spikes_hit hinj n x).symm ▸ wt_pos n⟩

private lemma cutoff {t : ℕ × I → I} (hinj : Injective t) (r : ℝ)
    (x : I) (hx : (x : ℝ) < 1 / 2) :
    (∑' j : I, if (j : ℝ) ≤ r then spikes t j x else 0) =
      ∑' n : ℕ, if (t (n,x) : ℝ) ≤ r then wt n else 0 := by
  classical
  rw [← tsum_extend_zero (injSlice hinj x) (fun n => if (t (n,x) : ℝ) ≤ r then wt n else 0)]
  apply tsum_congr
  intro j
  by_cases h : ∃ n : ℕ, t (n,x) = j
  · obtain ⟨n, rfl⟩ := h
    rw [spikes_hit hinj, (injSlice hinj x).extend_apply]
  · rw [spikes_on, section_zero _ h, extend_apply' _ _ _ h]
    have hj := j.property.1
    have hne : (x : ℝ) ≠ (1 + (j : ℝ)) / 2 := by linarith
    simp [extra, hne]


theorem disproof (t : ℕ × I → I) (ht : Injective t)
    (hd : ∀ x : I, Icc (0 : ℝ) 1 ⊆ closure (range (fun n : ℕ => (t (n,x) : ℝ))))
    (R : Set ℝ) (hR : 0 < (volume.restrict (Icc (0 : ℝ) 1)) R)
    (huniform : ∀ r ∈ R, ∀ n, ∀ x y : I, ((t (n,x) : ℝ) ≤ r ↔ (t (n,y) : ℝ) ≤ r)) :
    ¬ ∀ f : I → ℝ → ℝ,
      (∀ j, ∃ x ∈ Icc (0 : ℝ) 1, 0 < f j x ∧ ∀ y ∈ Icc (0 : ℝ) 1, y ≠ x → f j y = 0) →
      (∀ x ∈ Icc (0 : ℝ) 1, Summable (fun j => f j x)) →
      (∀ x ∈ Icc (0 : ℝ) 1,
        Icc (0 : ℝ) 1 ⊆ closure {r : ℝ | ∃ j : I, (j : ℝ) = r ∧ 0 < f j x}) →
      ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ¬ ContinuousWithinAt (fun z => ∑' j : I, if (j : ℝ) ≤ r then f j z else 0)
            (Icc (0 : ℝ) 1) x := by
  classical
  intro claim
  have hdis := claim (spikes t) (oneSpike ht)
    (fun x hx => sumsAt ht ⟨x, hx⟩) (fun x hx => denseAt ht ⟨x, hx⟩ (hd _))
  obtain ⟨r, hr, hbad⟩ := ((frequently_ae_mem_iff.mpr hR.ne').and_eventually hdis).exists
  let U := Ioo (0 : ℝ) (1 / 2)
  have hUI : U ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.le, le_trans hx.2.le (by norm_num)⟩
  have hU : (volume.restrict (Icc (0 : ℝ) 1)) U ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hUI, Real.volume_Ioo]
    norm_num
  obtain ⟨x, hx, hxdis⟩ := ((frequently_ae_mem_iff.mpr hU).and_eventually hbad).exists
  apply hxdis
  apply ContinuousAt.continuousWithinAt
  let x' : I := ⟨x, hUI hx⟩
  let c := ∑' n : ℕ, if (t (n,x') : ℝ) ≤ r then wt n else 0
  apply (continuousAt_const (x := x) (y := c)).congr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  let z' : I := ⟨z, hUI hz⟩
  change c = ∑' j : I, if (j : ℝ) ≤ r then spikes t j z' else 0
  rw [cutoff ht r z' hz.2]
  apply tsum_congr
  intro n
  simp only [huniform r hr n x' z']

end OMA.SpikeWitness


open MeasureTheory

namespace OMA.S_mo_323713

private def unitInterval : Set ℝ := Set.Icc 0 1

private noncomputable def partialSum (f : unitInterval → ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∑' t : unitInterval, if (t : ℝ) ≤ r then f t x else 0

theorem counterexample : ¬ ( ∀ f : unitInterval → ℝ → ℝ,
    (∀ r, ∃ x ∈ unitInterval,
      0 < f r x ∧ ∀ y ∈ unitInterval, y ≠ x → f r y = 0) →
    (∀ x ∈ unitInterval, Summable (fun r => f r x)) →
    (∀ x ∈ unitInterval,
      unitInterval ⊆ closure {r : ℝ | ∃ t : unitInterval, (t : ℝ) = r ∧ 0 < f t x}) →
    ∀ᵐ r ∂(volume.restrict unitInterval), ∀ᵐ x ∂(volume.restrict unitInterval),
      ¬ ContinuousWithinAt (partialSum f r) unitInterval x) := by
  obtain ⟨a,b,R,h,hbase,hm,hs,hR,hside⟩ := SpikeCutoffs.exists_cutoffs
  obtain ⟨t,ht,hd,R',hR',hunif⟩ := OMA.SpikeWitness.spike_maps_from_cutoffs a b R h hbase hm hs hR hside
  exact OMA.SpikeWitness.disproof t ht hd R' hR' hunif

end OMA.S_mo_323713
