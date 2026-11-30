import Erdos910AnalyticPerfect
import Erdos910BorelCodes

/-! Compact-code concentration on an analytic Euclidean domain. -/

namespace Erdos910AnalyticCodes
open Set Function Topology Cardinal MeasureTheory
open scoped Cardinal

/-- Removing the preimage of a countable set of values of a relatively continuous map
from an analytic domain leaves an analytic set. -/
private theorem analytic_outside {T M : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [TopologicalSpace M] [T1Space M] [MeasurableSpace M] [BorelSpace M]
    {D : Set T} (hd : AnalyticSet D) {g : T → M} (gc : ContinuousOn g D)
    {S : Set M} (sc : S.Countable) : AnalyticSet (D ∩ g ⁻¹' Sᶜ) := by
  obtain ⟨Z,t,_,f,fc,eq⟩ := analyticSet_iff_exists_polishSpace_range.mp hd
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  have rng (z : Z) : f z ∈ D := eq ▸ mem_range_self z
  have hc : Continuous (g ∘ f) := gc.comp_continuous fc rng
  have ms : MeasurableSet ((g ∘ f) ⁻¹' Sᶜ) := hc.measurable sc.measurableSet.compl
  have e : D ∩ g ⁻¹' Sᶜ = f '' ((g ∘ f) ⁻¹' Sᶜ) := by
    ext x
    constructor
    · rintro ⟨xd,xc⟩
      obtain ⟨z,rfl⟩ := eq.symm ▸ xd
      exact ⟨z,xc,rfl⟩
    · rintro ⟨z,zc,rfl⟩
      exact ⟨rng z,zc⟩
  rw [e]
  exact ms.analyticSet_image fc.measurable

/-- The ambient space can be arbitrary. Only the domain of the code map needs to be
analytic. The countable exceptional set is in the domain, not just its image. -/
theorem countable_outside_dense_codes {n : ℕ} {X D P : Set (EuclideanSpace ℝ (Fin n))}
    {M : Type*} [TopologicalSpace M] [T1Space M] [MeasurableSpace M] [BorelSpace M]
    (hd : AnalyticSet D) (dx : D ⊆ X) (px : P ⊆ X)
    (dense : X ⊆ closure P) (pn : P.Nontrivial) (pc : P.Countable) (g : _ → M)
    (gc : ContinuousOn g D) (connected : ∀ K : Set M, IsCompact K →
      IsConnected (X \ (D ∩ g ⁻¹' K)))
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    (D ∩ g ⁻¹' (g '' (D ∩ P))ᶜ).Countable := by
  classical
  let S := g '' (D ∩ P)
  let B := D ∩ g ⁻¹' Sᶜ
  have sc : S.Countable := (pc.mono inter_subset_right).image g
  have bh : AnalyticSet B := analytic_outside hd gc sc
  by_contra unc
  obtain ⟨h,hr,hc,hi⟩ := Erdos910AnalyticPerfect.cantor_of_analytic bh unc
  let K := range h
  have kc : IsCompact K := isCompact_range hc
  let C := X \ (D ∩ g ⁻¹' (g '' K))
  have cc : IsConnected C := connected _ (kc.image_of_continuousOn (gc.mono (hr.trans inter_subset_left)))
  have ps : P ⊆ C := by
    intro x xp
    refine ⟨px xp,?_⟩
    rintro ⟨xd,y,yk,eq⟩
    exact (hr yk).2 (eq ▸ mem_image_of_mem g ⟨xd,xp⟩)
  have rest : K ⊆ (X ∩ closure C) \ C := by
    intro x xk
    have xd := (hr xk).1
    exact ⟨⟨dx xd,closure_mono ps (dense (dx xd))⟩,fun v => v.2 ⟨xd,mem_image_of_mem g xk⟩⟩
  have card : 𝔠 ≤ #K := by
    have factor : Injective (rangeFactorization h) := fun _ _ eq => hi (congrArg Subtype.val eq)
    simpa [K] using Cardinal.mk_le_of_injective factor
  obtain ⟨Y,yx,yc,yn,no⟩ := Erdos910Partial.witness_of_many_extensions cc (pn.mono ps)
    (show C ⊆ X from sdiff_subset) (fun _ v => (rest v).1.1)
    (Set.disjoint_left.mpr fun _ a b => (rest b).2 a) (fun _ v => (rest v).1.2)
    (card.trans_lt (cantor _))
  exact no (copies Y yx yc yn)

end Erdos910AnalyticCodes
