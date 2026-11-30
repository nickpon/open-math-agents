import Erdos910BorelRemainder
import Mathlib.Topology.MetricSpace.Perfect

/-! Countable concentration of continuous codes in a Borel 910(i) counterexample. -/

open Set Topology Function Cardinal
open scoped Cardinal

namespace Erdos910BorelCodes

/-- Every uncountable Borel subset of a Polish space contains an uncountable compact subset. -/
theorem compact_subset_of_borel {T : Type*} [t : TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] {A : Set T} (hA : MeasurableSet A)
    (unc : ¬ A.Countable) : ∃ K ⊆ A, IsCompact K ∧ ¬ K.Countable := by
  classical
  obtain ⟨t', refines, pol, closed, _⟩ := hA.isClopenable
  obtain ⟨g, sub, cont, inj⟩ :=
    @IsClosed.exists_nat_bool_injection_of_not_countable T t' pol A closed unc
  let _ : TopologicalSpace T := t
  have c' : Continuous g := @Continuous.comp _ T T _ t' t g id (continuous_id_of_le refines) cont
  refine ⟨range g,sub,isCompact_range c',?_⟩
  intro count
  have : Countable (range g) := count
  have factor : Injective (rangeFactorization g) := fun _ _ h => inj (congrArg Subtype.val h)
  obtain ⟨sequence, onto⟩ := countable_iff_exists_surjective.mp factor.countable
  obtain ⟨n,eq⟩ := onto (fun i => !(sequence i i))
  have impossible := congrFun eq n
  cases h : sequence n n <;> simp [h] at impossible

/-- On a Borel subset of any 910(i) counterexample, a relatively continuous map with connected
complements of compact-code preimages is concentrated on the codes of every
relative dense set, up to countably many points. -/
theorem countable_outside_dense_codes {n : ℕ} {X D P : Set (EuclideanSpace ℝ (Fin n))}
    {M : Type*} [TopologicalSpace M] [T1Space M] [MeasurableSpace M] [BorelSpace M]
    (hd : MeasurableSet D) (dx : D ⊆ X) (px : P ⊆ X)
    (dense : X ⊆ closure P) (pn : P.Nontrivial) (pc : P.Countable) (g : _ → M)
    (gc : ContinuousOn g D) (connected : ∀ K : Set M, IsCompact K →
      IsConnected (X \ (D ∩ g ⁻¹' K)))
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    (D ∩ g ⁻¹' (g '' (D ∩ P))ᶜ).Countable := by
  classical
  let S := g '' (D ∩ P)
  let B := D ∩ g ⁻¹' Sᶜ
  have sc : S.Countable := (pc.mono inter_subset_right).image g
  let r : D → M := D.domRestrict g
  have rc : Continuous r := continuousOn_iff_continuous_domRestrict.mp gc
  have bm : MeasurableSet B := by
    have e : B = Subtype.val '' (r ⁻¹' Sᶜ) := by
      ext x
      exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨y,hy,e⟩ => e ▸ ⟨y.property,hy⟩⟩
    rw [e]
    exact (MeasurableEmbedding.subtype_coe hd).measurableSet_image' (rc.measurable sc.measurableSet.compl)
  by_contra unc
  obtain ⟨K,kb,kc,ku⟩ := compact_subset_of_borel bm unc
  let C := X \ (D ∩ g ⁻¹' (g '' K))
  have cc : IsConnected C := connected _ (kc.image_of_continuousOn (gc.mono (kb.trans inter_subset_left)))
  have ps : P ⊆ C := by
    intro x xp
    refine ⟨px xp,?_⟩
    rintro ⟨xd,y,yk,eq⟩
    exact (kb yk).2 (eq ▸ mem_image_of_mem g ⟨xd,xp⟩)
  have rest : K ⊆ (X ∩ closure C) \ C := by
    intro x xk
    have xd := (kb xk).1
    exact ⟨⟨dx xd,closure_mono ps (dense (dx xd))⟩,fun h => h.2 ⟨xd,mem_image_of_mem g xk⟩⟩
  let _ : StandardBorelSpace K := kc.isClosed.measurableSet.standardBorel
  have card : #K = 𝔠 := (Cardinal.mk_congr (PolishSpace.measurableEquivOfNotCountable
    (α := K) (β := ℝ) (fun h => ku h) (not_countable (α := ℝ))).toEquiv).trans mk_real
  obtain ⟨Y,ys,yc,yn,no⟩ := Erdos910Partial.witness_of_many_extensions cc (pn.mono ps)
    (show C ⊆ X from sdiff_subset) (fun _ h => (rest h).1.1)
    (Set.disjoint_left.mpr fun _ a b => (rest b).2 a) (fun _ h => (rest h).1.2)
    (card ▸ cantor 𝔠 : 𝔠 < 2 ^ #K)
  exact no (copies Y ys yc yn)

end Erdos910BorelCodes
