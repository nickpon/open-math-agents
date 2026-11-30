import FormalConjectures.ErdosProblems.«910»

/-!
# Connected subsets and homeomorphism types in Erdős 910(i)

A separable subspace has at most continuum many homeomorphic copies in Euclidean space.
This counting observation also occurs in Left to Solve pull request 146147 by Rainbows4Blood.
Here it bounds each fiber of the quotient by homeomorphism. Applying it to the subsets
between a connected set and its relative closure yields a restriction on every counterexample.

See https://github.com/lefttosolve2/open-math-agents/pull/146147 and Erdős,
*Some remarks on connected sets* (1944), pp. 442–446.
-/

namespace Erdos910Partial

open Set Cardinal TopologicalSpace
open scoped Cardinal

/-- Sampling a continuous map on a dense sequence determines its image and the map itself. -/
theorem count_maps (A : Type) [TopologicalSpace A] [SeparableSpace A] [Nonempty A] (n : ℕ) :
    #(C(A, EuclideanSpace ℝ (Fin n))) ≤ 𝔠 := by
  let sample (f : C(A, EuclideanSpace ℝ (Fin n))) (ij : ℕ × Fin n) :=
    f (denseSeq A ij.1) ij.2
  have hinj : Function.Injective sample := by
    intro f g h
    apply DFunLike.coe_injective
    apply (denseRange_denseSeq A).equalizer f.continuous g.continuous
    funext i
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    funext j
    exact congrFun h (i, j)
  calc
    _ ≤ #((ℕ × Fin n) → ℝ) := mk_le_of_injective hinj
    _ = 𝔠 ^ #(ℕ × Fin n) := by simp [mk_real]
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
    _ = 𝔠 := continuum_power_aleph0

/-- At most continuum many distinct subsets can be copies of a fixed separable space. -/
theorem count_family {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hx : X.Nonempty)
    {I : Type} (family : I → Set (EuclideanSpace ℝ (Fin n))) (inj : Function.Injective family)
    (copies : ∀ i, Nonempty (family i ≃ₜ X)) : #I ≤ 𝔠 := by
  classical
  let e (i : I) := (copies i).some.symm
  let f (i : I) : C(X, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => (e i x).val, continuous_subtype_val.comp (e i).continuous⟩
  have range_eq (i : I) : range (f i) = family i := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e i x).property
    · intro hz
      obtain ⟨x, h⟩ := (e i).surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val h⟩
  let _ : Nonempty X := hx.to_subtype
  refine le_trans ?_ (count_maps X n)
  apply mk_le_of_injective (f := f)
  intro i j h
  apply inj
  rw [← range_eq i, ← range_eq j, h]

/-- Adjoin a selected subset of B to A. -/
def extend {E : Type} (A B : Set E) (s : Set B) : Set E := A ∪ Subtype.val '' s

theorem extend_injective {E : Type} {A B : Set E} (hdis : Disjoint A B) :
    Function.Injective (extend A B) := by
  have mem_extend (s : Set B) (b : B) : b.val ∈ extend A B s ↔ b ∈ s := by
    have hnot : b.val ∉ A := fun ha => Set.disjoint_left.mp hdis ha b.property
    simp [extend, hnot]
  intro s t he
  ext b
  rw [← mem_extend s b, he, mem_extend t b]

theorem extend_connected {E : Type} [TopologicalSpace E] {A B : Set E}
    (hA : IsConnected A) (hcl : B ⊆ closure A) (s : Set B) : IsConnected (extend A B s) :=
  hA.subset_closure subset_union_left
    (union_subset subset_closure (image_subset_iff.mpr fun b _ => hcl b.property))

/-- Every subset of B can be adjoined to A while preserving connectedness.
If the power set of B is larger than the continuum, some such extension differs from X. -/
theorem witness_of_many_extensions {n : ℕ} {A B X : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsConnected A) (hn : A.Nontrivial) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hdis : Disjoint A B) (hcl : B ⊆ closure A) (hsize : 𝔠 < 2 ^ #B) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! copies
  have bound := count_family (hA.nonempty.mono hAX) (extend A B) (extend_injective hdis) fun s =>
    copies (extend A B s)
    (union_subset hAX (image_subset_iff.mpr fun b _ => hBX b.property))
    (extend_connected hA hcl s)
    (hn.mono subset_union_left)
  exact hsize.not_ge (mk_set ▸ bound)

theorem continuum_le_of_connected {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hb : IsConnected B) (hn : B.Nontrivial) : 𝔠 ≤ #B := by
  obtain ⟨a, ha, b, hb', hne⟩ := hn
  let radius := fun x => dist x a
  have hpos : 0 < radius b := dist_pos.mpr hne.symm
  have interval : Icc 0 (radius b) ⊆ radius '' B := by
    apply (hb.image radius (continuous_id.dist continuous_const).continuousOn).isPreconnected.ordConnected.out
    · exact ⟨a, ha, dist_self a⟩
    · exact ⟨b, hb', rfl⟩
  rw [← mk_Icc_real hpos]
  exact (mk_le_mk_of_subset interval).trans mk_image_le

/-- A nondegenerate connected set in the relative closure of another, disjoint one suffices. -/
theorem witness_of_disjoint_adherent {n : ℕ} {A B X : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsConnected A) (hnA : A.Nontrivial) (hB : IsConnected B) (hnB : B.Nontrivial)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hdis : Disjoint A B) (hcl : B ⊆ closure A) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  exact witness_of_many_extensions hA hnA hAX hBX hdis hcl
    ((continuum_le_of_connected hB hnB).trans_lt (cantor _))

/-- Quotient by homeomorphism of the spaces in a family. -/
def sameType {n : ℕ} {I : Type} (F : I → Set (EuclideanSpace ℝ (Fin n))) : Setoid I where
  r i j := Nonempty (F i ≃ₜ F j)
  iseqv := ⟨fun _ => ⟨Homeomorph.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Above the continuum threshold, passing from distinct subsets to distinct
homeomorphism types preserves the cardinality of the family. -/
theorem count_types {n : ℕ} {I : Type} (F : I → Set (EuclideanSpace ℝ (Fin n)))
    (inj : Function.Injective F) (hne : ∀ i, (F i).Nonempty) (large : 𝔠 < #I) :
    #(Quotient (sameType F)) = #I := by
  let project : I → Quotient (sameType F) := Quotient.mk _
  have onto : Function.Surjective project := Quotient.mk_surjective
  apply le_antisymm (mk_le_of_surjective onto)
  have bound := mk_le_mk_mul_of_mk_preimage_le (c := 𝔠) project (by
    intro q
    obtain ⟨r, rfl⟩ := onto q
    refine count_family (hne r) (fun j : project ⁻¹' {project r} => F j.val)
      (fun i j hij => Subtype.ext (inj hij)) ?_
    intro j
    exact Quotient.exact (s := sameType F) (show project j.val = project r from j.property))
  have pos : Nonempty I := mk_ne_zero_iff.mp (ne_of_gt ((zero_le : 0 ≤ 𝔠).trans_lt large))
  have qpos : Nonempty (Quotient (sameType F)) := pos.map project
  rw [mul_eq_max_of_aleph0_le_right (mk_ne_zero_iff.mpr qpos) aleph0_le_continuum] at bound
  exact (le_max_iff.mp bound).resolve_right large.not_ge

/-- The extensions of A realize the full power-set cardinality in homeomorphism
types whenever it exceeds the continuum. The lemma `extend_connected` supplies
connectedness when B lies in the closure of a connected A. -/
theorem extension_types {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (ha : A.Nonempty) (hdis : Disjoint A B) (hsize : 𝔠 < 2 ^ #B) :
    #(Quotient (sameType (extend A B))) = 2 ^ #B := by
  rw [← mk_set] at hsize ⊢
  exact count_types _ (extend_injective hdis) (fun _ => ha.mono subset_union_left) hsize

/-- The disjoint adherent case gives the maximum number of homeomorphism types.
Every member of this particular family is connected and nondegenerate. -/
theorem many_connected_types {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsConnected A) (hnA : A.Nontrivial) (hB : IsConnected B) (hnB : B.Nontrivial)
    (hdis : Disjoint A B) (hcl : B ⊆ closure A) :
    (∀ s, IsConnected (extend A B s) ∧ (extend A B s).Nontrivial) ∧
      #(Quotient (sameType (extend A B))) = 2 ^ 𝔠 := by
  have hcard : #B = 𝔠 := by
    apply le_antisymm _ (continuum_le_of_connected hB hnB)
    calc
      #B ≤ #(EuclideanSpace ℝ (Fin n)) := mk_subtype_le _
      _ = #(Fin n → ℝ) := mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv
      _ = 𝔠 ^ #(Fin n) := by simp [mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
      _ = 𝔠 := continuum_power_aleph0
  refine ⟨fun s => ⟨extend_connected hA hcl s, hnA.mono subset_union_left⟩, ?_⟩
  rw [← hcard]
  apply extension_types hA.nonempty hdis
  rw [hcard]
  exact cantor _

/-- In every counterexample the relative closure of any nondegenerate connected
subset can add only a totally disconnected set of points. -/
theorem remainder_totally_disconnected {n : ℕ} {A X : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsConnected A) (hn : A.Nontrivial) (hAX : A ⊆ X)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    IsTotallyDisconnected ((X ∩ closure A) \ A) := by
  intro B hB hpre
  by_contra hsub
  have hnB : B.Nontrivial := Set.not_subsingleton_iff.mp hsub
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => (hB hb).2 ha
  obtain ⟨Y, hy, hc, hny, hne⟩ := witness_of_disjoint_adherent hA hn
    ⟨hnB.nonempty, hpre⟩ hnB hAX (fun _ hb => (hB hb).1.1) hdis (fun _ hb => (hB hb).1.2)
  exact hne (copies Y hy hc hny)

/-- A construction with Rudin's countable-complement property would refute the
exact target if its connected, nondegenerate countable deletions are homeomorphic
to the original space. Both properties must hold for the same example. -/
theorem disproof_of_countable_deletion_stability {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsConnected X) (hnX : X.Nontrivial)
    (small : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → (X \ Y).Countable)
    (stable : ∀ D ⊆ X, D.Countable → IsConnected (X \ D) → (X \ D).Nontrivial →
      Nonempty (↥(X \ D) ≃ₜ X)) :
    ¬ (type_of% @Erdos910.erdos_910.parts.i) := by
  intro target
  obtain ⟨Y, hYX, hY, hnY, hdifferent⟩ := target n X hX hnX
  have recover : X \ (X \ Y) = Y := _root_.sdiff_sdiff_eq_self hYX
  have deletion := stable (X \ Y) sdiff_subset (small Y hYX hY hnY)
  rw [recover] at deletion
  exact hdifferent (deletion hY hnY)

end Erdos910Partial
