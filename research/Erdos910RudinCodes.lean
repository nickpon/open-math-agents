import Erdos910SmallSeparator

/-! # Closed-relation codes for embeddings between arbitrary subspaces

The closure of the graph of a homeomorphism gives single-valued fibers in both
directions at each point of its graph, even for non-Borel subspaces.
-/

namespace Erdos910RudinCodes
open Set Topology TopologicalSpace Cardinal
open scoped Cardinal

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- A closed relation coding both directions of a given partial homeomorphism. -/
theorem closed_code {A B : Set X} (f : A ≃ₜ B) :
    ∃ L : Set (X × X), IsClosed L ∧ ∀ a : A,
      (a.val, (f a).val) ∈ L ∧
      (∀ y : X, (a.val, y) ∈ L → y = (f a).val) ∧
      (∀ x : X, (x, (f a).val) ∈ L → x = a.val) := by
  let R := range (fun a : A => (a.val, (f a).val))
  let S : Set (A × X) := {z | z.2 = (f z.1).val}
  let T : Set (X × B) := {z | z.1 = (f.symm z.2).val}
  let i : A × X → X × X := Prod.map Subtype.val id
  let j : X × B → X × X := Prod.map id Subtype.val
  have ia : IsInducing (Subtype.val : A → X) := ⟨rfl⟩
  have ib : IsInducing (Subtype.val : B → X) := ⟨rfl⟩
  have hi : IsInducing i := ia.prodMap IsInducing.id
  have hj : IsInducing j := IsInducing.id.prodMap ib
  have cs : IsClosed S := isClosed_eq continuous_snd
    (continuous_subtype_val.comp (f.continuous.comp continuous_fst))
  have ct : IsClosed T := isClosed_eq continuous_fst
    (continuous_subtype_val.comp (f.symm.continuous.comp continuous_snd))
  have hs : i '' S = R := by
    ext z
    constructor
    · rintro ⟨⟨a,y⟩, ha, rfl⟩
      exact ⟨a, Prod.ext rfl (Eq.symm ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(a,(f a).val),rfl,rfl⟩
  have ht : j '' T = R := by
    ext z
    constructor
    · rintro ⟨⟨x,b⟩, hb, rfl⟩
      exact ⟨f.symm b, Prod.ext (Eq.symm hb) (congrArg Subtype.val (f.apply_symm_apply b))⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(a.val,f a), congrArg Subtype.val (f.symm_apply_apply a).symm, rfl⟩
  have eqS := hi.closure_eq_preimage_closure_image S
  have eqT := hj.closure_eq_preimage_closure_image T
  rw [cs.closure_eq, hs] at eqS
  rw [ct.closure_eq, ht] at eqT
  refine ⟨closure R, isClosed_closure, fun a => ⟨subset_closure ⟨a,rfl⟩, ?_, ?_⟩⟩
  · intro y hy
    exact (Set.ext_iff.mp eqS (a,y)).mpr hy
  · intro x hx
    have he : x = (f.symm (f a)).val := (Set.ext_iff.mp eqT (x,f a)).mpr hx
    simpa using he

omit [T2Space X] in
/-- There are at most continuum many closed-relation codes in a second-countable space. -/
theorem code_cardinal [SecondCountableTopology X] :
    #↥{L : Set (X × X) | IsClosed L} ≤ 𝔠 := by
  let g (L : {L : Set (X × X) | IsClosed L}) : Opens (X × X) := ⟨L.valᶜ,L.property.isOpen_compl⟩
  apply (mk_le_of_injective (f := g) ?_).trans Erdos910SmallSeparator.mk_opens_le
  intro a b e
  exact Subtype.ext (compl_injective (congrArg SetLike.coe e))

/-- A pair with a unique value in both coordinate fibers of a relation. -/
def Selects (L : Set (X × X)) (x y : X) : Prop :=
  (x,y) ∈ L ∧ (∀ z, (x,z) ∈ L → z = y) ∧ (∀ z, (z,y) ∈ L → z = x)

/-- Uncountably many excluded images for each moving code force every embedding
of a co-countable subspace into the original space to fix its domain. -/
theorem fixes_of_obstructions {M N B : Set X} (hN : (M \ N).Countable) (hB : B ⊆ M)
    (obstruct : ∀ (L : Set (X × X)), IsClosed L →
      (∃ x y, Selects L x y ∧ x ≠ y) →
      ¬ {x ∈ M | ∀ y ∈ M, ¬ Selects L x y}.Countable)
    (f : N ≃ₜ B) (a : N) : (f a).val = a.val := by
  obtain ⟨L,clL,choice⟩ := closed_code f
  by_contra neq
  apply obstruct L clL ⟨a.val,(f a).val,choice a,Ne.symm neq⟩
  apply hN.mono
  rintro x ⟨hm,bad⟩
  refine ⟨hm,fun hn => ?_⟩
  let b : N := ⟨x,hn⟩
  exact bad (f b).val (hB (f b).property) (choice b)

#print axioms fixes_of_obstructions
#print axioms closed_code
#print axioms code_cardinal
end Erdos910RudinCodes
