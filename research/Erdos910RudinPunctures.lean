import Erdos910RudinCodes
import Erdos910Cut

/-! # Connected one-point deletions and rigidity in the Rudin construction -/

namespace Erdos910RudinPunctures
open Set Topology Erdos910RudinCodes

/-- A widely connected nondegenerate Hausdorff space stays connected after
deleting any one point. A cut would give a nondense connected wing. -/
theorem connected_puncture {T : Type*} [TopologicalSpace T] [T1Space T]
    [ConnectedSpace T] [Nontrivial T] (p : T)
    (widely : ∀ A : Set T, IsConnected A → A.Nontrivial → Dense A) :
    IsConnected ({p}ᶜ : Set T) := by
  obtain ⟨q,hq⟩ := exists_ne p
  refine ⟨⟨q,hq⟩,?_⟩
  by_contra disc
  obtain ⟨U,V,uo,vo,un,vn,disj,cover⟩ :=
    Erdos910Cut.splitOpen isClosed_singleton.isOpen_compl disc
  have away {x : T} (hx : x ∈ U ∪ V) : x ≠ p := by
    rw [cover] at hx
    exact hx
  obtain ⟨u,hu⟩ := un
  have pre := Erdos910Cut.restore uo vo disj cover
  have large := widely (insert p U) ⟨⟨p,mem_insert _ _⟩,pre⟩
    ⟨u,mem_insert_of_mem p hu,p,mem_insert _ _,away (Or.inl hu)⟩
  obtain ⟨v,hv,hU⟩ := large.inter_open_nonempty V vo vn
  rcases hU with eq | hi
  · exact (away (Or.inr hv)) eq
  · exact disjoint_left.mp disj hi hv

/-- Once the closed-relation obstructions have been arranged, two different
co-countable subspaces of M have different homeomorphism types. -/
theorem different_types {T : Type} [TopologicalSpace T] [T2Space T] {M A B : Set T}
    (small : (M \ A).Countable) (sub : B ⊆ M) (diff : A ≠ B)
    (block : ∀ L : Set (T × T), IsClosed L → (∃ x y, Selects L x y ∧ x ≠ y) →
      ¬ {x ∈ M | ∀ y ∈ M, ¬ Selects L x y}.Countable) :
    ¬ Nonempty (A ≃ₜ B) := by
  rintro ⟨e⟩
  have fixes := fixes_of_obstructions small sub block e
  apply diff
  ext x
  constructor
  · intro hx
    have eq : (e ⟨x,hx⟩).val = x := fixes ⟨x,hx⟩
    exact eq ▸ (e ⟨x,hx⟩).property
  · intro hx
    obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    have eq : a.val = x := (fixes a).symm.trans (congrArg Subtype.val ha)
    exact eq ▸ a.property

#print axioms connected_puncture
#print axioms different_types
end Erdos910RudinPunctures
