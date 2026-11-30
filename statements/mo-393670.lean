import Mathlib
/-!
# Canonical notation for regions cut out by nonintersecting circles
Source: https://mathoverflow.net/questions/393670 . A region is a vertex of
the dual tree. Each circle joins its two incident regions. Record the number
of dots in each region. Mark the exterior vertex in the plane and leave all
vertices unmarked on the sphere. The encoding below works for any finite
graph recorded by its arcs, in particular for these region trees.
-/
namespace OMA.S_mo_393670
structure Diagram (v : ℕ) where
  outer : Option (Fin v)
  dots : Fin v → ℕ
  arcs : Finset (Fin v × Fin v)
  deriving DecidableEq

def relabel {v : ℕ} (p : Equiv.Perm (Fin v)) (D : Diagram v) : Diagram v where
  outer := D.outer.map p
  dots := fun i => D.dots (p.symm i)
  arcs := D.arcs.image (fun e => (p e.1,p e.2))

def word {v : ℕ} (D : Diagram v) : List (List ℕ) :=
  [D.outer.toList.map Fin.val, List.ofFn D.dots,
   (D.arcs.image (fun e => Nat.pair e.1.val e.2.val)).sort]

def words {v : ℕ} (D : Diagram v) : Finset (List (List ℕ)) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin v) => word (relabel p D))

theorem main : ∀ v : ℕ, ∃ code : Diagram v → List (List ℕ), ∀ A : Diagram v,
    code A ∈ words A ∧ (∀ w ∈ words A, code A ≤ w) ∧
    (∀ B, code A = code B ↔ ∃ p, relabel p A = B) ∧
    (∑ l ∈ (Finset.univ : Finset (Fin 3)), (((code A)[l.val]?).getD []).length) ≤ 1+v+A.arcs.card := by
  sorry
end OMA.S_mo_393670
