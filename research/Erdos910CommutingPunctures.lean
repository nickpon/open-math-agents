import FormalConjectures.ErdosProblems.«910»

/-! # Commuting self-embeddings that omit a single point

A fixed-point-free puncture operation cannot commute with a different
singleton deletion. The statement applies to arbitrary sets, and hence to
translations on the set of composants of a solenoid.
-/

namespace Erdos910CommutingPunctures

open Set Function

/-- If two commuting injections each omit one point from a set, they must
fix one another's omissions when the two omissions differ. -/
theorem commute_fixes_omission {α : Type*} {X : Set α} {p q : α}
    {f g : α → α} (hf : Injective f) (hg : Injective g) (comm : Function.Commute f g)
    (hp : p ∈ X) (hq : q ∈ X) (hfX : f '' X = X \ {p}) (hgX : g '' X = X \ {q})
    (hpq : p ≠ q) : f q = q ∧ g p = p := by
  have hswap : f '' (g '' X) = g '' (f '' X) := by
    rw [image_image, image_image]
    exact congrArg (fun h => h '' X) (funext comm)
  have im_f : f '' (X \ {q}) = (X \ {p}) \ {f q} := by
    rw [Set.image_sdiff hf, image_singleton, hfX]
  have im_g : g '' (X \ {p}) = (X \ {q}) \ {g p} := by
    rw [Set.image_sdiff hg, image_singleton, hgX]
  rw [hgX, hfX, im_f, im_g] at hswap
  constructor
  · by_contra hn
    have hmem : q ∈ (X \ {p}) \ {f q} := ⟨⟨hq,Ne.symm hpq⟩,Ne.symm hn⟩
    exact (hswap ▸ hmem : q ∈ (X \ {q}) \ {g p}).1.2 rfl
  · by_contra hn
    have hmem : p ∈ (X \ {q}) \ {g p} := ⟨⟨hp,hpq⟩,Ne.symm hn⟩
    exact (hswap.symm ▸ hmem : p ∈ (X \ {p}) \ {f q}).1.2 rfl

end Erdos910CommutingPunctures
