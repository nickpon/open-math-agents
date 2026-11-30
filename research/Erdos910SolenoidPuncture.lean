import FormalConjectures.ErdosProblems.«910»

/-!
# A dynamical construction of a widely connected set homeomorphic to a puncture

One orbit of a translation is kept only in the forward direction. Two-sided
orbits meet prescribed open sets and closed separators. If the ambient
composants have the structure abstracted below, the resulting transversal is
widely connected. The dyadic-solenoid realization is described in the
accompanying mathematical proof.
-/

namespace Erdos910SolenoidPuncture

open Set TopologicalSpace

variable {K : Type} [TopologicalSpace K]

/-- Tests for density and connectedness. Their index set has cardinality at most
the continuum in a second-countable space. -/
noncomputable def test (p : Opens K × Opens K) : Set K := by
  classical
  exact if (p.1 : Set K).Nonempty ∧ (p.2 : Set K).Nonempty ∧ Disjoint (p.1 : Set K) p.2 then
    (↑p.1 ∪ ↑p.2 : Set K)ᶜ
  else if (p.1 : Set K).Nonempty then p.1 else univ

theorem hit_test {B : Set K} (hd : Dense B) (hc : IsConnected B) (s : Opens K × Opens K) :
    (B ∩ test s).Nonempty := by
  classical
  unfold test
  split_ifs with h h'
  · by_contra hn
    have cov : B ⊆ (s.1 : Set K) ∪ s.2 := by
      intro x hx
      by_contra h'
      exact hn ⟨x, hx, h'⟩
    obtain ⟨a, ha, haB⟩ := hd.inter_open_nonempty _ s.1.isOpen h.1
    obtain ⟨b, hb, hbB⟩ := hd.inter_open_nonempty _ s.2.isOpen h.2.1
    obtain ⟨z, _, hz, hz'⟩ := hc.2 _ _ s.1.isOpen s.2.isOpen cov ⟨a, haB, ha⟩ ⟨b,hbB,hb⟩
    exact Set.disjoint_left.mp h.2.2 hz hz'
  · simpa [inter_comm] using hd.inter_open_nonempty _ s.1.isOpen h'
  · simpa using hc.nonempty

theorem connected_dense_of_hits [Nonempty K] {X : Set K}
    (hits : ∀ s : Opens K × Opens K, (X ∩ test s).Nonempty) : IsConnected X ∧ Dense X := by
  classical
  have hd : Dense X := by
    apply dense_iff_inter_open.mpr
    intro U hu hnu
    let u : Opens K := ⟨U, hu⟩
    simpa [test, u, hnu, inter_comm] using hits (u, ⊥)
  refine ⟨⟨hd.nonempty, ?_⟩, hd⟩
  intro U V hu hv hcov hxu hxv
  by_contra hn
  have hdis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty _ (hu.inter hv) ⟨x, hx, hy⟩
    exact hn ⟨z, hz', hz⟩
  let u : Opens K := ⟨U,hu⟩
  let v : Opens K := ⟨V,hv⟩
  have eqn : test (u,v) = (U ∪ V)ᶜ := if_pos
    ⟨hxu.mono inter_subset_right, hxv.mono inter_subset_right, hdis⟩
  obtain ⟨z, hx, hz⟩ := hits (u,v)
  rw [eqn] at hz
  exact hz (hcov hx)

/-- The first parameter indexes chains of composants under the translation.
The integer coordinate indexes a composant within its chain. -/
theorem exists_widely_connected_puncture [Nonempty K]
    {I : Type} (T : K ≃ₜ K) (orbit : ℤ → K → K)
    (zero : ∀ x, orbit 0 x = x) (step : ∀ k x, T (orbit k x) = orbit (k+1) x)
    (label : K → I × ℤ)
    (moves : ∀ k x, label (orbit k x) = ((label x).1, (label x).2 + k))
    (fibers : ∀ i, IsConnected (label ⁻¹' {(i, 0)}) ∧ Dense (label ⁻¹' {(i, 0)}))
    (composants : ∀ Y : Set K, IsConnected Y → ¬ Dense Y →
      ∀ x ∈ Y, ∀ y ∈ Y, label x = label y)
    (indices : Option (Opens K × Opens K) ↪ I) :
    ∃ (X : Set K) (p : K), p ∈ X ∧ IsConnected X ∧ X.Nontrivial ∧ Dense X ∧
      (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Dense Y) ∧
      T '' X = X \ {p} ∧ Nonempty (X ≃ₜ ↥(X \ {p})) := by
  classical
  let P := Opens K × Opens K
  have hex (s : P) := hit_test (fibers (indices (some s))).2 (fibers _).1 s
  choose rep hrep using hex
  obtain ⟨p, hp⟩ := (fibers (indices none)).1.nonempty
  let base : Option P → K := fun i => i.elim p rep
  have base_eq (i : Option P) : label (base i) = (indices i, 0) := by
    cases i with
    | none => exact hp
    | some s => exact (hrep s).1
  let f (u : Option P × ℤ) := orbit u.2 (base u.1)
  have flab (u : Option P × ℤ) : label (f u) = (indices u.1, u.2) := by
    simp [f, moves, base_eq]
  have hinj : Function.Injective f := by
    intro u v huv
    have h := congrArg label huv
    rw [flab, flab] at h
    exact Prod.ext (indices.injective (congrArg Prod.fst h)) (congrArg (fun v : I × ℤ => v.2) h)
  let allowed := {u : Option P × ℤ | u.1 ≠ none ∨ 0 ≤ u.2}
  let X := f '' allowed
  have fp : f (none, 0) = p := zero p
  have hpX : p ∈ X := ⟨(none,0), Or.inr le_rfl, fp⟩
  have hmain : IsConnected X ∧ Dense X := by
    apply connected_dense_of_hits
    intro s
    exact ⟨rep s, ⟨(some s,0), Or.inr le_rfl, zero _⟩, (hrep s).2⟩
  have wide : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Dense Y := by
    intro Y hYX hY hN
    by_contra hn
    obtain ⟨x, hx, y, hy, hne⟩ := hN
    obtain ⟨a, ha, ra⟩ := hYX hx
    obtain ⟨b, hb, rb⟩ := hYX hy
    have heq := composants Y hY hn x hx y hy
    rw [← ra, ← rb, flab, flab] at heq
    have hab : a = b := Prod.ext (indices.injective (congrArg Prod.fst heq)) (congrArg (fun v : I × ℤ => v.2) heq)
    exact hne (ra.symm.trans ((congrArg f hab).trans rb))
  have hstep (i : Option P) (z : ℤ) : T (f (i,z)) = f (i,z+1) := step _ _
  have ht : T '' X = X \ {p} := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨i,k⟩, hk, rfl⟩, rfl⟩
      change i ≠ none ∨ 0 ≤ k at hk
      rw [hstep]
      refine ⟨⟨(i,k+1), ?_, rfl⟩, ?_⟩
      · change i ≠ none ∨ 0 ≤ k+1
        exact hk.imp_right (fun h => by omega)
      · intro h
        have heq : (i,k+1) = (none,0) := hinj (h.trans fp.symm)
        have hi := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        change i = none at hi
        change k+1 = 0 at h2
        have hpos := hk.resolve_left (not_not_intro hi)
        omega
    · rintro ⟨⟨⟨i,k⟩, hk, rfl⟩, hne⟩
      change i ≠ none ∨ 0 ≤ k at hk
      have hpred : (i,k-1) ∈ allowed := by
        change i ≠ none ∨ 0 ≤ k-1
        by_cases hi : i = none
        · have hk0 : k ≠ 0 := by
            rintro rfl
            exact hne (hi ▸ fp)
          have hpos := hk.resolve_left (not_not_intro hi)
          exact Or.inr (by omega)
        · exact Or.inl hi
      exact ⟨_, ⟨(i,k-1), hpred,rfl⟩, by simpa using hstep i (k-1)⟩
  have ne : f (none, 0) ≠ f (none, 1) := fun h => by simpa using congrArg Prod.snd (hinj h)
  exact ⟨X, p, hpX, hmain.1,
    ⟨_, ⟨(none,0), Or.inr le_rfl, rfl⟩, _, ⟨(none,1), Or.inr zero_le_one, rfl⟩, ne⟩,
    hmain.2, wide, ht, ht ▸ ⟨T.isEmbedding.homeomorphImage X⟩⟩

end Erdos910SolenoidPuncture
