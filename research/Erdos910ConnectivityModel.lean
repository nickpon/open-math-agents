import Erdos910LocallyConnectedSubspace
import Erdos910FiniteCut

/-! # Locally connected models with exactly the same connected subsets -/

namespace Erdos910ConnectivityModel
open Set Function Topology TopologicalSpace Erdos910CyclicChain

private theorem puncture {T E : Type} [TopologicalSpace T] [TopologicalSpace E] {f : T → E}
    (hf : Injective f) (conn : ∀ A : Set T, IsPreconnected (f '' A) ↔ IsPreconnected A)
    {A : Set T} {p : T} (hp : p ∈ A) :
    IsPreconnected ({(⟨f p,mem_image_of_mem f hp⟩ : f '' A)}ᶜ : Set (f '' A)) ↔
      IsPreconnected (A \ {p}) := by
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
    Erdos910LocallyConnectedSubspace.puncture_image]
  simpa only [image_sdiff hf, image_singleton] using (conn (A \ {p}))

/-- No continuity of f is needed. The local and Euclidean topologies need
only agree on which subsets are connected. -/
theorem witness {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {T : Type} [TopologicalSpace T] [T3Space T] [LocallyConnectedSpace T]
    [ConnectedSpace T] [Nontrivial T] {f : T → EuclideanSpace ℝ (Fin n)}
    (hf : Injective f) (into : range f ⊆ X)
    (conn : ∀ A : Set T, IsPreconnected (f '' A) ↔ IsPreconnected A) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  have sub (A : Set T) : f '' A ⊆ X := (image_subset_range _ _).trans into
  have image_conn {A : Set T} (h : IsConnected A) : IsConnected (f '' A) :=
    ⟨h.nonempty.image f,(conn A).mpr h.isPreconnected⟩
  by_cases h : ∃ a b : T, a ≠ b ∧ Erdos910ConjugatePair.Conjugate a b
  · obtain ⟨a,b,ne,conj⟩ := h
    obtain ⟨A,aA,bA,cA,free⟩ := Erdos910ConjugatePair.exists_cut_free_block ne conj
    obtain ⟨B,cB,nB,p,pB,pCut⟩ := Erdos910LocalCut.connected_subspace_with_cut (X := T)
    by_contra! copies
    obtain ⟨g⟩ := copies (f '' A) (sub A) (image_conn cA) ((show A.Nontrivial from ⟨a,aA,b,bA,ne⟩).image hf)
    obtain ⟨j⟩ := copies (f '' B) (sub B) (image_conn cB) (nB.image hf)
    let e := j.trans g.symm
    let q : f '' B := ⟨f p,mem_image_of_mem _ pB⟩
    obtain ⟨r,rA,hr⟩ := (e q).property
    have eq : (⟨f r,mem_image_of_mem f rA⟩ : f '' A) = e q := Subtype.ext hr
    have hfree : e q ∈ Erdos910Cut.noncutPoints (f '' A) := by
      rw [← eq]
      exact (puncture hf conn rA).mpr (free r rA)
    have old := Erdos910Cut.noncut_image e.symm hfree
    rw [e.symm_apply_apply] at old
    exact pCut ((puncture hf conn pB).mp old)
  · obtain ⟨a,b,ne⟩ := exists_pair_ne T
    have splits (p q : T) (neq : p ≠ q) :
        ∃ z : T, p ≠ z ∧ q ≠ z ∧ q ∉ connectedComponentIn {z}ᶜ p := by
      have no : ¬ Erdos910ConjugatePair.Conjugate p q := fun h' => h ⟨p,q,neq,h'⟩
      unfold Erdos910ConjugatePair.Conjugate at no
      push Not at no
      exact no
    let A := unavoidable a b
    have ha : a ∈ A := Erdos910DendriticPair.left_mem _ _
    have hb : b ∈ A := Erdos910DendriticPair.right_mem _ _
    apply Erdos910Cut.witness_of_finite_noncut (sub A)
      (image_conn (Erdos910DendriticPair.connected_interval splits a b)) ((show A.Nontrivial from ⟨a,ha,b,hb,ne⟩).image hf)
    let bounded : Set (f '' A) := Subtype.val ⁻¹' {f a,f b}
    have fin : bounded.Finite := ((finite_singleton (f b)).insert (f a)).preimage Subtype.val_injective.injOn
    apply fin.subset
    intro x hx
    obtain ⟨p,hp,eq⟩ := x.property
    have xp : (⟨f p,mem_image_of_mem f hp⟩ : f '' A) = x := Subtype.ext eq
    have pre : IsPreconnected (A \ {p}) := (puncture hf conn hp).mp (xp ▸ hx)
    by_cases ap : a = p
    · exact Or.inl (eq.symm.trans (congrArg f ap.symm))
    by_cases bp : b = p
    · exact Or.inr (eq.symm.trans (congrArg f bp.symm))
    exact False.elim ((hp (A \ {p}) pre ⟨ha,ap⟩ ⟨hb,bp⟩).2 rfl)

end Erdos910ConnectivityModel
