import Erdos910CutPoints

/-! # A compact separator away from finitely many cut points suffices for Erdős 910(i). -/

namespace Erdos910CompactSeparators
open Set Topology Cardinal TopologicalSpace Erdos910CutPoints
open scoped Cardinal

theorem witness {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hc : IsConnected X)
    (hnt : X.Nontrivial) (finite : (cutPoints (univ : Set X)).Finite)
    {K : Set X} (hk : IsCompact K) (dis : Disjoint (cutPoints (univ : Set X)) K)
    (sep : ¬ IsPreconnected Kᶜ) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_cases ct : K.Countable
  · by_contra! copies
    let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
    let _ : Nontrivial X := hnt.coe_sort
    have dense : Dense Kᶜ := by
      apply dense_iff_inter_open.mpr
      intro U ho ne
      by_contra! h
      have subs : U ⊆ K := by
        intro x hx
        by_contra hk'
        exact (Set.not_nonempty_empty (h ▸ (show (U ∩ Kᶜ).Nonempty from ⟨x,hx,hk'⟩)))
      exact aleph0_lt_continuum.not_ge ((Erdos910SmallSeparator.continuum_le_open ⟨U,ho⟩ ne).trans
        ((mk_le_mk_of_subset subs).trans ct.le_aleph0))
    have local_copies (S : Set X) (hs : S ⊆ K) (hp : IsPreconnected Sᶜ) :
        Nonempty (X ≃ₜ ↥(Sᶜ)) := by
      have hd := dense.mono (compl_subset_compl.mpr hs)
      have hcs : IsConnected Sᶜ := ⟨hd.nonempty,hp⟩
      obtain ⟨e⟩ := copies (Subtype.val '' Sᶜ) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
        (hcs.image _ continuous_subtype_val.continuousOn) ((Erdos910SmallSeparator.dense_nontrivial hd).image Subtype.val_injective)
      exact ⟨e.symm.trans (IsEmbedding.subtypeVal.homeomorphImage Sᶜ).symm⟩
    exact sep (countable_compact_deletion dense Subset.rfl hk ct
      (deletion_stable_of_finite_cutPoints dense dis finite local_copies))
  · exact witness_of_finite_cutPoints_of_uncountable_compact hc hnt finite hk ct

/-- Even a compact-boundary neighborhood base at a single noncut point suffices. -/
theorem witness_of_local_rimCompact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hnt : X.Nontrivial) (fin : (cutPoints (univ : Set X)).Finite)
    {x : X} (hx : x ∉ cutPoints (univ : Set X))
    (rim : ∀ O : Set X, IsOpen O → x ∈ O → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsCompact (frontier V)) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : Nontrivial X := hnt.coe_sort
  obtain ⟨y,hne⟩ := exists_ne x
  let C := insert y (cutPoints (univ : Set X))
  have hxc : x ∈ Cᶜ := fun h => (h.elim (fun he => hne he.symm) hx)
  obtain ⟨O,⟨hxo,ho⟩,hcl⟩ := (hasBasis_opens_closure x).mem_iff.mp
    (((fin.insert y).isClosed.isOpen_compl : IsOpen Cᶜ).mem_nhds hxc)
  obtain ⟨V,hV,hVx,hVO,hcmp⟩ := rim O ho hxo
  have noC : closure V ⊆ Cᶜ := (closure_mono hVO).trans hcl
  have hVy : y ∉ closure V := fun h => noC h (mem_insert _ _)
  have dis : Disjoint (cutPoints (univ : Set X)) (frontier V) :=
    disjoint_left.mpr fun _ hs hv => noC (frontier_subset_closure hv) (Or.inr hs)
  apply witness hc hnt fin hcmp dis
  intro pre
  have cover : (frontier V)ᶜ ⊆ V ∪ (closure V)ᶜ := by
    intro z hz
    by_cases hv : z ∈ V
    · exact Or.inl hv
    · exact Or.inr (fun h => hz ⟨h,fun hI => hv (interior_subset hI)⟩)
  have dc : Disjoint V (closure V)ᶜ := disjoint_left.mpr (fun _ hv hn => hn (subset_closure hv))
  have vmem : x ∈ (frontier V)ᶜ := fun h => h.2 (by simpa only [hV.interior_eq] using hVx)
  have ymem : y ∈ (frontier V)ᶜ := fun h => hVy (frontier_subset_closure h)
  rcases pre.subset_or_subset hV isClosed_closure.isOpen_compl dc cover with h|h
  · exact hVy (subset_closure (h ymem))
  · exact h vmem (subset_closure hVx)

end Erdos910CompactSeparators
