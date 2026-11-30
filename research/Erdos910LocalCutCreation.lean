import Erdos910CutPoints

/-! A local cut point forced by deletions supported in an uncountable compact set. -/

namespace Erdos910LocalCutCreation
open Set Cardinal TopologicalSpace
open scoped Cardinal

/-- In any counterexample, each uncountable compact set supports a deletion,
avoiding a prescribed countable dense set, after which a surviving point
of the compact set is a cut point. -/
theorem exists_deletion {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial) {P K : Set X}
    (pd : Dense P) (pc : P.Countable) (kc : IsCompact K) (ku : ¬ K.Countable)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∃ D ⊆ K, Disjoint D P ∧ IsConnected Dᶜ ∧
      ∃ z ∈ K, z ∈ Erdos910CutPoints.cutPoints Dᶜ := by
  classical
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp xc
  let _ : Nontrivial X := xn.coe_sort
  obtain ⟨L,lk,lp,large,thin⟩ := Erdos910CutPoints.thin_large_subset kc ku pc
  have ld : Dense Lᶜ := pd.mono (fun p pp pl => disjoint_left.mp lp pl pp)
  by_contra absent
  have stable (D : Set X) (dl : D ⊆ L) (z : X) (zl : z ∈ L)
      (hp : IsPreconnected Dᶜ) : IsPreconnected (insert z D)ᶜ := by
    have dd := ld.mono (compl_subset_compl.mpr dl)
    by_cases zd : z ∈ D
    · simpa [insert_eq_of_mem zd] using hp
    · by_contra cut
      have eq : Dᶜ \ {z} = (insert z D)ᶜ := by
        ext; simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_insert_iff]; tauto
      exact absent ⟨D,dl.trans lk,lp.mono_left dl,⟨dd.nonempty,hp⟩,z,lk zl,
        ⟨zd,eq.symm ▸ cut⟩⟩
  have hp : IsPreconnected Lᶜ := by
    by_contra bad
    obtain ⟨S,sl,sc,sbad⟩ := Erdos910CutPoints.closed_separator_subset ld bad
    exact sbad (Erdos910CutPoints.countable_compact_deletion ld sl
      (kc.of_isClosed_subset sc (sl.trans lk)) (thin S sl sc) stable)
  have lc : IsConnected Lᶜ := ⟨ld.nonempty,hp⟩
  let inc : X → EuclideanSpace ℝ (Fin n) := Subtype.val
  have incX {B : Set X} : inc '' B ⊆ X := by rintro _ ⟨b,_,rfl⟩; exact b.property
  have incl : inc '' L ⊆ closure (inc '' Lᶜ) := by
    rintro _ ⟨x,_,rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨x,ld x,rfl⟩
  have sz : 𝔠 < 2 ^ #(inc '' L) := by
    rw [mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn]
    exact large.trans_lt (cantor _)
  obtain ⟨Y,yx,yc,yn,no⟩ := Erdos910Partial.witness_of_many_extensions
    (lc.image _ continuous_subtype_val.continuousOn)
    ((Erdos910SmallSeparator.dense_nontrivial ld).image Subtype.val_injective) incX incX
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_left) incl sz
  exact no (copies Y yx yc yn)

/-- In a connected space, a dense subspace remains connected if, near
each omitted point, all its nearby points belong to one connected part. -/
theorem connected_of_local_patches {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    {A : Set T} (dense : Dense A)
    (repair : ∀ z ∉ A, ∃ W B : Set T, IsOpen W ∧ z ∈ W ∧ W ∩ A ⊆ B ∧
      B ⊆ A ∧ IsPreconnected B) : IsConnected A := by
  refine ⟨dense.nonempty,?_⟩
  intro U V uo vo cover hitU hitV
  have unions : A ∩ U ∪ A ∩ V = A := by rw [← inter_union_distrib_left,inter_eq_left.mpr cover]
  have all : (univ : Set T) ⊆ closure (A ∩ U) ∪ closure (A ∩ V) := by
    rw [← closure_union,unions,dense.closure_eq]
  have common := isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set T))
    (closure (A ∩ U)) (closure (A ∩ V)) isClosed_closure isClosed_closure all
    (by simpa using hitU.closure) (by simpa using hitV.closure)
  obtain ⟨z,_,zu,zv⟩ := common
  by_cases za : z ∈ A
  · rcases cover za with hu | hv
    · obtain ⟨w,wu,wa,wv⟩ := mem_closure_iff.mp zv U uo hu
      exact ⟨w,wa,wu,wv⟩
    · obtain ⟨w,wv,wa,wu⟩ := mem_closure_iff.mp zu V vo hv
      exact ⟨w,wa,wu,wv⟩
  · obtain ⟨W,B,wo,zw,wb,ba,bc⟩ := repair z za
    obtain ⟨u,uw,ua,uu⟩ := mem_closure_iff.mp zu W wo zw
    obtain ⟨v,vw,va,vv⟩ := mem_closure_iff.mp zv W wo zw
    obtain ⟨w,wB,wu,wv⟩ := bc U V uo vo (ba.trans cover)
      ⟨u,wb ⟨uw,ua⟩,uu⟩ ⟨v,wb ⟨vw,va⟩,vv⟩
    exact ⟨w,ba wB,wu,wv⟩

/-- A sequence of deletions with connected finite stages can be combined when every
deleted point has a neighborhood in which deletion has already stabilized, and all
deletions are supported by one compact set. -/
theorem connected_of_local_stabilization {T : Type} [TopologicalSpace T] [T2Space T]
    [Nonempty T] {K : Set T} (kc : IsCompact K) (F : ℕ → Set T)
    (mono : Monotone F) (support : (⋃ n, F n) ⊆ K)
    (dense : Dense (⋃ n, F n)ᶜ) (stages : ∀ n, IsPreconnected (F n)ᶜ)
    (stabilizes : ∀ x ∈ ⋃ n, F n, ∃ n, x ∈ interior ((⋃ i, F i)ᶜ ∪ F n)) :
    IsConnected (⋃ n, F n)ᶜ := by
  refine ⟨dense.nonempty,?_⟩
  by_contra bad
  obtain ⟨S,ss,sc,sbad⟩ := Erdos910CutPoints.closed_separator_subset dense bad
  let V (n : ℕ) := interior ((⋃ i, F i)ᶜ ∪ F n)
  have vm : Monotone V := fun _ _ h => interior_mono (union_subset_union_right _ (mono h))
  have covered : S ⊆ ⋃ n, V n := fun x hx => mem_iUnion.mpr (stabilizes x (ss hx))
  obtain ⟨n,h⟩ := (kc.of_isClosed_subset sc (ss.trans support)).elim_directed_cover V
    (fun _ => isOpen_interior) covered vm.directed_le
  have sf : S ⊆ F n := fun x hx => (interior_subset (h hx)).resolve_left (fun e => e (ss hx))
  have nd : Dense (F n)ᶜ := dense.mono (compl_subset_compl.mpr (subset_iUnion F n))
  exact sbad ((stages n).subset_closure (compl_subset_compl.mpr sf) (fun x _ => nd x))

end Erdos910LocalCutCreation
