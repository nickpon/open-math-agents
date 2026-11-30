import Erdos910CutPoints
import Mathlib.Order.TeichmullerTukey

/-! A countable compact separator without a finite sub-separator in any compact
uncountable part of a putative small-cut-locus counterexample to Erdős 910(i). -/

namespace Erdos910InfiniteSeparator
open Set Topology TopologicalSpace Function Cardinal Erdos910CutPoints
open scoped Cardinal

/-- Maximize a subset whose finite deletions preserve connectedness. If the
whole maximal deletion is still admissible, every point left over in the
parameter is a cut point of the complement. -/
theorem maximal_finite_deletion {T : Type} [TopologicalSpace T] [ConnectedSpace T]
    (K : Set T) (dense : Dense Kᶜ) :
    ∃ H ⊆ K, (∀ F ⊆ H, F.Finite → IsPreconnected Fᶜ) ∧
      (IsPreconnected Hᶜ → K \ H ⊆ cutPoints Hᶜ) := by
  classical
  let J : Set (Set T) := {D | D ⊆ K ∧ ∀ F ⊆ D, F.Finite → IsPreconnected Fᶜ}
  have char : Order.IsOfFiniteCharacter J := by
    intro S
    constructor
    · intro h F fs _
      exact ⟨fs.trans h.1,fun _ sub => h.2 _ (sub.trans fs)⟩
    · intro h
      refine ⟨fun x xs => (h {x} (singleton_subset_iff.mpr xs) (finite_singleton _)).1 (mem_singleton _),?_⟩
      exact fun F fs ff => (h F fs ff).2 F Subset.rfl ff
  have empty : ∅ ∈ J := by
    refine ⟨empty_subset _,fun F fs _ => ?_⟩
    simpa [subset_empty_iff.mp fs] using (isPreconnected_univ : IsPreconnected (univ : Set T))
  obtain ⟨H,_,hm⟩ := char.exists_maximal empty
  refine ⟨H,hm.prop.1,hm.prop.2,?_⟩
  rintro _ x ⟨xK,xH⟩
  refine ⟨xH,?_⟩
  intro good
  let D := insert x H
  have dk : D ⊆ K := insert_subset xK hm.prop.1
  have pc : IsPreconnected Dᶜ := by
    have eq : Dᶜ = Hᶜ \ {x} := by ext; simp [D,and_comm]
    exact eq ▸ good
  have hd : Dense Dᶜ := dense.mono (compl_subset_compl.mpr dk)
  have mem : D ∈ J := ⟨dk,fun _ fs _ => pc.subset_closure
    (compl_subset_compl.mpr fs) (fun y _ => hd y)⟩
  exact xH ((hm.le_of_ge mem (subset_insert x H)) (mem_insert x H))

/-- In a putative counterexample with fewer than continuum many cuts, every
uncountable compact subset contains a countably infinite compact separator
whose every finite subset has connected complement. The separator can avoid
any specified countable set. -/
theorem necessary {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    (cutsmall : #(cutPoints (univ : Set X)) < 𝔠) {K P : Set X}
    (kc : IsCompact K) (ku : ¬ K.Countable) (pc : P.Countable) :
    ∃ S ⊆ K, Disjoint S P ∧ IsCompact S ∧ S.Countable ∧ S.Infinite ∧
      ¬ IsPreconnected Sᶜ ∧ ∀ F ⊆ S, F.Finite → IsConnected Fᶜ := by
  classical
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp xc
  let _ : Nontrivial X := xn.coe_sort
  obtain ⟨Q,qc,qd⟩ := exists_countable_dense X
  obtain ⟨L,lk,avoid,large,thin⟩ := thin_large_subset kc ku (qc.union pc)
  have ld : Dense Lᶜ := qd.mono (fun x hq hl => disjoint_left.mp avoid hl (Or.inl hq))
  obtain ⟨H,hl,finite,mc⟩ := maximal_finite_deletion L ld
  have hd : Dense Hᶜ := ld.mono (compl_subset_compl.mpr hl)
  have below (A : Set X) : Subtype.val '' A ⊆ X := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have bad : ¬ IsPreconnected Hᶜ := by
    intro good
    have hc : IsConnected Hᶜ := ⟨hd.nonempty,good⟩
    have hn := Erdos910SmallSeparator.dense_nontrivial hd
    obtain ⟨copy⟩ := copies (Subtype.val '' Hᶜ) (below _)
      (hc.image _ continuous_subtype_val.continuousOn) (hn.image Subtype.val_injective)
    let e : X ≃ₜ ↥(Hᶜ) := copy.symm.trans (IsEmbedding.subtypeVal.homeomorphImage Hᶜ).symm
    let f (x : X) : X := (e x).val
    have fe : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    have range : f '' univ = Hᶜ := by
      ext y
      constructor
      · rintro ⟨x,_,rfl⟩
        exact (e x).property
      · intro hy
        exact ⟨e.symm ⟨y,hy⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
    have bound : #↥(L \ H) < 𝔠 := by
      apply (Cardinal.mk_le_mk_of_subset (mc good)).trans_lt
      rw [← range,cutPoints_image fe]
      exact Cardinal.mk_image_le.trans_lt cutsmall
    have mass : 𝔠 ≤ #H := by
      by_contra! small
      exact (add_lt_of_lt aleph0_le_continuum bound small).not_ge (large.trans (le_mk_sdiff_add_mk L H))
    have cl : Subtype.val '' H ⊆ closure (Subtype.val '' Hᶜ) := by
      rintro _ ⟨x,_,rfl⟩
      exact image_closure_subset_closure_image continuous_subtype_val ⟨x,hd x,rfl⟩
    have power : 𝔠 < 2 ^ #(Subtype.val '' H) := by
      rw [mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn]
      exact mass.trans_lt (cantor _)
    obtain ⟨Y,yx,yc,yn,no⟩ := Erdos910Partial.witness_of_many_extensions
      (hc.image _ continuous_subtype_val.continuousOn) (hn.image Subtype.val_injective)
      (below _) (below _) (disjoint_image_of_injective Subtype.val_injective disjoint_compl_left) cl power
    exact no (copies Y yx yc yn)
  obtain ⟨S,sh,sc,ss⟩ := closed_separator_subset hd bad
  have sl := sh.trans hl
  refine ⟨S,sl.trans lk,(avoid.mono_left sl).mono_right subset_union_right,
    kc.of_isClosed_subset sc (sl.trans lk),thin S sl sc,fun sf => ss (finite S sh sf),ss,?_⟩
  exact fun F fs ff => ⟨(hd.mono (compl_subset_compl.mpr (fs.trans sh))).nonempty,finite F (fs.trans sh) ff⟩

end Erdos910InfiniteSeparator
