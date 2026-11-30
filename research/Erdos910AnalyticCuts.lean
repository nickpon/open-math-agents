import Erdos910AnalyticPerfect
import Erdos910CutPoints
import Erdos910Cut

/-! Finite cut loci in analytic Euclidean subspaces. -/

namespace Erdos910AnalyticCuts
open Set Function Cardinal MeasureTheory
open scoped Cardinal

/-- Every analytic Euclidean space with at most finitely many cut points
satisfies the conclusion of Erdős 910(i). -/
theorem witness {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (ha : AnalyticSet X) (hc : IsConnected X) (hn : X.Nontrivial)
    (hf : (Erdos910CutPoints.cutPoints (univ : Set X)).Finite) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  have unc : ¬ X.Countable := fun h => aleph0_lt_continuum.not_ge
    ((Erdos910Partial.continuum_le_of_connected hc hn).trans h.le_aleph0)
  obtain ⟨f,sub,cf,inj⟩ := Erdos910AnalyticPerfect.cantor_of_analytic ha unc
  let g (a : ℕ → Bool) : X := ⟨f a,sub (mem_range_self a)⟩
  have cg : Continuous g := cf.subtype_mk _
  have ig : Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  apply Erdos910CutPoints.witness_of_finite_cutPoints_of_uncountable_compact hc hn hf (isCompact_range cg)
  intro small
  have low : 𝔠 ≤ #(range g) := by
    rw [Cardinal.mk_range_eq g ig]
    simp
  exact aleph0_lt_continuum.not_ge (low.trans small.le_aleph0)

private theorem away_side {T : Type*} [TopologicalSpace T] [T1Space T] [PreconnectedSpace T]
    {p q : T} (ne : q ≠ p) (cut : ¬ IsPreconnected ({p}ᶜ : Set T)) :
    ∃ A B : Set T, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = {p}ᶜ ∧
      q ∈ B ∧ A.Nonempty := by
  obtain ⟨A,B,ao,bo,an,bn,dj,cover⟩ := Erdos910Cut.splitOpen isClosed_singleton.isOpen_compl cut
  have h : q ∈ A ∪ B := cover ▸ ne
  rcases h with ha | hb
  · exact ⟨B,A,bo,ao,dj.symm,union_comm B A ▸ cover,ha,bn⟩
  · exact ⟨A,B,ao,bo,dj,cover,hb,an⟩

/-- If any two nondegenerate connected subspaces intersect, the cut locus
has at most one point. -/
theorem subsingleton_cutPoints_of_biconnected {T : Type} [TopologicalSpace T] [T1Space T]
    [PreconnectedSpace T] (bi : ∀ A B : Set T, IsConnected A → A.Nontrivial →
      IsConnected B → B.Nontrivial → (A ∩ B).Nonempty) :
    (Erdos910CutPoints.cutPoints (univ : Set T)).Subsingleton := by
  intro p hp q hq
  by_contra ne
  have side (p q : T) (ne : q ≠ p) (hp : p ∈ Erdos910CutPoints.cutPoints (univ : Set T)) :
      ∃ A B : Set T, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = {p}ᶜ ∧
        q ∈ B ∧ IsConnected (insert p A) ∧ (insert p A).Nontrivial := by
    obtain ⟨A,B,ao,bo,dj,cover,qb,⟨a,aa⟩⟩ := away_side ne (by simpa [sdiff_eq] using hp.2)
    have pn : p ∉ A := by
      intro x
      have h : p ∈ A ∪ B := Or.inl x
      simp [cover] at h
    exact ⟨A,B,ao,bo,dj,cover,qb,⟨⟨p,mem_insert _ _⟩,Erdos910Cut.restore ao bo dj cover⟩,
      ⟨p,mem_insert _ _,a,Or.inr aa,fun e => pn (e ▸ aa)⟩⟩
  obtain ⟨A,B,ao,bo,ab,cover,qb,ac,an⟩ := side p q (Ne.symm ne) hp
  obtain ⟨U,V,uo,vo,uv,cover',pv,uc,un⟩ := side q p ne hq
  have qa : q ∉ insert p A := by
    rintro (e | v)
    · exact ne e.symm
    · exact disjoint_left.mp ab v qb
  obtain ⟨x,xa,xu⟩ := bi (insert p A) (insert q U) ac an uc un
  have ux : x ∈ U := xu.resolve_left (fun e => qa (e ▸ xa))
  obtain ⟨z,_,zu,zv⟩ := ac.2 U V uo vo (by
    rw [cover']
    exact fun a ha e => qa (e ▸ ha)) ⟨x,xa,ux⟩ ⟨p,mem_insert _ _,pv⟩
  exact disjoint_left.mp uv zu zv

/-- Every nondegenerate connected analytic biconnected Euclidean space
has a nondegenerate connected subset of another homeomorphism type. -/
theorem witness_biconnected {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (ha : AnalyticSet X) (hc : IsConnected X) (hn : X.Nontrivial)
    (bi : ∀ A B : Set X, IsConnected A → A.Nontrivial →
      IsConnected B → B.Nontrivial → (A ∩ B).Nonempty) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  exact witness ha hc hn (subsingleton_cutPoints_of_biconnected bi).finite

end Erdos910AnalyticCuts
