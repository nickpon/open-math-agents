import Erdos910DendriticPair
import Erdos910FiniteCut

/-! # An unavoidable interval in a Euclidean subspace without local connectedness -/

namespace Erdos910OneInterval
open Set Topology TopologicalSpace Erdos910CyclicChain Erdos910DendriticPair
variable {T : Type} [TopologicalSpace T]

/-- An open separation of a puncture gives strict betweenness for the interval operator. -/
theorem strict_of_sides [PreconnectedSpace T] {p q z : T} {U V : Set T}
    (uo : IsOpen U) (vo : IsOpen V) (uv : Disjoint U V) (cover : U ∪ V = {z}ᶜ)
    (pu : p ∈ U) (qv : q ∈ V) :
    z ∈ unavoidable p q ∧ p ∉ unavoidable z q ∧ q ∉ unavoidable p z := by
  have pz : p ≠ z := (cover ▸ (show p ∈ U ∪ V from Or.inl pu) : p ∈ {z}ᶜ)
  have qz : q ≠ z := (cover ▸ (show q ∈ U ∪ V from Or.inr qv) : q ∈ {z}ᶜ)
  have wU := Erdos910Cut.restore uo vo uv cover
  have wV := Erdos910Cut.restore vo uo uv.symm ((union_comm V U).trans cover)
  refine ⟨?_,?_,?_⟩
  · intro C hc pc qc
    by_contra miss
    have inside : C ⊆ U ∪ V := by
      rw [cover]
      intro x hx e
      exact miss ((show x = z from e) ▸ hx)
    rcases hc.subset_or_subset uo vo uv inside with h|h
    · exact disjoint_left.mp uv (h qc) qv
    · exact disjoint_left.mp uv pu (h pc)
  · intro h
    exact (h _ wV (mem_insert _ _) (Or.inr qv)).elim pz (disjoint_left.mp uv pu)
  · intro h
    exact (h _ wU (Or.inr pu) (mem_insert _ _)).elim qz (fun hq => disjoint_left.mp uv hq qv)

variable {X : Type} [TopologicalSpace X]

/-- Compactness and strict separation are only needed on the subintervals of
the single interval being tested. -/
theorem connected_of_intervals [T2Space X] (a b : X)
    (pack : ∀ p q : X, p ∈ unavoidable a b → q ∈ unavoidable a b → IsCompact (unavoidable p q))
    (splits : ∀ p q : X, p ∈ unavoidable a b → q ∈ unavoidable a b → p ≠ q →
      ∃ z ∈ unavoidable p q, p ∉ unavoidable z q ∧ q ∉ unavoidable p z) :
    IsConnected (unavoidable a b) := by
  classical
  refine ⟨⟨a,left_mem _ _⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro P Q cP cQ cover meetP meetQ
  by_contra none
  let K := unavoidable a b
  let S : Set (Set X) := {t | t ⊆ K ∧ ∃ p ∈ P, ∃ q ∈ Q, t = unavoidable p q}
  have interval {t : Set X} (ht : t ∈ S) {p q : X} (hp : p ∈ t) (hq : q ∈ t) :
      unavoidable p q ⊆ t := by
    obtain ⟨_,u,_,v,_,rfl⟩ := ht
    exact interval_mono hp hq
  have bound (C : Set (Set X)) (hC : C ⊆ S) (ch : IsChain (· ⊆ ·) C) (hn : C.Nonempty) :
      ∃ t ∈ S, ∀ v ∈ C, t ⊆ v := by
    let _ : Nonempty C := hn.to_subtype
    have chooseIn (T : Set X) (cl : IsClosed T) (hit : ∀ v ∈ C, (v ∩ T).Nonempty) :
        ∃ p ∈ T, ∀ v ∈ C, p ∈ v := by
      let F (v : C) := v.val ∩ T
      have dir : Directed (· ⊇ ·) F := by
        intro u v
        rcases ch.total u.property v.property with h|h
        · exact ⟨u,Subset.rfl,inter_subset_inter_left _ h⟩
        · exact ⟨v,inter_subset_inter_left _ h,Subset.rfl⟩
      have compact (v : C) : IsCompact (F v) := by
        obtain ⟨vK,x,_,y,_,eq⟩ := hC v.property
        have comp := pack x y (vK (eq ▸ left_mem x y)) (vK (eq ▸ right_mem x y))
        exact (eq ▸ comp).inter_right cl
      obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F dir (fun i => hit _ i.property) compact (fun i => (compact i).isClosed)
      have allF := mem_iInter.mp hw
      exact ⟨w,(allF (Classical.choice (inferInstance : Nonempty C))).2,fun v hv => (allF ⟨v,hv⟩).1⟩
    obtain ⟨p,hp,allP⟩ := chooseIn P cP (by
      intro v hv; obtain ⟨_,x,hx,y,_,rfl⟩ := hC hv; exact ⟨x,left_mem _ _,hx⟩)
    obtain ⟨q,hq,allQ⟩ := chooseIn Q cQ (by
      intro v hv; obtain ⟨_,x,_,y,hy,rfl⟩ := hC hv; exact ⟨y,right_mem _ _,hy⟩)
    have sub (v : Set X) (hv : v ∈ C) := interval (hC hv) (allP v hv) (allQ v hv)
    obtain ⟨v,hv⟩ := hn
    exact ⟨unavoidable p q,⟨(sub v hv).trans (hC hv).1,p,hp,q,hq,rfl⟩,sub⟩
  obtain ⟨p,pK,pP⟩ := meetP
  obtain ⟨q,qK,qQ⟩ := meetQ
  have start : unavoidable p q ∈ S := ⟨interval_mono pK qK,p,pP,q,qQ,rfl⟩
  obtain ⟨m,_,hm⟩ := zorn_superset_nonempty S bound _ start
  obtain ⟨sub,x,hx,y,hy,eq⟩ := hm.prop
  have xK := sub (eq ▸ left_mem x y)
  have yK := sub (eq ▸ right_mem x y)
  have ne : x ≠ y := fun e => none ⟨x,xK,hx,e ▸ hy⟩
  obtain ⟨z,zm,xx,yy⟩ := splits x y xK yK ne
  have zK := sub (eq ▸ zm)
  rcases cover zK with h|h
  · have le : unavoidable z y ⊆ m := eq ▸ interval_mono zm (right_mem _ _)
    have back := hm.le_of_le (show unavoidable z y ∈ S from ⟨le.trans sub,z,h,y,hy,rfl⟩) le
    exact xx (back (eq ▸ left_mem _ _))
  · have le : unavoidable x z ⊆ m := eq ▸ interval_mono (left_mem _ _) zm
    have back := hm.le_of_le (show unavoidable x z ∈ S from ⟨le.trans sub,x,hx,z,h,rfl⟩) le
    exact yy (back (eq ▸ right_mem _ _))

/-- No proper connected subset of the interval can contain both marked points.
Thus all of its noncut points, in its own topology, are among the endpoints. -/
theorem noncuts_finite (a b : T) :
    (Erdos910Cut.noncutPoints (unavoidable a b)).Finite := by
  let K := unavoidable a b
  let ends : Set K := Subtype.val ⁻¹' {a,b}
  have fin : ends.Finite := ((finite_singleton b).insert a).preimage Subtype.val_injective.injOn
  apply fin.subset
  intro p hp
  by_contra outside
  have pa : a ≠ p.val := fun e => outside (Or.inl e.symm)
  have pb : b ≠ p.val := fun e => outside (Or.inr e.symm)
  have ha : (⟨a,left_mem a b⟩ : K) ∈ ({p}ᶜ : Set K) := fun e => pa (congrArg Subtype.val e)
  have hb : (⟨b,right_mem a b⟩ : K) ∈ ({p}ᶜ : Set K) := fun e => pb (congrArg Subtype.val e)
  have img := (show IsPreconnected ({p}ᶜ : Set K) from hp).image _ continuous_subtype_val.continuousOn
  obtain ⟨x,hx,eq⟩ := p.property _ img (mem_image_of_mem Subtype.val ha) (mem_image_of_mem Subtype.val hb)
  exact hx (Subtype.ext eq)

theorem witness {n : ℕ} {Z X : Set (EuclideanSpace ℝ (Fin n))}
    (zx : Z ⊆ X) (a b : Z) (ne : a ≠ b)
    (connected : IsConnected (unavoidable a b)) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let K := unavoidable a b
  let e := Topology.IsEmbedding.subtypeVal.homeomorphImage K
  apply Erdos910Cut.witness_of_finite_noncut (Z := Subtype.val '' K)
    (by rintro _ ⟨z,_,rfl⟩; exact zx z.property)
    (connected.image _ continuous_subtype_val.continuousOn)
    ((show K.Nontrivial from ⟨a,left_mem _ _,b,right_mem _ _,ne⟩).image Subtype.val_injective)
  apply ((noncuts_finite a b).image e).subset
  intro x hx
  exact ⟨e.symm x,Erdos910Cut.noncut_image e.symm hx,e.apply_symm_apply _⟩

end Erdos910OneInterval
