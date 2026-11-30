import Erdos910LocalCutCreation
import Mathlib.Data.Nat.Pairing

/-! Fusion of local deletions near retained cut points in a compact parameter space. -/

open Set Topology Filter Function TopologicalSpace
namespace Erdos910CutFusion

variable {K T : Type} [MetricSpace K] [TopologicalSpace T]

def LocalOracle (i : K → T) : Prop :=
  ∀ H L : Set K, IsConnected (i '' H)ᶜ → IsCompact L → ¬ L.Countable → Disjoint L H →
    ∃ D ⊆ L, IsConnected (i '' (H ∪ D))ᶜ ∧
      ∃ z ∈ L, i z ∈ Erdos910CutPoints.cutPoints (i '' (H ∪ D))ᶜ

private structure Stage (i : K → T) where
  spent : Set K
  removed : Set K
  closed : IsClosed spent
  inside : removed ⊆ interior spent
  available : spentᶜ.Nonempty
  connected : IsConnected (i '' removed)ᶜ

private structure Move {i : K → T} (s t : Stage i) (z : K) (U : Set K) : Prop where
  spent_mono : s.spent ⊆ t.spent
  removed_mono : s.removed ⊆ t.removed
  stable : ∀ x ∈ s.spent, x ∈ t.removed → x ∈ s.removed
  boundary : ∀ x ∈ s.spent, x ∉ interior s.spent → x ∉ interior t.spent
  new_point : z ∉ s.spent
  belongs : z ∈ t.spent
  exposed : z ∉ interior t.spent
  target : (U ∩ s.spentᶜ).Nonempty → z ∈ U
  cut : i z ∈ Erdos910CutPoints.cutPoints (i '' t.removed)ᶜ

private theorem interior_union_away {A B : Set K} (bc : IsClosed B) {x : K} (xb : x ∉ B)
    (h : x ∈ interior (A ∪ B)) : x ∈ interior A := by
  apply interior_maximal (t := interior (A ∪ B) ∩ Bᶜ) _ (isOpen_interior.inter bc.isOpen_compl) ⟨h,xb⟩
  rintro y ⟨hy,hn⟩
  exact (interior_subset hy).resolve_right hn

private theorem step {i : K → T} (oracle : LocalOracle i)
    (rich : ∀ U : Set K, IsOpen U → U.Nonempty →
      ∃ L ⊆ U, IsCompact L ∧ ¬ L.Countable ∧ interior L = ∅)
    (gate : ∀ U L : Set K, IsOpen U → IsCompact L → L ⊆ U → interior L = ∅ →
      ∀ z ∈ L, ∃ F : Set K, IsClosed F ∧ F ⊆ U ∧ L ⊆ F ∧
        L \ {z} ⊆ interior F ∧ z ∉ interior F)
    (s : Stage i) (U : Set K) (uo : IsOpen U) :
    ∃ t : Stage i, ∃ z : K, Move s t z U := by
  classical
  let V := if (U ∩ s.spentᶜ).Nonempty then U ∩ s.spentᶜ else s.spentᶜ
  have vs : V ⊆ s.spentᶜ := by dsimp [V]; split_ifs <;> simp
  have vo : IsOpen V := by
    dsimp [V]; split_ifs
    · exact uo.inter s.closed.isOpen_compl
    · exact s.closed.isOpen_compl
  have vn : V.Nonempty := by dsimp [V]; split_ifs with h; exacts [h,s.available]
  obtain ⟨L,lv,lc,lu,li⟩ := rich V vo vn
  have lh : Disjoint L s.removed := disjoint_left.mpr
    (fun _ hl hr => vs (lv hl) (interior_subset (s.inside hr)))
  obtain ⟨D,dl,conn,z,zl,cut⟩ := oracle s.removed L s.connected lc lu lh
  obtain ⟨F,fc,fv,lf,sp,edge⟩ := gate V L vo lc lv li z zl
  have zs : z ∉ s.spent := vs (lv zl)
  have ez : z ∉ interior (s.spent ∪ F) := by
    intro h
    rw [union_comm] at h
    exact edge (interior_union_away s.closed zs h)
  have avail : (s.spent ∪ F)ᶜ.Nonempty := by
    by_contra none
    apply ez
    have all : s.spent ∪ F = univ := eq_univ_of_forall (fun x => by by_contra h; exact none ⟨x,h⟩)
    simp [all]
  have inside : s.removed ∪ D ⊆ interior (s.spent ∪ F) := by
    rintro x (old | new)
    · exact interior_mono subset_union_left (s.inside old)
    · apply interior_mono subset_union_right
      apply sp
      refine ⟨dl new,?_⟩
      rintro rfl
      exact cut.1 (mem_image_of_mem i (Or.inr new))
  let t : Stage i := ⟨s.spent ∪ F,s.removed ∪ D,s.closed.union fc,inside,avail,conn⟩
  refine ⟨t,z,⟨subset_union_left,subset_union_left,?_,?_,zs,Or.inr (lf zl),ez,?_,cut⟩⟩
  · intro x xs h
    exact h.resolve_right (fun xd => vs (lv (dl xd)) xs)
  · intro x xs hx h
    exact hx (interior_union_away fc (fun xf => vs (fv xf) xs) h)
  · intro meet
    have vz : z ∈ U ∩ s.spentᶜ := by simpa only [V,if_pos meet] using lv zl
    exact vz.1

private theorem repeat_basis (K : Type) [TopologicalSpace K] [SecondCountableTopology K] [Nonempty K] :
    ∃ b : ℕ → Set K, (∀ n, IsOpen (b n)) ∧
      ∀ x : K, ∀ U ∈ 𝓝 x, ∀ N : ℕ, ∃ n ≥ N, x ∈ b n ∧ b n ⊆ U := by
  classical
  obtain ⟨B,bc,_,basis⟩ := exists_countable_basis K
  have bn : B.Nonempty := by
    obtain ⟨V,hv,_,_⟩ := basis.mem_nhds_iff.mp (univ_mem : (univ : Set K) ∈ 𝓝 (Classical.arbitrary K))
    exact ⟨V,hv⟩
  obtain ⟨e,onto⟩ := bc.exists_surjective bn
  refine ⟨fun n => (e n.unpair.1).val,fun n => basis.isOpen (e _).property,?_⟩
  intro x U xu N
  obtain ⟨V,hv,xv,vu⟩ := basis.mem_nhds_iff.mp xu
  obtain ⟨j,ej⟩ := onto ⟨V,hv⟩
  use Nat.pair j N, Nat.right_le_pair j N
  simpa only [Nat.unpair_pair,ej] using And.intro xv vu

/-- Fusion preserves connectedness while building a dense-in-itself set of cuts.
Its compact relative closure in the parameter space is retained in the final subspace. -/
theorem fuse_preserving [SecondCountableTopology K] [CompactSpace K] [Nonempty K]
    [T2Space T] [ConnectedSpace T] (i : K → T) (hi : IsEmbedding i)
    (outside : Dense (range i)ᶜ) (oracle : LocalOracle i)
    (rich : ∀ U : Set K, IsOpen U → U.Nonempty →
      ∃ L ⊆ U, IsCompact L ∧ ¬ L.Countable ∧ interior L = ∅)
    (gate : ∀ U L : Set K, IsOpen U → IsCompact L → L ⊆ U → interior L = ∅ →
      ∀ z ∈ L, ∃ F : Set K, IsClosed F ∧ F ⊆ U ∧ L ⊆ F ∧
        L \ {z} ⊆ interior F ∧ z ∉ interior F) :
    ∃ A : Set T, IsConnected A ∧ Dense A ∧ (range i)ᶜ ⊆ A ∧ ∃ Z : Set K,
      Z.Nonempty ∧ Z.Countable ∧ Preperfect Z ∧ i '' closure Z ⊆ A ∧
      i '' Z ⊆ Erdos910CutPoints.cutPoints A := by
  classical
  obtain ⟨b,bo,late⟩ := repeat_basis K
  let start : Stage i := ⟨∅,∅,isClosed_empty,empty_subset _,by simp,by simpa using
    (isConnected_univ : IsConnected (univ : Set T))⟩
  choose next point moves using fun (n : ℕ) (s : Stage i) =>
    step oracle rich gate s (b n) (bo n)
  let run (n : ℕ) : Stage i := Nat.rec (motive := fun _ => Stage i) start next n
  let z (n : ℕ) := point n (run n)
  have mv (n) : Move (run n) (run (n+1)) (z n) (b n) := moves n (run n)
  have sm : Monotone (fun n => (run n).spent) := monotone_nat_of_le_succ fun n => (mv n).spent_mono
  have rm : Monotone (fun n => (run n).removed) := monotone_nat_of_le_succ fun n => (mv n).removed_mono
  have st {x : K} {m n : ℕ} (mn : m ≤ n) (xs : x ∈ (run m).spent)
      (xr : x ∈ (run n).removed) : x ∈ (run m).removed := by
    induction n, mn using Nat.le_induction with
    | base => exact xr
    | succ n mn ih => exact ih ((mv n).stable x (sm mn xs) xr)
  have bd {x : K} {m n : ℕ} (mn : m ≤ n) (xs : x ∈ (run m).spent)
      (xe : x ∉ interior (run m).spent) : x ∉ interior (run n).spent := by
    induction n, mn using Nat.le_induction with
    | base => exact xe
    | succ n mn ih => exact (mv n).boundary x (sm mn xs) ih
  have out (n j : ℕ) : z j ∉ interior (run n).spent := by
    rcases le_or_gt (j+1) n with later | earlier
    · exact bd later (mv j).belongs (mv j).exposed
    · exact fun h => (mv j).new_point (sm (by omega : n ≤ j) (interior_subset h))
  let H (n : ℕ) := i '' (run n).removed
  let A : Set T := (⋃ n, H n)ᶜ
  have hm : Monotone H := fun _ _ h => image_mono (rm h)
  have support : (⋃ n, H n) ⊆ range i := iUnion_subset fun _ => image_subset_range _ _
  have dense : Dense A := outside.mono (compl_subset_compl.mpr support)
  have ac : IsConnected A := by
    apply Erdos910LocalCutCreation.connected_of_local_stabilization (isCompact_range hi.continuous)
      H hm support dense (fun n => (run n).connected.2)
    rintro _ hx
    obtain ⟨n,y,yr,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨U,uo,eq⟩ := hi.isInducing.isOpen_iff.mp (isOpen_interior (s := (run n).spent))
    have yU : i y ∈ U := (show y ∈ i ⁻¹' U by rw [eq]; exact (run n).inside yr)
    use n
    apply interior_maximal (t := U) _ uo yU
    intro v vU
    by_cases vr : v ∈ ⋃ j, H j
    · right
      obtain ⟨j,w,wr,rfl⟩ := mem_iUnion.mp vr
      have ws : w ∈ (run n).spent := interior_subset (eq ▸ (show w ∈ i ⁻¹' U from vU))
      rcases le_total j n with jn | nj
      · exact mem_image_of_mem i (rm jn wr)
      · exact mem_image_of_mem i (st nj ws wr)
    · exact Or.inl vr
  have pp : Preperfect (range z) := by
    rw [preperfect_iff_nhds]
    rintro _ ⟨j,rfl⟩ U uJ
    obtain ⟨n,jn,zb,bu⟩ := late (z j) U uJ (j+1)
    have bn : (b n ∩ (run n).spentᶜ).Nonempty := by
      by_contra! empty
      apply out n j
      apply interior_maximal (t := b n) _ (bo n) zb
      intro y yb
      by_contra ys
      have : y ∈ b n ∩ (run n).spentᶜ := ⟨yb,ys⟩
      simp [empty] at this
    refine ⟨z n,⟨bu ((mv n).target bn),mem_range_self n⟩,?_⟩
    exact fun e => (mv n).new_point (e ▸ sm jn (mv j).belongs)
  have retain : i '' closure (range z) ⊆ A := by
    rintro _ ⟨x,xc,rfl⟩ xr
    obtain ⟨n,y,yr,eq⟩ := mem_iUnion.mp xr
    have ye : y = x := hi.injective eq
    subst y
    obtain ⟨_,ws,j,rfl⟩ := mem_closure_iff.mp xc (interior (run n).spent)
      isOpen_interior ((run n).inside yr)
    exact out n j ws
  refine ⟨A,ac,dense,compl_subset_compl.mpr support,range z,range_nonempty _,countable_range _,pp,retain,?_⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  have za : i (z j) ∈ A := retain (mem_image_of_mem i (subset_closure (mem_range_self j)))
  refine ⟨za,?_⟩
  intro good
  apply (mv j).cut.2
  apply good.subset_closure (sdiff_subset_sdiff_left (compl_subset_compl.mpr (subset_iUnion H (j+1))))
  have h := dense.open_subset_closure_inter (isClosed_singleton (x := i (z j))).isOpen_compl
  intro x hx
  simpa [Set.sdiff_eq,inter_comm] using h (show x ∈ {i (z j)}ᶜ from hx.2)

theorem fuse [SecondCountableTopology K] [CompactSpace K] [Nonempty K]
    [T2Space T] [ConnectedSpace T] (i : K → T) (hi : IsEmbedding i)
    (outside : Dense (range i)ᶜ) (oracle : LocalOracle i)
    (rich : ∀ U : Set K, IsOpen U → U.Nonempty →
      ∃ L ⊆ U, IsCompact L ∧ ¬ L.Countable ∧ interior L = ∅)
    (gate : ∀ U L : Set K, IsOpen U → IsCompact L → L ⊆ U → interior L = ∅ →
      ∀ z ∈ L, ∃ F : Set K, IsClosed F ∧ F ⊆ U ∧ L ⊆ F ∧
        L \ {z} ⊆ interior F ∧ z ∉ interior F) :
    ∃ A : Set T, IsConnected A ∧ Dense A ∧ ∃ Z : Set K,
      Z.Nonempty ∧ Z.Countable ∧ Preperfect Z ∧ i '' closure Z ⊆ A ∧
      i '' Z ⊆ Erdos910CutPoints.cutPoints A := by
  obtain ⟨A,ac,ad,_,rest⟩ := fuse_preserving i hi outside oracle rich gate
  exact ⟨A,ac,ad,rest⟩

end Erdos910CutFusion
