import Mathlib

/-! # A connected crossing of a real slab with two finite endpoint fibers -/

namespace Erdos910FiniteSlab
open Set TopologicalSpace Topology

variable {T : Type} [TopologicalSpace T]

/-- A finite set which meets every nonempty clopen is enough to make all the
components clopen. Distinct clopens have distinct traces on the finite set. -/
theorem isClopen_components_of_finite_anchor {F : Set T} (fin : F.Finite)
    (hit : ∀ S : Set T, IsClopen S → S.Nonempty → (S ∩ F).Nonempty) (p : T) :
    IsClopen (connectedComponent p) := by
  classical
  let C := {S : Set T // IsClopen S}
  let _ : Finite F := fin.to_subtype
  let trace (c : C) : Set F := Subtype.val ⁻¹' c.val
  have trace_inj : Function.Injective trace := by
    intro c d e
    apply Subtype.ext
    have sub (u v : C) (eq : trace u = trace v) : u.val ⊆ v.val := by
      intro x hu
      by_contra hv
      obtain ⟨y,⟨yu,yv⟩,yf⟩ := hit (u.val \ v.val) (u.property.inter v.property.compl) ⟨x,hu,hv⟩
      exact yv ((Set.ext_iff.mp eq ⟨y,yf⟩).mp yu)
    exact subset_antisymm (sub c d e) (sub d c e.symm)
  let _ : Finite C := Finite.of_injective _ trace_inj
  let I := {c : C // p ∈ c.val}
  let Q := ⋂ i : I, i.val.val
  have qc : IsClopen Q := isClopen_iInter_of_finite (fun i : I => i.val.property)
  have qp : p ∈ Q := mem_iInter.mpr fun i => i.property
  have least {S : Set T} (cl : IsClopen S) (mem : p ∈ S) : Q ⊆ S := by
    intro x hx
    exact mem_iInter.mp hx (⟨⟨S,cl⟩,mem⟩ : I)
  have pre : IsPreconnected Q := by
    by_contra hn
    obtain ⟨U,V,cu,cv,nu,nv,dj,eq⟩ := qc.not_isPreconnected_iff.mp hn
    rcases (eq ▸ qp : p ∈ U ∪ V) with pu | pv
    · obtain ⟨v,hv⟩ := nv
      exact disjoint_left.mp dj (least cu pu (eq.symm ▸ Or.inr hv)) hv
    · obtain ⟨u,hu⟩ := nu
      exact disjoint_left.mp dj hu (least cv pv (eq.symm ▸ Or.inl hu))
  have eq : Q = connectedComponent p :=
    subset_antisymm (pre.subset_connectedComponent qp) (qc.connectedComponent_subset qp)
  exact eq ▸ qc

variable [PreconnectedSpace T] {f : T → ℝ} {a b : ℝ}

/-- Every nonempty clopen of a slab touches an endpoint fiber. -/
theorem slab_clopen_meets_ends (cf : Continuous f) (hab : a < b) (ra : a ∈ range f)
    (S : Set (f ⁻¹' Icc a b)) (sc : IsClopen S) (sn : S.Nonempty) :
    ∃ x ∈ S, f x.val = a ∨ f x.val = b := by
  classical
  let D := f ⁻¹' Icc a b
  let inc : D → T := Subtype.val
  have closedD : IsClosed D := isClosed_Icc.preimage cf
  have ci : IsClosedMap inc := closedD.isClosedMap_subtype_val
  by_contra! miss
  let P := inc '' S
  let B := (f ⁻¹' Iic a ∪ f ⁻¹' Ici b) ∪ inc '' Sᶜ
  have cp : IsClosed P := ci _ sc.isClosed
  have cb : IsClosed B := ((isClosed_Iic.preimage cf).union (isClosed_Ici.preimage cf)).union
    (ci _ sc.isOpen.isClosed_compl)
  have eq : B = Pᶜ := by
    ext x
    constructor
    · rintro (lohi | ⟨z,hz,rfl⟩) ⟨w,hw,he⟩
      · subst x
        obtain ⟨ne1,ne2⟩ := miss w hw
        rcases lohi with lo | hi
        · exact ne1 (le_antisymm lo w.property.1)
        · exact ne2 (le_antisymm w.property.2 hi)
      · exact hz (Subtype.val_injective he ▸ hw)
    · intro xp
      by_cases hd : x ∈ D
      · right
        exact ⟨⟨x,hd⟩,fun hx => xp ⟨⟨x,hd⟩,hx,rfl⟩,rfl⟩
      · left
        have out : ¬(a ≤ f x ∧ f x ≤ b) := hd
        change f x ≤ a ∨ b ≤ f x
        by_cases lo : f x ≤ a
        · exact Or.inl lo
        · exact Or.inr (le_of_not_ge fun hi => out ⟨(lt_of_not_ge lo).le,hi⟩)
  have pcl : IsClopen P := ⟨cp, isClosed_compl_iff.mp (eq ▸ cb)⟩
  have un : P = univ := pcl.eq_univ (sn.image inc)
  obtain ⟨x,hx⟩ := ra
  obtain ⟨w,hw,he⟩ : x ∈ P := un ▸ mem_univ _
  exact (miss w hw).1 ((congrArg f he).trans hx)

/-- A preconnected space with finite nonempty endpoint fibers contains a
connected subset of the slab meeting both ends. -/
theorem crossing (cf : Continuous f) (hab : a < b) (ra : a ∈ range f) (rb : b ∈ range f)
    (fa : (f ⁻¹' {a}).Finite) (fb : (f ⁻¹' {b}).Finite) :
    ∃ C ⊆ f ⁻¹' Icc a b, IsConnected C ∧ a ∈ f '' C ∧ b ∈ f '' C := by
  classical
  let D := f ⁻¹' Icc a b
  let inc : D → T := Subtype.val
  let L := inc ⁻¹' (f ⁻¹' {a})
  let R := inc ⁻¹' (f ⁻¹' {b})
  have fL : L.Finite := fa.preimage Subtype.val_injective.injOn
  have fR : R.Finite := fb.preimage Subtype.val_injective.injOn
  have comps (p : D) : IsClopen (connectedComponent p) := by
    apply isClopen_components_of_finite_anchor (fL.union fR)
    intro S sc sn
    obtain ⟨x,hx,ep⟩ := slab_clopen_meets_ends cf hab ra S sc sn
    exact ⟨x,hx,ep⟩
  let W := ⋃ x ∈ L, connectedComponent x
  have wc : IsClopen W := fL.isClopen_biUnion fun x _ => comps x
  have ls : L ⊆ W := fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_connectedComponent⟩
  by_cases ex : (W ∩ R).Nonempty
  · obtain ⟨y,yw,yr⟩ := ex
    obtain ⟨x,xl,yx⟩ := mem_iUnion₂.mp yw
    refine ⟨inc '' connectedComponent x,?_,
      isConnected_connectedComponent.image inc continuous_subtype_val.continuousOn,
      ⟨inc x,mem_image_of_mem inc mem_connectedComponent,xl⟩,⟨inc y,mem_image_of_mem inc yx,yr⟩⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  exfalso
  let U := f ⁻¹' Iic a ∪ inc '' W
  let V := f ⁻¹' Ici b ∪ inc '' Wᶜ
  have ci : IsClosedMap inc := (isClosed_Icc.preimage cf).isClosedMap_subtype_val
  have cu : IsClosed U := (isClosed_Iic.preimage cf).union (ci W wc.isClosed)
  have cv : IsClosed V := (isClosed_Ici.preimage cf).union (ci Wᶜ wc.isOpen.isClosed_compl)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    rintro z (lo|⟨p,pw,rfl⟩) (hi|⟨q,qw,hq⟩)
    · exact hab.not_ge (le_trans hi lo)
    · subst z
      exact qw (ls (le_antisymm lo q.property.1))
    · exact ex ⟨p,pw,le_antisymm p.property.2 hi⟩
    · exact qw ((Subtype.val_injective hq).symm ▸ pw)
  have cov : univ ⊆ U ∪ V := by
    intro z _
    by_cases low : f z ≤ a
    · exact Or.inl (Or.inl low)
    by_cases high : b ≤ f z
    · exact Or.inr (Or.inl high)
    have mem : z ∈ D := ⟨(lt_of_not_ge low).le,(lt_of_not_ge high).le⟩
    let p : D := ⟨z,mem⟩
    by_cases yes : p ∈ W
    · exact Or.inl (Or.inr ⟨p,yes,rfl⟩)
    · exact Or.inr (Or.inr ⟨p,yes,rfl⟩)
  have van := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ U V cu cv cov dis
  obtain ⟨x,hx⟩ := ra
  obtain ⟨y,hy⟩ := rb
  rcases van with left | right
  · exact disjoint_left.mp dis (left (mem_univ y)) (Or.inl (by change b ≤ f y; rw [hy]))
  · exact disjoint_left.mp dis (Or.inl (by change f x ≤ a; rw [hx])) (right (mem_univ x))

end Erdos910FiniteSlab

/-! # Nested choices from finite nonempty levels of crossing components -/

namespace Erdos910NestedSlabs

open Set

private def project {α : ℕ → Type*} (parent : ∀ n, α (n + 1) → α n)
    {i j : ℕ} (h : i ≤ j) : α j → α i :=
  Nat.leRecOn (C := fun n => α n → α i) h
    (fun {n} g => g ∘ parent n) id

private theorem project_refl {α : ℕ → Type*} (p : ∀ n, α (n+1) → α n)
    (i : ℕ) : @project α p i i (le_refl _) = id := by
  apply Nat.leRecOn_self

private theorem project_succ {α : ℕ → Type*} (p : ∀ n, α (n+1) → α n)
    {i j : ℕ} (h : i ≤ j) : project p (Nat.le_succ_of_le h) = project p h ∘ p j := by
  apply Nat.leRecOn_succ h

private theorem project_trans {α : ℕ → Type*} (p : ∀ n, α (n+1) → α n)
    {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : α k) :
    project p h (project p h' x) = project p (h.trans h') x := by
  induction h' with
  | refl => rw [project_refl]; rfl
  | step hjk ih =>
    rw [project_succ p hjk, project_succ p (h.trans hjk)]
    exact ih _

/-- A chain through finite nonempty levels, using only the existence of a
predecessor for each successor node. -/
theorem finite_level_chain {α : ℕ → Type*} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (r : ∀ i, α i → α (i+1) → Prop) (pred : ∀ i b, ∃ a, r i a b) :
    ∃ f : ∀ i, α i, ∀ i, r i (f i) (f (i+1)) := by
  classical
  choose p hp using pred
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite (@project α p)
    (fun i a => by rw [project_refl]; rfl)
    (fun _ _ _ => project_trans p) (fun _ _ => Set.toFinite _)
  refine ⟨f, fun i => ?_⟩
  have eq := hf (Nat.le_succ i)
  rw [project_succ p (le_refl i), project_refl] at eq
  exact (show p i (f (i+1)) = f i from eq) ▸ hp i (f (i+1))

/-- For nested slabs, a nonempty finite family of crossing sets at each stage
has a nested selection when each later crossing set contains an earlier one. -/
theorem nested_selection {T : Type*} (level : ℕ → Set (Set T))
    (fin : ∀ i, (level i).Finite) (ne : ∀ i, (level i).Nonempty)
    (pred : ∀ i B, B ∈ level (i+1) → ∃ A ∈ level i, A ⊆ B) :
    ∃ C : ℕ → Set T, (∀ i, C i ∈ level i) ∧ Monotone C := by
  letI (i : ℕ) : Finite (level i) := (fin i).to_subtype
  letI (i : ℕ) : Nonempty (level i) := nonempty_coe_sort.mpr (ne i)
  obtain ⟨f,hf⟩ := finite_level_chain (α := fun i => ↥(level i))
    (fun _ A B => A.val ⊆ B.val) (fun i b => by
      obtain ⟨a,ha,sub⟩ := pred i b.val b.property
      exact ⟨⟨a,ha⟩,sub⟩)
  exact ⟨fun i => (f i).val, fun i => (f i).property, monotone_nat_of_le_succ hf⟩

end Erdos910NestedSlabs

/-! # Finding an interval of densely bounded fiber sizes -/

namespace Erdos910FiniteLevels
open Set Topology

/-- Every assignment of natural-number weights to the reals is bounded on
a dense subset of some subinterval of each nonempty open interval. -/
theorem bounded_levels (w : ℝ → ℕ) {u v : ℝ} (uv : u < v) :
    ∃ (k : ℕ) (p q : ℝ), p < q ∧ Ioo p q ⊆ Ioo u v ∧
      Ioo p q ⊆ closure {t : ℝ | w t ≤ k} := by
  let F (k : ℕ) := closure {t : ℝ | w t ≤ k}
  have all : (⋃ k, F k) = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨w t,subset_closure (show w t ≤ w t from le_rfl)⟩
  have den := dense_iUnion_interior_of_closed (f := F) (fun _ => isClosed_closure) all
  obtain ⟨x,xuv,xun⟩ := den.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr uv)
  obtain ⟨k,xk⟩ := mem_iUnion.mp xun
  obtain ⟨p,q,pq,sub⟩ := (isOpen_Ioo.inter (isOpen_interior (s := F k))).exists_Ioo_subset
    ⟨x,xuv,xk⟩
  exact ⟨k,p,q,pq,sub.trans inter_subset_left,(sub.trans inter_subset_right).trans interior_subset⟩

/-- A set dense throughout an interval meets every smaller open interval. -/
theorem between_good {D : Set ℝ} {p q a b : ℝ} (hd : Ioo p q ⊆ closure D)
    (pa : p ≤ a) (ab : a < b) (bq : b ≤ q) : ∃ t ∈ D, a < t ∧ t < b := by
  obtain ⟨m,am,mb⟩ := exists_between ab
  have hm := hd ⟨pa.trans_lt am,mb.trans_le bq⟩
  obtain ⟨t,tm,td⟩ := mem_closure_iff.mp hm (Ioo a b) isOpen_Ioo ⟨am,mb⟩
  exact ⟨t,td,tm⟩

/-- An increasing sequence of good levels starting strictly above an arbitrary
initial coordinate and bounded by the prescribed right endpoint. -/
theorem increasing_good {D : Set ℝ} {p q r : ℝ} (hd : Ioo p q ⊆ closure D)
    (pr : p ≤ r) (rq : r < q) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ ∀ n, t n ∈ D ∧ r < t n ∧ t n < q := by
  classical
  let I := {x : ℝ // x ∈ D ∧ r < x ∧ x < q}
  obtain ⟨z,zd,rz,zq⟩ := between_good hd pr rq le_rfl
  have step (x : I) : ∃ y : I, x.val < y.val := by
    obtain ⟨y,yd,xy,yq⟩ := between_good hd (pr.trans x.property.2.1.le) x.property.2.2 le_rfl
    exact ⟨⟨y,yd,x.property.2.1.trans xy,yq⟩,xy⟩
  let seq (n : ℕ) : I := Nat.rec ⟨z,zd,rz,zq⟩ (fun _ x => (step x).choose) n
  exact ⟨fun n => (seq n).val,strictMono_nat_of_lt_succ fun n => (step (seq n)).choose_spec,
    fun n => (seq n).property⟩

end Erdos910FiniteLevels

/-! # Descent on the sizes of the fibers of a real coordinate -/

namespace Erdos910Width
open Set Topology Function

variable {T : Type} [TopologicalSpace T]

/-- A pair can be kept in one connected set while another nondegenerate
connected set remains disjoint from it. -/
def PairRoom (C : Set T) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ A ⊆ C, IsConnected A ∧ x ∈ A ∧ y ∈ A ∧
    ∃ B ⊆ C, IsConnected B ∧ B.Nontrivial ∧ Disjoint A B

/-- Construct a connected crossing in the part of a given subspace within a slab. -/
theorem crossing_subset {C : Set T} (hc : IsConnected C) {f : T → ℝ} (cf : Continuous f)
    {a b : ℝ} (hab : a < b) (ha : a ∈ f '' C) (hb : b ∈ f '' C)
    (fa : (C ∩ f ⁻¹' {a}).Finite) (fb : (C ∩ f ⁻¹' {b}).Finite) :
    ∃ S ⊆ C, IsConnected S ∧ S ⊆ f ⁻¹' Icc a b ∧ a ∈ f '' S ∧ b ∈ f '' S := by
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp hc
  let g (x : C) := f x.val
  have hin (t : ℝ) (h : t ∈ f '' C) : t ∈ range g := by
    obtain ⟨x,hx,he⟩ := h
    exact ⟨⟨x,hx⟩,he⟩
  have hfin (t : ℝ) (h : (C ∩ f ⁻¹' {t}).Finite) : (g ⁻¹' {t}).Finite :=
    (h.preimage (f := (Subtype.val : C → T)) Subtype.val_injective.injOn).subset
      (fun x hx => ⟨x.property,hx⟩)
  obtain ⟨W,ws,wc,wa,wb⟩ := Erdos910FiniteSlab.crossing (cf.comp continuous_subtype_val)
    hab (hin _ ha) (hin _ hb) (hfin _ fa) (hfin _ fb)
  refine ⟨Subtype.val '' W, fun _ ⟨x,_,he⟩ => he ▸ x.property,
    wc.image _ continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ws hx
  · obtain ⟨x,hx,he⟩ := wa
    exact ⟨x.val,⟨x,hx,rfl⟩,he⟩
  · obtain ⟨x,hx,he⟩ := wb
    exact ⟨x.val,⟨x,hx,rfl⟩,he⟩

def Between (D G : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a < b → (G ∩ Ioo a b).Nonempty

/-- A hereditary supply of disjoint connected sets forces unbounded fiber sizes
whenever the coordinate varies on every nondegenerate connected subset. -/
theorem no_bounded_width {X : Set T} {f : T → ℝ} (cf : Continuous f)
    (rooms : ∀ C ⊆ X, IsConnected C → C.Nontrivial → PairRoom C)
    (light : ∀ B ⊆ X, IsConnected B → B.Nontrivial → (f '' B).Nontrivial)
    (k : ℕ) (G : Set ℝ) {D : Set T} (dx : D ⊆ X) (dc : IsConnected D)
    (dn : D.Nontrivial) (dense_levels : Between (f '' D) G)
    (bound : ∀ t ∈ G, (D ∩ f ⁻¹' {t}).Finite ∧ (D ∩ f ⁻¹' {t}).ncard ≤ k) : False := by
  classical
  induction k generalizing D with
  | zero =>
    obtain ⟨a,ha,b,hb,lt⟩ := (light _ dx dc dn).exists_lt
    obtain ⟨t,tg,ht⟩ := dense_levels a ha b hb lt
    obtain ⟨z,zd,hz⟩ := (dc.2.image f cf.continuousOn).Icc_subset ha hb
      (show t ∈ Icc a b from ⟨ht.1.le, ht.2.le⟩)
    have ne : (D ∩ f ⁻¹' {t}).Nonempty := ⟨z,zd,hz⟩
    exact (ne.ncard_pos (bound _ tg).1).not_ge (bound _ tg).2
  | succ j ih =>
    obtain ⟨u,hu,v,hv,uv⟩ := (light _ dx dc dn).exists_lt
    have interval := (dc.2.image f cf.continuousOn).Icc_subset hu hv
    obtain ⟨a,ag,ua,av⟩ := dense_levels u hu v hv uv
    have ha := interval (show a ∈ Icc u v from ⟨ua.le,av.le⟩)
    obtain ⟨b,bg,ab,bv⟩ := dense_levels a ha v hv av
    have hb := interval (show b ∈ Icc u v from ⟨(ua.trans ab).le,bv.le⟩)
    obtain ⟨C,cd,cc,slab,⟨x,xc,fx⟩,⟨y,yc,fy⟩⟩ :=
      crossing_subset dc cf ab ha hb (bound a ag).1 (bound b bg).1
    have cn : C.Nontrivial := ⟨x,xc,y,yc,fun e => ab.ne (fx.symm.trans ((congrArg f e).trans fy))⟩
    obtain ⟨A,ac,ca,xa,ya,B,bc,cb,bn,disj⟩ := rooms C (cd.trans dx) cc cn x xc y yc
    have bd := bc.trans cd
    apply ih (bd.trans dx) cb bn
    · intro s hs t ht
      exact dense_levels s (image_mono bd hs) t (image_mono bd ht)
    · intro t tg
      let F := D ∩ f ⁻¹' {t}
      let E := B ∩ f ⁻¹' {t}
      have ef : E ⊆ F := inter_subset_inter_left _ bd
      obtain ⟨fin,sz⟩ := bound t tg
      refine ⟨fin.subset ef,?_⟩
      by_cases emp : E = ∅
      · change E.ncard ≤ j
        simp [emp]
      · obtain ⟨z,zb,zt⟩ := nonempty_iff_ne_empty.mpr emp
        have icc : t ∈ Icc a b := (show f z = t from zt) ▸ slab (bc zb)
        obtain ⟨w,wa,wt⟩ := (ca.2.image f cf.continuousOn).Icc_subset
          (show a ∈ f '' A from ⟨x,xa,fx⟩) (show b ∈ f '' A from ⟨y,ya,fy⟩) icc
        have strict' : E ⊂ F := lt_of_le_of_ne ef (by
          intro eq
          have wf : w ∈ F := ⟨cd (ac wa),wt⟩
          exact disjoint_left.mp disj wa ((eq ▸ wf : w ∈ E).1))
        exact Nat.le_of_lt_succ ((ncard_lt_ncard strict' fin).trans_le sz)

end Erdos910Width

/-! # A connected union of nested crossings with room beyond every pair -/

namespace Erdos910SlabRoom
open Set Function Erdos910Width
variable {T : Type} [TopologicalSpace T]

/-- One finite left fiber and a strictly increasing sequence of finite right
fibers give a nondegenerate connected subspace with the pair-room property. -/
theorem exists_room {D : Set T} (dc : IsConnected D) {f : T → ℝ} (cf : Continuous f)
    {a : ℝ} {b : ℕ → ℝ} (inc : StrictMono b) (ab : ∀ n, a < b n)
    (ha : a ∈ f '' D) (hb : ∀ n, b n ∈ f '' D)
    (fa : (D ∩ f ⁻¹' {a}).Finite) (fb : ∀ n, (D ∩ f ⁻¹' {b n}).Finite) :
    ∃ W ⊆ D, IsConnected W ∧ W.Nontrivial ∧ PairRoom W := by
  classical
  let slab (n : ℕ) := D ∩ f ⁻¹' Icc a (b n)
  let level (n : ℕ) : Set (Set T) := {C | C ∈ connectedComponentIn (slab n) '' (D ∩ f ⁻¹' {a}) ∧
    b n ∈ f '' C}
  have slab_mono : Monotone slab := by
    intro i j hij x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans (inc.monotone hij)⟩
  have specs {n : ℕ} {C : Set T} (hc : C ∈ level n) :
      IsConnected C ∧ C ⊆ slab n ∧ a ∈ f '' C ∧ b n ∈ f '' C := by
    obtain ⟨⟨x,⟨xd,xa⟩,rfl⟩,hb'⟩ := hc
    have xs : x ∈ slab n := ⟨xd,by change f x = a at xa; simp [xa,(ab n).le]⟩
    exact ⟨isConnected_connectedComponentIn_iff.mpr xs,
      connectedComponentIn_subset _ _,⟨x,mem_connectedComponentIn xs,xa⟩,hb'⟩
  have enlarge (n : ℕ) {S : Set T} (sub : S ⊆ slab n) (sc : IsConnected S)
      (sa : a ∈ f '' S) (sb : b n ∈ f '' S) :
      ∃ x ∈ S, connectedComponentIn (slab n) x ∈ level n := by
    obtain ⟨x,xs,xa⟩ := sa
    exact ⟨x,xs,⟨x,⟨(sub xs).1,xa⟩,rfl⟩,
      image_mono (sc.2.subset_connectedComponentIn xs sub) sb⟩
  have ne (n : ℕ) : (level n).Nonempty := by
    obtain ⟨S,sd,sc,sl,sa,sb⟩ := crossing_subset dc cf (ab n) ha (hb n) fa (fb n)
    obtain ⟨x,_,hx⟩ := enlarge n (subset_inter sd sl) sc sa sb
    exact ⟨_,hx⟩
  have pred (n : ℕ) (B : Set T) (hB : B ∈ level (n+1)) :
      ∃ A ∈ level n, A ⊆ B := by
    obtain ⟨cc,cs,ba,bb⟩ := specs hB
    have bd : B ⊆ D := cs.trans inter_subset_left
    have mid : b n ∈ f '' B := (cc.2.image f cf.continuousOn).Icc_subset ba bb
      ⟨(ab n).le,inc.monotone (Nat.le_succ n)⟩
    obtain ⟨S,sb,sc,sl,sa,sr⟩ := crossing_subset cc cf (ab n) ba mid
      (fa.subset (inter_subset_inter_left _ bd)) ((fb n).subset (inter_subset_inter_left _ bd))
    obtain ⟨x,xs,hx⟩ := enlarge n (subset_inter (sb.trans bd) sl) sc sa sr
    refine ⟨_,hx,?_⟩
    obtain ⟨⟨y,_,rfl⟩,_⟩ := hB
    have eq := connectedComponentIn_eq (sb xs)
    rw [eq]
    exact connectedComponentIn_mono x (slab_mono (Nat.le_succ n))
  obtain ⟨C,levels,mono⟩ := Erdos910NestedSlabs.nested_selection level
    (fun n => (fa.image _).subset (fun _ hx => hx.1)) ne pred
  let W := ⋃ n, C n
  have cw (n : ℕ) : C n ⊆ W := subset_iUnion C n
  have wd : W ⊆ D := iUnion_subset (fun n => (specs (levels n)).2.1.trans inter_subset_left)
  have cr (n : ℕ) := specs (levels n)
  obtain ⟨l,hl,fl⟩ := (cr 0).2.2.1
  obtain ⟨r,hr,fr⟩ := (cr 0).2.2.2
  have wc : IsConnected W := ⟨⟨l,cw 0 hl⟩,
    isPreconnected_iUnion ⟨l,mem_iInter.mpr (fun n => mono (Nat.zero_le n) hl)⟩
      (fun n => (cr n).1.2)⟩
  have wn : W.Nontrivial := ⟨l,cw 0 hl,r,cw 0 hr,fun eq =>
    (ab 0).ne (fl.symm.trans ((congrArg f eq).trans fr))⟩
  refine ⟨W,wd,wc,wn,?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  let k := max i j
  refine ⟨C k,cw k,(cr k).1,mono (le_max_left _ _) hi,mono (le_max_right _ _) hj,?_⟩
  let m := k+2
  have mk : k+1 < m := Nat.lt_succ_self _
  have cd : C m ⊆ D := (cr m).2.1.trans inter_subset_left
  have middle : b (k+1) ∈ f '' C m := ((cr m).1.2.image f cf.continuousOn).Icc_subset
    (cr m).2.2.1 (cr m).2.2.2 ⟨(ab _).le,(inc mk).le⟩
  obtain ⟨B,bs,bc,sl,⟨u,hu,fu⟩,⟨v,hv,fv⟩⟩ := crossing_subset (cr m).1 cf (inc mk)
    middle (cr m).2.2.2 ((fb _).subset (inter_subset_inter_left _ cd))
      ((fb _).subset (inter_subset_inter_left _ cd))
  refine ⟨B,bs.trans (cw m),bc,⟨u,hu,v,hv,fun eq =>
    (inc mk).ne (fu.symm.trans ((congrArg f eq).trans fv))⟩,?_⟩
  exact disjoint_left.mpr (fun z hz hb' => (inc (Nat.lt_succ_self k)).not_ge
    ((sl hb').1.trans (((cr k).2.1 hz).2.2)))

end Erdos910SlabRoom

/-! # Transport of the two connected subsets used in fiber-width descent -/

namespace Erdos910CoordinateWitness
open Set Topology Erdos910Width

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

theorem transport_room {C : Set T} {D : Set S} (e : C ≃ₜ D) (room : PairRoom C) :
    PairRoom D := by
  classical
  intro x xd y yd
  let u := e.symm ⟨x,xd⟩
  let v := e.symm ⟨y,yd⟩
  let h (z : T) : S := if hz : z ∈ C then (e ⟨z,hz⟩).val else x
  have eq (z : C) : h z.val = (e z).val := by simp [h,z.property]
  have cont : ContinuousOn h C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr (fun z => (eq z).symm)
  have inj : InjOn h C := by
    intro z hz w hw he
    have g : (e ⟨z,hz⟩).val = (e ⟨w,hw⟩).val :=
      (eq ⟨z,hz⟩).symm.trans (he.trans (eq ⟨w,hw⟩))
    exact congrArg Subtype.val (e.injective (Subtype.ext g))
  have sub {A : Set T} (ac : A ⊆ C) : h '' A ⊆ D := by
    rintro _ ⟨z,hz,rfl⟩
    rw [eq ⟨z,ac hz⟩]
    exact (e ⟨z,ac hz⟩).property
  obtain ⟨A,ac,ca,ua,va,B,bc,cb,bn,dj⟩ := room u.val u.property v.val v.property
  refine ⟨h '' A, sub ac, ca.image h (cont.mono ac), ⟨u.val,ua,?_⟩, ⟨v.val,va,?_⟩,
    h '' B, sub bc, cb.image h (cont.mono bc), bn.image_of_injOn (inj.mono bc), ?_⟩
  · exact (eq u).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,xd⟩))
  · exact (eq v).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y,yd⟩))
  · apply disjoint_left.mpr
    rintro z ⟨s,sa,es⟩ ⟨t,tb,et⟩
    exact disjoint_left.mp dj sa ((inj (ac sa) (bc tb) (es.trans et.symm)).symm ▸ tb)

/-- A finite fiber of a real coordinate on a T1 space contains no
nondegenerate connected subset. -/
theorem light_of_finite [T1Space T] {f : T → ℝ} {X : Set T}
    (fin : ∀ t, (X ∩ f ⁻¹' {t}).Finite)
    (C : Set T) (cx : C ⊆ X) (cc : IsConnected C) (cn : C.Nontrivial) :
    (f '' C).Nontrivial := by
  by_contra hn
  have ss : (f '' C).Subsingleton := not_nontrivial_iff.mp hn
  obtain ⟨x,hx⟩ := cc.nonempty
  have sub : C ⊆ X ∩ f ⁻¹' {f x} := fun y hy =>
    ⟨cx hy, ss (mem_image_of_mem f hy) (mem_image_of_mem f hx)⟩
  have finiteC := (fin (f x)).subset sub
  exact cc.2.infinite_of_nontrivial cn finiteC

/-- A nondegenerate connected subset of a different homeomorphism type exists
when a continuous light coordinate has bounded finite fibers on a set dense
in some interval of its image. No uniform bound is needed outside that set. -/
theorem witness_local_width {X : Set T} (xc : IsConnected X) {f : T → ℝ}
    (cf : Continuous f)
    (light : ∀ B ⊆ X, IsConnected B → B.Nontrivial → (f '' B).Nontrivial)
    {p q : ℝ} (lt : p < q) (cover : Ioo p q ⊆ f '' X)
    (G : Set ℝ) (dense_levels : Ioo p q ⊆ closure G) (k : ℕ)
    (bound : ∀ t ∈ G, (X ∩ f ⁻¹' {t}).Finite ∧ (X ∩ f ⁻¹' {t}).ncard ≤ k) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! copies
  obtain ⟨a,ag,pa,aq⟩ := Erdos910FiniteLevels.between_good dense_levels le_rfl lt le_rfl
  obtain ⟨b,inc,hb⟩ := Erdos910FiniteLevels.increasing_good dense_levels pa.le aq
  have ar := cover (show a ∈ Ioo p q from ⟨pa,aq⟩)
  have br (n) := cover (show b n ∈ Ioo p q from ⟨pa.trans (hb n).2.1,(hb n).2.2⟩)
  obtain ⟨W,wx,wc,wn,wr⟩ := Erdos910SlabRoom.exists_room xc cf inc (fun n => (hb n).2.1)
    ar br (bound _ ag).1 (fun n => (bound _ (hb n).1).1)
  have rooms (C : Set T) (cx : C ⊆ X) (cc : IsConnected C) (cn : C.Nontrivial) :
      PairRoom C := by
    obtain ⟨e⟩ := copies W wx wc wn
    obtain ⟨g⟩ := copies C cx cc cn
    exact transport_room (e.trans g.symm) wr
  obtain ⟨D,dx,dc,sl,⟨x,xd,fx⟩,⟨y,yd,fy⟩⟩ := crossing_subset xc cf (hb 0).2.1
    ar (br 0) (bound _ ag).1 (bound _ (hb 0).1).1
  have dn : D.Nontrivial := ⟨x,xd,y,yd,fun e =>
    (hb 0).2.1.ne (fx.symm.trans ((congrArg f e).trans fy))⟩
  apply no_bounded_width cf rooms light k G dx dc dn
  · rintro u ⟨z,zd,rfl⟩ v ⟨w,wd,rfl⟩ zw
    obtain ⟨t,tg,tu,tv⟩ := Erdos910FiniteLevels.between_good dense_levels
      (pa.le.trans (sl zd).1) zw ((sl wd).2.trans (hb 0).2.2.le)
    exact ⟨t,tg,tu,tv⟩
  · intro t tg
    obtain ⟨fn,sz⟩ := bound _ tg
    have sub : D ∩ f ⁻¹' {t} ⊆ X ∩ f ⁻¹' {t} := inter_subset_inter_left _ dx
    exact ⟨fn.subset sub,(ncard_le_ncard sub fn).trans sz⟩

/-- In particular an arbitrary finite-to-one real coordinate, with unbounded
multiplicities allowed, suffices in every T1 space. -/
theorem witness_finite_to_one [T1Space T] {X : Set T} (xc : IsConnected X) (xn : X.Nontrivial)
    {f : T → ℝ} (cf : Continuous f) (finite : ∀ t, (X ∩ f ⁻¹' {t}).Finite) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let w (t : ℝ) := (X ∩ f ⁻¹' {t}).ncard
  have light := light_of_finite finite
  obtain ⟨u,hu,v,hv,uv⟩ := (light X Subset.rfl xc xn).exists_lt
  obtain ⟨k,p,q,pq,sub,hd⟩ := Erdos910FiniteLevels.bounded_levels w uv
  apply witness_local_width xc cf light pq (sub.trans ?_) _ hd k
  · exact fun t ht => ⟨finite t,ht⟩
  · exact Ioo_subset_Icc_self.trans ((xc.2.image f cf.continuousOn).Icc_subset hu hv)

/-- The conclusion of Erdős 910(i) follows if even one nondegenerate connected
subspace of the proposed X admits a continuous finite-to-one real coordinate. -/
theorem witness_of_finite_coordinate_subspace [T1Space T] {X Z : Set T}
    (zx : Z ⊆ X) (zc : IsConnected Z) (zn : Z.Nontrivial)
    (f : Z → ℝ) (cf : Continuous f) (fin : ∀ t, (f ⁻¹' {t}).Finite) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  let _ : ConnectedSpace Z := isConnected_iff_connectedSpace.mp zc
  let _ : Nontrivial Z := zn.coe_sort
  obtain ⟨V,_,vc,vn,no⟩ := witness_finite_to_one (X := (univ : Set Z)) isConnected_univ
    nontrivial_univ cf (fun t => by simpa using fin t)
  by_contra! copies
  obtain ⟨ez⟩ := copies Z zx zc zn
  let inc : Z → T := Subtype.val
  have sub : inc '' V ⊆ X := by rintro _ ⟨z,_,rfl⟩; exact zx z.property
  obtain ⟨ev⟩ := copies _ sub (vc.image inc continuous_subtype_val.continuousOn)
    (vn.image Subtype.val_injective)
  exact no ⟨(IsEmbedding.subtypeVal.homeomorphImage V).trans
    (ev.trans (ez.symm.trans (Homeomorph.Set.univ Z).symm))⟩

end Erdos910CoordinateWitness
