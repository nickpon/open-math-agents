import OMAReductions.R_mse_4941096_R4
import Mathlib

/-!
# No width-three example on the integer line

The number of forward arcs across each cut eventually stabilizes. On that ray, every
local edge is oriented and every vertex has exactly three outneighbors. Represent the
positive edges with a three-bit letter. Two consecutive tight second neighborhoods and
two crossing directions at a nearby cut are incompatible. The finite contradiction below
uses 355 unit-propagation steps, each checked by the Lean kernel.
-/


namespace WidthThreePatch

private def arc (out : ℤ → Finset ℤ) (x y : ℤ) : ℕ := if y ∈ out x then 1 else 0

private theorem degree_sum (out : ℤ → Finset ℤ) (v : ℤ)
    (loop : v ∉ out v) (hw : ∀ w ∈ out v, v-3 ≤ w ∧ w ≤ v+3) :
    (out v).card = arc out v (v-1) + arc out v (v-2) + arc out v (v-3) +
      arc out v (v+1) + arc out v (v+2) + arc out v (v+3) := by
  classical
  let W : Finset ℤ := {v-1,v-2,v-3,v+1,v+2,v+3}
  have hw' : out v = W.filter (· ∈ out v) := by
    ext w
    constructor
    · intro h
      have := hw w h
      have ne : w ≠ v := fun e => loop (e ▸ h)
      apply Finset.mem_filter.mpr
      refine ⟨?_,h⟩
      simp only [W, Finset.mem_insert, Finset.mem_singleton]
      omega
    · exact fun h => (Finset.mem_filter.mp h).2
  calc
    (out v).card = (W.filter (· ∈ out v)).card := congrArg Finset.card hw'
    _ = ∑ w ∈ W, arc out v w := by simp only [arc, Finset.sum_boole, Nat.cast_id]
    _ = _ := by
      simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        only [W, Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- Number of rightward arcs crossing the cut immediately after v. -/
private def flux (out : ℤ → Finset ℤ) (v : ℤ) : ℕ :=
    arc out v (v+1) + arc out v (v+2) + arc out (v-1) (v+1) +
    arc out v (v+3) + arc out (v-1) (v+2) + arc out (v-2) (v+1)

private theorem flux_bound (out : ℤ → Finset ℤ) (v : ℤ) : flux out v ≤ 6 := by
  have h (x y : ℤ) : arc out x y ≤ 1 := by unfold arc; split <;> decide
  unfold flux
  grind

private theorem opposite (out : ℤ → Finset ℤ) (no : ∀ v w, w ∈ out v → v ∉ out w)
    (v w : ℤ) : arc out v w + arc out w v ≤ 1 := by
  unfold arc
  split_ifs with h₁ h₂
  · exact False.elim (no v w h₁ h₂)
  all_goals decide

private theorem increment (out : ℤ → Finset ℤ) (v : ℤ)
    (loop : v ∉ out v) (hw : ∀ w ∈ out v, v-3 ≤ w ∧ w ≤ v+3) :
    flux out v + (arc out v (v-1) + arc out (v-1) v) +
      (arc out v (v-2) + arc out (v-2) v) + (arc out v (v-3) + arc out (v-3) v) =
      flux out (v-1) + (out v).card := by
  rw [degree_sum out v loop hw]
  unfold flux
  simp only [show v-1+1=v by omega, show v-1+2=v+1 by omega, show v-1+3=v+2 by omega,
    show v-1-1=v-2 by omega, show v-1-2=v-3 by omega]
  omega


/-- Every oriented graph on the integer line with step bound three and minimum
outdegree three is eventually locally complete and three-out-regular to the right. -/
theorem exists_clean_ray (out : ℤ → Finset ℤ) (loop : ∀ v, v ∉ out v)
    (no : ∀ v w, w ∈ out v → v ∉ out w)
    (hw : ∀ v w, w ∈ out v → v-3 ≤ w ∧ w ≤ v+3)
    (hdeg : ∀ v, 3 ≤ (out v).card) :
    ∃ a : ℤ, (∀ v ≥ a, (out v).card = 3) ∧
      ∀ v ≥ a, ∀ w, v < w → w ≤ v+3 → w ∈ out v ∨ v ∈ out w := by
  classical
  have inc (v : ℤ) := increment out v (loop v) (hw v)
  have mono : Monotone (flux out) := by
    apply monotone_of_le_add_one
    intro v _
    have H := inc (v+1)
    rw [show v+1-1=v by omega] at H
    have h := opposite out no (v+1) v
    have h' := opposite out no (v+1) (v+1-2)
    have h'' := opposite out no (v+1) (v+1-3)
    have := hdeg (v+1)
    omega
  let S := (Finset.range 7).filter (fun t => ∃ v : ℤ, flux out v = t)
  have mem (v : ℤ) : flux out v ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := flux_bound out v; omega),v,rfl⟩
  have hS : S.Nonempty := ⟨_, mem 0⟩
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have const (v : ℤ) (hv : b ≤ v) : flux out v = flux out b := by
    apply le_antisymm _ (mono hv)
    rw [hb]
    exact S.le_max' _ (mem v)
  have saturate (v : ℤ) (hv : b+1 ≤ v) :
      (out v).card = 3 ∧
      arc out v (v-1) + arc out (v-1) v = 1 ∧
      arc out v (v-2) + arc out (v-2) v = 1 ∧
      arc out v (v-3) + arc out (v-3) v = 1 := by
    have H := inc v
    rw [const v (by omega), const (v-1) (by omega)] at H
    have h1 := opposite out no v (v-1)
    have h2 := opposite out no v (v-2)
    have h3 := opposite out no v (v-3)
    have := hdeg v
    omega
  refine ⟨b+1, fun v hv => (saturate v hv).1, ?_⟩
  intro v hv w hlt hle
  obtain ⟨_,h1,h2,h3⟩ := saturate w (by omega)
  have h : arc out w v + arc out v w = 1 := by
    rcases show v=w-1 ∨ v=w-2 ∨ v=w-3 by omega with e | e | e
    · simpa only [e] using h1
    · simpa only [e] using h2
    · simpa only [e] using h3
  unfold arc at h
  split_ifs at h <;> simp_all


end WidthThreePatch


namespace ThreeMasks

abbrev Row := ℤ → Fin 8

def arcBit (a : Row) (i : ℤ) (n : ℕ) : Bool := (a i).val.testBit n

def step (a : Row) (i d : ℤ) : Bool :=
  if 0 < d then arcBit a i (d.toNat-1)
  else !arcBit a (i+d) ((-d).toNat-1)

noncomputable def off (a : Row) (i : ℤ) : Finset ℤ :=
  (Finset.Icc (-3) 3).filter (fun d => d ≠ 0 ∧ step a i d = true)

noncomputable def second (a : Row) (i : ℤ) : Finset ℤ :=
  ((off a i).biUnion (fun d => (off a (i+d)).image (d+·))) \ off a i

def crossing (a : Row) (i : ℤ) (v : Bool) : Prop :=
  ∃ k ∈ Finset.Icc (i-2) i, ∃ d ∈ Finset.Icc (1:ℤ) 3,
    i < k+d ∧ step a k d = v

noncomputable instance (a : Row) (i : ℤ) (v : Bool) : Decidable (crossing a i v) := by
  unfold crossing
  infer_instance

end ThreeMasks

namespace ThreeMasks

def near : List ℤ := [-3,-2,-1,1,2,3]
def far : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]

def one (a : Row) (i d : ℤ) : Bool :=
  decide (d ∈ near) && step a i d

def twice (a : Row) (i h : ℤ) : Bool :=
  !(one a i h) && near.any (fun d => one a i d && one a (i+d) (h-d))

private theorem both {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by simpa using h

theorem mem_off (a : Row) (i d : ℤ) : d ∈ off a i ↔ one a i d = true := by
  simp only [off,Finset.mem_filter,Finset.mem_Icc,one,Bool.and_eq_true,decide_eq_true_eq]
  have h : d ∈ near ↔ -3 ≤ d ∧ d ≤ 3 ∧ d ≠ 0 := by
    simp [near]; omega
  tauto

theorem mem_second (a : Row) (i h : ℤ) : h ∈ second a i ↔ twice a i h = true := by
  simp only [second,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_image,mem_off,
    twice,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true]
  constructor
  · rintro ⟨⟨d,hd,e,he,rfl⟩, hn⟩
    exact ⟨by simpa using hn, d, (by simpa [one] using (both hd).1),
      hd, by simpa using he⟩
  · rintro ⟨hn,d,_,hd,he⟩
    exact ⟨⟨d,hd,h-d,he,by omega⟩, by simp [hn]⟩

def count (p : ℤ → Bool) : List ℤ → BitVec 4
  | [] => 0
  | x::xs => (BitVec.ofBool (p x)).zeroExtend 4 + count p xs

theorem count_eq (p : ℤ → Bool) (l : List ℤ) :
    count p l = BitVec.ofNat 4 (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [count,ih,h,BitVec.ofNat_add,BitVec.add_comm]

theorem count_card (a : Finset ℤ) (p : ℤ → Bool) (l : List ℤ) (hn : l.Nodup)
    (hs : (l.filter p).toFinset = a) : count p l = BitVec.ofNat 4 a.card := by
  rw [count_eq, ← hs, List.toFinset_card_of_nodup (hn.filter _)]

theorem degree_code {a : Row} {i : ℤ} (h : (off a i).card = 3) :
    count (one a i) near = 3 := by
  rw [count_card (off a i) _ _ (by decide) ?eq,h]; rfl
  case eq =>
    ext d
    simp only [List.mem_toFinset,List.mem_filter,mem_off]
    exact and_iff_right_of_imp (fun hd => of_decide_eq_true (both hd).1)

theorem second_code {a : Row} {i : ℤ} (h : (second a i).card = 3) :
    count (twice a i) far = 3 := by
  rw [count_card (second a i) _ _ (by decide) ?eq,h]; rfl
  case eq =>
    ext t
    simp only [List.mem_toFinset,List.mem_filter,mem_second]
    apply and_iff_right_of_imp
    intro ht
    obtain ⟨d,hd,he⟩ := List.any_eq_true.mp (both ht).2
    have he' : t-d ∈ near := of_decide_eq_true (both (both he).2).1
    simp [near] at hd he'
    simp [far]; omega

theorem cut_code {a : Row} {b : Bool} (h : crossing a 8 b) :
    step a 6 3 = b ∨ step a 7 2 = b ∨ step a 7 3 = b ∨
      step a 8 1 = b ∨ step a 8 2 = b ∨ step a 8 3 = b := by
  obtain ⟨k,hk,d,hd,hh,hv⟩ := h
  simp only [Finset.mem_Icc] at hk hd
  obtain ⟨hl,hu⟩ := hk
  obtain ⟨hl',hu'⟩ := hd
  interval_cases k <;> interval_cases d <;> simp_all

end ThreeMasks

namespace WidthResolution

private def wrong (v : ℕ → Bool) (x : ℤ) : Prop :=
  if x < 0 then v x.natAbs = true else v x.natAbs = false

private theorem flip {v : ℕ → Bool} {x : ℤ} (hx : x ≠ 0) (h : ¬ wrong v x) :
    wrong v (-x) := by
  by_cases hs : x < 0
  · have ht : ¬ -x < 0 := by omega
    simpa [wrong, ht, hs, show ¬ 0 < x by omega] using h
  · have ht : -x < 0 := by omega
    simpa [wrong, ht, hs, show 0 < x by omega] using h

private def Valid (v : ℕ → Bool) : List ℤ → Prop
  | [] => False
  | x::xs => wrong v x → Valid v xs

private theorem valid_iff (v : ℕ → Bool) (l : List ℤ) :
    Valid v l ↔ ¬ (∀ x ∈ l, wrong v x) := by
  induction l with
  | nil => simp [Valid]
  | cons x xs ih => simp [Valid, ih]

private def Inputs (v : ℕ → Bool) : List (List ℤ) → Prop
  | [] => True
  | c::cs => Valid v c ∧ Inputs v cs

private def check (s : List ℤ) : List (List ℤ) → Bool
  | [] => false
  | c::cs =>
    match c.filter (fun x => !(s.contains x)) with
    | [] => true
    | [u] => decide (u ≠ 0) && check (-u::s) cs
    | _ => false

private theorem check_sound (v : ℕ → Bool) (s : List ℤ) (steps : List (List ℤ))
    (ok : check s steps = true) (input : Inputs v steps) : Valid v s := by
  rw [valid_iff]
  intro hs
  induction steps generalizing s with
  | nil => simp [check] at ok
  | cons c cs ih =>
    have hc := (valid_iff v c).mp input.1
    have missing {x : ℤ} (hx : x ∈ c) (h : x ∉ s) :
        x ∈ c.filter (fun t => !(s.contains t)) := by simp [hx, h]
    simp only [check] at ok
    split at ok
    next eq =>
      apply hc
      intro x hx
      by_cases h : x ∈ s
      · exact hs _ h
      · have z := missing hx h
        rw [eq] at z
        simp at z
    next u eq =>
      have both : decide (u ≠ 0) = true ∧ check (-u::s) cs = true := by simpa using ok
      obtain ⟨hu, go⟩ := both
      have good : ¬ wrong v u := by
        intro contradiction
        apply hc
        intro x hx
        by_cases h : x ∈ s
        · exact hs _ h
        · have hmem := missing hx h
          rw [eq] at hmem
          simp only [List.mem_singleton] at hmem
          exact hmem ▸ contradiction
      apply ih _ go input.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact flip (of_decide_eq_true hu) good
      · exact hs _ h
    next => contradiction

end WidthResolution

namespace WidthResolution

private def L18 : List ℤ := [-3,-5,-7,12]

private def L20 : List ℤ := [-3,-5,10,12]

private def L21 : List ℤ := [-3,-5,11,12]

private def L23 : List ℤ := [-3,-7,10,12]

private def L24 : List ℤ := [-3,-7,11,12]

private def L25 : List ℤ := [-3,10,11,12]

private def L27 : List ℤ := [-5,-7,10,12]

private def L28 : List ℤ := [-5,-7,11,12]

private def L29 : List ℤ := [-5,10,11,12]

private def L47 : List ℤ := [-6,-8,-10,14]

private def L48 : List ℤ := [-6,-8,-10,15]

private def L49 : List ℤ := [-6,-8,13,14]

private def L50 : List ℤ := [-6,-8,13,15]

private def L51 : List ℤ := [-6,-8,14,15]

private def L52 : List ℤ := [-6,-10,13,14]

private def L53 : List ℤ := [-6,-10,13,15]

private def L54 : List ℤ := [-6,-10,14,15]

private def L55 : List ℤ := [-6,13,14,15]

private def L57 : List ℤ := [-8,-10,13,15]

private def L58 : List ℤ := [-8,-10,14,15]

private def L59 : List ℤ := [-8,13,14,15]

private def L60 : List ℤ := [-10,13,14,15]

private def L75 : List ℤ := [13,-16,-17,-18]

private def L76 : List ℤ := [-9,-11,-13,16]

private def L77 : List ℤ := [-9,-11,-13,17]

private def L79 : List ℤ := [-9,-11,16,17]

private def L80 : List ℤ := [-9,-11,16,18]

private def L81 : List ℤ := [-9,-11,17,18]

private def L82 : List ℤ := [-9,-13,16,17]

private def L83 : List ℤ := [-9,-13,16,18]

private def L84 : List ℤ := [-9,-13,17,18]

private def L85 : List ℤ := [-9,16,17,18]

private def L86 : List ℤ := [-11,-13,16,17]

private def L87 : List ℤ := [-11,-13,16,18]

private def L88 : List ℤ := [-11,-13,17,18]

private def L89 : List ℤ := [-11,16,17,18]

private def L90 : List ℤ := [-13,16,17,18]

private def L91 : List ℤ := [12,14,16,-19]

private def L92 : List ℤ := [12,14,16,-20]

private def L93 : List ℤ := [12,14,16,-21]

private def L96 : List ℤ := [12,14,-20,-21]

private def L97 : List ℤ := [12,16,-19,-20]

private def L99 : List ℤ := [12,16,-20,-21]

private def L101 : List ℤ := [14,16,-19,-20]

private def L102 : List ℤ := [14,16,-19,-21]

private def L103 : List ℤ := [14,16,-20,-21]

private def L104 : List ℤ := [14,-19,-20,-21]

private def L105 : List ℤ := [16,-19,-20,-21]

private def L106 : List ℤ := [-12,-14,-16,19]

private def L108 : List ℤ := [-12,-14,-16,21]

private def L109 : List ℤ := [-12,-14,19,20]

private def L110 : List ℤ := [-12,-14,19,21]

private def L111 : List ℤ := [-12,-14,20,21]

private def L112 : List ℤ := [-12,-16,19,20]

private def L113 : List ℤ := [-12,-16,19,21]

private def L114 : List ℤ := [-12,-16,20,21]

private def L115 : List ℤ := [-12,19,20,21]

private def L116 : List ℤ := [-14,-16,19,20]

private def L117 : List ℤ := [-14,-16,19,21]

private def L118 : List ℤ := [-14,-16,20,21]

private def L119 : List ℤ := [-14,19,20,21]

private def L120 : List ℤ := [-16,19,20,21]

private def L121 : List ℤ := [15,17,19,-22]

private def L122 : List ℤ := [15,17,19,-23]

private def L123 : List ℤ := [15,17,19,-24]

private def L124 : List ℤ := [15,17,-22,-23]

private def L125 : List ℤ := [15,17,-22,-24]

private def L126 : List ℤ := [15,17,-23,-24]

private def L127 : List ℤ := [15,19,-22,-23]

private def L128 : List ℤ := [15,19,-22,-24]

private def L129 : List ℤ := [15,19,-23,-24]

private def L130 : List ℤ := [15,-22,-23,-24]

private def L131 : List ℤ := [17,19,-22,-23]

private def L132 : List ℤ := [17,19,-22,-24]

private def L133 : List ℤ := [17,19,-23,-24]

private def L134 : List ℤ := [17,-22,-23,-24]

private def L135 : List ℤ := [19,-22,-23,-24]

private def L136 : List ℤ := [-15,-17,-19,22]

private def L137 : List ℤ := [-15,-17,-19,23]

private def L138 : List ℤ := [-15,-17,-19,24]

private def L139 : List ℤ := [-15,-17,22,23]

private def L140 : List ℤ := [-15,-17,22,24]

private def L141 : List ℤ := [-15,-17,23,24]

private def L142 : List ℤ := [-15,-19,22,23]

private def L143 : List ℤ := [-15,-19,22,24]

private def L144 : List ℤ := [-15,-19,23,24]

private def L145 : List ℤ := [-15,22,23,24]

private def L146 : List ℤ := [-17,-19,22,23]

private def L147 : List ℤ := [-17,-19,22,24]

private def L148 : List ℤ := [-17,-19,23,24]

private def L149 : List ℤ := [-17,22,23,24]

private def L150 : List ℤ := [-19,22,23,24]

private def L151 : List ℤ := [18,20,22,-25]

private def L152 : List ℤ := [18,20,22,-26]

private def L153 : List ℤ := [18,20,22,-27]

private def L161 : List ℤ := [20,22,-25,-26]

private def L162 : List ℤ := [20,22,-25,-27]

private def L163 : List ℤ := [20,22,-26,-27]

private def L166 : List ℤ := [-18,-20,-22,25]

private def L167 : List ℤ := [-18,-20,-22,26]

private def L168 : List ℤ := [-18,-20,-22,27]

private def L169 : List ℤ := [-18,-20,25,26]

private def L170 : List ℤ := [-18,-20,25,27]

private def L171 : List ℤ := [-18,-20,26,27]

private def L172 : List ℤ := [-18,-22,25,26]

private def L173 : List ℤ := [-18,-22,25,27]

private def L174 : List ℤ := [-18,-22,26,27]

private def L176 : List ℤ := [-20,-22,25,26]

private def L177 : List ℤ := [-20,-22,25,27]

private def L178 : List ℤ := [-20,-22,26,27]

private def L179 : List ℤ := [-20,25,26,27]

private def L180 : List ℤ := [-22,25,26,27]

private def L181 : List ℤ := [21,23,25,-28]

private def L188 : List ℤ := [21,25,-28,-30]

private def L196 : List ℤ := [-21,-23,-25,28]

private def L197 : List ℤ := [-21,-23,-25,29]

private def L198 : List ℤ := [-21,-23,-25,30]

private def L199 : List ℤ := [-21,-23,28,29]

private def L200 : List ℤ := [-21,-23,28,30]

private def L201 : List ℤ := [-21,-23,29,30]

private def L202 : List ℤ := [-21,-25,28,29]

private def L203 : List ℤ := [-21,-25,28,30]

private def L204 : List ℤ := [-21,-25,29,30]

private def L205 : List ℤ := [-21,28,29,30]

private def L206 : List ℤ := [-23,-25,28,29]

private def L207 : List ℤ := [-23,-25,28,30]

private def L208 : List ℤ := [-23,-25,29,30]

private def L209 : List ℤ := [-23,28,29,30]

private def L210 : List ℤ := [-25,28,29,30]

private def L226 : List ℤ := [-24,-26,-28,31]

private def L227 : List ℤ := [-24,-26,-28,32]

private def L228 : List ℤ := [-24,-26,-28,33]

private def L229 : List ℤ := [-24,-26,31,32]

private def L230 : List ℤ := [-24,-26,31,33]

private def L231 : List ℤ := [-24,-26,32,33]

private def L232 : List ℤ := [-24,-28,31,32]

private def L233 : List ℤ := [-24,-28,31,33]

private def L234 : List ℤ := [-24,-28,32,33]

private def L235 : List ℤ := [-24,31,32,33]

private def L243 : List ℤ := [34,12,3]

private def L244 : List ℤ := [-35,-34]

private def L248 : List ℤ := [36,12,5]

private def L251 : List ℤ := [37,14,6]

private def L252 : List ℤ := [-38,-36]

private def L253 : List ℤ := [-38,-37]

private def L257 : List ℤ := [39,12,7]

private def L260 : List ℤ := [40,14,8]

private def L263 : List ℤ := [41,16,9]

private def L264 : List ℤ := [-42,-39]

private def L265 : List ℤ := [-42,-40]

private def L266 : List ℤ := [-42,-41]

private def L270 : List ℤ := [43,14,10]

private def L273 : List ℤ := [44,16,11]

private def L274 : List ℤ := [-45,-43]

private def L275 : List ℤ := [-45,-44]

private def L279 : List ℤ := [46,45,-12]

private def L282 : List ℤ := [47,12,-10]

private def L285 : List ℤ := [48,16,13]

private def L288 : List ℤ := [49,-19,15]

private def L289 : List ℤ := [-50,-47]

private def L290 : List ℤ := [-50,-48]

private def L291 : List ℤ := [-50,-49]

private def L295 : List ℤ := [51,50,-14]

private def L298 : List ℤ := [52,12,-11]

private def L301 : List ℤ := [53,14,-13]

private def L304 : List ℤ := [54,-19,17]

private def L307 : List ℤ := [55,-20,18]

private def L308 : List ℤ := [-56,-52]

private def L309 : List ℤ := [-56,-53]

private def L310 : List ℤ := [-56,-54]

private def L311 : List ℤ := [-56,-55]

private def L314 : List ℤ := [-57,16]

private def L315 : List ℤ := [57,56,-16]

private def L343 : List ℤ := [65,14,-15]

private def L346 : List ℤ := [66,16,-17]

private def L349 : List ℤ := [67,-20,22]

private def L352 : List ℤ := [68,-21,23]

private def L353 : List ℤ := [-69,-65]

private def L354 : List ℤ := [-69,-66]

private def L355 : List ℤ := [-69,-67]

private def L356 : List ℤ := [-69,-68]

private def L360 : List ℤ := [70,69,19]

private def L361 : List ℤ := [-71,-16]

private def L363 : List ℤ := [71,16,-18]

private def L364 : List ℤ := [-72,19]

private def L366 : List ℤ := [72,-19,-22]

private def L368 : List ℤ := [-73,-25]

private def L369 : List ℤ := [73,-21,25]

private def L370 : List ℤ := [-74,-71]

private def L371 : List ℤ := [-74,-72]

private def L372 : List ℤ := [-74,-73]

private def L373 : List ℤ := [74,71,72,73]

private def L376 : List ℤ := [75,74,20]

private def L379 : List ℤ := [76,-19,-23]

private def L382 : List ℤ := [77,-20,-25]

private def L383 : List ℤ := [-78,-76]

private def L384 : List ℤ := [-78,-77]

private def L388 : List ℤ := [79,78,21]

private def L389 : List ℤ := [-80,19]

private def L391 : List ℤ := [80,-19,-24]

private def L392 : List ℤ := [-81,20]

private def L394 : List ℤ := [81,-20,-26]

private def L396 : List ℤ := [-82,28]

private def L397 : List ℤ := [82,-21,-28]

private def L398 : List ℤ := [-83,-80]

private def L399 : List ℤ := [-83,-81]

private def L400 : List ℤ := [-83,-82]

private def L401 : List ℤ := [83,80,81,82]

private def L404 : List ℤ := [84,-20,-27]

private def L407 : List ℤ := [85,-21,-29]

private def L408 : List ℤ := [-86,-84]

private def L409 : List ℤ := [-86,-85]

private def L413 : List ℤ := [87,-21,-30]

private def L414 : List ℤ := [-88,-87]

private def L420 : List ℤ := [35,38,42,-70]

private def L421 : List ℤ := [35,38,42,-75]

private def L458 : List ℤ := [35,38,-70,83]

private def L461 : List ℤ := [35,38,-75,-79]

private def L502 : List ℤ := [35,42,-70,-79]

private def L503 : List ℤ := [35,42,-70,83]

private def L506 : List ℤ := [35,42,-75,-79]

private def L567 : List ℤ := [35,-51,-70,83]

private def L570 : List ℤ := [35,-51,-75,-79]

private def L587 : List ℤ := [35,-57,-70,-79]

private def L588 : List ℤ := [35,-57,-70,83]

private def L589 : List ℤ := [35,-57,-70,86]

private def L591 : List ℤ := [35,-57,-75,-79]

private def L617 : List ℤ := [35,-70,-75,83]

private def L618 : List ℤ := [35,-70,-75,86]

private def L619 : List ℤ := [35,-70,-75,88]

private def L620 : List ℤ := [35,-70,-79,83]

private def L621 : List ℤ := [35,-70,-79,86]

private def L623 : List ℤ := [35,-70,83,86]

private def L624 : List ℤ := [35,-70,83,88]

private def L625 : List ℤ := [35,-70,86,88]

private def L626 : List ℤ := [35,-75,-79,83]

private def L632 : List ℤ := [35,-79,83,86]

private def L667 : List ℤ := [38,42,-70,-79]

private def L668 : List ℤ := [38,42,-70,83]

private def L671 : List ℤ := [38,42,-75,-79]

private def L707 : List ℤ := [38,-46,-75,-79]

private def L732 : List ℤ := [38,-51,-70,83]

private def L735 : List ℤ := [38,-51,-75,-79]

private def L752 : List ℤ := [38,-57,-70,-79]

private def L753 : List ℤ := [38,-57,-70,83]

private def L754 : List ℤ := [38,-57,-70,86]

private def L756 : List ℤ := [38,-57,-75,-79]

private def L759 : List ℤ := [38,-57,-75,88]

private def L782 : List ℤ := [38,-70,-75,83]

private def L783 : List ℤ := [38,-70,-75,86]

private def L784 : List ℤ := [38,-70,-75,88]

private def L786 : List ℤ := [38,-70,-79,86]

private def L788 : List ℤ := [38,-70,83,86]

private def L789 : List ℤ := [38,-70,83,88]

private def L790 : List ℤ := [38,-70,86,88]

private def L791 : List ℤ := [38,-75,-79,83]

private def L797 : List ℤ := [38,-79,83,86]

private def L823 : List ℤ := [42,-46,-70,-79]

private def L824 : List ℤ := [42,-46,-70,83]

private def L825 : List ℤ := [42,-46,-70,86]

private def L827 : List ℤ := [42,-46,-75,-79]

private def L851 : List ℤ := [42,-51,-70,-79]

private def L852 : List ℤ := [42,-51,-70,83]

private def L853 : List ℤ := [42,-51,-70,86]

private def L855 : List ℤ := [42,-51,-75,-79]

private def L872 : List ℤ := [42,-57,-70,-79]

private def L873 : List ℤ := [42,-57,-70,83]

private def L874 : List ℤ := [42,-57,-70,86]

private def L876 : List ℤ := [42,-57,-75,-79]

private def L879 : List ℤ := [42,-57,-75,88]

private def L902 : List ℤ := [42,-70,-75,83]

private def L903 : List ℤ := [42,-70,-75,86]

private def L904 : List ℤ := [42,-70,-75,88]

private def L906 : List ℤ := [42,-70,-79,86]

private def L908 : List ℤ := [42,-70,83,86]

private def L909 : List ℤ := [42,-70,83,88]

private def L910 : List ℤ := [42,-70,86,88]

private def L911 : List ℤ := [42,-75,-79,83]

private def L917 : List ℤ := [42,-79,83,86]

private def L938 : List ℤ := [-46,-51,-70,88]

private def L992 : List ℤ := [-46,-70,83,86]

private def L994 : List ℤ := [-46,-70,86,88]

private def L995 : List ℤ := [-46,-75,-79,83]

private def L1001 : List ℤ := [-46,-79,83,86]

private def L1019 : List ℤ := [-51,-57,-75,88]

private def L1048 : List ℤ := [-51,-70,83,86]

private def L1051 : List ℤ := [-51,-75,-79,83]

private def L1054 : List ℤ := [-51,-75,83,86]

private def L1055 : List ℤ := [-51,-75,83,88]

private def L1057 : List ℤ := [-51,-79,83,86]

private def L1081 : List ℤ := [-57,-70,-79,86]

private def L1083 : List ℤ := [-57,-70,83,86]

private def L1085 : List ℤ := [-57,-70,86,88]

private def L1089 : List ℤ := [-57,-75,83,86]

private def L1092 : List ℤ := [-57,-79,83,86]

private def L1095 : List ℤ := [-57,83,86,88]

private def L1119 : List ℤ := [-70,-75,83,86]

private def L1120 : List ℤ := [-70,-75,83,88]

private def L1129 : List ℤ := [-75,83,86,88]

private def L1209 : List ℤ := [-89,-15]

private def L1211 : List ℤ := [89,15,6]

private def L1212 : List ℤ := [-90,-89]

private def L1213 : List ℤ := [90,89]

private def L1214 : List ℤ := [-91,-15]

private def L1216 : List ℤ := [91,15,8]

private def L1217 : List ℤ := [-92,-17]

private def L1219 : List ℤ := [92,17,9]

private def L1220 : List ℤ := [-93,-91]

private def L1221 : List ℤ := [-93,-92]

private def L1222 : List ℤ := [93,91,92]

private def L1223 : List ℤ := [-94,-15]

private def L1225 : List ℤ := [94,15,10]

private def L1226 : List ℤ := [-95,-17]

private def L1228 : List ℤ := [95,17,11]

private def L1229 : List ℤ := [-96,-19]

private def L1230 : List ℤ := [-96,-12]

private def L1231 : List ℤ := [96,19,12]

private def L1232 : List ℤ := [-97,-94]

private def L1233 : List ℤ := [-97,-95]

private def L1234 : List ℤ := [-97,-96]

private def L1235 : List ℤ := [97,94,95,96]

private def L1236 : List ℤ := [-98,-17]

private def L1238 : List ℤ := [98,17,13]

private def L1239 : List ℤ := [-99,-19]

private def L1241 : List ℤ := [99,19,14]

private def L1242 : List ℤ := [-100,-98]

private def L1243 : List ℤ := [-100,-99]

private def L1244 : List ℤ := [100,98,99]

private def L1245 : List ℤ := [-101,-100]

private def L1247 : List ℤ := [101,100,-15]

private def L1248 : List ℤ := [-102,-15]

private def L1250 : List ℤ := [102,15,-13]

private def L1251 : List ℤ := [-103,-19]

private def L1253 : List ℤ := [103,19,16]

private def L1255 : List ℤ := [-104,-18]

private def L1256 : List ℤ := [104,-22,18]

private def L1257 : List ℤ := [-105,-102]

private def L1258 : List ℤ := [-105,-103]

private def L1259 : List ℤ := [-105,-104]

private def L1260 : List ℤ := [105,102,103,104]

private def L1261 : List ℤ := [-106,-105]

private def L1263 : List ℤ := [106,105,-17]

private def L1264 : List ℤ := [-107,-15]

private def L1265 : List ℤ := [-107,14]

private def L1266 : List ℤ := [107,15,-14]

private def L1267 : List ℤ := [-108,-17]

private def L1268 : List ℤ := [-108,16]

private def L1269 : List ℤ := [108,17,-16]

private def L1270 : List ℤ := [-109,22]

private def L1271 : List ℤ := [-109,-20]

private def L1272 : List ℤ := [109,-22,20]

private def L1273 : List ℤ := [-110,23]

private def L1274 : List ℤ := [-110,-21]

private def L1275 : List ℤ := [110,-23,21]

private def L1276 : List ℤ := [-111,-107]

private def L1277 : List ℤ := [-111,-108]

private def L1278 : List ℤ := [-111,-109]

private def L1279 : List ℤ := [-111,-110]

private def L1280 : List ℤ := [111,107,108,109,110]

private def L1281 : List ℤ := [-112,-111]

private def L1283 : List ℤ := [112,111,-19]

private def L1284 : List ℤ := [-113,-15]

private def L1287 : List ℤ := [-114,-17]

private def L1290 : List ℤ := [-115,-19]

private def L1294 : List ℤ := [-116,-22]

private def L1297 : List ℤ := [-117,-23]

private def L1300 : List ℤ := [-118,-24]

private def L1308 : List ℤ := [119,113,114,115,116,117,118]

private def L1309 : List ℤ := [-120,-17]

private def L1310 : List ℤ := [-120,18]

private def L1311 : List ℤ := [120,17,-18]

private def L1312 : List ℤ := [-121,-19]

private def L1313 : List ℤ := [-121,20]

private def L1314 : List ℤ := [121,19,-20]

private def L1315 : List ℤ := [-122,23]

private def L1317 : List ℤ := [122,-23,25]

private def L1318 : List ℤ := [-123,24]

private def L1320 : List ℤ := [123,-24,26]

private def L1321 : List ℤ := [-124,-120]

private def L1322 : List ℤ := [-124,-121]

private def L1323 : List ℤ := [-124,-122]

private def L1324 : List ℤ := [-124,-123]

private def L1325 : List ℤ := [124,120,121,122,123]

private def L1327 : List ℤ := [-125,-22]

private def L1328 : List ℤ := [125,124,22]

private def L1329 : List ℤ := [-126,-19]

private def L1330 : List ℤ := [-126,21]

private def L1331 : List ℤ := [126,19,-21]

private def L1332 : List ℤ := [-127,22]

private def L1333 : List ℤ := [-127,25]

private def L1334 : List ℤ := [127,-22,-25]

private def L1336 : List ℤ := [-128,-28]

private def L1337 : List ℤ := [128,-24,28]

private def L1338 : List ℤ := [-129,-126]

private def L1339 : List ℤ := [-129,-127]

private def L1340 : List ℤ := [-129,-128]

private def L1341 : List ℤ := [129,126,127,128]

private def L1343 : List ℤ := [-130,-23]

private def L1344 : List ℤ := [130,129,23]

private def L1345 : List ℤ := [-131,22]

private def L1346 : List ℤ := [-131,26]

private def L1347 : List ℤ := [131,-22,-26]

private def L1348 : List ℤ := [-132,23]

private def L1349 : List ℤ := [-132,28]

private def L1350 : List ℤ := [132,-23,-28]

private def L1351 : List ℤ := [-133,-131]

private def L1352 : List ℤ := [-133,-132]

private def L1353 : List ℤ := [133,131,132]

private def L1354 : List ℤ := [-134,-133]

private def L1355 : List ℤ := [-134,-24]

private def L1356 : List ℤ := [134,133,24]

private def L1357 : List ℤ := [-135,22]

private def L1358 : List ℤ := [-135,27]

private def L1359 : List ℤ := [135,-22,-27]

private def L1360 : List ℤ := [-136,23]

private def L1361 : List ℤ := [-136,29]

private def L1362 : List ℤ := [136,-23,-29]

private def L1363 : List ℤ := [-137,24]

private def L1365 : List ℤ := [137,-24,-31]

private def L1366 : List ℤ := [-138,-135]

private def L1367 : List ℤ := [-138,-136]

private def L1368 : List ℤ := [-138,-137]

private def L1369 : List ℤ := [138,135,136,137]

private def L1370 : List ℤ := [-139,23]

private def L1371 : List ℤ := [-139,30]

private def L1372 : List ℤ := [139,-23,-30]

private def L1373 : List ℤ := [-140,24]

private def L1375 : List ℤ := [140,-24,-32]

private def L1376 : List ℤ := [-141,-139]

private def L1377 : List ℤ := [-141,-140]

private def L1378 : List ℤ := [141,139,140]

private def L1379 : List ℤ := [-142,24]

private def L1381 : List ℤ := [142,-24,-33]

private def L1382 : List ℤ := [-143,-142]

private def L1383 : List ℤ := [143,142]

private def L1388 : List ℤ := [90,93,97,-125]

private def L1389 : List ℤ := [90,93,97,-130]

private def L1391 : List ℤ := [90,93,97,138]

private def L1393 : List ℤ := [90,93,97,143]

private def L1406 : List ℤ := [90,93,-106,-130]

private def L1407 : List ℤ := [90,93,-106,-134]

private def L1408 : List ℤ := [90,93,-106,138]

private def L1410 : List ℤ := [90,93,-106,143]

private def L1413 : List ℤ := [90,93,-112,-130]

private def L1414 : List ℤ := [90,93,-112,-134]

private def L1415 : List ℤ := [90,93,-112,138]

private def L1416 : List ℤ := [90,93,-112,141]

private def L1424 : List ℤ := [90,93,-125,-130]

private def L1426 : List ℤ := [90,93,-125,138]

private def L1427 : List ℤ := [90,93,-125,141]

private def L1451 : List ℤ := [90,97,-106,-130]

private def L1452 : List ℤ := [90,97,-106,-134]

private def L1453 : List ℤ := [90,97,-106,138]

private def L1455 : List ℤ := [90,97,-106,143]

private def L1459 : List ℤ := [90,97,-112,-134]

private def L1460 : List ℤ := [90,97,-112,138]

private def L1461 : List ℤ := [90,97,-112,141]

private def L1469 : List ℤ := [90,97,-125,-130]

private def L1470 : List ℤ := [90,97,-125,-134]

private def L1471 : List ℤ := [90,97,-125,138]

private def L1472 : List ℤ := [90,97,-125,141]

private def L1524 : List ℤ := [90,-106,-112,138]

private def L1534 : List ℤ := [90,-106,-125,-134]

private def L1538 : List ℤ := [90,-106,-130,-134]

private def L1539 : List ℤ := [90,-106,-130,138]

private def L1555 : List ℤ := [90,-112,-125,-134]

private def L1556 : List ℤ := [90,-112,-125,138]

private def L1557 : List ℤ := [90,-112,-125,141]

private def L1559 : List ℤ := [90,-112,-130,-134]

private def L1560 : List ℤ := [90,-112,-130,138]

private def L1563 : List ℤ := [90,-112,-134,138]

private def L1564 : List ℤ := [90,-112,-134,141]

private def L1566 : List ℤ := [90,-112,138,141]

private def L1567 : List ℤ := [90,-112,138,143]

private def L1568 : List ℤ := [90,-112,141,143]

private def L1588 : List ℤ := [90,-125,-134,138]

private def L1591 : List ℤ := [90,-125,138,141]

private def L1598 : List ℤ := [90,-130,138,143]

private def L1600 : List ℤ := [90,-134,138,141]

private def L1603 : List ℤ := [90,138,141,143]

private def L1608 : List ℤ := [93,97,-101,-130]

private def L1609 : List ℤ := [93,97,-101,-134]

private def L1610 : List ℤ := [93,97,-101,138]

private def L1616 : List ℤ := [93,97,-106,-130]

private def L1617 : List ℤ := [93,97,-106,-134]

private def L1618 : List ℤ := [93,97,-106,138]

private def L1620 : List ℤ := [93,97,-106,143]

private def L1623 : List ℤ := [93,97,-112,-130]

private def L1624 : List ℤ := [93,97,-112,-134]

private def L1625 : List ℤ := [93,97,-112,138]

private def L1634 : List ℤ := [93,97,-125,-130]

private def L1635 : List ℤ := [93,97,-125,-134]

private def L1636 : List ℤ := [93,97,-125,138]

private def L1637 : List ℤ := [93,97,-125,141]

private def L1638 : List ℤ := [93,97,-125,143]

private def L1639 : List ℤ := [93,97,-130,-134]

private def L1640 : List ℤ := [93,97,-130,138]

private def L1643 : List ℤ := [93,97,-134,138]

private def L1644 : List ℤ := [93,97,-134,141]

private def L1646 : List ℤ := [93,97,138,141]

private def L1671 : List ℤ := [93,-101,-125,-134]

private def L1672 : List ℤ := [93,-101,-125,138]

private def L1673 : List ℤ := [93,-101,-125,141]

private def L1674 : List ℤ := [93,-101,-125,143]

private def L1675 : List ℤ := [93,-101,-130,-134]

private def L1676 : List ℤ := [93,-101,-130,138]

private def L1679 : List ℤ := [93,-101,-134,138]

private def L1682 : List ℤ := [93,-101,138,141]

private def L1689 : List ℤ := [93,-106,-112,138]

private def L1703 : List ℤ := [93,-106,-130,-134]

private def L1704 : List ℤ := [93,-106,-130,138]

private def L1720 : List ℤ := [93,-112,-125,-134]

private def L1721 : List ℤ := [93,-112,-125,138]

private def L1722 : List ℤ := [93,-112,-125,141]

private def L1724 : List ℤ := [93,-112,-130,-134]

private def L1725 : List ℤ := [93,-112,-130,138]

private def L1727 : List ℤ := [93,-112,-130,143]

private def L1728 : List ℤ := [93,-112,-134,138]

private def L1729 : List ℤ := [93,-112,-134,141]

private def L1731 : List ℤ := [93,-112,138,141]

private def L1732 : List ℤ := [93,-112,138,143]

private def L1733 : List ℤ := [93,-112,141,143]

private def L1750 : List ℤ := [93,-125,-130,138]

private def L1751 : List ℤ := [93,-125,-130,141]

private def L1753 : List ℤ := [93,-125,-134,138]

private def L1756 : List ℤ := [93,-125,138,141]

private def L1757 : List ℤ := [93,-125,138,143]

private def L1758 : List ℤ := [93,-125,141,143]

private def L1763 : List ℤ := [93,-130,138,143]

private def L1764 : List ℤ := [93,-130,141,143]

private def L1765 : List ℤ := [93,-134,138,141]

private def L1773 : List ℤ := [97,-101,-106,-134]

private def L1774 : List ℤ := [97,-101,-106,138]

private def L1776 : List ℤ := [97,-101,-106,143]

private def L1791 : List ℤ := [97,-101,-125,-134]

private def L1792 : List ℤ := [97,-101,-125,138]

private def L1793 : List ℤ := [97,-101,-125,141]

private def L1794 : List ℤ := [97,-101,-125,143]

private def L1795 : List ℤ := [97,-101,-130,-134]

private def L1796 : List ℤ := [97,-101,-130,138]

private def L1799 : List ℤ := [97,-101,-134,138]

private def L1800 : List ℤ := [97,-101,-134,141]

private def L1802 : List ℤ := [97,-101,138,141]

private def L1803 : List ℤ := [97,-101,138,143]

private def L1804 : List ℤ := [97,-101,141,143]

private def L1809 : List ℤ := [97,-106,-112,138]

private def L1819 : List ℤ := [97,-106,-125,-134]

private def L1820 : List ℤ := [97,-106,-125,138]

private def L1821 : List ℤ := [97,-106,-125,141]

private def L1822 : List ℤ := [97,-106,-125,143]

private def L1823 : List ℤ := [97,-106,-130,-134]

private def L1824 : List ℤ := [97,-106,-130,138]

private def L1825 : List ℤ := [97,-106,-130,141]

private def L1826 : List ℤ := [97,-106,-130,143]

private def L1827 : List ℤ := [97,-106,-134,138]

private def L1828 : List ℤ := [97,-106,-134,141]

private def L1830 : List ℤ := [97,-106,138,141]

private def L1831 : List ℤ := [97,-106,138,143]

private def L1840 : List ℤ := [97,-112,-125,-134]

private def L1841 : List ℤ := [97,-112,-125,138]

private def L1842 : List ℤ := [97,-112,-125,141]

private def L1844 : List ℤ := [97,-112,-130,-134]

private def L1845 : List ℤ := [97,-112,-130,138]

private def L1846 : List ℤ := [97,-112,-130,141]

private def L1847 : List ℤ := [97,-112,-130,143]

private def L1848 : List ℤ := [97,-112,-134,138]

private def L1849 : List ℤ := [97,-112,-134,141]

private def L1851 : List ℤ := [97,-112,138,141]

private def L1852 : List ℤ := [97,-112,138,143]

private def L1853 : List ℤ := [97,-112,141,143]

private def L1870 : List ℤ := [97,-125,-130,138]

private def L1871 : List ℤ := [97,-125,-130,141]

private def L1872 : List ℤ := [97,-125,-130,143]

private def L1873 : List ℤ := [97,-125,-134,138]

private def L1874 : List ℤ := [97,-125,-134,141]

private def L1876 : List ℤ := [97,-125,138,141]

private def L1877 : List ℤ := [97,-125,138,143]

private def L1878 : List ℤ := [97,-125,141,143]

private def L1879 : List ℤ := [97,-130,-134,138]

private def L1882 : List ℤ := [97,-130,138,141]

private def L1883 : List ℤ := [97,-130,138,143]

private def L1884 : List ℤ := [97,-130,141,143]

private def L1885 : List ℤ := [97,-134,138,141]

private def L1888 : List ℤ := [97,138,141,143]

private def L1904 : List ℤ := [-101,-106,-125,138]

private def L1905 : List ℤ := [-101,-106,-125,141]

private def L1908 : List ℤ := [-101,-106,-130,138]

private def L1909 : List ℤ := [-101,-106,-130,141]

private def L1910 : List ℤ := [-101,-106,-130,143]

private def L1911 : List ℤ := [-101,-106,-134,138]

private def L1912 : List ℤ := [-101,-106,-134,141]

private def L1914 : List ℤ := [-101,-106,138,141]

private def L1925 : List ℤ := [-101,-112,-125,138]

private def L1926 : List ℤ := [-101,-112,-125,141]

private def L1929 : List ℤ := [-101,-112,-130,138]

private def L1930 : List ℤ := [-101,-112,-130,141]

private def L1931 : List ℤ := [-101,-112,-130,143]

private def L1932 : List ℤ := [-101,-112,-134,138]

private def L1933 : List ℤ := [-101,-112,-134,141]

private def L1935 : List ℤ := [-101,-112,138,141]

private def L1936 : List ℤ := [-101,-112,138,143]

private def L1954 : List ℤ := [-101,-125,-130,138]

private def L1955 : List ℤ := [-101,-125,-130,141]

private def L1956 : List ℤ := [-101,-125,-130,143]

private def L1958 : List ℤ := [-101,-125,-134,141]

private def L1960 : List ℤ := [-101,-125,138,141]

private def L1961 : List ℤ := [-101,-125,138,143]

private def L1962 : List ℤ := [-101,-125,141,143]

private def L1966 : List ℤ := [-101,-130,138,141]

private def L1967 : List ℤ := [-101,-130,138,143]

private def L1968 : List ℤ := [-101,-130,141,143]

private def L1969 : List ℤ := [-101,-134,138,141]

private def L1986 : List ℤ := [-106,-112,-130,141]

private def L1987 : List ℤ := [-106,-112,-130,143]

private def L1991 : List ℤ := [-106,-112,138,141]

private def L1992 : List ℤ := [-106,-112,138,143]

private def L2011 : List ℤ := [-106,-125,-130,141]

private def L2012 : List ℤ := [-106,-125,-130,143]

private def L2014 : List ℤ := [-106,-125,-134,141]

private def L2016 : List ℤ := [-106,-125,138,141]

private def L2017 : List ℤ := [-106,-125,138,143]

private def L2018 : List ℤ := [-106,-125,141,143]

private def L2022 : List ℤ := [-106,-130,138,141]

private def L2023 : List ℤ := [-106,-130,138,143]

private def L2024 : List ℤ := [-106,-130,141,143]

private def L2025 : List ℤ := [-106,-134,138,141]

private def L2028 : List ℤ := [-106,138,141,143]

private def L2047 : List ℤ := [-112,-125,-130,143]

private def L2052 : List ℤ := [-112,-125,138,143]

private def L2053 : List ℤ := [-112,-125,141,143]

private def L2058 : List ℤ := [-112,-130,138,143]

private def L2059 : List ℤ := [-112,-130,141,143]

private def L2063 : List ℤ := [-112,138,141,143]

private def L2101 : List ℤ := [-90,-93,-97,101,106,112,-119,125,130,134,-143]

private def L2177 : List ℤ := [21,23,24,25,26,27]

private def L2178 : List ℤ := [-21,-23,-24,-25,-26,-27]

private def L2180 : List ℤ := [-57,-75,-79,20,21]

private def L2181 : List ℤ := [12,34,36,39]

private def L2182 : List ℤ := [-12,37,-42,20,18,21]

private def L2183 : List ℤ := [-38,-42,-75,-79,-19,20,18,21]

private def L2184 : List ℤ := [-12,46,41,20,18,21]

private def L2185 : List ℤ := [-42,-75,-79,-19,20,18,21]

private def L2186 : List ℤ := [-12,37,46,20,18,21]

private def L2187 : List ℤ := [-19,20,18,-22,21,-23]

private def L2188 : List ℤ := [-22,21,25,-23,-134,135]

private def L2191 : List ℤ := [-19,-125,22,111,-134]

private def L2193 : List ℤ := [97,100,14,-125,-134]

private def L2194 : List ℤ := [15,105,14,19,-125,-23,-134]

private def L2195 : List ℤ := [14,-125,22,21,-23,-134]

private def L2196 : List ℤ := [-23,-134,-138,139]

private def L2197 : List ℤ := [-9,97,16,-15,27,23,-134]

private def L2198 : List ℤ := [97,16,-15,27,23,-134]

private def L2199 : List ℤ := [16,-15,-14,27,23,-134]

private def L2200 : List ℤ := [-15,-14,27,23,-134]

private def L2201 : List ℤ := [-19,124,-14,27,23,-134]

private def L2202 : List ℤ := [124,-14,27,23,-134]

private def L2203 : List ℤ := [-17,121,-14,23,-134]

private def L2204 : List ℤ := [97,-112,18,17,15,-134]

private def L2205 : List ℤ := [-112,18,-134,17,15]

private def L2206 : List ℤ := [-14,27,23,-134]

private def L2207 : List ℤ := [-111,-19,17,14,-22]

private def L2208 : List ℤ := [15,17,27,23,-134]

private def L2209 : List ℤ := [-18,17,27,23,-134]

private def L2210 : List ℤ := [-97,18,-101,19,17,23,-134]

private def L2211 : List ℤ := [17,27,23,-134]

private def L2212 : List ℤ := [97,-106,15,14,-134]

private def L2213 : List ℤ := [-106,-134,15,14]

private def L2214 : List ℤ := [-134,-138,139]

private def L2215 : List ℤ := [97,14,-130,-106,15]

private def L2216 : List ℤ := [14,-130,15,-106]

private def L2217 : List ℤ := [24,15,27,23,-17,134]

private def L2218 : List ℤ := [-24,137,140,142]

private def L2219 : List ℤ := [23,-17,24,134,135]

private def L2220 : List ℤ := [-23,132,136,139]

private def L2221 : List ℤ := [-14,26,19,22,-27,25,21,17]

private def L2222 : List ℤ := [16,-70,86,-20,18,14,17]

private def L2223 : List ℤ := [18,14,19,22,-27,21,17]

private def L2224 : List ℤ := [-42,16,14,15,17]

private def L2225 : List ℤ := [13,97,-125,14,15]

private def L2226 : List ℤ := [26,19,22,-27,15,25,21,17]

private def L2227 : List ℤ := [19,22,17,-27,15,25,21]

private def L2228 : List ℤ := [-27,15,25,21,17,23,24,135]

private def L2229 : List ℤ := [-20,42,16,14,19,22,-26,27,25,17]

private def L2230 : List ℤ := [16,14,19,22,-26,27,15,25,21,17]

private def L2231 : List ℤ := [-16,19,22,-26,27,25,21]

private def L2232 : List ℤ := [16,19,17,22,-26,27,15,25,21]

private def L2233 : List ℤ := [15,25,21,17,23,131,24,135]

private def L2234 : List ℤ := [25,21,135,17,23,131,24]

private def L2235 : List ℤ := [28,29,30,17,23,131,24,135]

private def L2236 : List ℤ := [-15,-130,20,18,21,17,23,24]

private def L2237 : List ℤ := [16,-112,-130,18,17]

private def L2238 : List ℤ := [93,14,-112,15,-130]

private def L2239 : List ℤ := [-22,27,-25,21,17,23,131,24]

private def L2240 : List ℤ := [-16,19,15,22,-25,21]

private def L2241 : List ℤ := [-20,42,14,19,15,22,-25,21]

private def L2242 : List ℤ := [14,19,15,22,-25,21,17]

private def L2243 : List ℤ := [42,-79,-70,12,-14]

private def L2244 : List ℤ := [27,-25,24,21,17,23,131]

private def L2245 : List ℤ := [21,24,135,17,23,131]

private def L2246 : List ℤ := [34,39,12,-14,-70,83]

private def L2247 : List ℤ := [39,12,-14,-70,83]

private def L2248 : List ℤ := [12,-14,83,-70]

private def L2249 : List ℤ := [42,16,-20,-14,-70,83,25,17]

private def L2250 : List ℤ := [16,-20,17,-14,-70,83,25]

private def L2251 : List ℤ := [-14,-70,19,83,25,17]

private def L2252 : List ℤ := [-8,-125,15,14,-130]

private def L2253 : List ℤ := [-125,15,-130,14]

private def L2254 : List ℤ := [15,14,-130,-70,19,74,83,17]

private def L2255 : List ℤ := [-22,25,131,135]

private def L2256 : List ℤ := [29,30,17,23,131,24,135]

private def L2257 : List ℤ := [14,-130,-70,19,15,74,22,86,17]

private def L2259 : List ℤ := [20,-14,-70,19,74,86]

private def L2260 : List ℤ := [12,39,56,-20,-70,86,-21]

private def L2261 : List ℤ := [-42,18,-20,-14,-70,19,86,-21,17]

private def L2262 : List ℤ := [25,86,17,23,131,24,135]

private def L2263 : List ℤ := [16,44,41,17]

private def L2264 : List ℤ := [19,83,86,69,17]

private def L2265 : List ℤ := [30,17,23,131,24,135]

private def L2266 : List ℤ := [-19,17,23,131,24,135]

private def L2267 : List ℤ := [20,74,-16,-70,19,88]

private def L2268 : List ℤ := [74,-16,17,23,131,24,135]

private def L2269 : List ℤ := [22,124,-25,-16,19,88,-21,17,23,24]

private def L2270 : List ℤ := [-20,-16,17,23,131,24,135]

private def L2271 : List ℤ := [86,12,-70,88]

private def L2272 : List ℤ := [-16,17,23,131,24,135]

private def L2273 : List ℤ := [12,29,20,16,-70,88,-21]

private def L2274 : List ℤ := [-42,14,17,23,131,24,135]

private def L2275 : List ℤ := [29,20,17,23,131,24,135]

private def L2276 : List ℤ := [20,17,23,131,24,135]

private def L2277 : List ℤ := [41,-12,-14,16,-70,88,17]

private def L2278 : List ℤ := [24,131,135,17,23]

private def L2279 : List ℤ := [-138,-141,142]

private def L2280 : List ℤ := [16,-130,18,17,138]

private def L2281 : List ℤ := [-21,-57,86,-25,19,17,23]

private def L2282 : List ℤ := [-20,19,26,17,-135,23,138]

private def L2283 : List ℤ := [-16,20,-15,19,23,138]

private def L2284 : List ℤ := [-101,-130,16,17,138]

private def L2285 : List ℤ := [-130,16,-15,17,138]

private def L2286 : List ℤ := [19,26,17,-135,23,138]

private def L2288 : List ℤ := [-130,-112,15,138]

private def L2289 : List ℤ := [-97,18,-112,15,17,138]

private def L2290 : List ℤ := [18,-112,138,15,17]

private def L2291 : List ℤ := [-112,15,26,17,-22,23,138]

private def L2292 : List ℤ := [26,17,24,23,138]

private def L2293 : List ℤ := [-111,15,-19,17,-22]

private def L2294 : List ℤ := [-19,17,24,23,138]

private def L2295 : List ℤ := [-16,-12,19,-26,17,-27,23]

private def L2296 : List ℤ := [-12,111,-15,19,-26,17,-27,23,138]

private def L2297 : List ℤ := [97,-15,19,-134,17,23,138]

private def L2298 : List ℤ := [17,24,23,138]

private def L2299 : List ℤ := [-129,-12,-106,19,15,-22,24]

private def L2300 : List ℤ := [-130,-106,15,138]

private def L2301 : List ℤ := [-106,24,23,138]

private def L2302 : List ℤ := [24,23,138]

private def L2303 : List ℤ := [19,103,15,-130,124,-24,138]

private def L2304 : List ℤ := [15,-17,-130,26,23,138]

private def L2305 : List ℤ := [-105,-22,19,-15,26,23,138]

private def L2306 : List ℤ := [-17,28,26,23,138]

private def L2308 : List ℤ := [-112,-15,17,-130,138]

private def L2309 : List ℤ := [-15,17,-130,124,-24,138]

private def L2310 : List ℤ := [17,-130,138,124,-24]

private def L2311 : List ℤ := [23,-141,142]

private def L2312 : List ℤ := [-24,17,-141,142]

private def L2313 : List ℤ := [-19,-15,25,21,26,24,-23]

private def L2314 : List ℤ := [20,18,-125,19,21,17,138]

private def L2315 : List ℤ := [18,-125,22,19,25,21,26,17,138]

private def L2316 : List ℤ := [-15,25,21,26,124,24,17,-23,138]

private def L2317 : List ℤ := [28,26,124,24,17,30,-23,138]

private def L2318 : List ℤ := [15,-134,124,17,-23,138]

private def L2319 : List ℤ := [-111,-22,-19,17,-23]

private def L2320 : List ℤ := [-134,-9,-112,-15,17,138]

private def L2321 : List ℤ := [-133,124,-22,24,17,30,-23,138]

private def L2322 : List ℤ := [-134,-112,138,-15,17]

private def L2323 : List ℤ := [-19,-15,24,17,30,-23,138]

private def L2324 : List ℤ := [93,-125,21,19,-15,138]

private def L2325 : List ℤ := [-97,-9,21,19,17]

private def L2326 : List ℤ := [28,19,-15,17,30,-23,138]

private def L2327 : List ℤ := [97,-9,-134,22,138,-15,17]

private def L2328 : List ℤ := [-9,-28,24,138,19,-15,17]

private def L2329 : List ℤ := [-28,24,138,19,-15,17]

private def L2330 : List ℤ := [93,141,22,138,-15,17]

private def L2331 : List ℤ := [-97,24,138,19,-15,17]

private def L2332 : List ℤ := [24,138,19,-15,17]

private def L2333 : List ℤ := [-124,-24,19,17]

private def L2334 : List ℤ := [97,-125,23,138]

private def L2335 : List ℤ := [138,19,17,-15]

private def L2336 : List ℤ := [-101,93,-125,-138]

private def L2337 : List ℤ := [-100,-97,19,17]

private def L2338 : List ℤ := [-97,-24,-125,-138,19,17]

private def L2339 : List ℤ := [-125,97,-138,-101]

private def L2340 : List ℤ := [22,125,135,19,17]

private def L2341 : List ℤ := [-22,19,17]

private def L2342 : List ℤ := [19,17,-101,-15]

private def L2343 : List ℤ := [-9,-125,-97,141,15,-19,17]

private def L2344 : List ℤ := [-125,-97,141,15,-19,17]

private def L2345 : List ℤ := [-97,141,15,22,-19,17]

private def L2346 : List ℤ := [93,-25,97,141,-23,24]

private def L2347 : List ℤ := [-124,97,141,15,-23,24,-19,17]

private def L2348 : List ℤ := [141,24,22,-19,17]

private def L2349 : List ℤ := [-125,-8,97,138,15,-19]

private def L2350 : List ℤ := [-124,30,138,15,-23,-19,17]

private def L2351 : List ℤ := [97,-125,138,15,-19]

private def L2352 : List ℤ := [24,22,-19,17]

private def L2353 : List ℤ := [-112,-10,138,-125,15]

private def L2354 : List ℤ := [138,-125,-19,15]

private def L2355 : List ℤ := [-125,15,-141,-24,-19]

private def L2356 : List ℤ := [-130,143,14,138,15]

private def L2357 : List ℤ := [-129,32,-24,109,125]

private def L2358 : List ℤ := [-23,129,139,-24,110,15,126]

private def L2359 : List ℤ := [-141,-24,-111,138,125,15,126]

private def L2360 : List ℤ := [-138,32,-24,109,125]

private def L2363 : List ℤ := [17,138,-15,108,-130]

private def L2364 : List ℤ := [143,-14,19,-17,138,-130]

private def L2365 : List ℤ := [-14,19,-17,138,-130]

private def L2366 : List ℤ := [138,-15,108,-130]

private def L2367 : List ℤ := [142,-101,27,31,-22,-24,-17,-130]

private def L2368 : List ℤ := [-101,27,-130,31,-22,-24,-17]

private def L2369 : List ℤ := [32,143,-14,-22,-17,19,-138,-130]

private def L2370 : List ℤ := [143,-14,-22,-17,19,-138,-130]

private def L2371 : List ℤ := [-17,19,-138,-15,-130]

private def L2372 : List ℤ := [19,-138,-15,-130]

private def L2373 : List ℤ := [-138,-22,142,17,-15,-130]

private def L2374 : List ℤ := [-22,142,17,-15,-130]

private def L2375 : List ℤ := [19,17,-15,-130]

private def L2376 : List ℤ := [-112,17,-15,-130]

private def L2377 : List ℤ := [-138,16,109,143,-22,-24,17,-130]

private def L2378 : List ℤ := [17,-15,-130]

private def L2379 : List ℤ := [-15,-130]

private def L2380 : List ℤ := [14,-24,19,-17,-130]

private def L2381 : List ℤ := [-16,143,-14,22,19,-130]

private def L2382 : List ℤ := [143,-138,19,-17,-130]

private def L2383 : List ℤ := [-138,19,-17,-130]

private def L2384 : List ℤ := [19,-17,-130]

private def L2385 : List ℤ := [138,-17,-130]

private def L2386 : List ℤ := [14,-17,-130]

private def L2387 : List ℤ := [-26,-17,-130]

private def L2388 : List ℤ := [-17,-130]

private def L2389 : List ℤ := [24,23]

private def L2390 : List ℤ := [-141,-130]

private def L2391 : List ℤ := [-130]

private def L2392 : List ℤ := [-19,112,138,124,26,127,15]

private def L2393 : List ℤ := [19,138,124,23,15,141]

private def L2394 : List ℤ := [23,15,142,141]

private def L2395 : List ℤ := [138,-112,15,141]

private def L2396 : List ℤ := [-112,22,33,-24,15,141]

private def L2397 : List ℤ := [-138,-21,33,-24,-23]

private def L2398 : List ℤ := [-24,15,142,141]

private def L2399 : List ℤ := [-134,138,15,141]

private def L2400 : List ℤ := [-22,25,131,112,138,-23,15]

private def L2401 : List ℤ := [-125,138,15,141]

private def L2402 : List ℤ := [22,28,138,-23,15,141]

private def L2403 : List ℤ := [138,24,-23,15,141]

private def L2404 : List ℤ := [-134,-112,15,141]

private def L2405 : List ℤ := [-133,-22,29,135,-23]

private def L2406 : List ℤ := [-22,24,-23,15,141]

private def L2407 : List ℤ := [-19,24,22]

private def L2408 : List ℤ := [-111,-134,-17,22,29,-23,15,141]

private def L2409 : List ℤ := [-21,111,-134,-17,19,22,29,-23,141]

private def L2410 : List ℤ := [133,24,-23,15,141]

private def L2411 : List ℤ := [-14,-125,21,-17,19,141]

private def L2412 : List ℤ := [97,14,-125,-17,15,141]

private def L2413 : List ℤ := [14,-125,141,-17,15]

private def L2414 : List ℤ := [24,-23,141,15]

private def L2415 : List ℤ := [15,142,141]

private def L2418 : List ℤ := [-134,21,-101,19,-17,141]

private def L2419 : List ℤ := [-12,26,21,-101,19,-22,-17,141]

private def L2420 : List ℤ := [21,-101,19,-22,-17,24,-23,141]

private def L2421 : List ℤ := [12,-21,-101,-70,19,-22,24,-23,141]

private def L2422 : List ℤ := [-138,88,-21,-70,-22,-23]

private def L2423 : List ℤ := [14,-17,24,-23,-15,141]

private def L2424 : List ℤ := [-106,138,-21,-14,19,-22,24,-23,141]

private def L2425 : List ℤ := [138,-21,-14,19,-22,-17,24,-23,141]

private def L2426 : List ℤ := [-21,-14,19,-22,-17,24,-23,141]

private def L2427 : List ℤ := [-14,19,141,-22,-17,24,-23]

private def L2428 : List ℤ := [-17,24,-23,-15,141]

private def L2429 : List ℤ := [19,24,-23,-15,141]

private def L2430 : List ℤ := [-134,24,141]

private def L2431 : List ℤ := [138,24,141]

private def L2432 : List ℤ := [-15,-23,141,24]

private def L2433 : List ℤ := [24,141]

private def L2434 : List ℤ := [-19,-125,22,111,-15,141]

private def L2435 : List ℤ := [-138,33,-23,-15,141]

private def L2436 : List ℤ := [-101,-12,22,-17,19,138,141]

private def L2437 : List ℤ := [-12,22,19,138,-15,141]

private def L2438 : List ℤ := [19,138,-23,-15,141]

private def L2439 : List ℤ := [-13,-9,17,-19,138,141]

private def L2440 : List ℤ := [22,-19,138,-15,141]

private def L2441 : List ℤ := [12,50,16,-79,74,83,-19]

private def L2442 : List ℤ := [20,-12,-79,21,13,74,83]

private def L2443 : List ℤ := [21,13,-22,-19,138,-23,141]

private def L2444 : List ℤ := [16,-21,13,74,83,-19,-23]

private def L2445 : List ℤ := [-86,-20,-21,-22,-23]

private def L2446 : List ℤ := [13,-22,-19,138,33,-23,141]

private def L2447 : List ℤ := [-21,-20,-22,-19,33,-143,-23,-15,-24]

private def L2448 : List ℤ := [-16,-12,57,21,-13]

private def L2449 : List ℤ := [-20,142,-23,-15,141]

private def L2450 : List ℤ := [21,-75,20,-13,78,83]

private def L2453 : List ℤ := [29,-21,-18,-22,33,-23,-24]

private def L2454 : List ℤ := [142,-23,-15,141]

private def L2455 : List ℤ := [138,-19,20,143,-15,141]

private def L2456 : List ℤ := [-19,-13,-21,20,-23,-15,141]

private def L2457 : List ℤ := [19,83,81,-23,-15,141]

private def L2458 : List ℤ := [83,-21,20,-23,-15,141]

private def L2459 : List ℤ := [-21,20,-23,-15,141]

private def L2460 : List ℤ := [19,21,20,143,-15,141]

private def L2461 : List ℤ := [25,125,135,-19,21,20,-23]

private def L2462 : List ℤ := [20,-23,-15,141]

private def L2463 : List ℤ := [26,135,125,-20,-24]

private def L2464 : List ℤ := [-112,-20,143,-23,141]

private def L2465 : List ℤ := [-138,125,-21,-20,-23,-24]

private def L2466 : List ℤ := [-19,-23,-15,141]

private def L2467 : List ℤ := [-23,-15,141]

private def L2468 : List ℤ := [22,-15,141]

private def L2469 : List ℤ := [-20,-15,141]

private def L2470 : List ℤ := [-138,25,-22,-28,-24]

private def L2471 : List ℤ := [-15,141]

private def L2472 : List ℤ := [-22,141]

private def L2473 : List ℤ := [138,-19,141]

private def L2474 : List ℤ := [-17,-111,-19,141]

private def L2475 : List ℤ := [17,-19,141]

private def L2476 : List ℤ := [-112,141]

private def L2477 : List ℤ := [-19,141]

private def L2478 : List ℤ := [141]

private def L2479 : List ℤ := [-139]

private def L2480 : List ℤ := [-140]

private def L2481 : List ℤ := [-106,93,90]

private def L2482 : List ℤ := [-10,14,15,-17]

private def L2483 : List ℤ := [93,90,97]

private def L2484 : List ℤ := [-106,90,97]

private def L2485 : List ℤ := [90,14,15,-17]

private def L2486 : List ℤ := [-106,93,97]

private def L2487 : List ℤ := [14,15,-17]

private def L2488 : List ℤ := [15,-17,107]

private def L2489 : List ℤ := [-106,97,-101]

private def L2490 : List ℤ := [142,12,97,-101,14,-111]

private def L2491 : List ℤ := [97,-101,14,-17,-111]

private def L2492 : List ℤ := [-138,-24,-15,-17,109]

private def L2493 : List ℤ := [143,-101,-17,-111,19]

private def L2494 : List ℤ := [14,-17,-111,19]

private def L2495 : List ℤ := [129,23]

private def L2496 : List ℤ := [-30,-23]

private def L2497 : List ℤ := [-32,-24]

private def L2577 : List ℤ := [132,136,-23]

private def L2578 : List ℤ := [142,-138]

private def L2579 : List ℤ := [142,23]

private def L2580 : List ℤ := [142,-24,17]

private def L2581 : List ℤ := [-125,-24,15,-19]

private def L2583 : List ℤ := [138,126,15,-24,125,-111]

private def L2584 : List ℤ := [-12,83,86,-14,-17,19]

private def L2585 : List ℤ := [142,-14,-17,110,19]

private def L2586 : List ℤ := [97,-17,-111,19]

private def L2587 : List ℤ := [-17,-111,19]

private def L2588 : List ℤ := [-15,-111,19]

private def L2589 : List ℤ := [15,17,19]

private def L2590 : List ℤ := [-111,19]

private def L2591 : List ℤ := [-15,17,19]

private def L2592 : List ℤ := [17,19]

private def L2593 : List ℤ := [23,-15,19]

private def L2594 : List ℤ := [-129,21,138,109,-24,19]

private def L2596 : List ℤ := [-106,-24,-15,19]

private def L2597 : List ℤ := [-24,-15,19]

private def L2598 : List ℤ := [-105,21,-15,19]

private def L2599 : List ℤ := [97,21,-15,19]

private def L2600 : List ℤ := [21,-15,19]

private def L2601 : List ℤ := [-15,19]

private def L2602 : List ℤ := [-21,19]

private def L2603 : List ℤ := [-24,19]

private def L2604 : List ℤ := [19]

private def L2612 : List ℤ := [-126]

private def L2613 : List ℤ := [-106,24,15]

private def L2614 : List ℤ := [-10,24,15]

private def L2615 : List ℤ := [24,15]

private def L2616 : List ℤ := [-6,-8,138,15]

private def L2617 : List ℤ := [-8,138,15]

private def L2618 : List ℤ := [138,125,15,-24]

private def L2619 : List ℤ := [15]

private def L2628 : List ℤ := [-138,-24]

private def L2629 : List ℤ := [23,-24]

private def L2630 : List ℤ := [-112,-129,-24]

private def L2631 : List ℤ := [-129,-24]

private def L2632 : List ℤ := [-21,-24]

private def L2633 : List ℤ := [-28,-24]

private def L2634 : List ℤ := [20,74,-24]

private def L2635 : List ℤ := [-17,-24]

private def L2636 : List ℤ := [-24]

private def L2642 : List ℤ := [-142]

private def L2643 : List ℤ := [23]

private def L2644 : List ℤ := [-17]

private def L2647 : List ℤ := [-138]

private def L2650 : List ℤ := [-30]

private def L2656 : List ℤ := []

private def C18 (v : ℕ → Bool) := v 3 = true → v 5 = true → v 7 = true → v 12 = false → False

private def C20 (v : ℕ → Bool) := v 3 = true → v 5 = true → v 10 = false → v 12 = false → False

private def C21 (v : ℕ → Bool) := v 3 = true → v 5 = true → v 11 = false → v 12 = false → False

private def C23 (v : ℕ → Bool) := v 3 = true → v 7 = true → v 10 = false → v 12 = false → False

private def C24 (v : ℕ → Bool) := v 3 = true → v 7 = true → v 11 = false → v 12 = false → False

private def C25 (v : ℕ → Bool) := v 3 = true → v 10 = false → v 11 = false → v 12 = false → False

private def C27 (v : ℕ → Bool) := v 5 = true → v 7 = true → v 10 = false → v 12 = false → False

private def C28 (v : ℕ → Bool) := v 5 = true → v 7 = true → v 11 = false → v 12 = false → False

private def C29 (v : ℕ → Bool) := v 5 = true → v 10 = false → v 11 = false → v 12 = false → False

private def C47 (v : ℕ → Bool) := v 6 = true → v 8 = true → v 10 = true → v 14 = false → False

private def C48 (v : ℕ → Bool) := v 6 = true → v 8 = true → v 10 = true → v 15 = false → False

private def C49 (v : ℕ → Bool) := v 6 = true → v 8 = true → v 13 = false → v 14 = false → False

private def C50 (v : ℕ → Bool) := v 6 = true → v 8 = true → v 13 = false → v 15 = false → False

private def C51 (v : ℕ → Bool) := v 6 = true → v 8 = true → v 14 = false → v 15 = false → False

private def C52 (v : ℕ → Bool) := v 6 = true → v 10 = true → v 13 = false → v 14 = false → False

private def C53 (v : ℕ → Bool) := v 6 = true → v 10 = true → v 13 = false → v 15 = false → False

private def C54 (v : ℕ → Bool) := v 6 = true → v 10 = true → v 14 = false → v 15 = false → False

private def C55 (v : ℕ → Bool) := v 6 = true → v 13 = false → v 14 = false → v 15 = false → False

private def C57 (v : ℕ → Bool) := v 8 = true → v 10 = true → v 13 = false → v 15 = false → False

private def C58 (v : ℕ → Bool) := v 8 = true → v 10 = true → v 14 = false → v 15 = false → False

private def C59 (v : ℕ → Bool) := v 8 = true → v 13 = false → v 14 = false → v 15 = false → False

private def C60 (v : ℕ → Bool) := v 10 = true → v 13 = false → v 14 = false → v 15 = false → False

private def C75 (v : ℕ → Bool) := v 13 = false → v 16 = true → v 17 = true → v 18 = true → False

private def C76 (v : ℕ → Bool) := v 9 = true → v 11 = true → v 13 = true → v 16 = false → False

private def C77 (v : ℕ → Bool) := v 9 = true → v 11 = true → v 13 = true → v 17 = false → False

private def C79 (v : ℕ → Bool) := v 9 = true → v 11 = true → v 16 = false → v 17 = false → False

private def C80 (v : ℕ → Bool) := v 9 = true → v 11 = true → v 16 = false → v 18 = false → False

private def C81 (v : ℕ → Bool) := v 9 = true → v 11 = true → v 17 = false → v 18 = false → False

private def C82 (v : ℕ → Bool) := v 9 = true → v 13 = true → v 16 = false → v 17 = false → False

private def C83 (v : ℕ → Bool) := v 9 = true → v 13 = true → v 16 = false → v 18 = false → False

private def C84 (v : ℕ → Bool) := v 9 = true → v 13 = true → v 17 = false → v 18 = false → False

private def C85 (v : ℕ → Bool) := v 9 = true → v 16 = false → v 17 = false → v 18 = false → False

private def C86 (v : ℕ → Bool) := v 11 = true → v 13 = true → v 16 = false → v 17 = false → False

private def C87 (v : ℕ → Bool) := v 11 = true → v 13 = true → v 16 = false → v 18 = false → False

private def C88 (v : ℕ → Bool) := v 11 = true → v 13 = true → v 17 = false → v 18 = false → False

private def C89 (v : ℕ → Bool) := v 11 = true → v 16 = false → v 17 = false → v 18 = false → False

private def C90 (v : ℕ → Bool) := v 13 = true → v 16 = false → v 17 = false → v 18 = false → False

private def C91 (v : ℕ → Bool) := v 12 = false → v 14 = false → v 16 = false → v 19 = true → False

private def C92 (v : ℕ → Bool) := v 12 = false → v 14 = false → v 16 = false → v 20 = true → False

private def C93 (v : ℕ → Bool) := v 12 = false → v 14 = false → v 16 = false → v 21 = true → False

private def C96 (v : ℕ → Bool) := v 12 = false → v 14 = false → v 20 = true → v 21 = true → False

private def C97 (v : ℕ → Bool) := v 12 = false → v 16 = false → v 19 = true → v 20 = true → False

private def C99 (v : ℕ → Bool) := v 12 = false → v 16 = false → v 20 = true → v 21 = true → False

private def C101 (v : ℕ → Bool) := v 14 = false → v 16 = false → v 19 = true → v 20 = true → False

private def C102 (v : ℕ → Bool) := v 14 = false → v 16 = false → v 19 = true → v 21 = true → False

private def C103 (v : ℕ → Bool) := v 14 = false → v 16 = false → v 20 = true → v 21 = true → False

private def C104 (v : ℕ → Bool) := v 14 = false → v 19 = true → v 20 = true → v 21 = true → False

private def C105 (v : ℕ → Bool) := v 16 = false → v 19 = true → v 20 = true → v 21 = true → False

private def C106 (v : ℕ → Bool) := v 12 = true → v 14 = true → v 16 = true → v 19 = false → False

private def C108 (v : ℕ → Bool) := v 12 = true → v 14 = true → v 16 = true → v 21 = false → False

private def C109 (v : ℕ → Bool) := v 12 = true → v 14 = true → v 19 = false → v 20 = false → False

private def C110 (v : ℕ → Bool) := v 12 = true → v 14 = true → v 19 = false → v 21 = false → False

private def C111 (v : ℕ → Bool) := v 12 = true → v 14 = true → v 20 = false → v 21 = false → False

private def C112 (v : ℕ → Bool) := v 12 = true → v 16 = true → v 19 = false → v 20 = false → False

private def C113 (v : ℕ → Bool) := v 12 = true → v 16 = true → v 19 = false → v 21 = false → False

private def C114 (v : ℕ → Bool) := v 12 = true → v 16 = true → v 20 = false → v 21 = false → False

private def C115 (v : ℕ → Bool) := v 12 = true → v 19 = false → v 20 = false → v 21 = false → False

private def C116 (v : ℕ → Bool) := v 14 = true → v 16 = true → v 19 = false → v 20 = false → False

private def C117 (v : ℕ → Bool) := v 14 = true → v 16 = true → v 19 = false → v 21 = false → False

private def C118 (v : ℕ → Bool) := v 14 = true → v 16 = true → v 20 = false → v 21 = false → False

private def C119 (v : ℕ → Bool) := v 14 = true → v 19 = false → v 20 = false → v 21 = false → False

private def C120 (v : ℕ → Bool) := v 16 = true → v 19 = false → v 20 = false → v 21 = false → False

private def C121 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 19 = false → v 22 = true → False

private def C122 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 19 = false → v 23 = true → False

private def C123 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 19 = false → v 24 = true → False

private def C124 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 22 = true → v 23 = true → False

private def C125 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 22 = true → v 24 = true → False

private def C126 (v : ℕ → Bool) := v 15 = false → v 17 = false → v 23 = true → v 24 = true → False

private def C127 (v : ℕ → Bool) := v 15 = false → v 19 = false → v 22 = true → v 23 = true → False

private def C128 (v : ℕ → Bool) := v 15 = false → v 19 = false → v 22 = true → v 24 = true → False

private def C129 (v : ℕ → Bool) := v 15 = false → v 19 = false → v 23 = true → v 24 = true → False

private def C130 (v : ℕ → Bool) := v 15 = false → v 22 = true → v 23 = true → v 24 = true → False

private def C131 (v : ℕ → Bool) := v 17 = false → v 19 = false → v 22 = true → v 23 = true → False

private def C132 (v : ℕ → Bool) := v 17 = false → v 19 = false → v 22 = true → v 24 = true → False

private def C133 (v : ℕ → Bool) := v 17 = false → v 19 = false → v 23 = true → v 24 = true → False

private def C134 (v : ℕ → Bool) := v 17 = false → v 22 = true → v 23 = true → v 24 = true → False

private def C135 (v : ℕ → Bool) := v 19 = false → v 22 = true → v 23 = true → v 24 = true → False

private def C136 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 19 = true → v 22 = false → False

private def C137 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 19 = true → v 23 = false → False

private def C138 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 19 = true → v 24 = false → False

private def C139 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 22 = false → v 23 = false → False

private def C140 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 22 = false → v 24 = false → False

private def C141 (v : ℕ → Bool) := v 15 = true → v 17 = true → v 23 = false → v 24 = false → False

private def C142 (v : ℕ → Bool) := v 15 = true → v 19 = true → v 22 = false → v 23 = false → False

private def C143 (v : ℕ → Bool) := v 15 = true → v 19 = true → v 22 = false → v 24 = false → False

private def C144 (v : ℕ → Bool) := v 15 = true → v 19 = true → v 23 = false → v 24 = false → False

private def C145 (v : ℕ → Bool) := v 15 = true → v 22 = false → v 23 = false → v 24 = false → False

private def C146 (v : ℕ → Bool) := v 17 = true → v 19 = true → v 22 = false → v 23 = false → False

private def C147 (v : ℕ → Bool) := v 17 = true → v 19 = true → v 22 = false → v 24 = false → False

private def C148 (v : ℕ → Bool) := v 17 = true → v 19 = true → v 23 = false → v 24 = false → False

private def C149 (v : ℕ → Bool) := v 17 = true → v 22 = false → v 23 = false → v 24 = false → False

private def C150 (v : ℕ → Bool) := v 19 = true → v 22 = false → v 23 = false → v 24 = false → False

private def C151 (v : ℕ → Bool) := v 18 = false → v 20 = false → v 22 = false → v 25 = true → False

private def C152 (v : ℕ → Bool) := v 18 = false → v 20 = false → v 22 = false → v 26 = true → False

private def C153 (v : ℕ → Bool) := v 18 = false → v 20 = false → v 22 = false → v 27 = true → False

private def C161 (v : ℕ → Bool) := v 20 = false → v 22 = false → v 25 = true → v 26 = true → False

private def C162 (v : ℕ → Bool) := v 20 = false → v 22 = false → v 25 = true → v 27 = true → False

private def C163 (v : ℕ → Bool) := v 20 = false → v 22 = false → v 26 = true → v 27 = true → False

private def C166 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 22 = true → v 25 = false → False

private def C167 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 22 = true → v 26 = false → False

private def C168 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 22 = true → v 27 = false → False

private def C169 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 25 = false → v 26 = false → False

private def C170 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 25 = false → v 27 = false → False

private def C171 (v : ℕ → Bool) := v 18 = true → v 20 = true → v 26 = false → v 27 = false → False

private def C172 (v : ℕ → Bool) := v 18 = true → v 22 = true → v 25 = false → v 26 = false → False

private def C173 (v : ℕ → Bool) := v 18 = true → v 22 = true → v 25 = false → v 27 = false → False

private def C174 (v : ℕ → Bool) := v 18 = true → v 22 = true → v 26 = false → v 27 = false → False

private def C176 (v : ℕ → Bool) := v 20 = true → v 22 = true → v 25 = false → v 26 = false → False

private def C177 (v : ℕ → Bool) := v 20 = true → v 22 = true → v 25 = false → v 27 = false → False

private def C178 (v : ℕ → Bool) := v 20 = true → v 22 = true → v 26 = false → v 27 = false → False

private def C179 (v : ℕ → Bool) := v 20 = true → v 25 = false → v 26 = false → v 27 = false → False

private def C180 (v : ℕ → Bool) := v 22 = true → v 25 = false → v 26 = false → v 27 = false → False

private def C181 (v : ℕ → Bool) := v 21 = false → v 23 = false → v 25 = false → v 28 = true → False

private def C188 (v : ℕ → Bool) := v 21 = false → v 25 = false → v 28 = true → v 30 = true → False

private def C196 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 25 = true → v 28 = false → False

private def C197 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 25 = true → v 29 = false → False

private def C198 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 25 = true → v 30 = false → False

private def C199 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 28 = false → v 29 = false → False

private def C200 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 28 = false → v 30 = false → False

private def C201 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 29 = false → v 30 = false → False

private def C202 (v : ℕ → Bool) := v 21 = true → v 25 = true → v 28 = false → v 29 = false → False

private def C203 (v : ℕ → Bool) := v 21 = true → v 25 = true → v 28 = false → v 30 = false → False

private def C204 (v : ℕ → Bool) := v 21 = true → v 25 = true → v 29 = false → v 30 = false → False

private def C205 (v : ℕ → Bool) := v 21 = true → v 28 = false → v 29 = false → v 30 = false → False

private def C206 (v : ℕ → Bool) := v 23 = true → v 25 = true → v 28 = false → v 29 = false → False

private def C207 (v : ℕ → Bool) := v 23 = true → v 25 = true → v 28 = false → v 30 = false → False

private def C208 (v : ℕ → Bool) := v 23 = true → v 25 = true → v 29 = false → v 30 = false → False

private def C209 (v : ℕ → Bool) := v 23 = true → v 28 = false → v 29 = false → v 30 = false → False

private def C210 (v : ℕ → Bool) := v 25 = true → v 28 = false → v 29 = false → v 30 = false → False

private def C226 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 28 = true → v 31 = false → False

private def C227 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 28 = true → v 32 = false → False

private def C228 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 28 = true → v 33 = false → False

private def C229 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 31 = false → v 32 = false → False

private def C230 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 31 = false → v 33 = false → False

private def C231 (v : ℕ → Bool) := v 24 = true → v 26 = true → v 32 = false → v 33 = false → False

private def C232 (v : ℕ → Bool) := v 24 = true → v 28 = true → v 31 = false → v 32 = false → False

private def C233 (v : ℕ → Bool) := v 24 = true → v 28 = true → v 31 = false → v 33 = false → False

private def C234 (v : ℕ → Bool) := v 24 = true → v 28 = true → v 32 = false → v 33 = false → False

private def C235 (v : ℕ → Bool) := v 24 = true → v 31 = false → v 32 = false → v 33 = false → False

private def C243 (v : ℕ → Bool) := v 34 = false → v 12 = false → v 3 = false → False

private def C244 (v : ℕ → Bool) := v 35 = true → v 34 = true → False

private def C248 (v : ℕ → Bool) := v 36 = false → v 12 = false → v 5 = false → False

private def C251 (v : ℕ → Bool) := v 37 = false → v 14 = false → v 6 = false → False

private def C252 (v : ℕ → Bool) := v 38 = true → v 36 = true → False

private def C253 (v : ℕ → Bool) := v 38 = true → v 37 = true → False

private def C257 (v : ℕ → Bool) := v 39 = false → v 12 = false → v 7 = false → False

private def C260 (v : ℕ → Bool) := v 40 = false → v 14 = false → v 8 = false → False

private def C263 (v : ℕ → Bool) := v 41 = false → v 16 = false → v 9 = false → False

private def C264 (v : ℕ → Bool) := v 42 = true → v 39 = true → False

private def C265 (v : ℕ → Bool) := v 42 = true → v 40 = true → False

private def C266 (v : ℕ → Bool) := v 42 = true → v 41 = true → False

private def C270 (v : ℕ → Bool) := v 43 = false → v 14 = false → v 10 = false → False

private def C273 (v : ℕ → Bool) := v 44 = false → v 16 = false → v 11 = false → False

private def C274 (v : ℕ → Bool) := v 45 = true → v 43 = true → False

private def C275 (v : ℕ → Bool) := v 45 = true → v 44 = true → False

private def C279 (v : ℕ → Bool) := v 46 = false → v 45 = false → v 12 = true → False

private def C282 (v : ℕ → Bool) := v 47 = false → v 12 = false → v 10 = true → False

private def C285 (v : ℕ → Bool) := v 48 = false → v 16 = false → v 13 = false → False

private def C288 (v : ℕ → Bool) := v 49 = false → v 19 = true → v 15 = false → False

private def C289 (v : ℕ → Bool) := v 50 = true → v 47 = true → False

private def C290 (v : ℕ → Bool) := v 50 = true → v 48 = true → False

private def C291 (v : ℕ → Bool) := v 50 = true → v 49 = true → False

private def C295 (v : ℕ → Bool) := v 51 = false → v 50 = false → v 14 = true → False

private def C298 (v : ℕ → Bool) := v 52 = false → v 12 = false → v 11 = true → False

private def C301 (v : ℕ → Bool) := v 53 = false → v 14 = false → v 13 = true → False

private def C304 (v : ℕ → Bool) := v 54 = false → v 19 = true → v 17 = false → False

private def C307 (v : ℕ → Bool) := v 55 = false → v 20 = true → v 18 = false → False

private def C308 (v : ℕ → Bool) := v 56 = true → v 52 = true → False

private def C309 (v : ℕ → Bool) := v 56 = true → v 53 = true → False

private def C310 (v : ℕ → Bool) := v 56 = true → v 54 = true → False

private def C311 (v : ℕ → Bool) := v 56 = true → v 55 = true → False

private def C314 (v : ℕ → Bool) := v 57 = true → v 16 = false → False

private def C315 (v : ℕ → Bool) := v 57 = false → v 56 = false → v 16 = true → False

private def C343 (v : ℕ → Bool) := v 65 = false → v 14 = false → v 15 = true → False

private def C346 (v : ℕ → Bool) := v 66 = false → v 16 = false → v 17 = true → False

private def C349 (v : ℕ → Bool) := v 67 = false → v 20 = true → v 22 = false → False

private def C352 (v : ℕ → Bool) := v 68 = false → v 21 = true → v 23 = false → False

private def C353 (v : ℕ → Bool) := v 69 = true → v 65 = true → False

private def C354 (v : ℕ → Bool) := v 69 = true → v 66 = true → False

private def C355 (v : ℕ → Bool) := v 69 = true → v 67 = true → False

private def C356 (v : ℕ → Bool) := v 69 = true → v 68 = true → False

private def C360 (v : ℕ → Bool) := v 70 = false → v 69 = false → v 19 = false → False

private def C361 (v : ℕ → Bool) := v 71 = true → v 16 = true → False

private def C363 (v : ℕ → Bool) := v 71 = false → v 16 = false → v 18 = true → False

private def C364 (v : ℕ → Bool) := v 72 = true → v 19 = false → False

private def C366 (v : ℕ → Bool) := v 72 = false → v 19 = true → v 22 = true → False

private def C368 (v : ℕ → Bool) := v 73 = true → v 25 = true → False

private def C369 (v : ℕ → Bool) := v 73 = false → v 21 = true → v 25 = false → False

private def C370 (v : ℕ → Bool) := v 74 = true → v 71 = true → False

private def C371 (v : ℕ → Bool) := v 74 = true → v 72 = true → False

private def C372 (v : ℕ → Bool) := v 74 = true → v 73 = true → False

private def C373 (v : ℕ → Bool) := v 74 = false → v 71 = false → v 72 = false → v 73 = false → False

private def C376 (v : ℕ → Bool) := v 75 = false → v 74 = false → v 20 = false → False

private def C379 (v : ℕ → Bool) := v 76 = false → v 19 = true → v 23 = true → False

private def C382 (v : ℕ → Bool) := v 77 = false → v 20 = true → v 25 = true → False

private def C383 (v : ℕ → Bool) := v 78 = true → v 76 = true → False

private def C384 (v : ℕ → Bool) := v 78 = true → v 77 = true → False

private def C388 (v : ℕ → Bool) := v 79 = false → v 78 = false → v 21 = false → False

private def C389 (v : ℕ → Bool) := v 80 = true → v 19 = false → False

private def C391 (v : ℕ → Bool) := v 80 = false → v 19 = true → v 24 = true → False

private def C392 (v : ℕ → Bool) := v 81 = true → v 20 = false → False

private def C394 (v : ℕ → Bool) := v 81 = false → v 20 = true → v 26 = true → False

private def C396 (v : ℕ → Bool) := v 82 = true → v 28 = false → False

private def C397 (v : ℕ → Bool) := v 82 = false → v 21 = true → v 28 = true → False

private def C398 (v : ℕ → Bool) := v 83 = true → v 80 = true → False

private def C399 (v : ℕ → Bool) := v 83 = true → v 81 = true → False

private def C400 (v : ℕ → Bool) := v 83 = true → v 82 = true → False

private def C401 (v : ℕ → Bool) := v 83 = false → v 80 = false → v 81 = false → v 82 = false → False

private def C404 (v : ℕ → Bool) := v 84 = false → v 20 = true → v 27 = true → False

private def C407 (v : ℕ → Bool) := v 85 = false → v 21 = true → v 29 = true → False

private def C408 (v : ℕ → Bool) := v 86 = true → v 84 = true → False

private def C409 (v : ℕ → Bool) := v 86 = true → v 85 = true → False

private def C413 (v : ℕ → Bool) := v 87 = false → v 21 = true → v 30 = true → False

private def C414 (v : ℕ → Bool) := v 88 = true → v 87 = true → False

private def C420 (v : ℕ → Bool) := v 35 = false → v 38 = false → v 42 = false → v 70 = true → False

private def C421 (v : ℕ → Bool) := v 35 = false → v 38 = false → v 42 = false → v 75 = true → False

private def C458 (v : ℕ → Bool) := v 35 = false → v 38 = false → v 70 = true → v 83 = false → False

private def C461 (v : ℕ → Bool) := v 35 = false → v 38 = false → v 75 = true → v 79 = true → False

private def C502 (v : ℕ → Bool) := v 35 = false → v 42 = false → v 70 = true → v 79 = true → False

private def C503 (v : ℕ → Bool) := v 35 = false → v 42 = false → v 70 = true → v 83 = false → False

private def C506 (v : ℕ → Bool) := v 35 = false → v 42 = false → v 75 = true → v 79 = true → False

private def C567 (v : ℕ → Bool) := v 35 = false → v 51 = true → v 70 = true → v 83 = false → False

private def C570 (v : ℕ → Bool) := v 35 = false → v 51 = true → v 75 = true → v 79 = true → False

private def C587 (v : ℕ → Bool) := v 35 = false → v 57 = true → v 70 = true → v 79 = true → False

private def C588 (v : ℕ → Bool) := v 35 = false → v 57 = true → v 70 = true → v 83 = false → False

private def C589 (v : ℕ → Bool) := v 35 = false → v 57 = true → v 70 = true → v 86 = false → False

private def C591 (v : ℕ → Bool) := v 35 = false → v 57 = true → v 75 = true → v 79 = true → False

private def C617 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 75 = true → v 83 = false → False

private def C618 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 75 = true → v 86 = false → False

private def C619 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 75 = true → v 88 = false → False

private def C620 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 79 = true → v 83 = false → False

private def C621 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 79 = true → v 86 = false → False

private def C623 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 83 = false → v 86 = false → False

private def C624 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 83 = false → v 88 = false → False

private def C625 (v : ℕ → Bool) := v 35 = false → v 70 = true → v 86 = false → v 88 = false → False

private def C626 (v : ℕ → Bool) := v 35 = false → v 75 = true → v 79 = true → v 83 = false → False

private def C632 (v : ℕ → Bool) := v 35 = false → v 79 = true → v 83 = false → v 86 = false → False

private def C667 (v : ℕ → Bool) := v 38 = false → v 42 = false → v 70 = true → v 79 = true → False

private def C668 (v : ℕ → Bool) := v 38 = false → v 42 = false → v 70 = true → v 83 = false → False

private def C671 (v : ℕ → Bool) := v 38 = false → v 42 = false → v 75 = true → v 79 = true → False

private def C707 (v : ℕ → Bool) := v 38 = false → v 46 = true → v 75 = true → v 79 = true → False

private def C732 (v : ℕ → Bool) := v 38 = false → v 51 = true → v 70 = true → v 83 = false → False

private def C735 (v : ℕ → Bool) := v 38 = false → v 51 = true → v 75 = true → v 79 = true → False

private def C752 (v : ℕ → Bool) := v 38 = false → v 57 = true → v 70 = true → v 79 = true → False

private def C753 (v : ℕ → Bool) := v 38 = false → v 57 = true → v 70 = true → v 83 = false → False

private def C754 (v : ℕ → Bool) := v 38 = false → v 57 = true → v 70 = true → v 86 = false → False

private def C756 (v : ℕ → Bool) := v 38 = false → v 57 = true → v 75 = true → v 79 = true → False

private def C759 (v : ℕ → Bool) := v 38 = false → v 57 = true → v 75 = true → v 88 = false → False

private def C782 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 75 = true → v 83 = false → False

private def C783 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 75 = true → v 86 = false → False

private def C784 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 75 = true → v 88 = false → False

private def C786 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 79 = true → v 86 = false → False

private def C788 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 83 = false → v 86 = false → False

private def C789 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 83 = false → v 88 = false → False

private def C790 (v : ℕ → Bool) := v 38 = false → v 70 = true → v 86 = false → v 88 = false → False

private def C791 (v : ℕ → Bool) := v 38 = false → v 75 = true → v 79 = true → v 83 = false → False

private def C797 (v : ℕ → Bool) := v 38 = false → v 79 = true → v 83 = false → v 86 = false → False

private def C823 (v : ℕ → Bool) := v 42 = false → v 46 = true → v 70 = true → v 79 = true → False

private def C824 (v : ℕ → Bool) := v 42 = false → v 46 = true → v 70 = true → v 83 = false → False

private def C825 (v : ℕ → Bool) := v 42 = false → v 46 = true → v 70 = true → v 86 = false → False

private def C827 (v : ℕ → Bool) := v 42 = false → v 46 = true → v 75 = true → v 79 = true → False

private def C851 (v : ℕ → Bool) := v 42 = false → v 51 = true → v 70 = true → v 79 = true → False

private def C852 (v : ℕ → Bool) := v 42 = false → v 51 = true → v 70 = true → v 83 = false → False

private def C853 (v : ℕ → Bool) := v 42 = false → v 51 = true → v 70 = true → v 86 = false → False

private def C855 (v : ℕ → Bool) := v 42 = false → v 51 = true → v 75 = true → v 79 = true → False

private def C872 (v : ℕ → Bool) := v 42 = false → v 57 = true → v 70 = true → v 79 = true → False

private def C873 (v : ℕ → Bool) := v 42 = false → v 57 = true → v 70 = true → v 83 = false → False

private def C874 (v : ℕ → Bool) := v 42 = false → v 57 = true → v 70 = true → v 86 = false → False

private def C876 (v : ℕ → Bool) := v 42 = false → v 57 = true → v 75 = true → v 79 = true → False

private def C879 (v : ℕ → Bool) := v 42 = false → v 57 = true → v 75 = true → v 88 = false → False

private def C902 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 75 = true → v 83 = false → False

private def C903 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 75 = true → v 86 = false → False

private def C904 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 75 = true → v 88 = false → False

private def C906 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 79 = true → v 86 = false → False

private def C908 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 83 = false → v 86 = false → False

private def C909 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 83 = false → v 88 = false → False

private def C910 (v : ℕ → Bool) := v 42 = false → v 70 = true → v 86 = false → v 88 = false → False

private def C911 (v : ℕ → Bool) := v 42 = false → v 75 = true → v 79 = true → v 83 = false → False

private def C917 (v : ℕ → Bool) := v 42 = false → v 79 = true → v 83 = false → v 86 = false → False

private def C938 (v : ℕ → Bool) := v 46 = true → v 51 = true → v 70 = true → v 88 = false → False

private def C992 (v : ℕ → Bool) := v 46 = true → v 70 = true → v 83 = false → v 86 = false → False

private def C994 (v : ℕ → Bool) := v 46 = true → v 70 = true → v 86 = false → v 88 = false → False

private def C995 (v : ℕ → Bool) := v 46 = true → v 75 = true → v 79 = true → v 83 = false → False

private def C1001 (v : ℕ → Bool) := v 46 = true → v 79 = true → v 83 = false → v 86 = false → False

private def C1019 (v : ℕ → Bool) := v 51 = true → v 57 = true → v 75 = true → v 88 = false → False

private def C1048 (v : ℕ → Bool) := v 51 = true → v 70 = true → v 83 = false → v 86 = false → False

private def C1051 (v : ℕ → Bool) := v 51 = true → v 75 = true → v 79 = true → v 83 = false → False

private def C1054 (v : ℕ → Bool) := v 51 = true → v 75 = true → v 83 = false → v 86 = false → False

private def C1055 (v : ℕ → Bool) := v 51 = true → v 75 = true → v 83 = false → v 88 = false → False

private def C1057 (v : ℕ → Bool) := v 51 = true → v 79 = true → v 83 = false → v 86 = false → False

private def C1081 (v : ℕ → Bool) := v 57 = true → v 70 = true → v 79 = true → v 86 = false → False

private def C1083 (v : ℕ → Bool) := v 57 = true → v 70 = true → v 83 = false → v 86 = false → False

private def C1085 (v : ℕ → Bool) := v 57 = true → v 70 = true → v 86 = false → v 88 = false → False

private def C1089 (v : ℕ → Bool) := v 57 = true → v 75 = true → v 83 = false → v 86 = false → False

private def C1092 (v : ℕ → Bool) := v 57 = true → v 79 = true → v 83 = false → v 86 = false → False

private def C1095 (v : ℕ → Bool) := v 57 = true → v 83 = false → v 86 = false → v 88 = false → False

private def C1119 (v : ℕ → Bool) := v 70 = true → v 75 = true → v 83 = false → v 86 = false → False

private def C1120 (v : ℕ → Bool) := v 70 = true → v 75 = true → v 83 = false → v 88 = false → False

private def C1129 (v : ℕ → Bool) := v 75 = true → v 83 = false → v 86 = false → v 88 = false → False

private def C1209 (v : ℕ → Bool) := v 89 = true → v 15 = true → False

private def C1211 (v : ℕ → Bool) := v 89 = false → v 15 = false → v 6 = false → False

private def C1212 (v : ℕ → Bool) := v 90 = true → v 89 = true → False

private def C1213 (v : ℕ → Bool) := v 90 = false → v 89 = false → False

private def C1214 (v : ℕ → Bool) := v 91 = true → v 15 = true → False

private def C1216 (v : ℕ → Bool) := v 91 = false → v 15 = false → v 8 = false → False

private def C1217 (v : ℕ → Bool) := v 92 = true → v 17 = true → False

private def C1219 (v : ℕ → Bool) := v 92 = false → v 17 = false → v 9 = false → False

private def C1220 (v : ℕ → Bool) := v 93 = true → v 91 = true → False

private def C1221 (v : ℕ → Bool) := v 93 = true → v 92 = true → False

private def C1222 (v : ℕ → Bool) := v 93 = false → v 91 = false → v 92 = false → False

private def C1223 (v : ℕ → Bool) := v 94 = true → v 15 = true → False

private def C1225 (v : ℕ → Bool) := v 94 = false → v 15 = false → v 10 = false → False

private def C1226 (v : ℕ → Bool) := v 95 = true → v 17 = true → False

private def C1228 (v : ℕ → Bool) := v 95 = false → v 17 = false → v 11 = false → False

private def C1229 (v : ℕ → Bool) := v 96 = true → v 19 = true → False

private def C1230 (v : ℕ → Bool) := v 96 = true → v 12 = true → False

private def C1231 (v : ℕ → Bool) := v 96 = false → v 19 = false → v 12 = false → False

private def C1232 (v : ℕ → Bool) := v 97 = true → v 94 = true → False

private def C1233 (v : ℕ → Bool) := v 97 = true → v 95 = true → False

private def C1234 (v : ℕ → Bool) := v 97 = true → v 96 = true → False

private def C1235 (v : ℕ → Bool) := v 97 = false → v 94 = false → v 95 = false → v 96 = false → False

private def C1236 (v : ℕ → Bool) := v 98 = true → v 17 = true → False

private def C1238 (v : ℕ → Bool) := v 98 = false → v 17 = false → v 13 = false → False

private def C1239 (v : ℕ → Bool) := v 99 = true → v 19 = true → False

private def C1241 (v : ℕ → Bool) := v 99 = false → v 19 = false → v 14 = false → False

private def C1242 (v : ℕ → Bool) := v 100 = true → v 98 = true → False

private def C1243 (v : ℕ → Bool) := v 100 = true → v 99 = true → False

private def C1244 (v : ℕ → Bool) := v 100 = false → v 98 = false → v 99 = false → False

private def C1245 (v : ℕ → Bool) := v 101 = true → v 100 = true → False

private def C1247 (v : ℕ → Bool) := v 101 = false → v 100 = false → v 15 = true → False

private def C1248 (v : ℕ → Bool) := v 102 = true → v 15 = true → False

private def C1250 (v : ℕ → Bool) := v 102 = false → v 15 = false → v 13 = true → False

private def C1251 (v : ℕ → Bool) := v 103 = true → v 19 = true → False

private def C1253 (v : ℕ → Bool) := v 103 = false → v 19 = false → v 16 = false → False

private def C1255 (v : ℕ → Bool) := v 104 = true → v 18 = true → False

private def C1256 (v : ℕ → Bool) := v 104 = false → v 22 = true → v 18 = false → False

private def C1257 (v : ℕ → Bool) := v 105 = true → v 102 = true → False

private def C1258 (v : ℕ → Bool) := v 105 = true → v 103 = true → False

private def C1259 (v : ℕ → Bool) := v 105 = true → v 104 = true → False

private def C1260 (v : ℕ → Bool) := v 105 = false → v 102 = false → v 103 = false → v 104 = false → False

private def C1261 (v : ℕ → Bool) := v 106 = true → v 105 = true → False

private def C1263 (v : ℕ → Bool) := v 106 = false → v 105 = false → v 17 = true → False

private def C1264 (v : ℕ → Bool) := v 107 = true → v 15 = true → False

private def C1265 (v : ℕ → Bool) := v 107 = true → v 14 = false → False

private def C1266 (v : ℕ → Bool) := v 107 = false → v 15 = false → v 14 = true → False

private def C1267 (v : ℕ → Bool) := v 108 = true → v 17 = true → False

private def C1268 (v : ℕ → Bool) := v 108 = true → v 16 = false → False

private def C1269 (v : ℕ → Bool) := v 108 = false → v 17 = false → v 16 = true → False

private def C1270 (v : ℕ → Bool) := v 109 = true → v 22 = false → False

private def C1271 (v : ℕ → Bool) := v 109 = true → v 20 = true → False

private def C1272 (v : ℕ → Bool) := v 109 = false → v 22 = true → v 20 = false → False

private def C1273 (v : ℕ → Bool) := v 110 = true → v 23 = false → False

private def C1274 (v : ℕ → Bool) := v 110 = true → v 21 = true → False

private def C1275 (v : ℕ → Bool) := v 110 = false → v 23 = true → v 21 = false → False

private def C1276 (v : ℕ → Bool) := v 111 = true → v 107 = true → False

private def C1277 (v : ℕ → Bool) := v 111 = true → v 108 = true → False

private def C1278 (v : ℕ → Bool) := v 111 = true → v 109 = true → False

private def C1279 (v : ℕ → Bool) := v 111 = true → v 110 = true → False

private def C1280 (v : ℕ → Bool) := v 111 = false → v 107 = false → v 108 = false → v 109 = false → v 110 = false → False

private def C1281 (v : ℕ → Bool) := v 112 = true → v 111 = true → False

private def C1283 (v : ℕ → Bool) := v 112 = false → v 111 = false → v 19 = true → False

private def C1284 (v : ℕ → Bool) := v 113 = true → v 15 = true → False

private def C1287 (v : ℕ → Bool) := v 114 = true → v 17 = true → False

private def C1290 (v : ℕ → Bool) := v 115 = true → v 19 = true → False

private def C1294 (v : ℕ → Bool) := v 116 = true → v 22 = true → False

private def C1297 (v : ℕ → Bool) := v 117 = true → v 23 = true → False

private def C1300 (v : ℕ → Bool) := v 118 = true → v 24 = true → False

private def C1308 (v : ℕ → Bool) := v 119 = false → v 113 = false → v 114 = false → v 115 = false → v 116 = false → v 117 = false → v 118 = false → False

private def C1309 (v : ℕ → Bool) := v 120 = true → v 17 = true → False

private def C1310 (v : ℕ → Bool) := v 120 = true → v 18 = false → False

private def C1311 (v : ℕ → Bool) := v 120 = false → v 17 = false → v 18 = true → False

private def C1312 (v : ℕ → Bool) := v 121 = true → v 19 = true → False

private def C1313 (v : ℕ → Bool) := v 121 = true → v 20 = false → False

private def C1314 (v : ℕ → Bool) := v 121 = false → v 19 = false → v 20 = true → False

private def C1315 (v : ℕ → Bool) := v 122 = true → v 23 = false → False

private def C1317 (v : ℕ → Bool) := v 122 = false → v 23 = true → v 25 = false → False

private def C1318 (v : ℕ → Bool) := v 123 = true → v 24 = false → False

private def C1320 (v : ℕ → Bool) := v 123 = false → v 24 = true → v 26 = false → False

private def C1321 (v : ℕ → Bool) := v 124 = true → v 120 = true → False

private def C1322 (v : ℕ → Bool) := v 124 = true → v 121 = true → False

private def C1323 (v : ℕ → Bool) := v 124 = true → v 122 = true → False

private def C1324 (v : ℕ → Bool) := v 124 = true → v 123 = true → False

private def C1325 (v : ℕ → Bool) := v 124 = false → v 120 = false → v 121 = false → v 122 = false → v 123 = false → False

private def C1327 (v : ℕ → Bool) := v 125 = true → v 22 = true → False

private def C1328 (v : ℕ → Bool) := v 125 = false → v 124 = false → v 22 = false → False

private def C1329 (v : ℕ → Bool) := v 126 = true → v 19 = true → False

private def C1330 (v : ℕ → Bool) := v 126 = true → v 21 = false → False

private def C1331 (v : ℕ → Bool) := v 126 = false → v 19 = false → v 21 = true → False

private def C1332 (v : ℕ → Bool) := v 127 = true → v 22 = false → False

private def C1333 (v : ℕ → Bool) := v 127 = true → v 25 = false → False

private def C1334 (v : ℕ → Bool) := v 127 = false → v 22 = true → v 25 = true → False

private def C1336 (v : ℕ → Bool) := v 128 = true → v 28 = true → False

private def C1337 (v : ℕ → Bool) := v 128 = false → v 24 = true → v 28 = false → False

private def C1338 (v : ℕ → Bool) := v 129 = true → v 126 = true → False

private def C1339 (v : ℕ → Bool) := v 129 = true → v 127 = true → False

private def C1340 (v : ℕ → Bool) := v 129 = true → v 128 = true → False

private def C1341 (v : ℕ → Bool) := v 129 = false → v 126 = false → v 127 = false → v 128 = false → False

private def C1343 (v : ℕ → Bool) := v 130 = true → v 23 = true → False

private def C1344 (v : ℕ → Bool) := v 130 = false → v 129 = false → v 23 = false → False

private def C1345 (v : ℕ → Bool) := v 131 = true → v 22 = false → False

private def C1346 (v : ℕ → Bool) := v 131 = true → v 26 = false → False

private def C1347 (v : ℕ → Bool) := v 131 = false → v 22 = true → v 26 = true → False

private def C1348 (v : ℕ → Bool) := v 132 = true → v 23 = false → False

private def C1349 (v : ℕ → Bool) := v 132 = true → v 28 = false → False

private def C1350 (v : ℕ → Bool) := v 132 = false → v 23 = true → v 28 = true → False

private def C1351 (v : ℕ → Bool) := v 133 = true → v 131 = true → False

private def C1352 (v : ℕ → Bool) := v 133 = true → v 132 = true → False

private def C1353 (v : ℕ → Bool) := v 133 = false → v 131 = false → v 132 = false → False

private def C1354 (v : ℕ → Bool) := v 134 = true → v 133 = true → False

private def C1355 (v : ℕ → Bool) := v 134 = true → v 24 = true → False

private def C1356 (v : ℕ → Bool) := v 134 = false → v 133 = false → v 24 = false → False

private def C1357 (v : ℕ → Bool) := v 135 = true → v 22 = false → False

private def C1358 (v : ℕ → Bool) := v 135 = true → v 27 = false → False

private def C1359 (v : ℕ → Bool) := v 135 = false → v 22 = true → v 27 = true → False

private def C1360 (v : ℕ → Bool) := v 136 = true → v 23 = false → False

private def C1361 (v : ℕ → Bool) := v 136 = true → v 29 = false → False

private def C1362 (v : ℕ → Bool) := v 136 = false → v 23 = true → v 29 = true → False

private def C1363 (v : ℕ → Bool) := v 137 = true → v 24 = false → False

private def C1365 (v : ℕ → Bool) := v 137 = false → v 24 = true → v 31 = true → False

private def C1366 (v : ℕ → Bool) := v 138 = true → v 135 = true → False

private def C1367 (v : ℕ → Bool) := v 138 = true → v 136 = true → False

private def C1368 (v : ℕ → Bool) := v 138 = true → v 137 = true → False

private def C1369 (v : ℕ → Bool) := v 138 = false → v 135 = false → v 136 = false → v 137 = false → False

private def C1370 (v : ℕ → Bool) := v 139 = true → v 23 = false → False

private def C1371 (v : ℕ → Bool) := v 139 = true → v 30 = false → False

private def C1372 (v : ℕ → Bool) := v 139 = false → v 23 = true → v 30 = true → False

private def C1373 (v : ℕ → Bool) := v 140 = true → v 24 = false → False

private def C1375 (v : ℕ → Bool) := v 140 = false → v 24 = true → v 32 = true → False

private def C1376 (v : ℕ → Bool) := v 141 = true → v 139 = true → False

private def C1377 (v : ℕ → Bool) := v 141 = true → v 140 = true → False

private def C1378 (v : ℕ → Bool) := v 141 = false → v 139 = false → v 140 = false → False

private def C1379 (v : ℕ → Bool) := v 142 = true → v 24 = false → False

private def C1381 (v : ℕ → Bool) := v 142 = false → v 24 = true → v 33 = true → False

private def C1382 (v : ℕ → Bool) := v 143 = true → v 142 = true → False

private def C1383 (v : ℕ → Bool) := v 143 = false → v 142 = false → False

private def C1388 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 97 = false → v 125 = true → False

private def C1389 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 97 = false → v 130 = true → False

private def C1391 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 97 = false → v 138 = false → False

private def C1393 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 97 = false → v 143 = false → False

private def C1406 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 106 = true → v 130 = true → False

private def C1407 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 106 = true → v 134 = true → False

private def C1408 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 106 = true → v 138 = false → False

private def C1410 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 106 = true → v 143 = false → False

private def C1413 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 112 = true → v 130 = true → False

private def C1414 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 112 = true → v 134 = true → False

private def C1415 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 112 = true → v 138 = false → False

private def C1416 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 112 = true → v 141 = false → False

private def C1424 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 125 = true → v 130 = true → False

private def C1426 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 125 = true → v 138 = false → False

private def C1427 (v : ℕ → Bool) := v 90 = false → v 93 = false → v 125 = true → v 141 = false → False

private def C1451 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 106 = true → v 130 = true → False

private def C1452 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 106 = true → v 134 = true → False

private def C1453 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 106 = true → v 138 = false → False

private def C1455 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 106 = true → v 143 = false → False

private def C1459 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 112 = true → v 134 = true → False

private def C1460 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 112 = true → v 138 = false → False

private def C1461 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 112 = true → v 141 = false → False

private def C1469 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 125 = true → v 130 = true → False

private def C1470 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 125 = true → v 134 = true → False

private def C1471 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 125 = true → v 138 = false → False

private def C1472 (v : ℕ → Bool) := v 90 = false → v 97 = false → v 125 = true → v 141 = false → False

private def C1524 (v : ℕ → Bool) := v 90 = false → v 106 = true → v 112 = true → v 138 = false → False

private def C1534 (v : ℕ → Bool) := v 90 = false → v 106 = true → v 125 = true → v 134 = true → False

private def C1538 (v : ℕ → Bool) := v 90 = false → v 106 = true → v 130 = true → v 134 = true → False

private def C1539 (v : ℕ → Bool) := v 90 = false → v 106 = true → v 130 = true → v 138 = false → False

private def C1555 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 125 = true → v 134 = true → False

private def C1556 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 125 = true → v 138 = false → False

private def C1557 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 125 = true → v 141 = false → False

private def C1559 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 130 = true → v 134 = true → False

private def C1560 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 130 = true → v 138 = false → False

private def C1563 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 134 = true → v 138 = false → False

private def C1564 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 134 = true → v 141 = false → False

private def C1566 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 138 = false → v 141 = false → False

private def C1567 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 138 = false → v 143 = false → False

private def C1568 (v : ℕ → Bool) := v 90 = false → v 112 = true → v 141 = false → v 143 = false → False

private def C1588 (v : ℕ → Bool) := v 90 = false → v 125 = true → v 134 = true → v 138 = false → False

private def C1591 (v : ℕ → Bool) := v 90 = false → v 125 = true → v 138 = false → v 141 = false → False

private def C1598 (v : ℕ → Bool) := v 90 = false → v 130 = true → v 138 = false → v 143 = false → False

private def C1600 (v : ℕ → Bool) := v 90 = false → v 134 = true → v 138 = false → v 141 = false → False

private def C1603 (v : ℕ → Bool) := v 90 = false → v 138 = false → v 141 = false → v 143 = false → False

private def C1608 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 101 = true → v 130 = true → False

private def C1609 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 101 = true → v 134 = true → False

private def C1610 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 101 = true → v 138 = false → False

private def C1616 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 106 = true → v 130 = true → False

private def C1617 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 106 = true → v 134 = true → False

private def C1618 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 106 = true → v 138 = false → False

private def C1620 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 106 = true → v 143 = false → False

private def C1623 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 112 = true → v 130 = true → False

private def C1624 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 112 = true → v 134 = true → False

private def C1625 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 112 = true → v 138 = false → False

private def C1634 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 125 = true → v 130 = true → False

private def C1635 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 125 = true → v 134 = true → False

private def C1636 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 125 = true → v 138 = false → False

private def C1637 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 125 = true → v 141 = false → False

private def C1638 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 125 = true → v 143 = false → False

private def C1639 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 130 = true → v 134 = true → False

private def C1640 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 130 = true → v 138 = false → False

private def C1643 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 134 = true → v 138 = false → False

private def C1644 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 134 = true → v 141 = false → False

private def C1646 (v : ℕ → Bool) := v 93 = false → v 97 = false → v 138 = false → v 141 = false → False

private def C1671 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 125 = true → v 134 = true → False

private def C1672 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 125 = true → v 138 = false → False

private def C1673 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 125 = true → v 141 = false → False

private def C1674 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 125 = true → v 143 = false → False

private def C1675 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 130 = true → v 134 = true → False

private def C1676 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 130 = true → v 138 = false → False

private def C1679 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 134 = true → v 138 = false → False

private def C1682 (v : ℕ → Bool) := v 93 = false → v 101 = true → v 138 = false → v 141 = false → False

private def C1689 (v : ℕ → Bool) := v 93 = false → v 106 = true → v 112 = true → v 138 = false → False

private def C1703 (v : ℕ → Bool) := v 93 = false → v 106 = true → v 130 = true → v 134 = true → False

private def C1704 (v : ℕ → Bool) := v 93 = false → v 106 = true → v 130 = true → v 138 = false → False

private def C1720 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 125 = true → v 134 = true → False

private def C1721 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 125 = true → v 138 = false → False

private def C1722 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 125 = true → v 141 = false → False

private def C1724 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 130 = true → v 134 = true → False

private def C1725 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 130 = true → v 138 = false → False

private def C1727 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 130 = true → v 143 = false → False

private def C1728 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 134 = true → v 138 = false → False

private def C1729 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 134 = true → v 141 = false → False

private def C1731 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 138 = false → v 141 = false → False

private def C1732 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 138 = false → v 143 = false → False

private def C1733 (v : ℕ → Bool) := v 93 = false → v 112 = true → v 141 = false → v 143 = false → False

private def C1750 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 130 = true → v 138 = false → False

private def C1751 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 130 = true → v 141 = false → False

private def C1753 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 134 = true → v 138 = false → False

private def C1756 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 138 = false → v 141 = false → False

private def C1757 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 138 = false → v 143 = false → False

private def C1758 (v : ℕ → Bool) := v 93 = false → v 125 = true → v 141 = false → v 143 = false → False

private def C1763 (v : ℕ → Bool) := v 93 = false → v 130 = true → v 138 = false → v 143 = false → False

private def C1764 (v : ℕ → Bool) := v 93 = false → v 130 = true → v 141 = false → v 143 = false → False

private def C1765 (v : ℕ → Bool) := v 93 = false → v 134 = true → v 138 = false → v 141 = false → False

private def C1773 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 106 = true → v 134 = true → False

private def C1774 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 106 = true → v 138 = false → False

private def C1776 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 106 = true → v 143 = false → False

private def C1791 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 125 = true → v 134 = true → False

private def C1792 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 125 = true → v 138 = false → False

private def C1793 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 125 = true → v 141 = false → False

private def C1794 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 125 = true → v 143 = false → False

private def C1795 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 130 = true → v 134 = true → False

private def C1796 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 130 = true → v 138 = false → False

private def C1799 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 134 = true → v 138 = false → False

private def C1800 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 134 = true → v 141 = false → False

private def C1802 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 138 = false → v 141 = false → False

private def C1803 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 138 = false → v 143 = false → False

private def C1804 (v : ℕ → Bool) := v 97 = false → v 101 = true → v 141 = false → v 143 = false → False

private def C1809 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 112 = true → v 138 = false → False

private def C1819 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 125 = true → v 134 = true → False

private def C1820 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 125 = true → v 138 = false → False

private def C1821 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 125 = true → v 141 = false → False

private def C1822 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 125 = true → v 143 = false → False

private def C1823 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 130 = true → v 134 = true → False

private def C1824 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 130 = true → v 138 = false → False

private def C1825 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 130 = true → v 141 = false → False

private def C1826 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 130 = true → v 143 = false → False

private def C1827 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 134 = true → v 138 = false → False

private def C1828 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 134 = true → v 141 = false → False

private def C1830 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 138 = false → v 141 = false → False

private def C1831 (v : ℕ → Bool) := v 97 = false → v 106 = true → v 138 = false → v 143 = false → False

private def C1840 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 125 = true → v 134 = true → False

private def C1841 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 125 = true → v 138 = false → False

private def C1842 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 125 = true → v 141 = false → False

private def C1844 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 130 = true → v 134 = true → False

private def C1845 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 130 = true → v 138 = false → False

private def C1846 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 130 = true → v 141 = false → False

private def C1847 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 130 = true → v 143 = false → False

private def C1848 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 134 = true → v 138 = false → False

private def C1849 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 134 = true → v 141 = false → False

private def C1851 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 138 = false → v 141 = false → False

private def C1852 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 138 = false → v 143 = false → False

private def C1853 (v : ℕ → Bool) := v 97 = false → v 112 = true → v 141 = false → v 143 = false → False

private def C1870 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 130 = true → v 138 = false → False

private def C1871 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 130 = true → v 141 = false → False

private def C1872 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 130 = true → v 143 = false → False

private def C1873 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 134 = true → v 138 = false → False

private def C1874 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 134 = true → v 141 = false → False

private def C1876 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 138 = false → v 141 = false → False

private def C1877 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 138 = false → v 143 = false → False

private def C1878 (v : ℕ → Bool) := v 97 = false → v 125 = true → v 141 = false → v 143 = false → False

private def C1879 (v : ℕ → Bool) := v 97 = false → v 130 = true → v 134 = true → v 138 = false → False

private def C1882 (v : ℕ → Bool) := v 97 = false → v 130 = true → v 138 = false → v 141 = false → False

private def C1883 (v : ℕ → Bool) := v 97 = false → v 130 = true → v 138 = false → v 143 = false → False

private def C1884 (v : ℕ → Bool) := v 97 = false → v 130 = true → v 141 = false → v 143 = false → False

private def C1885 (v : ℕ → Bool) := v 97 = false → v 134 = true → v 138 = false → v 141 = false → False

private def C1888 (v : ℕ → Bool) := v 97 = false → v 138 = false → v 141 = false → v 143 = false → False

private def C1904 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 125 = true → v 138 = false → False

private def C1905 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 125 = true → v 141 = false → False

private def C1908 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 130 = true → v 138 = false → False

private def C1909 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 130 = true → v 141 = false → False

private def C1910 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 130 = true → v 143 = false → False

private def C1911 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 134 = true → v 138 = false → False

private def C1912 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 134 = true → v 141 = false → False

private def C1914 (v : ℕ → Bool) := v 101 = true → v 106 = true → v 138 = false → v 141 = false → False

private def C1925 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 125 = true → v 138 = false → False

private def C1926 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 125 = true → v 141 = false → False

private def C1929 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 130 = true → v 138 = false → False

private def C1930 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 130 = true → v 141 = false → False

private def C1931 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 130 = true → v 143 = false → False

private def C1932 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 134 = true → v 138 = false → False

private def C1933 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 134 = true → v 141 = false → False

private def C1935 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 138 = false → v 141 = false → False

private def C1936 (v : ℕ → Bool) := v 101 = true → v 112 = true → v 138 = false → v 143 = false → False

private def C1954 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 130 = true → v 138 = false → False

private def C1955 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 130 = true → v 141 = false → False

private def C1956 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 130 = true → v 143 = false → False

private def C1958 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 134 = true → v 141 = false → False

private def C1960 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 138 = false → v 141 = false → False

private def C1961 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 138 = false → v 143 = false → False

private def C1962 (v : ℕ → Bool) := v 101 = true → v 125 = true → v 141 = false → v 143 = false → False

private def C1966 (v : ℕ → Bool) := v 101 = true → v 130 = true → v 138 = false → v 141 = false → False

private def C1967 (v : ℕ → Bool) := v 101 = true → v 130 = true → v 138 = false → v 143 = false → False

private def C1968 (v : ℕ → Bool) := v 101 = true → v 130 = true → v 141 = false → v 143 = false → False

private def C1969 (v : ℕ → Bool) := v 101 = true → v 134 = true → v 138 = false → v 141 = false → False

private def C1986 (v : ℕ → Bool) := v 106 = true → v 112 = true → v 130 = true → v 141 = false → False

private def C1987 (v : ℕ → Bool) := v 106 = true → v 112 = true → v 130 = true → v 143 = false → False

private def C1991 (v : ℕ → Bool) := v 106 = true → v 112 = true → v 138 = false → v 141 = false → False

private def C1992 (v : ℕ → Bool) := v 106 = true → v 112 = true → v 138 = false → v 143 = false → False

private def C2011 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 130 = true → v 141 = false → False

private def C2012 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 130 = true → v 143 = false → False

private def C2014 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 134 = true → v 141 = false → False

private def C2016 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 138 = false → v 141 = false → False

private def C2017 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 138 = false → v 143 = false → False

private def C2018 (v : ℕ → Bool) := v 106 = true → v 125 = true → v 141 = false → v 143 = false → False

private def C2022 (v : ℕ → Bool) := v 106 = true → v 130 = true → v 138 = false → v 141 = false → False

private def C2023 (v : ℕ → Bool) := v 106 = true → v 130 = true → v 138 = false → v 143 = false → False

private def C2024 (v : ℕ → Bool) := v 106 = true → v 130 = true → v 141 = false → v 143 = false → False

private def C2025 (v : ℕ → Bool) := v 106 = true → v 134 = true → v 138 = false → v 141 = false → False

private def C2028 (v : ℕ → Bool) := v 106 = true → v 138 = false → v 141 = false → v 143 = false → False

private def C2047 (v : ℕ → Bool) := v 112 = true → v 125 = true → v 130 = true → v 143 = false → False

private def C2052 (v : ℕ → Bool) := v 112 = true → v 125 = true → v 138 = false → v 143 = false → False

private def C2053 (v : ℕ → Bool) := v 112 = true → v 125 = true → v 141 = false → v 143 = false → False

private def C2058 (v : ℕ → Bool) := v 112 = true → v 130 = true → v 138 = false → v 143 = false → False

private def C2059 (v : ℕ → Bool) := v 112 = true → v 130 = true → v 141 = false → v 143 = false → False

private def C2063 (v : ℕ → Bool) := v 112 = true → v 138 = false → v 141 = false → v 143 = false → False

private def C2101 (v : ℕ → Bool) := v 90 = true → v 93 = true → v 97 = true → v 101 = false → v 106 = false → v 112 = false → v 119 = true → v 125 = false → v 130 = false → v 134 = false → v 143 = true → False

private def C2177 (v : ℕ → Bool) := v 21 = false → v 23 = false → v 24 = false → v 25 = false → v 26 = false → v 27 = false → False

private def C2178 (v : ℕ → Bool) := v 21 = true → v 23 = true → v 24 = true → v 25 = true → v 26 = true → v 27 = true → False

private theorem t2180 : check L2180 [L314,L591,L756,L876,L114,L244,L252,L264,L243,L248,L257,L18] = true := by decide +kernel

private theorem t2181 : check L2181 [L257,L248,L243,L18] = true := by decide +kernel

private theorem t2182 : check L2182 [L266,L265,L111,L114,L260,L251,L263,L49,L83] = true := by decide +kernel

private theorem t2183 : check L2183 [L264,L2180,L252,L253,L2182,L257,L248,L2181,L27,L28,L244,L282,L298,L570,L289,L308,L295,L315,L91] = true := by decide +kernel

private theorem t2184 : check L2184 [L114,L279,L263,L275,L80,L273] = true := by decide +kernel

private theorem t2185 : check L2185 [L2180,L264,L266,L2183,L461,L707,L735,L244,L2184,L257,L243,L23,L24,L282,L298,L289,L308,L295,L315,L91] = true := by decide +kernel

private theorem t2186 : check L2186 [L111,L114,L279,L251,L274,L275,L270,L273,L52,L87] = true := by decide +kernel

private theorem t2187 : check L2187 [L379,L366,L383,L371,L388,L376,L2180,L2185,L506,L671,L827,L855,L244,L252,L253,L2186,L243,L248,L20,L21,L282,L298,L289,L308,L295,L315,L91] = true := by decide +kernel

private theorem t2188 : check L2188 [L1359,L173,L177,L1256,L1259,L2187,L115,L119,L1231,L1241,L127,L131,L1234,L1243,L1263,L1773,L1247] = true := by decide +kernel

private theorem t2191 : check L2191 [L1355,L143,L1283,L1555,L1720,L1840,L1212,L1220,L1232,L1211,L1216,L1225,L48] = true := by decide +kernel

private theorem t2193 : check L2193 [L1791,L1470,L1635,L1247,L1212,L1220,L1211,L1216,L51] = true := by decide +kernel

private theorem t2194 : check L2194 [L1241,L1243,L2193,L1232,L122,L1225,L1263,L54,L1534,L1211,L1212] = true := by decide +kernel

private theorem t2195 : check L2195 [L1275,L1279,L2191,L1355,L1241,L1243,L2193,L1233,L1234,L1231,L113,L1253,L1258,L2194,L140,L1247,L1228,L1671,L79,L1221,L1219] = true := by decide +kernel

private theorem t2196 : check L2196 [L1367,L1366,L1362,L1372,L208,L201,L1317,L1275,L1323,L1279,L2188,L1328,L2191,L2195,L110,L117,L1231,L1253,L1234,L1258,L1791,L1635,L1819,L1221,L1263,L1219,L122,L82,L1247,L1238,L1242] = true := by decide +kernel

private theorem t2197 : check L2197 [L1355,L141,L1354,L1348,L1353,L1345,L85,L82,L173,L1238,L1334,L1242,L1339,L1247,L1344,L1795] = true := by decide +kernel

private theorem t2198 : check L2198 [L1355,L141,L1354,L1348,L1353,L1345,L2197,L1219,L1221,L1609,L1639,L1247,L1344,L1242,L1339,L1238,L1334,L90,L173] = true := by decide +kernel

private theorem t2199 : check L2199 [L1355,L144,L141,L1354,L1348,L1353,L1345,L2198,L1233,L1234,L1228,L1231,L89,L109,L168] = true := by decide +kernel

private theorem t2200 : check L2200 [L1354,L1348,L1353,L1345,L1355,L141,L144,L2199,L106,L117,L116,L1231,L1331,L168,L1234,L1338,L1344,L1639,L1795,L1221,L1247,L1219,L1242,L84,L1238] = true := by decide +kernel

private theorem t2201 : check L2201 [L2200,L1266,L1276,L1354,L1348,L1353,L1345,L1315,L1355,L1318,L1312,L1283,L1325,L1310,L173,L1334,L1339,L1344,L1559,L1844,L1724,L1212,L1232,L1220,L1211,L1225,L1216,L48] = true := by decide +kernel

private theorem t2202 : check L2202 [L2200,L1354,L1348,L1353,L1345,L1315,L1355,L1318,L2201,L121,L1309,L1325,L1313,L168,L177,L1256,L1334,L1259,L1339,L1263,L1344,L1703,L1538,L1823,L1220,L1212,L1232,L1216,L1211,L1225,L48] = true := by decide +kernel

private theorem t2203 : check L2203 [L1355,L148,L1314,L119,L116,L109,L1331,L1253,L1231,L1338,L1258,L1234,L1344,L1263,L1823] = true := by decide +kernel

private theorem t2204 : check L2204 [L1459,L1624,L1212,L1220,L1221,L1211,L1216,L1219,L50,L84] = true := by decide +kernel

private theorem t2205 : check L2205 [L2204,L1232,L1233,L1225,L1228,L81,L88,L1219,L53,L1221,L1211,L1414,L1212] = true := by decide +kernel

private theorem t2206 : check L2206 [L1354,L1348,L1353,L1345,L2200,L1266,L1276,L2202,L1321,L1322,L2203,L121,L1311,L1283,L2205] = true := by decide +kernel

private theorem t2207 : check L2207 [L1277,L1278,L1269,L1272,L101] = true := by decide +kernel

private theorem t2208 : check L2208 [L2206,L1354,L1348,L1353,L1345,L121,L2207,L1283,L2205,L173,L1334,L1339,L1344,L1559,L1844,L1724,L1212,L1232,L1220,L1211,L1225,L1216,L48] = true := by decide +kernel

private theorem t2209 : check L2209 [L2208,L2206,L1355,L144,L1241,L1243,L1247,L1354,L1348,L1353,L1345,L173,L168,L1334,L1339,L1344,L1795,L1675,L1233,L1234,L1221,L1228,L1231,L1219,L112,L79] = true := by decide +kernel

private theorem t2210 : check L2210 [L1233,L1234,L1228,L1231,L89,L81,L113,L1219,L1331,L1221,L1338,L1675,L1344] = true := by decide +kernel

private theorem t2211 : check L2211 [L2206,L1354,L1348,L1353,L1345,L1355,L2208,L144,L1241,L1243,L1247,L2209,L2210,L2198,L1795,L1344,L1338,L1339,L1331,L1334,L120,L177] = true := by decide +kernel

private theorem t2212 : check L2212 [L1452,L1617,L1212,L1220,L1211,L1216,L51] = true := by decide +kernel

private theorem t2213 : check L2213 [L2212,L1232,L1225,L54,L58,L1211,L1216,L1212,L1220,L1407] = true := by decide +kernel

private theorem t2214 : check L2214 [L1366,L1354,L1355,L2196,L1348,L1353,L1345,L1359,L2206,L2211,L141,L148,L2213,L1263,L1257,L1258,L1259,L1250,L1253,L1256,L75] = true := by decide +kernel

private theorem t2215 : check L2215 [L1451,L1616,L1212,L1220,L1211,L1216,L51] = true := by decide +kernel

private theorem t2216 : check L2216 [L2215,L1232,L1225,L54,L58,L1211,L1216,L1212,L1220,L1406] = true := by decide +kernel

private theorem t2217 : check L2217 [L1356,L148,L149,L1351,L1347,L174,L178,L180,L1256,L1334,L1259,L1339,L1263,L1344,L2216,L119,L116,L109,L352,L1231,L356,L1234,L360,L1451,L1616,L1212,L1220,L1211,L1216,L48,L50,L87,L83,L25,L29,L263,L243,L248,L266,L244,L252,L420] = true := by decide +kernel

private theorem t2218 : check L2218 [L1365,L1381,L1375,L235] = true := by decide +kernel

private theorem t2219 : check L2219 [L141,L149,L2217,L1359] = true := by decide +kernel

private theorem t2220 : check L2220 [L1362,L1372,L1350,L209] = true := by decide +kernel

private theorem t2221 : check L2221 [L119,L117,L349,L169,L404,L90,L85,L355,L408,L285,L263,L360,L290,L266,L295,L853] = true := by decide +kernel

private theorem t2222 : check L2222 [L92,L89,L85,L273,L263,L275,L266,L279,L825] = true := by decide +kernel

private theorem t2223 : check L2223 [L153,L307,L349,L404,L311,L355,L408,L360,L2222,L113,L315,L589,L754,L874,L244,L252,L264,L2181] = true := by decide +kernel

private theorem t2224 : check L2224 [L265,L266,L260,L263,L59,L82] = true := by decide +kernel

private theorem t2225 : check L2225 [L59,L55,L1216,L1211,L1220,L1212,L1388] = true := by decide +kernel

private theorem t2226 : check L2226 [L2221,L2223,L1311,L169,L1321,L120,L115,L1328,L363,L1231,L370,L1234,L376,L2224,L2225,L86,L82,L1219,L1221,L1388,L1212,L1211,L54,L25,L29,L243,L248,L244,L252,L421] = true := by decide +kernel

private theorem t2227 : check L2227 [L2226,L163,L349,L394,L404,L355,L399,L408,L360,L623,L788,L908,L244,L252,L264,L2181,L110,L113,L2224] = true := by decide +kernel

private theorem t2228 : check L2228 [L1359,L150,L2227] = true := by decide +kernel

private theorem t2229 : check L2229 [L349,L394,L170,L92,L355,L399,L89,L360,L824,L273,L279,L275] = true := by decide +kernel

private theorem t2230 : check L2230 [L2224,L2229,L152,L115,L1311,L363,L1231,L1321,L370,L1234,L1328,L376,L2225,L86,L82,L1219,L1221,L1388,L1212,L1211,L54,L25,L29,L243,L248,L244,L252,L421] = true := by decide +kernel

private theorem t2231 : check L2231 [L120,L113,L349,L394,L170,L355,L399,L307,L360,L311,L315,L588,L753,L873,L244,L252,L264,L2181] = true := by decide +kernel

private theorem t2232 : check L2232 [L2230,L119,L349,L394,L170,L355,L399,L90,L85,L360,L285,L263,L290,L266,L295,L852] = true := by decide +kernel

private theorem t2233 : check L2233 [L2228,L2177,L1347,L150,L2231,L2232] = true := by decide +kernel

private theorem t2234 : check L2234 [L2233,L145,L1359,L1347,L180] = true := by decide +kernel

private theorem t2235 : check L2235 [L205,L210,L2234] = true := by decide +kernel

private theorem t2236 : check L2236 [L144,L119,L120,L115,L1241,L85,L1231,L1243,L1219,L1234,L1247,L1221,L1608] = true := by decide +kernel

private theorem t2237 : check L2237 [L89,L85,L1228,L1219,L1233,L1221,L1623] = true := by decide +kernel

private theorem t2238 : check L2238 [L1623,L1413,L1232,L1212,L1225,L1211,L54] = true := by decide +kernel

private theorem t2239 : check L2239 [L1347,L1334,L174,L178,L1339,L1272,L1344,L1278,L2236,L121,L1283,L2237,L118,L2238,L1220,L1221,L1216,L1219,L59,L84] = true := by decide +kernel

private theorem t2240 : check L2240 [L117,L120,L113,L349,L1314,L382,L1231,L355,L1322,L384,L1234,L360,L1328,L388,L2225,L301,L309,L315,L752,L587,L872,L252,L244,L264,L2181] = true := by decide +kernel

private theorem t2241 : check L2241 [L2240,L349,L92,L382,L355,L384,L360,L388,L667,L823,L253,L279,L251,L274,L54,L270] = true := by decide +kernel

private theorem t2242 : check L2242 [L2240,L2224,L2241,L151,L115,L1311,L363,L1231,L1321,L370,L1234,L1328,L376,L2225,L86,L82,L1219,L1221,L1388,L1212,L1211,L54,L25,L29,L243,L248,L244,L252,L421] = true := by decide +kernel

private theorem t2243 : check L2243 [L851,L502,L667,L295,L244,L252,L289,L243,L248,L282,L20] = true := by decide +kernel

private theorem t2244 : check L2244 [L2239,L145,L150,L2240,L2242,L119,L110,L349,L382,L355,L384,L360,L388,L2243,L264,L266,L257,L263,L85,L79,L171,L24,L394,L243,L399,L244,L620] = true := by decide +kernel

private theorem t2245 : check L2245 [L2234,L2244,L1359,L145,L150,L162,L2242,L349,L404,L382,L110,L355,L408,L384,L360,L388,L621,L906,L786,L244,L264,L252,L2181] = true := by decide +kernel

private theorem t2246 : check L2246 [L257,L243,L2181,L23,L252,L282,L732,L289,L295] = true := by decide +kernel

private theorem t2247 : check L2247 [L257,L2246,L244,L458,L567,L252,L295,L248,L289,L27,L282] = true := by decide +kernel

private theorem t2248 : check L2248 [L2247,L264,L852,L503,L668,L295,L244,L252,L289,L243,L248,L282,L20] = true := by decide +kernel

private theorem t2249 : check L2249 [L852,L908,L295,L408,L290,L404,L285,L170,L90] = true := by decide +kernel

private theorem t2250 : check L2250 [L2249,L266,L263,L85,L82,L170,L285,L404,L290,L408,L295,L1048] = true := by decide +kernel

private theorem t2251 : check L2251 [L2248,L109,L106,L2250] = true := by decide +kernel

private theorem t2252 : check L2252 [L58,L51,L1225,L1211,L1232,L1212,L1469] = true := by decide +kernel

private theorem t2253 : check L2253 [L2252,L1216,L1220,L1424,L1634,L1212,L1232,L1211,L1225,L54] = true := by decide +kernel

private theorem t2254 : check L2254 [L121,L2253,L1328,L1322,L1314,L376,L902,L617,L782,L264,L2224,L244,L252,L112,L2181] = true := by decide +kernel

private theorem t2255 : check L2255 [L1359,L1347,L180] = true := by decide +kernel

private theorem t2256 : check L2256 [L2245,L352,L356,L2235,L204,L397,L369,L400,L372,L2255,L145,L150,L1331,L360,L1338,L2251,L1344,L2254] = true := by decide +kernel

private theorem t2257 : check L2257 [L2253,L1328,L1322,L1314,L376,L903,L618,L783,L264,L2224,L244,L252,L112,L2181] = true := by decide +kernel

private theorem t2259 : check L2259 [L376,L109,L903,L618,L783,L264,L244,L252,L2181] = true := by decide +kernel

private theorem t2260 : check L2260 [L99,L315,L589,L754,L244,L252,L2181] = true := by decide +kernel

private theorem t2261 : check L2261 [L307,L311,L264,L266,L2260,L106,L85,L263] = true := by decide +kernel

private theorem t2262 : check L2262 [L2245,L352,L356,L369,L2255,L372,L145,L150,L1331,L360,L1338,L1344,L2257,L2251,L399,L2259,L394,L169,L307,L311,L2261,L874,L853,L315,L295,L90,L290,L285] = true := by decide +kernel

private theorem t2263 : check L2263 [L263,L273,L79] = true := by decide +kernel

private theorem t2264 : check L2264 [L360,L623,L788,L908,L992,L244,L252,L253,L264,L265,L266,L2181,L279,L274,L275,L2263,L106,L251,L260,L270,L47] = true := by decide +kernel

private theorem t2265 : check L2265 [L2245,L352,L356,L2256,L407,L409,L2262,L203,L397,L400,L2264,L150,L304,L1359,L1347,L1334,L366,L310,L174,L178,L1339,L371,L1272,L1344,L376,L1278,L1089,L1283,L315,L2237] = true := by decide +kernel

private theorem t2266 : check L2266 [L2245,L2265,L413,L414,L144,L150,L288,L304,L1359,L1347,L2255,L366,L291,L310,L174,L178,L1334,L371,L1272,L1339,L376,L1278,L1344,L1283,L2237,L315,L759,L879,L1019,L253,L265,L295,L251,L260,L51] = true := by decide +kernel

private theorem t2267 : check L2267 [L112,L376,L904,L619,L784,L264,L244,L252,L2181] = true := by decide +kernel

private theorem t2268 : check L2268 [L361,L2245,L2266,L1331,L1338,L1344,L352,L356,L360,L364,L2265,L413,L414,L373,L368,L2255,L2262,L145,L408,L2267,L1314,L404,L1322,L179,L1328,L394,L2253,L399,L2251] = true := by decide +kernel

private theorem t2269 : check L2269 [L1331,L1338,L1344,L352,L356,L360,L145,L1328,L2253,L106,L1231,L2248,L1234,L400,L1469,L1634,L397,L1212,L1220,L1221,L202,L1211,L1216,L1219,L407,L48,L50,L77,L409,L25,L625,L243,L244] = true := by decide +kernel

private theorem t2270 : check L2270 [L2245,L2268,L372,L369,L2266,L2265,L413,L414,L1314,L1322,L2269,L1359,L1347,L178] = true := by decide +kernel

private theorem t2271 : check L2271 [L625,L790,L910,L244,L252,L264,L2181] = true := by decide +kernel

private theorem t2272 : check L2272 [L2245,L352,L356,L2266,L360,L2265,L413,L414,L2268,L372,L369,L2270,L112,L2271,L409,L407,L202,L397,L400,L789,L909,L624,L252,L264,L244,L2181] = true := by decide +kernel

private theorem t2273 : check L2273 [L93,L2248,L400,L397,L202,L369,L372,L376,L904,L619,L784,L264,L244,L252,L2181] = true := by decide +kernel

private theorem t2274 : check L2274 [L2272,L266,L2224,L263,L145,L85,L1359,L1347,L174] = true := by decide +kernel

private theorem t2275 : check L2275 [L2272,L2245,L352,L356,L2266,L360,L2265,L413,L414,L2273,L109,L2274,L904,L909,L376,L400,L372,L397,L369,L202] = true := by decide +kernel

private theorem t2276 : check L2276 [L2245,L352,L356,L2266,L360,L2265,L413,L414,L2275,L407,L409,L910,L2271,L2274,L109] = true := by decide +kernel

private theorem t2277 : check L2277 [L263,L2263,L82,L275,L285,L279,L290,L938,L295] = true := by decide +kernel

private theorem t2278 : check L2278 [L2245,L352,L356,L2265,L413,L414,L2266,L360,L2272,L2276,L103,L99,L2277,L266,L909,L910,L399,L400,L408,L409,L394,L397,L404,L407,L202,L179] = true := by decide +kernel

private theorem t2279 : check L2279 [L1377,L1376,L1366,L1367,L1368,L2214,L2218,L1356,L1351,L1352,L2220,L2219,L2278] = true := by decide +kernel

private theorem t2280 : check L2280 [L89,L85,L1228,L1219,L1233,L1221,L1640] = true := by decide +kernel

private theorem t2281 : check L2281 [L352,L356,L360,L2264,L1085,L400,L414,L397,L413,L203] = true := by decide +kernel

private theorem t2282 : check L2282 [L1357,L121,L1358,L176,L404,L167,L382,L1334,L408,L307,L384,L1339,L311,L1344,L2280,L315,L2281,L388,L117,L1081,L343,L360,L353] = true := by decide +kernel

private theorem t2283 : check L2283 [L120,L112,L116,L1331,L1231,L1241,L1338,L1234,L1243,L1344,L1796,L1247] = true := by decide +kernel

private theorem t2284 : check L2284 [L1796,L1676,L1233,L1221,L1228,L1219,L79] = true := by decide +kernel

private theorem t2285 : check L2285 [L2284,L1247,L1242,L1238,L86,L82,L1228,L1219,L1233,L1221,L1640] = true := by decide +kernel

private theorem t2286 : check L2286 [L1357,L121,L2282,L2283,L2285,L1344,L1338,L1339,L1331,L1334,L119,L115,L172,L1241,L1231,L85,L1243,L1234,L1219,L1247,L1610,L1221] = true := by decide +kernel

private theorem t2288 : check L2288 [L1560,L1845,L1725,L1212,L1232,L1220,L1211,L1225,L1216,L48] = true := by decide +kernel

private theorem t2289 : check L2289 [L1232,L1233,L1225,L1228,L88,L81,L53,L1219,L1211,L1221,L1212,L1415] = true := by decide +kernel

private theorem t2290 : check L2290 [L2289,L1460,L1625,L1212,L1220,L1221,L1211,L1216,L1219,L50,L84] = true := by decide +kernel

private theorem t2291 : check L2291 [L2288,L1344,L1339,L1334,L172,L2290] = true := by decide +kernel

private theorem t2292 : check L2292 [L1360,L1363,L1369,L1357,L2286,L144,L2291,L1283,L1276,L2207,L1266] = true := by decide +kernel

private theorem t2293 : check L2293 [L1276,L2207,L1266] = true := by decide +kernel

private theorem t2294 : check L2294 [L1360,L1363,L1369,L1357,L2292,L1347,L1351,L1356,L144,L2293,L1283,L1563,L1728,L1848,L1212,L1220,L1232,L1211,L1216,L1225,L48] = true := by decide +kernel

private theorem t2295 : check L2295 [L112,L113,L404,L394,L352,L408,L399,L356,L2264] = true := by decide +kernel

private theorem t2296 : check L2296 [L1264,L1273,L2295,L1268,L2285,L1280,L1344,L1271,L1338,L115,L1331] = true := by decide +kernel

private theorem t2297 : check L2297 [L1799,L1879,L1643,L1247,L1344,L1221,L1242,L1243,L1338,L1219,L1238,L1241,L1331,L82,L117] = true := by decide +kernel

private theorem t2298 : check L2298 [L1360,L1363,L1369,L1358,L1357,L2292,L1347,L1351,L1356,L2294,L121,L2297,L1233,L1234,L1228,L1231,L2295,L2296,L2285,L89,L1278,L1344,L1272,L1339,L166,L1334] = true := by decide +kernel

private theorem t2299 : check L2299 [L1338,L1339,L1331,L1334,L115,L110,L176,L2213,L1347,L1356,L1351] = true := by decide +kernel

private theorem t2300 : check L2300 [L1539,L1824,L1704,L1212,L1232,L1220,L1211,L1225,L1216,L48] = true := by decide +kernel

private theorem t2301 : check L2301 [L2298,L148,L141,L1360,L1363,L1369,L1357,L2300,L1344,L1338,L1339,L2299,L1331,L1334,L1231,L1234,L1827,L1453,L1618,L1356,L1212,L1220,L1351,L1211,L1216,L1347,L51,L176,L119] = true := by decide +kernel

private theorem t2302 : check L2302 [L1360,L1363,L1369,L1357,L2298,L141,L148,L2301,L1263,L1257,L1258,L1259,L1250,L1253,L1256,L75] = true := by decide +kernel

private theorem t2303 : check L2303 [L128,L1253,L1328,L1870,L2253,L1234,L106,L1231] = true := by decide +kernel

private theorem t2304 : check L2304 [L2302,L1320,L1324,L2288,L2300,L1263,L1258,L1259,L2303,L146,L1283,L1256,L1278,L167,L1272] = true := by decide +kernel

private theorem t2305 : check L2305 [L1258,L1259,L1253,L1256,L2283,L167] = true := by decide +kernel

private theorem t2306 : check L2306 [L2302,L1337,L1340,L1344,L2304,L137,L139,L2305,L1263,L1908,L1824,L1247,L1234,L1243,L1231,L1241,L109,L106,L110,L178,L404,L176,L167,L346,L408,L203,L354,L413,L360,L414,L910,L994,L266,L279,L263,L275,L80,L273] = true := by decide +kernel

private theorem t2308 : check L2308 [L1929,L1845,L1725,L1247,L1233,L1221,L1242,L1228,L1219,L1238,L77] = true := by decide +kernel

private theorem t2309 : check L2309 [L2285,L1269,L1277,L2308,L1283,L132,L1328,L1750,L1870,L1954,L1221,L1233,L1247,L1219,L1228,L1242,L77,L1238] = true := by decide +kernel

private theorem t2310 : check L2310 [L2309,L2288,L123,L125,L1283,L1328,L1276,L2253,L1266] = true := by decide +kernel

private theorem t2311 : check L2311 [L2279,L1377,L2302,L1381,L1375,L231,L234,L1320,L1337,L1324,L1340,L1344,L2306,L2310] = true := by decide +kernel

private theorem t2312 : check L2312 [L1376,L2311,L1372,L2279,L1377,L1381,L1375,L126,L133,L134,L231,L234,L1320,L200,L1324,L1275,L1328,L1279,L1283,L1721,L1841,L1925,L1221,L1233,L1247,L1219,L1228,L1242,L77,L1238] = true := by decide +kernel

private theorem t2313 : check L2313 [L143,L172,L176,L2187] = true := by decide +kernel

private theorem t2314 : check L2314 [L120,L115,L85,L1231,L1219,L1234,L1221,L1636] = true := by decide +kernel

private theorem t2315 : check L2315 [L2314,L179,L2221,L2223] = true := by decide +kernel

private theorem t2316 : check L2316 [L2313,L131,L1328,L2315,L169,L115,L119,L1231,L1241,L1234,L1243,L1792,L1247] = true := by decide +kernel

private theorem t2317 : check L2317 [L200,L207,L1275,L1279,L2316,L124,L122,L1328,L1283,L1556,L1721,L1841,L1212,L1220,L1232,L1211,L1216,L1225,L48] = true := by decide +kernel

private theorem t2318 : check L2318 [L124,L122,L1328,L1588,L1753,L2191,L1212,L1220,L1276,L1211,L1216,L1266,L51] = true := by decide +kernel

private theorem t2319 : check L2319 [L1277,L1278,L1279,L1269,L1272,L1275,L105] = true := by decide +kernel

private theorem t2320 : check L2320 [L1848,L1932,L1233,L1247,L1228,L1242,L77,L1238] = true := by decide +kernel

private theorem t2321 : check L2321 [L1351,L1352,L1347,L1350,L2317] = true := by decide +kernel

private theorem t2322 : check L2322 [L2320,L1728,L1219,L1221] = true := by decide +kernel

private theorem t2323 : check L2323 [L143,L2319,L1283,L2322,L1356,L1352,L2321,L1350,L1323,L207,L1317] = true := by decide +kernel

private theorem t2324 : check L2324 [L1636,L1672,L1234,L1247,L1231,L1243,L110,L1241] = true := by decide +kernel

private theorem t2325 : check L2325 [L1233,L1234,L1228,L1231,L79,L113] = true := by decide +kernel

private theorem t2326 : check L2326 [L131,L200,L207,L1317,L1323,L1328,L2324,L1221,L1219,L2325,L1792,L1247,L1242,L1243,L1238,L1241,L82,L117] = true := by decide +kernel

private theorem t2327 : check L2327 [L1799,L1873,L1247,L1328,L1242,L1321,L1238,L1311,L84] = true := by decide +kernel

private theorem t2328 : check L2328 [L2302,L1350,L1352,L1356,L1363,L131,L1357,L1369,L1361,L2327,L1233,L1234,L2325,L1228,L1231,L397,L407,L79,L106,L400,L409,L343,L2264,L353] = true := by decide +kernel

private theorem t2329 : check L2329 [L2302,L131,L1350,L1352,L1356,L2328,L1219,L1221,L1643,L1679,L1753,L1233,L1247,L1328,L1228,L1242,L1321,L1238,L1311,L88] = true := by decide +kernel

private theorem t2330 : check L2330 [L1646,L1682,L1756,L1233,L1247,L1328,L1228,L1242,L1321,L1238,L1311,L88] = true := by decide +kernel

private theorem t2331 : check L2331 [L2302,L131,L2329,L2326,L1372,L1376,L2330,L1221,L1219,L1233,L2325,L1228,L196,L77,L1317,L1238,L1323,L1242,L1328,L1247,L1960] = true := by decide +kernel

private theorem t2332 : check L2332 [L2302,L131,L2329,L2326,L1372,L1376,L2330,L1221,L1219,L2331,L1802,L1876,L1247,L1328,L1242,L1321,L1238,L1311,L84] = true := by decide +kernel

private theorem t2333 : check L2333 [L132,L1321,L1322,L1324,L1311,L1314,L1320,L152] = true := by decide +kernel

private theorem t2334 : check L2334 [L1876,L1877,L2311,L1382] = true := by decide +kernel

private theorem t2335 : check L2335 [L2332,L133,L132,L2333,L1328,L2310,L1344,L2334,L1338,L1331,L2325,L2324,L1219,L1221] = true := by decide +kernel

private theorem t2336 : check L2336 [L1673,L1674,L2279,L1382] = true := by decide +kernel

private theorem t2337 : check L2337 [L1234,L1231,L1233,L1228,L1242,L1243,L1238,L1241,L86,L106] = true := by decide +kernel

private theorem t2338 : check L2338 [L123,L133,L2337,L1247,L2336,L1221,L1219,L2325,L1331,L1338,L1344,L1955,L1956,L2279,L1382] = true := by decide +kernel

private theorem t2339 : check L2339 [L1793,L1794,L2279,L1382] = true := by decide +kernel

private theorem t2340 : check L2340 [L1345,L1328,L1321,L1322,L1323,L2333,L1311,L1314,L2278,L151,L1317] = true := by decide +kernel

private theorem t2341 : check L2341 [L132,L131,L1373,L1379,L1370,L2311,L1378] = true := by decide +kernel

private theorem t2342 : check L2342 [L2335,L1366,L1367,L2341,L2340,L2336,L2339,L1221,L2338,L1219,L1379,L145,L2325,L2279,L1362,L1958,L199,L1356,L1350,L1352] = true := by decide +kernel

private theorem t2343 : check L2343 [L1233,L1228,L1232,L1225,L79,L77,L1269,L53,L1277,L1211,L1283,L1212,L1557] = true := by decide +kernel

private theorem t2344 : check L2344 [L1232,L1225,L2343,L1219,L1221,L1722,L1427,L1283,L1212,L1276,L1211,L1266,L54] = true := by decide +kernel

private theorem t2345 : check L2345 [L1232,L1233,L1225,L1228,L2344,L1328,L1321,L1311,L81,L88,L89,L1219,L53,L1269,L1221,L1211,L1277,L1212,L1283,L1416] = true := by decide +kernel

private theorem t2346 : check L2346 [L1646,L1644,L1367,L1356,L1362,L1352,L206,L1350] = true := by decide +kernel

private theorem t2347 : check L2347 [L1321,L1323,L1311,L1317,L2346,L1220,L1221,L1216,L1219,L84,L85,L50,L1269,L1211,L1277,L1212,L1283,L1461] = true := by decide +kernel

private theorem t2348 : check L2348 [L143,L1345,L1357,L2278,L2345,L2347,L1328,L1472,L1842,L1637,L1212,L1283,L1220,L1211,L1276,L1216,L51,L1266] = true := by decide +kernel

private theorem t2349 : check L2349 [L1471,L1841,L1212,L1283,L1211,L1276,L51,L1266] = true := by decide +kernel

private theorem t2350 : check L2350 [L1321,L1323,L1311,L1317,L2290,L198,L1283,L1275,L1279] = true := by decide +kernel

private theorem t2351 : check L2351 [L1636,L2349,L1220,L1216] = true := by decide +kernel

private theorem t2352 : check L2352 [L1357,L1345,L1379,L2278,L143,L2348,L1376,L2279,L1372,L2350,L1328,L2318,L1356,L2351,L1352,L1232,L1350,L1225,L200,L1275,L1279,L1283,L1556,L1721,L1212,L1220,L1211,L1216,L48] = true := by decide +kernel

private theorem t2353 : check L2353 [L1556,L1721,L1212,L1220,L1211,L1216,L48] = true := by decide +kernel

private theorem t2354 : check L2354 [L2351,L1232,L1225,L2353,L1283,L1276,L1266,L54,L58,L1211,L1216,L1212,L1220,L1426] = true := by decide +kernel

private theorem t2355 : check L2355 [L1377,L1375,L1376,L2354,L1367,L1368,L2279,L1365,L1382,L232,L1349,L1337,L2220,L1340,L1344,L2253,L2047,L1266,L1283,L1276] = true := by decide +kernel

private theorem t2356 : check L2356 [L1598,L1763,L1212,L1220,L1211,L1216,L51] = true := by decide +kernel

private theorem t2357 : check L2357 [L1339,L1340,L1337,L227,L1320,L1324,L1328,L1272,L1334,L176] = true := by decide +kernel

private theorem t2358 : check L2358 [L1372,L1275,L130,L200,L1332,L1336,L1341] = true := by decide +kernel

private theorem t2359 : check L2359 [L1276,L1266,L1279,L1278,L1376,L1377,L1375,L2357,L2358,L2311,L1344,L1382,L2356] = true := by decide +kernel

private theorem t2360 : check L2360 [L1366,L1368,L1365,L229,L1320,L1324,L1328,L1272,L1359,L178] = true := by decide +kernel

private theorem t2363 : check L2363 [L1269,L2285] = true := by decide +kernel

private theorem t2364 : check L2364 [L1883,L2023,L1234,L1263,L1231,L1258,L106,L1253] = true := by decide +kernel

private theorem t2365 : check L2365 [L1343,L2364,L1382,L2311,L1882,L2022,L1234,L1263,L1231,L1258,L106,L1253] = true := by decide +kernel

private theorem t2366 : check L2366 [L1343,L2363,L137,L2365,L1241,L1243,L1247,L1966,L1967,L2311,L1382] = true := by decide +kernel

private theorem t2367 : check L2367 [L1343,L1381,L2311,L230,L1909,L174,L1263,L1256,L1259] = true := by decide +kernel

private theorem t2368 : check L2368 [L2367,L1382,L1910,L1968,L1263,L1377,L1259,L1375,L1256,L229,L174] = true := by decide +kernel

private theorem t2369 : check L2369 [L1366,L1359,L1327,L1368,L1343,L1370,L2214,L2219,L1365,L2360,L229,L1271,L174,L109,L1256,L1231,L1259,L1234,L1263,L1826] = true := by decide +kernel

private theorem t2370 : check L2370 [L1343,L1370,L2214,L1366,L2219,L2369,L1375,L1377,L1884,L2024,L1234,L1263,L1231,L1258,L106,L1253] = true := by decide +kernel

private theorem t2371 : check L2371 [L1343,L1370,L2214,L1368,L1366,L2219,L139,L1365,L1359,L2368,L1247,L1243,L1241,L2370,L1382,L1381,L2311,L230,L178,L174,L109,L1256,L1231,L1259,L1234,L1263,L1825] = true := by decide +kernel

private theorem t2372 : check L2372 [L1366,L1343,L2371,L2341,L2340,L145,L2338,L1872,L1871,L1382,L2311] = true := by decide +kernel

private theorem t2373 : check L2373 [L2341,L1343,L1370,L2311,L1378,L1373,L1381,L1366,L1368,L1359,L1365,L230,L178,L174,L1272,L1278,L1283,L1930,L1846,L1247,L1233,L1242,L1228,L1238,L88] = true := by decide +kernel

private theorem t2374 : check L2374 [L2341,L2373,L2366,L2308,L1277,L1283] = true := by decide +kernel

private theorem t2375 : check L2375 [L2335,L2372] = true := by decide +kernel

private theorem t2376 : check L2376 [L1343,L2375,L142,L2374,L1382,L1931,L1847,L1727,L1247,L1233,L1221,L1242,L1228,L1219,L1238,L77] = true := by decide +kernel

private theorem t2377 : check L2377 [L1272,L1327,L1366,L1359,L2360,L1375,L168,L1377,L85,L1764,L1219,L1221] = true := by decide +kernel

private theorem t2378 : check L2378 [L1343,L2375,L144,L142,L2374,L1382,L2376,L1283,L1277,L1278,L1269,L2377,L2366] = true := by decide +kernel

private theorem t2379 : check L2379 [L1343,L2378,L1267,L137,L2366,L2372] = true := by decide +kernel

private theorem t2380 : check L2380 [L2379,L128,L2253,L2216,L1328,L1263,L1322,L1324,L1257,L1258,L1314,L1320,L1250,L1253,L152,L75] = true := by decide +kernel

private theorem t2381 : check L2381 [L116,L106,L1314,L1231,L1322,L1234,L1328,L1872] = true := by decide +kernel

private theorem t2382 : check L2382 [L1343,L1370,L2214,L1366,L2219,L2380,L2379,L128,L1270,L2381,L1253,L1258,L1263,L2012,L2024,L2360,L1377,L1375] = true := by decide +kernel

private theorem t2383 : check L2383 [L2379,L1343,L1370,L1366,L1368,L2214,L2219,L1365,L128,L2382,L1382,L2311,L1381,L230,L1320,L1324,L1328,L2011,L1871,L1751,L1263,L1232,L1220,L1257,L1225,L1216,L1250,L57] = true := by decide +kernel

private theorem t2384 : check L2384 [L1343,L2383,L2302,L2365,L2380] = true := by decide +kernel

private theorem t2385 : check L2385 [L1343,L2384,L146,L2379,L2288,L2300,L1283,L1263,L1276,L1278,L1257,L1259,L1266,L1272,L1250,L1256,L101,L75] = true := by decide +kernel

private theorem t2386 : check L2386 [L2379,L2216,L1263,L1257,L1250,L60,L59,L55,L1225,L1216,L1211,L1232,L1220,L1212,L1389] = true := by decide +kernel

private theorem t2387 : check L2387 [L2384,L2379,L2386,L1266,L1276,L1283,L1343,L148,L2385,L1368,L1365,L229,L230,L1375,L1381,L1377,L1382,L2059] = true := by decide +kernel

private theorem t2388 : check L2388 [L2379,L1343,L2384,L146,L2385,L1366,L1359,L2386,L1266,L1276,L1283,L2387,L174,L1256,L1259,L1263,L1986,L1987,L2311,L1382] = true := by decide +kernel

private theorem t2389 : check L2389 [L1370,L1373,L1379,L1378,L2311] = true := by decide +kernel

private theorem t2390 : check L2390 [L2388,L2379,L1343,L2389,L123,L1329,L125,L1270,L1377,L2355,L2311,L1375,L1382,L2360,L2058,L2359,L1283] = true := by decide +kernel

private theorem t2391 : check L2391 [L1343,L2379,L2388,L2389,L125,L123,L2390,L2345,L1882,L1871,L1884,L1368,L1328,L1382,L1365,L1324,L1381,L1320,L230] = true := by decide +kernel

private theorem t2392 : check L2392 [L2354,L1283,L1328,L1278,L1334,L1272,L176] = true := by decide +kernel

private theorem t2393 : check L2393 [L2391,L2389,L1344,L1340,L1337,L1338,L123,L128,L1331,L1328,L181,L2016,L2240,L1263,L1253,L1258] = true := by decide +kernel

private theorem t2394 : check L2394 [L2391,L2389,L1344,L1381,L1339,L1340,L1337,L228,L233,L1320,L1365,L1324,L1368,L2393,L2354,L2392,L1328,L1991,L125,L1334,L1263,L172,L1259,L1256] = true := by decide +kernel

private theorem t2395 : check L2395 [L1731,L1851,L1566,L1220,L1232,L1212,L1216,L1225,L1211,L48] = true := by decide +kernel

private theorem t2396 : check L2396 [L2395,L1368,L1365,L230,L1320,L1324,L1328,L1842,L1557,L1722,L1232,L1212,L1220,L1225,L1211,L1216,L48] = true := by decide +kernel

private theorem t2397 : check L2397 [L1367,L1368,L1362,L1365,L199,L233] = true := by decide +kernel

private theorem t2398 : check L2398 [L2394,L1381,L130,L129,L2396,L1283,L1276,L1279,L1266,L1275,L104,L2397,L2354,L1328,L1323,L1324,L1317,L1320,L161] = true := by decide +kernel

private theorem t2399 : check L2399 [L1600,L1885,L1765,L1212,L1232,L1220,L1211,L1225,L1216,L48] = true := by decide +kernel

private theorem t2400 : check L2400 [L1317,L1323,L1333,L127,L1347,L2392] = true := by decide +kernel

private theorem t2401 : check L2401 [L1876,L1591,L1756,L1232,L1212,L1220,L1225,L1211,L1216,L48] = true := by decide +kernel

private theorem t2402 : check L2402 [L2401,L2395,L1328,L1322,L1323,L1317,L196,L1275,L1279,L1283,L122,L1314,L2240,L115,L1253,L1231,L1258,L1234,L1263,L1830] = true := by decide +kernel

private theorem t2403 : check L2403 [L2395,L2399,L1356,L1351,L1352,L1350,L2402,L127,L2400,L1283,L196,L1279,L1275] = true := by decide +kernel

private theorem t2404 : check L2404 [L1729,L1849,L1564,L1220,L1232,L1212,L1216,L1225,L1211,L48] = true := by decide +kernel

private theorem t2405 : check L2405 [L1351,L1352,L2255,L1350,L206] = true := by decide +kernel

private theorem t2406 : check L2406 [L2403,L1367,L1362,L1366,L127,L2405,L1356,L2404,L1283,L1276,L1278,L1279,L1266,L1272,L1275,L104] = true := by decide +kernel

private theorem t2407 : check L2407 [L2352,L147] = true := by decide +kernel

private theorem t2408 : check L2408 [L1276,L1279,L1266,L1275,L2213,L197,L1263,L1317,L1257,L1323,L1250,L1328,L60,L1874,L1225,L1232] = true := by decide +kernel

private theorem t2409 : check L2409 [L1267,L1270,L1274,L197,L1280,L1317,L1265,L1323,L1328,L2014,L1874,L1263,L1234,L1258,L1231,L1253,L106] = true := by decide +kernel

private theorem t2410 : check L2410 [L2406,L2407,L122,L1345,L2403,L1367,L1362,L1373,L1378,L1371,L1356,L1353,L1349,L2408,L2409,L188,L2240,L1253,L1258,L1263,L1828,L2213,L1234,L110,L1231] = true := by decide +kernel

private theorem t2411 : check L2411 [L110,L117,L1231,L1253,L1234,L1258,L1821,L1263] = true := by decide +kernel

private theorem t2412 : check L2412 [L1821,L2225,L1263,L1250,L1257] = true := by decide +kernel

private theorem t2413 : check L2413 [L2412,L1232,L1225,L54,L58,L1211,L1216,L1212,L1220,L1427] = true := by decide +kernel

private theorem t2414 : check L2414 [L2403,L1367,L1362,L2406,L2407,L122,L2410,L1352,L1350,L199,L206,L1317,L1323,L1328,L2411,L2413] = true := by decide +kernel

private theorem t2415 : check L2415 [L2394,L2398,L2414] = true := by decide +kernel

private theorem t2418 : check L2418 [L1800,L1912,L1234,L1263,L1231,L1258,L113,L1253] = true := by decide +kernel

private theorem t2419 : check L2419 [L115,L113,L178,L1253,L1359,L1258,L1366,L1263,L1914] = true := by decide +kernel

private theorem t2420 : check L2420 [L2418,L1356,L1351,L1347,L2419,L1231,L1234,L1802,L1366,L1367,L2405,L1362] = true := by decide +kernel

private theorem t2421 : check L2421 [L1373,L1378,L1371,L413,L414,L1231,L2271,L1234,L409,L1802,L1800,L407,L1366,L1356,L2405] = true := by decide +kernel

private theorem t2422 : check L2422 [L1366,L1367,L1359,L1362,L199,L197,L397,L369,L177,L400,L372,L1120,L376] = true := by decide +kernel

private theorem t2423 : check L2423 [L138,L140,L1373,L1378,L1371,L343,L1241,L353,L1243,L360,L1247,L2420,L413,L414,L2421,L2422,L1969,L1914,L1356,L1263,L1351,L1258,L1259,L1347,L1253,L1256,L112,L167] = true := by decide +kernel

private theorem t2424 : check L2424 [L1830,L2025,L1234,L1356,L1231,L1351,L1352,L109,L1347,L1350,L176,L196] = true := by decide +kernel

private theorem t2425 : check L2425 [L2424,L1263,L1258,L1259,L1253,L1256,L116,L106,L167,L1231,L1347,L1234,L1351,L1885,L1356] = true := by decide +kernel

private theorem t2426 : check L2426 [L1373,L1378,L1371,L413,L414,L2425,L1366,L1367,L2422,L1359,L1362,L360,L197,L354,L177,L346,L116] = true := by decide +kernel

private theorem t2427 : check L2427 [L2426,L110,L117,L1231,L1253,L1234,L1258,L1263,L1830,L1828,L1366,L1367,L1356,L1362,L2405] = true := by decide +kernel

private theorem t2428 : check L2428 [L140,L138,L2423,L2427] = true := by decide +kernel

private theorem t2429 : check L2429 [L2428,L2335,L2341,L2342,L1366,L1367,L2340,L1247,L1362,L1242,L1243,L2337,L1238,L1241,L1874,L1637,L1356,L1221,L1352,L1219,L1350,L82,L199,L117] = true := by decide +kernel

private theorem t2430 : check L2430 [L2389,L1379,L2415,L2429,L2428,L143,L2319,L1283,L1933,L1729,L1849,L1247,L1221,L1233,L1242,L1219,L1228,L1238,L77] = true := by decide +kernel

private theorem t2431 : check L2431 [L2389,L1379,L2415,L2429,L2428,L143,L2319,L1283,L1935,L1731,L1851,L1247,L1221,L1233,L1242,L1219,L1228,L1238,L77] = true := by decide +kernel

private theorem t2432 : check L2432 [L2429,L143,L2430,L1356,L2431,L1366,L1367,L2405,L1362] = true := by decide +kernel

private theorem t2433 : check L2433 [L1379,L2389,L2415,L2432] = true := by decide +kernel

private theorem t2434 : check L2434 [L136,L1283,L1926,L1842,L1722,L1247,L1233,L1221,L1242,L1228,L1219,L1238,L77] = true := by decide +kernel

private theorem t2435 : check L2435 [L2433,L1366,L1367,L1368,L2397,L1362,L1365,L1275,L233,L230,L1279,L206,L1346,L1320,L2255,L1324,L1328,L2434,L133,L2411,L1241,L1243,L1247,L2339,L1905,L1234,L1263,L1231,L1258,L113,L1253] = true := by decide +kernel

private theorem t2436 : check L2436 [L1960,L1914,L1328,L1263,L1322,L1258,L1314,L1253,L112] = true := by decide +kernel

private theorem t2437 : check L2437 [L2335,L2436,L1247,L1243,L1241,L109,L106,L1314,L1253,L1322,L1258,L1328,L1263,L2016] = true := by decide +kernel

private theorem t2438 : check L2438 [L2433,L2335,L135,L2437,L1231,L1234,L1802,L1876,L1830,L1247,L1328,L1263,L1243,L1322,L1258,L1241,L1314,L1253,L116] = true := by decide +kernel

private theorem t2439 : check L2439 [L77,L82,L1228,L1269,L1233,L1277,L1851,L1283] = true := by decide +kernel

private theorem t2440 : check L2440 [L136,L2330,L1221,L1219,L2439,L1238,L1242,L1247,L1960,L1802,L1328,L1233,L1321,L1228,L1311,L81] = true := by decide +kernel

private theorem t2441 : check L2441 [L91,L97,L295,L376,L1051] = true := by decide +kernel

private theorem t2442 : check L2442 [L376,L111,L791,L911,L253,L265,L251,L260,L49] = true := by decide +kernel

private theorem t2443 : check L2443 [L366,L371,L2433,L134,L379,L383,L391,L398,L1275,L388,L1279,L1283,L1991,L1263,L1259,L1256,L75,L285,L290,L2441,L2442,L101,L168,L295,L404,L1057,L408] = true := by decide +kernel

private theorem t2444 : check L2444 [L105,L102,L285,L376,L290,L295,L1055,L1054,L414,L409,L413,L407,L201] = true := by decide +kernel

private theorem t2445 : check L2445 [L408,L409,L404,L407,L177,L197] = true := by decide +kernel

private theorem t2446 : check L2446 [L366,L371,L2433,L134,L391,L398,L2443,L2444,L75,L1256,L1259,L1263,L1991,L1283,L1278,L1272,L307,L311,L315,L2445,L1095,L414,L413,L200,L198,L228,L176] = true := by decide +kernel

private theorem t2447 : check L2447 [L2391,L1271,L1239,L134,L1236,L1244,L1245,L1300,L1294,L1290,L1297,L1284,L1287,L1308,L1229,L1223,L1226,L1235,L1214,L1217,L1222,L1267,L1327,L391,L398,L1251,L1209,L1213,L1264,L1248,L1355,L1274,L105,L2445,L1280,L1281,L2101,L1261,L1260,L1255,L307,L311,L315,L1095,L414,L413,L200,L198,L228,L176] = true := by decide +kernel

private theorem t2448 : check L2448 [L108,L315,L301,L309] = true := by decide +kernel

private theorem t2449 : check L2449 [L2433,L1381,L2435,L2438,L2440,L2446,L134,L379,L383,L391,L398,L1383,L2447,L1275,L388,L1279,L1283,L1991,L1263,L1259,L1256,L168,L404,L408,L917,L1092,L632,L1001,L797,L264,L266,L244,L252,L2181,L279,L275,L2448,L263,L273,L76] = true := by decide +kernel

private theorem t2450 : check L2450 [L388,L791,L911,L626,L995,L252,L264,L266,L244,L2181,L114,L279,L263,L275,L76,L273] = true := by decide +kernel

private theorem t2453 : check L2453 [L199,L197,L228,L172] = true := by decide +kernel

private theorem t2454 : check L2454 [L2433,L1381,L2435,L2438,L391,L379,L398,L383,L2440,L134,L366,L371,L2446,L2449,L1272,L376,L1278,L1283,L1991,L1263,L1259,L1256,L2450,L2453,L407,L409,L1129,L414,L413,L200,L198,L228,L172] = true := by decide +kernel

private theorem t2455 : check L2455 [L2063,L2440,L1283,L1272,L1278] = true := by decide +kernel

private theorem t2456 : check L2456 [L2454,L1382,L2433,L2455,L1366,L1367,L1368,L1362,L1365,L199,L197,L226,L1317,L1346,L1323,L2255,L1328,L136,L2434,L1758,L1277,L1221,L1269,L1219,L82] = true := by decide +kernel

private theorem t2457 : check L2457 [L2454,L1382,L2433,L389,L133,L135,L2438,L401,L1368,L396,L1365,L226,L1320,L1324,L1328,L2018,L1962,L1878,L1263,L1247,L1234,L1258,L1243,L1231,L1253,L1241,L106] = true := by decide +kernel

private theorem t2458 : check L2458 [L392,L2454,L1382,L2433,L2457,L2455,L2456,L1366,L1367,L1368,L1362,L1365,L199,L197,L226,L1317,L369,L1346,L1323,L372,L2255,L1328,L2444,L136,L2434,L1269,L1277] = true := by decide +kernel

private theorem t2459 : check L2459 [L2433,L2458,L398,L400,L391,L397,L2438,L199,L1367,L1362] = true := by decide +kernel

private theorem t2460 : check L2460 [L119,L115,L1241,L1231,L1243,L1234,L1247,L1804] = true := by decide +kernel

private theorem t2461 : check L2461 [L1317,L1323,L1328,L1359,L2187,L173] = true := by decide +kernel

private theorem t2462 : check L2462 [L2454,L1382,L2433,L2459,L1275,L1279,L2460,L2455,L1283,L1366,L1367,L1368,L2053,L1362,L1365,L2461,L206,L226,L1320,L1324,L1328,L1359,L2187,L174] = true := by decide +kernel

private theorem t2463 : check L2463 [L1320,L1324,L1328,L1359,L178] = true := by decide +kernel

private theorem t2464 : check L2464 [L2433,L2053,L2063,L1366,L1367,L1368,L1362,L1365,L2463,L226,L206,L1317,L1323,L1328,L1359,L177] = true := by decide +kernel

private theorem t2465 : check L2465 [L1366,L1367,L1368,L2463,L1362,L1365,L226,L199] = true := by decide +kernel

private theorem t2466 : check L2466 [L2454,L1382,L2462,L2464,L2433,L1283,L1277,L1279,L1275,L105,L1269,L136,L1327,L2465,L2028,L1263,L1259,L1256,L168,L166,L167,L2178] = true := by decide +kernel

private theorem t2467 : check L2467 [L2433,L2454,L1382,L2462,L2466,L133,L135,L1314,L1322,L1328,L2018,L1962,L1878,L1263,L1247,L1234,L1258,L1243,L1231,L1253,L1241,L106] = true := by decide +kernel

private theorem t2468 : check L2468 [L2391,L2433,L2467,L1344,L1340,L1337,L1357,L142,L139,L2335,L2340,L1368,L2338,L1365,L1878,L233,L1382,L1381] = true := by decide +kernel

private theorem t2469 : check L2469 [L2391,L2467,L1344,L1338,L2433,L1340,L1337,L1339,L2468,L1334,L181,L1331,L137,L176,L177,L228,L1359,L105,L1381,L1366,L1269,L1382,L2063,L1277,L1283] = true := by decide +kernel

private theorem t2470 : check L2470 [L1366,L1368,L1359,L1365,L180,L226] = true := by decide +kernel

private theorem t2471 : check L2471 [L2391,L2433,L2467,L1344,L1338,L1339,L1340,L1337,L2468,L1334,L181,L1331,L137,L2469,L1272,L1278,L1283,L2470,L1935,L1731,L1247,L1221,L1242,L1219,L1238,L2439] = true := by decide +kernel

private theorem t2472 : check L2472 [L2391,L2471,L2415,L1382,L2433,L130,L128,L1344,L1339,L1340,L1334,L1337,L2470,L2063,L1888,L1603,L1283,L1232,L1212,L1276,L1225,L1211,L1266,L54] = true := by decide +kernel

private theorem t2473 : check L2473 [L2471,L2415,L1382,L2063,L1888,L1603,L1283,L1232,L1212,L1276,L1225,L1211,L1266,L54] = true := by decide +kernel

private theorem t2474 : check L2474 [L2471,L1276,L1266,L1279,L2473,L1367,L2472,L146,L2413,L1362,L1275,L1328,L197,L1323,L1317] = true := by decide +kernel

private theorem t2475 : check L2475 [L2391,L2433,L2473,L1368,L1365,L2472,L2471,L2415,L1382,L126,L2345,L1344,L1878,L1340,L1328,L1337,L1324,L226,L1320] = true := by decide +kernel

private theorem t2476 : check L2476 [L2471,L2415,L1382,L1568,L1733,L1853,L1212,L1220,L1232,L1211,L1216,L1225,L48] = true := by decide +kernel

private theorem t2477 : check L2477 [L2476,L2475,L1283,L2474] = true := by decide +kernel

private theorem t2478 : check L2478 [L2391,L2433,L2471,L2415,L1382,L2472,L2477,L123,L129,L1344,L1338,L1340,L1331,L1337,L181,L2240,L1253,L1258,L1263,L2018,L2028,L1328,L1368,L1324,L1365,L1320,L226] = true := by decide +kernel

private theorem t2479 : check L2479 [L2478,L1376] = true := by decide +kernel

private theorem t2480 : check L2480 [L2478,L1377] = true := by decide +kernel

private theorem t2481 : check L2481 [L2478,L1408,L1410,L2279,L1382] = true := by decide +kernel

private theorem t2482 : check L2482 [L54,L58,L60,L1211,L1216,L1250,L1212,L1220,L1257,L1263,L2481] = true := by decide +kernel

private theorem t2483 : check L2483 [L2478,L1391,L1393,L2279,L1382] = true := by decide +kernel

private theorem t2484 : check L2484 [L2478,L1453,L1455,L2279,L1382] = true := by decide +kernel

private theorem t2485 : check L2485 [L2482,L1225,L1232,L2483,L1220,L1216,L59,L1250,L1257,L1263,L2484] = true := by decide +kernel

private theorem t2486 : check L2486 [L2478,L1618,L1620,L2279,L1382] = true := by decide +kernel

private theorem t2487 : check L2487 [L2482,L1225,L1232,L2485,L1212,L1211,L55,L51,L1250,L1216,L1257,L1220,L1263,L2486] = true := by decide +kernel

private theorem t2488 : check L2488 [L1266,L2487] = true := by decide +kernel

private theorem t2489 : check L2489 [L2478,L1774,L1776,L2279,L1382] = true := by decide +kernel

private theorem t2490 : check L2490 [L2478,L2479,L1279,L1278,L2311,L2279,L1372,L1275,L1792,L198,L96,L1317,L1272,L1323,L1328] = true := by decide +kernel

private theorem t2491 : check L2491 [L2480,L1276,L2488,L1223,L1226,L1278,L1235,L1230,L2490,L1379,L1382,L1375,L1803,L1794,L2360] = true := by decide +kernel

private theorem t2492 : check L2492 [L2480,L2479,L1375,L1367,L1368,L2360,L1365,L1327,L232,L139,L1349,L2220] = true := by decide +kernel

private theorem t2493 : check L2493 [L2480,L2391,L2479,L1276,L2488,L1279,L1278,L1383,L1379,L1375,L2492,L1961,L2357,L1344,L1372,L1275,L135,L198,L1328,L1317,L1323] = true := by decide +kernel

private theorem t2494 : check L2494 [L2478,L2479,L1276,L2488,L1279,L343,L1241,L353,L1243,L360,L1247,L2491,L1234,L1231,L2493,L1382,L2311,L1372,L1275,L201,L200,L407,L397,L409,L400,L908,L992,L788,L265,L279,L253,L260,L274,L251,L270,L47] = true := by decide +kernel

private theorem t2495 : check L2495 [L2391,L1344] = true := by decide +kernel

private theorem t2496 : check L2496 [L2479,L1372] = true := by decide +kernel

private theorem t2497 : check L2497 [L2480,L1375] = true := by decide +kernel

private theorem t2577 : check L2577 [L2479,L2220] = true := by decide +kernel

private theorem t2578 : check L2578 [L2478,L2279] = true := by decide +kernel

private theorem t2579 : check L2579 [L2478,L2311] = true := by decide +kernel

private theorem t2580 : check L2580 [L2478,L2312] = true := by decide +kernel

private theorem t2581 : check L2581 [L2478,L2355] = true := by decide +kernel

private theorem t2583 : check L2583 [L2478,L2359] = true := by decide +kernel

private theorem t2584 : check L2584 [L106,L346,L354,L360,L908,L992,L1048,L266,L279,L295,L263,L275,L290,L273,L285,L76] = true := by decide +kernel

private theorem t2585 : check L2585 [L2579,L2578,L2496,L1275,L198,L201,L200,L407,L1350,L397,L409,L1352,L400,L2584,L1231,L2248,L1234,L360,L354,L355,L346,L116,L349,L135,L166,L1356,L1256,L1827,L1259,L1263] = true := by decide +kernel

private theorem t2586 : check L2586 [L1278,L1276,L2488,L1279,L2494,L2585,L1379,L2492,L2497,L1382,L1831,L1877,L1263,L2357,L1258,L2495,L1253,L2496,L1275,L135,L116,L200,L1357,L2463,L227] = true := by decide +kernel

private theorem t2587 : check L2587 [L1279,L1278,L1276,L2488,L2494,L2585,L1379,L1382,L2492,L2586,L1234,L1231,L106,L110,L109,L1253,L1331,L1314,L1258,L1338,L1322,L1263,L2495,L2017,L135,L1328] = true := by decide +kernel

private theorem t2588 : check L2588 [L2587,L2341,L1357,L2340,L1277,L1269,L2342,L2335,L1247,L2578,L1242,L2337,L1382,L1238,L1638,L82,L1221,L1219] = true := by decide +kernel

private theorem t2589 : check L2589 [L123,L122,L2389] = true := by decide +kernel

private theorem t2590 : check L2590 [L2587,L2588,L2589] = true := by decide +kernel

private theorem t2591 : check L2591 [L2335,L1368,L2578,L1379,L2497,L133,L1365,L2495,L232,L1340,L1337] = true := by decide +kernel

private theorem t2592 : check L2592 [L2589,L2591] = true := by decide +kernel

private theorem t2593 : check L2593 [L2592,L2389,L2495,L139,L1338,L1339,L1340,L1331,L1334,L1337,L181] = true := by decide +kernel

private theorem t2594 : check L2594 [L2497,L2592,L1340,L2357,L1337,L234,L1381,L1382,L1877,L2017,L1234,L1263,L1231,L1258,L113,L1253] = true := by decide +kernel

private theorem t2596 : check L2596 [L2593,L135,L2496,L2590,L2592,L1267,L1264,L1270,L1280,L1274,L1330,L1332,L2492,L2594,L1341,L1336,L207,L1317,L1323,L1328,L1820,L1904,L1234,L1247,L1231,L1243,L110,L1241] = true := by decide +kernel

private theorem t2597 : check L2597 [L2593,L2496,L1264,L2592,L1267,L2590,L135,L1270,L1332,L1280,L2492,L1274,L1330,L2594,L1341,L1336,L207,L1317,L1323,L1328,L2596,L1263,L1258,L1253,L113,L117,L1231,L1241,L1234,L1243,L1792,L1247] = true := by decide +kernel

private theorem t2598 : check L2598 [L2592,L2597,L140,L1258,L1259,L1253,L1256,L117,L120,L75,L167,L168,L343,L301,L394,L404,L353,L309,L399,L408,L360,L315,L1083] = true := by decide +kernel

private theorem t2599 : check L2599 [L2592,L2598,L1263,L2597,L1379,L2578,L140,L2593,L2496,L1827,L2489,L1356,L1247,L1351,L1352,L1243,L1347,L1350,L1241,L207,L119,L176] = true := by decide +kernel

private theorem t2600 : check L2600 [L2597,L1379,L2578,L2592,L140,L2593,L2496,L2598,L1263,L2599,L1234,L1231,L110,L115,L1241,L1243,L1247,L1911,L1356,L1351,L1352,L1347,L1350,L176,L207] = true := by decide +kernel

private theorem t2601 : check L2601 [L2592,L1267,L2590,L1264,L2593,L2496,L2597,L1379,L2600,L1274,L198,L201,L200,L1280,L2585,L369,L407,L397,L1271,L343,L372,L409,L400,L353,L376,L360,L1119] = true := by decide +kernel

private theorem t2602 : check L2602 [L2592,L2601,L2487,L1274,L1331,L2585,L1338,L1379,L2495,L129] = true := by decide +kernel

private theorem t2603 : check L2603 [L2592,L2601,L2487,L2602,L117,L1253,L1258,L1263,L110,L1231,L1234,L119,L1314,L1322,L129,L128,L2579,L1328,L1382,L1822] = true := by decide +kernel

private theorem t2604 : check L2604 [L2592,L2601,L2487,L2602,L119,L110,L117,L1314,L1231,L1253,L1322,L1234,L1258,L1263,L2603,L1379,L2389,L2578,L127,L1820,L1328] = true := by decide +kernel

private theorem t2612 : check L2612 [L2604,L1329] = true := by decide +kernel

private theorem t2613 : check L2613 [L2604,L2389,L2407,L124,L2488,L1276,L1283,L1379,L2578,L1524,L1689,L1809,L1212,L1220,L1232,L1211,L1216,L1225,L48] = true := by decide +kernel

private theorem t2614 : check L2614 [L2604,L2389,L2407,L124,L2613,L1263,L1257,L1250,L2488,L1276,L1283,L1379,L2578,L57,L53,L1216,L1211,L1220,L1212,L1415] = true := by decide +kernel

private theorem t2615 : check L2615 [L2604,L1379,L2389,L2407,L2578,L124,L2488,L1276,L1283,L2613,L1263,L1257,L1250,L2614,L1225,L1232,L1460,L1625,L1212,L1220,L1211,L1216,L50] = true := by decide +kernel

private theorem t2616 : check L2616 [L2612,L2604,L2615,L2581,L2583,L1283,L48,L50,L1225,L1250,L1232,L1257,L1809,L1852,L1263,L1382,L2580] = true := by decide +kernel

private theorem t2617 : check L2617 [L2612,L2604,L2615,L2581,L2583,L1283,L2616,L1211,L1212,L1524,L1567,L1460,L1382,L1232,L2580,L1225,L1263,L57,L1257,L1250] = true := by decide +kernel

private theorem t2618 : check L2618 [L2604,L2612,L2583,L1283,L2617,L1216,L1220,L1689,L1732,L1625,L1415,L1382,L1232,L1212,L2580,L1225,L1211,L1263,L53,L1257,L1250] = true := by decide +kernel

private theorem t2619 : check L2619 [L2604,L2615,L2497,L2581,L2618,L1368,L2360,L1365,L1270,L232,L130,L1337,L2495,L1340] = true := by decide +kernel

private theorem t2628 : check L2628 [L2497,L1367,L1368,L1365,L232,L1349,L1337,L2577,L1340,L2495] = true := by decide +kernel

private theorem t2629 : check L2629 [L2604,L2619,L2628,L2497,L2495,L2579,L142,L137,L1382,L1327,L2357,L1278,L1283,L1936,L1852,L1732,L1247,L1233,L1221,L1242,L1228,L1219,L1238,L77] = true := by decide +kernel

private theorem t2630 : check L2630 [L2497,L1340,L1337,L227,L1320,L1324,L234,L1381,L1382,L1339,L2629,L2628,L1992,L2052,L1328,L134,L1334,L1263,L172,L1259,L1256] = true := by decide +kernel

private theorem t2631 : check L2631 [L2604,L2619,L2628,L2497,L1340,L1337,L234,L1381,L1382,L2630,L1283,L1277,L1278,L2357,L1327,L1757,L1877,L136,L1221,L1233,L1228,L1219,L1269,L79] = true := by decide +kernel

private theorem t2632 : check L2632 [L2612,L2631,L2629,L2496,L198,L200,L1333,L1336,L1341] = true := by decide +kernel

private theorem t2633 : check L2633 [L2612,L2604,L2629,L2632,L1275,L1279,L1283,L379,L383,L388,L2631,L2628,L391,L398,L2497,L1336,L234,L227,L1341,L1381,L1332,L1382,L134,L366,L1992,L1263,L371,L1259,L1256,L167,L376,L2450,L791,L911,L626,L2442,L252,L264,L244,L2181] = true := by decide +kernel

private theorem t2634 : check L2634 [L2604,L2629,L379,L383,L2632,L388,L391,L398,L376,L2450,L791,L911,L626,L2442,L252,L264,L244,L2181] = true := by decide +kernel

private theorem t2635 : check L2635 [L2619,L2604,L2629,L2496,L2633,L207,L2632,L1275,L1279,L1283,L2628,L2497,L136,L366,L371,L2634,L166,L176,L1256,L231,L1259,L1381,L1263,L1382,L1992] = true := by decide +kernel

private theorem t2636 : check L2636 [L2604,L2628,L2629,L2496,L2632,L1275,L1279,L1283,L2633,L207,L1317,L1323,L2635,L134,L2580,L1328,L1382,L2052] = true := by decide +kernel

private theorem t2642 : check L2642 [L2636,L1379] = true := by decide +kernel

private theorem t2643 : check L2643 [L2636,L2389] = true := by decide +kernel

private theorem t2644 : check L2644 [L2636,L2619,L2604,L138] = true := by decide +kernel

private theorem t2647 : check L2647 [L2642,L2578] = true := by decide +kernel

private theorem t2650 : check L2650 [L2643,L2496] = true := by decide +kernel

private theorem t2656 : check L2656 [L2650,L2644,L2647,L2619,L2604,L2636,L2643,L2323] = true := by decide +kernel

structure Assumptions (v : ℕ → Bool) : Prop where
  d3 : (!(v 3)).toNat + (!(v 5)).toNat + (!(v 7)).toNat + ((v 10)).toNat + ((v 11)).toNat + ((v 12)).toNat = 3
  d4 : (!(v 6)).toNat + (!(v 8)).toNat + (!(v 10)).toNat + ((v 13)).toNat + ((v 14)).toNat + ((v 15)).toNat = 3
  d5 : (!(v 9)).toNat + (!(v 11)).toNat + (!(v 13)).toNat + ((v 16)).toNat + ((v 17)).toNat + ((v 18)).toNat = 3
  d6 : (!(v 12)).toNat + (!(v 14)).toNat + (!(v 16)).toNat + ((v 19)).toNat + ((v 20)).toNat + ((v 21)).toNat = 3
  d7 : (!(v 15)).toNat + (!(v 17)).toNat + (!(v 19)).toNat + ((v 22)).toNat + ((v 23)).toNat + ((v 24)).toNat = 3
  d8 : (!(v 18)).toNat + (!(v 20)).toNat + (!(v 22)).toNat + ((v 25)).toNat + ((v 26)).toNat + ((v 27)).toNat = 3
  d9 : (!(v 21)).toNat + (!(v 23)).toNat + (!(v 25)).toNat + ((v 28)).toNat + ((v 29)).toNat + ((v 30)).toNat = 3
  d10 : (!(v 24)).toNat + (!(v 26)).toNat + (!(v 28)).toNat + ((v 31)).toNat + ((v 32)).toNat + ((v 33)).toNat = 3
  s6 : (!(v 35)).toNat + (!(v 38)).toNat + (!(v 42)).toNat + ((v 46)).toNat + ((v 51)).toNat + ((v 57)).toNat + (!(v 64)).toNat + ((v 70)).toNat + ((v 75)).toNat + ((v 79)).toNat + (!(v 83)).toNat + (!(v 86)).toNat + (!(v 88)).toNat = 3
  s7 : (!(v 90)).toNat + (!(v 93)).toNat + (!(v 97)).toNat + ((v 101)).toNat + ((v 106)).toNat + ((v 112)).toNat + (!(v 119)).toNat + ((v 125)).toNat + ((v 130)).toNat + ((v 134)).toNat + (!(v 138)).toNat + (!(v 141)).toNat + (!(v 143)).toNat = 3
  g34 : v 34 = (!(v 12) && !(v 3))
  g35 : v 35 = (!(v 34))
  g36 : v 36 = (!(v 12) && !(v 5))
  g37 : v 37 = (!(v 14) && !(v 6))
  g38 : v 38 = (!(v 36) && !(v 37))
  g39 : v 39 = (!(v 12) && !(v 7))
  g40 : v 40 = (!(v 14) && !(v 8))
  g41 : v 41 = (!(v 16) && !(v 9))
  g42 : v 42 = (!(v 39) && !(v 40) && !(v 41))
  g43 : v 43 = (!(v 14) && !(v 10))
  g44 : v 44 = (!(v 16) && !(v 11))
  g45 : v 45 = (!(v 43) && !(v 44))
  g46 : v 46 = (!(v 45) && (v 12))
  g47 : v 47 = (!(v 12) && (v 10))
  g48 : v 48 = (!(v 16) && !(v 13))
  g49 : v 49 = ((v 19) && !(v 15))
  g50 : v 50 = (!(v 47) && !(v 48) && !(v 49))
  g51 : v 51 = (!(v 50) && (v 14))
  g52 : v 52 = (!(v 12) && (v 11))
  g53 : v 53 = (!(v 14) && (v 13))
  g54 : v 54 = ((v 19) && !(v 17))
  g55 : v 55 = ((v 20) && !(v 18))
  g56 : v 56 = (!(v 52) && !(v 53) && !(v 54) && !(v 55))
  g57 : v 57 = (!(v 56) && (v 16))
  g58 : v 58 = (!(v 12) && (v 12))
  g59 : v 59 = (!(v 14) && (v 14))
  g60 : v 60 = (!(v 16) && (v 16))
  g61 : v 61 = ((v 19) && !(v 19))
  g62 : v 62 = ((v 20) && !(v 20))
  g63 : v 63 = ((v 21) && !(v 21))
  g64 : v 64 = (!(v 58) && !(v 59) && !(v 60) && !(v 61) && !(v 62) && !(v 63))
  g65 : v 65 = (!(v 14) && (v 15))
  g66 : v 66 = (!(v 16) && (v 17))
  g67 : v 67 = ((v 20) && !(v 22))
  g68 : v 68 = ((v 21) && !(v 23))
  g69 : v 69 = (!(v 65) && !(v 66) && !(v 67) && !(v 68))
  g70 : v 70 = (!(v 69) && !(v 19))
  g71 : v 71 = (!(v 16) && (v 18))
  g72 : v 72 = ((v 19) && (v 22))
  g73 : v 73 = ((v 21) && !(v 25))
  g74 : v 74 = (!(v 71) && !(v 72) && !(v 73))
  g75 : v 75 = (!(v 74) && !(v 20))
  g76 : v 76 = ((v 19) && (v 23))
  g77 : v 77 = ((v 20) && (v 25))
  g78 : v 78 = (!(v 76) && !(v 77))
  g79 : v 79 = (!(v 78) && !(v 21))
  g80 : v 80 = ((v 19) && (v 24))
  g81 : v 81 = ((v 20) && (v 26))
  g82 : v 82 = ((v 21) && (v 28))
  g83 : v 83 = (!(v 80) && !(v 81) && !(v 82))
  g84 : v 84 = ((v 20) && (v 27))
  g85 : v 85 = ((v 21) && (v 29))
  g86 : v 86 = (!(v 84) && !(v 85))
  g87 : v 87 = ((v 21) && (v 30))
  g88 : v 88 = (!(v 87))
  g89 : v 89 = (!(v 15) && !(v 6))
  g90 : v 90 = (!(v 89))
  g91 : v 91 = (!(v 15) && !(v 8))
  g92 : v 92 = (!(v 17) && !(v 9))
  g93 : v 93 = (!(v 91) && !(v 92))
  g94 : v 94 = (!(v 15) && !(v 10))
  g95 : v 95 = (!(v 17) && !(v 11))
  g96 : v 96 = (!(v 19) && !(v 12))
  g97 : v 97 = (!(v 94) && !(v 95) && !(v 96))
  g98 : v 98 = (!(v 17) && !(v 13))
  g99 : v 99 = (!(v 19) && !(v 14))
  g100 : v 100 = (!(v 98) && !(v 99))
  g101 : v 101 = (!(v 100) && (v 15))
  g102 : v 102 = (!(v 15) && (v 13))
  g103 : v 103 = (!(v 19) && !(v 16))
  g104 : v 104 = ((v 22) && !(v 18))
  g105 : v 105 = (!(v 102) && !(v 103) && !(v 104))
  g106 : v 106 = (!(v 105) && (v 17))
  g107 : v 107 = (!(v 15) && (v 14))
  g108 : v 108 = (!(v 17) && (v 16))
  g109 : v 109 = ((v 22) && !(v 20))
  g110 : v 110 = ((v 23) && !(v 21))
  g111 : v 111 = (!(v 107) && !(v 108) && !(v 109) && !(v 110))
  g112 : v 112 = (!(v 111) && (v 19))
  g113 : v 113 = (!(v 15) && (v 15))
  g114 : v 114 = (!(v 17) && (v 17))
  g115 : v 115 = (!(v 19) && (v 19))
  g116 : v 116 = ((v 22) && !(v 22))
  g117 : v 117 = ((v 23) && !(v 23))
  g118 : v 118 = ((v 24) && !(v 24))
  g119 : v 119 = (!(v 113) && !(v 114) && !(v 115) && !(v 116) && !(v 117) && !(v 118))
  g120 : v 120 = (!(v 17) && (v 18))
  g121 : v 121 = (!(v 19) && (v 20))
  g122 : v 122 = ((v 23) && !(v 25))
  g123 : v 123 = ((v 24) && !(v 26))
  g124 : v 124 = (!(v 120) && !(v 121) && !(v 122) && !(v 123))
  g125 : v 125 = (!(v 124) && !(v 22))
  g126 : v 126 = (!(v 19) && (v 21))
  g127 : v 127 = ((v 22) && (v 25))
  g128 : v 128 = ((v 24) && !(v 28))
  g129 : v 129 = (!(v 126) && !(v 127) && !(v 128))
  g130 : v 130 = (!(v 129) && !(v 23))
  g131 : v 131 = ((v 22) && (v 26))
  g132 : v 132 = ((v 23) && (v 28))
  g133 : v 133 = (!(v 131) && !(v 132))
  g134 : v 134 = (!(v 133) && !(v 24))
  g135 : v 135 = ((v 22) && (v 27))
  g136 : v 136 = ((v 23) && (v 29))
  g137 : v 137 = ((v 24) && (v 31))
  g138 : v 138 = (!(v 135) && !(v 136) && !(v 137))
  g139 : v 139 = ((v 23) && (v 30))
  g140 : v 140 = ((v 24) && (v 32))
  g141 : v 141 = (!(v 139) && !(v 140))
  g142 : v 142 = ((v 24) && (v 33))
  g143 : v 143 = (!(v 142))
  ct : v 21 = true ∨ v 23 = true ∨ v 24 = true ∨ v 25 = true ∨ v 26 = true ∨ v 27 = true
  cf : v 21 = false ∨ v 23 = false ∨ v 24 = false ∨ v 25 = false ∨ v 26 = false ∨ v 27 = false
private theorem b18 (v : ℕ → Bool) (h : Assumptions v) : C18 v := by
  intro p3 p5 p7 p12
  have eq := h.d3
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p3, p5, p7, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b20 (v : ℕ → Bool) (h : Assumptions v) : C20 v := by
  intro p3 p5 p10 p12
  have eq := h.d3
  have b7 : (v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have n7 : (!v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p3, p5, p10, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b21 (v : ℕ → Bool) (h : Assumptions v) : C21 v := by
  intro p3 p5 p11 p12
  have eq := h.d3
  have b7 : (v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have n7 : (!v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  simp only [p3, p5, p11, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b23 (v : ℕ → Bool) (h : Assumptions v) : C23 v := by
  intro p3 p7 p10 p12
  have eq := h.d3
  have b5 : (v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have n5 : (!v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p3, p7, p10, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b24 (v : ℕ → Bool) (h : Assumptions v) : C24 v := by
  intro p3 p7 p11 p12
  have eq := h.d3
  have b5 : (v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have n5 : (!v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  simp only [p3, p7, p11, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b25 (v : ℕ → Bool) (h : Assumptions v) : C25 v := by
  intro p3 p10 p11 p12
  have eq := h.d3
  have b5 : (v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have n5 : (!v 5).toNat ≤ 1 := by cases v 5 <;> decide
  have b7 : (v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have n7 : (!v 7).toNat ≤ 1 := by cases v 7 <;> decide
  simp only [p3, p10, p11, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b27 (v : ℕ → Bool) (h : Assumptions v) : C27 v := by
  intro p5 p7 p10 p12
  have eq := h.d3
  have b3 : (v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have n3 : (!v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p5, p7, p10, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b28 (v : ℕ → Bool) (h : Assumptions v) : C28 v := by
  intro p5 p7 p11 p12
  have eq := h.d3
  have b3 : (v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have n3 : (!v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  simp only [p5, p7, p11, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b29 (v : ℕ → Bool) (h : Assumptions v) : C29 v := by
  intro p5 p10 p11 p12
  have eq := h.d3
  have b3 : (v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have n3 : (!v 3).toNat ≤ 1 := by cases v 3 <;> decide
  have b7 : (v 7).toNat ≤ 1 := by cases v 7 <;> decide
  have n7 : (!v 7).toNat ≤ 1 := by cases v 7 <;> decide
  simp only [p5, p10, p11, p12, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b47 (v : ℕ → Bool) (h : Assumptions v) : C47 v := by
  intro p6 p8 p10 p14
  have eq := h.d4
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  simp only [p6, p8, p10, p14, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b48 (v : ℕ → Bool) (h : Assumptions v) : C48 v := by
  intro p6 p8 p10 p15
  have eq := h.d4
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p6, p8, p10, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b49 (v : ℕ → Bool) (h : Assumptions v) : C49 v := by
  intro p6 p8 p13 p14
  have eq := h.d4
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  simp only [p6, p8, p13, p14, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b50 (v : ℕ → Bool) (h : Assumptions v) : C50 v := by
  intro p6 p8 p13 p15
  have eq := h.d4
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p6, p8, p13, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b51 (v : ℕ → Bool) (h : Assumptions v) : C51 v := by
  intro p6 p8 p14 p15
  have eq := h.d4
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  simp only [p6, p8, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b52 (v : ℕ → Bool) (h : Assumptions v) : C52 v := by
  intro p6 p10 p13 p14
  have eq := h.d4
  have b8 : (v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have n8 : (!v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  simp only [p6, p10, p13, p14, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b53 (v : ℕ → Bool) (h : Assumptions v) : C53 v := by
  intro p6 p10 p13 p15
  have eq := h.d4
  have b8 : (v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have n8 : (!v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p6, p10, p13, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b54 (v : ℕ → Bool) (h : Assumptions v) : C54 v := by
  intro p6 p10 p14 p15
  have eq := h.d4
  have b8 : (v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have n8 : (!v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  simp only [p6, p10, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b55 (v : ℕ → Bool) (h : Assumptions v) : C55 v := by
  intro p6 p13 p14 p15
  have eq := h.d4
  have b8 : (v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have n8 : (!v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  simp only [p6, p13, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b57 (v : ℕ → Bool) (h : Assumptions v) : C57 v := by
  intro p8 p10 p13 p15
  have eq := h.d4
  have b6 : (v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have n6 : (!v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p8, p10, p13, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b58 (v : ℕ → Bool) (h : Assumptions v) : C58 v := by
  intro p8 p10 p14 p15
  have eq := h.d4
  have b6 : (v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have n6 : (!v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  simp only [p8, p10, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b59 (v : ℕ → Bool) (h : Assumptions v) : C59 v := by
  intro p8 p13 p14 p15
  have eq := h.d4
  have b6 : (v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have n6 : (!v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have b10 : (v 10).toNat ≤ 1 := by cases v 10 <;> decide
  have n10 : (!v 10).toNat ≤ 1 := by cases v 10 <;> decide
  simp only [p8, p13, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b60 (v : ℕ → Bool) (h : Assumptions v) : C60 v := by
  intro p10 p13 p14 p15
  have eq := h.d4
  have b6 : (v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have n6 : (!v 6).toNat ≤ 1 := by cases v 6 <;> decide
  have b8 : (v 8).toNat ≤ 1 := by cases v 8 <;> decide
  have n8 : (!v 8).toNat ≤ 1 := by cases v 8 <;> decide
  simp only [p10, p13, p14, p15, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b75 (v : ℕ → Bool) (h : Assumptions v) : C75 v := by
  intro p13 p16 p17 p18
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p13, p16, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b76 (v : ℕ → Bool) (h : Assumptions v) : C76 v := by
  intro p9 p11 p13 p16
  have eq := h.d5
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  simp only [p9, p11, p13, p16, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b77 (v : ℕ → Bool) (h : Assumptions v) : C77 v := by
  intro p9 p11 p13 p17
  have eq := h.d5
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  simp only [p9, p11, p13, p17, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b79 (v : ℕ → Bool) (h : Assumptions v) : C79 v := by
  intro p9 p11 p16 p17
  have eq := h.d5
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  simp only [p9, p11, p16, p17, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b80 (v : ℕ → Bool) (h : Assumptions v) : C80 v := by
  intro p9 p11 p16 p18
  have eq := h.d5
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  simp only [p9, p11, p16, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b81 (v : ℕ → Bool) (h : Assumptions v) : C81 v := by
  intro p9 p11 p17 p18
  have eq := h.d5
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p9, p11, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b82 (v : ℕ → Bool) (h : Assumptions v) : C82 v := by
  intro p9 p13 p16 p17
  have eq := h.d5
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  simp only [p9, p13, p16, p17, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b83 (v : ℕ → Bool) (h : Assumptions v) : C83 v := by
  intro p9 p13 p16 p18
  have eq := h.d5
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  simp only [p9, p13, p16, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b84 (v : ℕ → Bool) (h : Assumptions v) : C84 v := by
  intro p9 p13 p17 p18
  have eq := h.d5
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p9, p13, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b85 (v : ℕ → Bool) (h : Assumptions v) : C85 v := by
  intro p9 p16 p17 p18
  have eq := h.d5
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  simp only [p9, p16, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b86 (v : ℕ → Bool) (h : Assumptions v) : C86 v := by
  intro p11 p13 p16 p17
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  simp only [p11, p13, p16, p17, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b87 (v : ℕ → Bool) (h : Assumptions v) : C87 v := by
  intro p11 p13 p16 p18
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  simp only [p11, p13, p16, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b88 (v : ℕ → Bool) (h : Assumptions v) : C88 v := by
  intro p11 p13 p17 p18
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p11, p13, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b89 (v : ℕ → Bool) (h : Assumptions v) : C89 v := by
  intro p11 p16 p17 p18
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b13 : (v 13).toNat ≤ 1 := by cases v 13 <;> decide
  have n13 : (!v 13).toNat ≤ 1 := by cases v 13 <;> decide
  simp only [p11, p16, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b90 (v : ℕ → Bool) (h : Assumptions v) : C90 v := by
  intro p13 p16 p17 p18
  have eq := h.d5
  have b9 : (v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have n9 : (!v 9).toNat ≤ 1 := by cases v 9 <;> decide
  have b11 : (v 11).toNat ≤ 1 := by cases v 11 <;> decide
  have n11 : (!v 11).toNat ≤ 1 := by cases v 11 <;> decide
  simp only [p13, p16, p17, p18, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b91 (v : ℕ → Bool) (h : Assumptions v) : C91 v := by
  intro p12 p14 p16 p19
  have eq := h.d6
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p14, p16, p19, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b92 (v : ℕ → Bool) (h : Assumptions v) : C92 v := by
  intro p12 p14 p16 p20
  have eq := h.d6
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p14, p16, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b93 (v : ℕ → Bool) (h : Assumptions v) : C93 v := by
  intro p12 p14 p16 p21
  have eq := h.d6
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p12, p14, p16, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b96 (v : ℕ → Bool) (h : Assumptions v) : C96 v := by
  intro p12 p14 p20 p21
  have eq := h.d6
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p12, p14, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b97 (v : ℕ → Bool) (h : Assumptions v) : C97 v := by
  intro p12 p16 p19 p20
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p16, p19, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b99 (v : ℕ → Bool) (h : Assumptions v) : C99 v := by
  intro p12 p16 p20 p21
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p12, p16, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b101 (v : ℕ → Bool) (h : Assumptions v) : C101 v := by
  intro p14 p16 p19 p20
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p14, p16, p19, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b102 (v : ℕ → Bool) (h : Assumptions v) : C102 v := by
  intro p14 p16 p19 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p14, p16, p19, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b103 (v : ℕ → Bool) (h : Assumptions v) : C103 v := by
  intro p14 p16 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p14, p16, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b104 (v : ℕ → Bool) (h : Assumptions v) : C104 v := by
  intro p14 p19 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p14, p19, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b105 (v : ℕ → Bool) (h : Assumptions v) : C105 v := by
  intro p16 p19 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p16, p19, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b106 (v : ℕ → Bool) (h : Assumptions v) : C106 v := by
  intro p12 p14 p16 p19
  have eq := h.d6
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p14, p16, p19, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b108 (v : ℕ → Bool) (h : Assumptions v) : C108 v := by
  intro p12 p14 p16 p21
  have eq := h.d6
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p12, p14, p16, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b109 (v : ℕ → Bool) (h : Assumptions v) : C109 v := by
  intro p12 p14 p19 p20
  have eq := h.d6
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p14, p19, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b110 (v : ℕ → Bool) (h : Assumptions v) : C110 v := by
  intro p12 p14 p19 p21
  have eq := h.d6
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p12, p14, p19, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b111 (v : ℕ → Bool) (h : Assumptions v) : C111 v := by
  intro p12 p14 p20 p21
  have eq := h.d6
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p12, p14, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b112 (v : ℕ → Bool) (h : Assumptions v) : C112 v := by
  intro p12 p16 p19 p20
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p12, p16, p19, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b113 (v : ℕ → Bool) (h : Assumptions v) : C113 v := by
  intro p12 p16 p19 p21
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p12, p16, p19, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b114 (v : ℕ → Bool) (h : Assumptions v) : C114 v := by
  intro p12 p16 p20 p21
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p12, p16, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b115 (v : ℕ → Bool) (h : Assumptions v) : C115 v := by
  intro p12 p19 p20 p21
  have eq := h.d6
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p12, p19, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b116 (v : ℕ → Bool) (h : Assumptions v) : C116 v := by
  intro p14 p16 p19 p20
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  simp only [p14, p16, p19, p20, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b117 (v : ℕ → Bool) (h : Assumptions v) : C117 v := by
  intro p14 p16 p19 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p14, p16, p19, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b118 (v : ℕ → Bool) (h : Assumptions v) : C118 v := by
  intro p14 p16 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p14, p16, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b119 (v : ℕ → Bool) (h : Assumptions v) : C119 v := by
  intro p14 p19 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b16 : (v 16).toNat ≤ 1 := by cases v 16 <;> decide
  have n16 : (!v 16).toNat ≤ 1 := by cases v 16 <;> decide
  simp only [p14, p19, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b120 (v : ℕ → Bool) (h : Assumptions v) : C120 v := by
  intro p16 p19 p20 p21
  have eq := h.d6
  have b12 : (v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have n12 : (!v 12).toNat ≤ 1 := by cases v 12 <;> decide
  have b14 : (v 14).toNat ≤ 1 := by cases v 14 <;> decide
  have n14 : (!v 14).toNat ≤ 1 := by cases v 14 <;> decide
  simp only [p16, p19, p20, p21, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b121 (v : ℕ → Bool) (h : Assumptions v) : C121 v := by
  intro p15 p17 p19 p22
  have eq := h.d7
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p19, p22, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b122 (v : ℕ → Bool) (h : Assumptions v) : C122 v := by
  intro p15 p17 p19 p23
  have eq := h.d7
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p19, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b123 (v : ℕ → Bool) (h : Assumptions v) : C123 v := by
  intro p15 p17 p19 p24
  have eq := h.d7
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p17, p19, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b124 (v : ℕ → Bool) (h : Assumptions v) : C124 v := by
  intro p15 p17 p22 p23
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b125 (v : ℕ → Bool) (h : Assumptions v) : C125 v := by
  intro p15 p17 p22 p24
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p17, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b126 (v : ℕ → Bool) (h : Assumptions v) : C126 v := by
  intro p15 p17 p23 p24
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p15, p17, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b127 (v : ℕ → Bool) (h : Assumptions v) : C127 v := by
  intro p15 p19 p22 p23
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p19, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b128 (v : ℕ → Bool) (h : Assumptions v) : C128 v := by
  intro p15 p19 p22 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p19, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b129 (v : ℕ → Bool) (h : Assumptions v) : C129 v := by
  intro p15 p19 p23 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p15, p19, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b130 (v : ℕ → Bool) (h : Assumptions v) : C130 v := by
  intro p15 p22 p23 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p15, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b131 (v : ℕ → Bool) (h : Assumptions v) : C131 v := by
  intro p17 p19 p22 p23
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p17, p19, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b132 (v : ℕ → Bool) (h : Assumptions v) : C132 v := by
  intro p17 p19 p22 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p17, p19, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b133 (v : ℕ → Bool) (h : Assumptions v) : C133 v := by
  intro p17 p19 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p17, p19, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b134 (v : ℕ → Bool) (h : Assumptions v) : C134 v := by
  intro p17 p22 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p17, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b135 (v : ℕ → Bool) (h : Assumptions v) : C135 v := by
  intro p19 p22 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  simp only [p19, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b136 (v : ℕ → Bool) (h : Assumptions v) : C136 v := by
  intro p15 p17 p19 p22
  have eq := h.d7
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p19, p22, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b137 (v : ℕ → Bool) (h : Assumptions v) : C137 v := by
  intro p15 p17 p19 p23
  have eq := h.d7
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p19, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b138 (v : ℕ → Bool) (h : Assumptions v) : C138 v := by
  intro p15 p17 p19 p24
  have eq := h.d7
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p17, p19, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b139 (v : ℕ → Bool) (h : Assumptions v) : C139 v := by
  intro p15 p17 p22 p23
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p17, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b140 (v : ℕ → Bool) (h : Assumptions v) : C140 v := by
  intro p15 p17 p22 p24
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p17, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b141 (v : ℕ → Bool) (h : Assumptions v) : C141 v := by
  intro p15 p17 p23 p24
  have eq := h.d7
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p15, p17, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b142 (v : ℕ → Bool) (h : Assumptions v) : C142 v := by
  intro p15 p19 p22 p23
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p15, p19, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b143 (v : ℕ → Bool) (h : Assumptions v) : C143 v := by
  intro p15 p19 p22 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p15, p19, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b144 (v : ℕ → Bool) (h : Assumptions v) : C144 v := by
  intro p15 p19 p23 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p15, p19, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b145 (v : ℕ → Bool) (h : Assumptions v) : C145 v := by
  intro p15 p22 p23 p24
  have eq := h.d7
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p15, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b146 (v : ℕ → Bool) (h : Assumptions v) : C146 v := by
  intro p17 p19 p22 p23
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b24 : (v 24).toNat ≤ 1 := by cases v 24 <;> decide
  have n24 : (!v 24).toNat ≤ 1 := by cases v 24 <;> decide
  simp only [p17, p19, p22, p23, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b147 (v : ℕ → Bool) (h : Assumptions v) : C147 v := by
  intro p17 p19 p22 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p17, p19, p22, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b148 (v : ℕ → Bool) (h : Assumptions v) : C148 v := by
  intro p17 p19 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p17, p19, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b149 (v : ℕ → Bool) (h : Assumptions v) : C149 v := by
  intro p17 p22 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b19 : (v 19).toNat ≤ 1 := by cases v 19 <;> decide
  have n19 : (!v 19).toNat ≤ 1 := by cases v 19 <;> decide
  simp only [p17, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b150 (v : ℕ → Bool) (h : Assumptions v) : C150 v := by
  intro p19 p22 p23 p24
  have eq := h.d7
  have b15 : (v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have n15 : (!v 15).toNat ≤ 1 := by cases v 15 <;> decide
  have b17 : (v 17).toNat ≤ 1 := by cases v 17 <;> decide
  have n17 : (!v 17).toNat ≤ 1 := by cases v 17 <;> decide
  simp only [p19, p22, p23, p24, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b151 (v : ℕ → Bool) (h : Assumptions v) : C151 v := by
  intro p18 p20 p22 p25
  have eq := h.d8
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p20, p22, p25, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b152 (v : ℕ → Bool) (h : Assumptions v) : C152 v := by
  intro p18 p20 p22 p26
  have eq := h.d8
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p20, p22, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b153 (v : ℕ → Bool) (h : Assumptions v) : C153 v := by
  intro p18 p20 p22 p27
  have eq := h.d8
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p18, p20, p22, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b161 (v : ℕ → Bool) (h : Assumptions v) : C161 v := by
  intro p20 p22 p25 p26
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p20, p22, p25, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b162 (v : ℕ → Bool) (h : Assumptions v) : C162 v := by
  intro p20 p22 p25 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p20, p22, p25, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b163 (v : ℕ → Bool) (h : Assumptions v) : C163 v := by
  intro p20 p22 p26 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p20, p22, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b166 (v : ℕ → Bool) (h : Assumptions v) : C166 v := by
  intro p18 p20 p22 p25
  have eq := h.d8
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p20, p22, p25, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b167 (v : ℕ → Bool) (h : Assumptions v) : C167 v := by
  intro p18 p20 p22 p26
  have eq := h.d8
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p20, p22, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b168 (v : ℕ → Bool) (h : Assumptions v) : C168 v := by
  intro p18 p20 p22 p27
  have eq := h.d8
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p18, p20, p22, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b169 (v : ℕ → Bool) (h : Assumptions v) : C169 v := by
  intro p18 p20 p25 p26
  have eq := h.d8
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p20, p25, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b170 (v : ℕ → Bool) (h : Assumptions v) : C170 v := by
  intro p18 p20 p25 p27
  have eq := h.d8
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p18, p20, p25, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b171 (v : ℕ → Bool) (h : Assumptions v) : C171 v := by
  intro p18 p20 p26 p27
  have eq := h.d8
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p18, p20, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b172 (v : ℕ → Bool) (h : Assumptions v) : C172 v := by
  intro p18 p22 p25 p26
  have eq := h.d8
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p18, p22, p25, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b173 (v : ℕ → Bool) (h : Assumptions v) : C173 v := by
  intro p18 p22 p25 p27
  have eq := h.d8
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p18, p22, p25, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b174 (v : ℕ → Bool) (h : Assumptions v) : C174 v := by
  intro p18 p22 p26 p27
  have eq := h.d8
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p18, p22, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b176 (v : ℕ → Bool) (h : Assumptions v) : C176 v := by
  intro p20 p22 p25 p26
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b27 : (v 27).toNat ≤ 1 := by cases v 27 <;> decide
  have n27 : (!v 27).toNat ≤ 1 := by cases v 27 <;> decide
  simp only [p20, p22, p25, p26, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b177 (v : ℕ → Bool) (h : Assumptions v) : C177 v := by
  intro p20 p22 p25 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  simp only [p20, p22, p25, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b178 (v : ℕ → Bool) (h : Assumptions v) : C178 v := by
  intro p20 p22 p26 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p20, p22, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b179 (v : ℕ → Bool) (h : Assumptions v) : C179 v := by
  intro p20 p25 p26 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b22 : (v 22).toNat ≤ 1 := by cases v 22 <;> decide
  have n22 : (!v 22).toNat ≤ 1 := by cases v 22 <;> decide
  simp only [p20, p25, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b180 (v : ℕ → Bool) (h : Assumptions v) : C180 v := by
  intro p22 p25 p26 p27
  have eq := h.d8
  have b18 : (v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have n18 : (!v 18).toNat ≤ 1 := by cases v 18 <;> decide
  have b20 : (v 20).toNat ≤ 1 := by cases v 20 <;> decide
  have n20 : (!v 20).toNat ≤ 1 := by cases v 20 <;> decide
  simp only [p22, p25, p26, p27, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b181 (v : ℕ → Bool) (h : Assumptions v) : C181 v := by
  intro p21 p23 p25 p28
  have eq := h.d9
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p21, p23, p25, p28, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b188 (v : ℕ → Bool) (h : Assumptions v) : C188 v := by
  intro p21 p25 p28 p30
  have eq := h.d9
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  simp only [p21, p25, p28, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b196 (v : ℕ → Bool) (h : Assumptions v) : C196 v := by
  intro p21 p23 p25 p28
  have eq := h.d9
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p21, p23, p25, p28, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b197 (v : ℕ → Bool) (h : Assumptions v) : C197 v := by
  intro p21 p23 p25 p29
  have eq := h.d9
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p21, p23, p25, p29, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b198 (v : ℕ → Bool) (h : Assumptions v) : C198 v := by
  intro p21 p23 p25 p30
  have eq := h.d9
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  simp only [p21, p23, p25, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b199 (v : ℕ → Bool) (h : Assumptions v) : C199 v := by
  intro p21 p23 p28 p29
  have eq := h.d9
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p21, p23, p28, p29, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b200 (v : ℕ → Bool) (h : Assumptions v) : C200 v := by
  intro p21 p23 p28 p30
  have eq := h.d9
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  simp only [p21, p23, p28, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b201 (v : ℕ → Bool) (h : Assumptions v) : C201 v := by
  intro p21 p23 p29 p30
  have eq := h.d9
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  simp only [p21, p23, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b202 (v : ℕ → Bool) (h : Assumptions v) : C202 v := by
  intro p21 p25 p28 p29
  have eq := h.d9
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p21, p25, p28, p29, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b203 (v : ℕ → Bool) (h : Assumptions v) : C203 v := by
  intro p21 p25 p28 p30
  have eq := h.d9
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  simp only [p21, p25, p28, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b204 (v : ℕ → Bool) (h : Assumptions v) : C204 v := by
  intro p21 p25 p29 p30
  have eq := h.d9
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  simp only [p21, p25, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b205 (v : ℕ → Bool) (h : Assumptions v) : C205 v := by
  intro p21 p28 p29 p30
  have eq := h.d9
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p21, p28, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b206 (v : ℕ → Bool) (h : Assumptions v) : C206 v := by
  intro p23 p25 p28 p29
  have eq := h.d9
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have b30 : (v 30).toNat ≤ 1 := by cases v 30 <;> decide
  have n30 : (!v 30).toNat ≤ 1 := by cases v 30 <;> decide
  simp only [p23, p25, p28, p29, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b207 (v : ℕ → Bool) (h : Assumptions v) : C207 v := by
  intro p23 p25 p28 p30
  have eq := h.d9
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have b29 : (v 29).toNat ≤ 1 := by cases v 29 <;> decide
  have n29 : (!v 29).toNat ≤ 1 := by cases v 29 <;> decide
  simp only [p23, p25, p28, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b208 (v : ℕ → Bool) (h : Assumptions v) : C208 v := by
  intro p23 p25 p29 p30
  have eq := h.d9
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  simp only [p23, p25, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b209 (v : ℕ → Bool) (h : Assumptions v) : C209 v := by
  intro p23 p28 p29 p30
  have eq := h.d9
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have b25 : (v 25).toNat ≤ 1 := by cases v 25 <;> decide
  have n25 : (!v 25).toNat ≤ 1 := by cases v 25 <;> decide
  simp only [p23, p28, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b210 (v : ℕ → Bool) (h : Assumptions v) : C210 v := by
  intro p25 p28 p29 p30
  have eq := h.d9
  have b21 : (v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have n21 : (!v 21).toNat ≤ 1 := by cases v 21 <;> decide
  have b23 : (v 23).toNat ≤ 1 := by cases v 23 <;> decide
  have n23 : (!v 23).toNat ≤ 1 := by cases v 23 <;> decide
  simp only [p25, p28, p29, p30, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b226 (v : ℕ → Bool) (h : Assumptions v) : C226 v := by
  intro p24 p26 p28 p31
  have eq := h.d10
  have b32 : (v 32).toNat ≤ 1 := by cases v 32 <;> decide
  have n32 : (!v 32).toNat ≤ 1 := by cases v 32 <;> decide
  have b33 : (v 33).toNat ≤ 1 := by cases v 33 <;> decide
  have n33 : (!v 33).toNat ≤ 1 := by cases v 33 <;> decide
  simp only [p24, p26, p28, p31, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b227 (v : ℕ → Bool) (h : Assumptions v) : C227 v := by
  intro p24 p26 p28 p32
  have eq := h.d10
  have b31 : (v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have n31 : (!v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have b33 : (v 33).toNat ≤ 1 := by cases v 33 <;> decide
  have n33 : (!v 33).toNat ≤ 1 := by cases v 33 <;> decide
  simp only [p24, p26, p28, p32, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b228 (v : ℕ → Bool) (h : Assumptions v) : C228 v := by
  intro p24 p26 p28 p33
  have eq := h.d10
  have b31 : (v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have n31 : (!v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have b32 : (v 32).toNat ≤ 1 := by cases v 32 <;> decide
  have n32 : (!v 32).toNat ≤ 1 := by cases v 32 <;> decide
  simp only [p24, p26, p28, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b229 (v : ℕ → Bool) (h : Assumptions v) : C229 v := by
  intro p24 p26 p31 p32
  have eq := h.d10
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have b33 : (v 33).toNat ≤ 1 := by cases v 33 <;> decide
  have n33 : (!v 33).toNat ≤ 1 := by cases v 33 <;> decide
  simp only [p24, p26, p31, p32, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b230 (v : ℕ → Bool) (h : Assumptions v) : C230 v := by
  intro p24 p26 p31 p33
  have eq := h.d10
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have b32 : (v 32).toNat ≤ 1 := by cases v 32 <;> decide
  have n32 : (!v 32).toNat ≤ 1 := by cases v 32 <;> decide
  simp only [p24, p26, p31, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b231 (v : ℕ → Bool) (h : Assumptions v) : C231 v := by
  intro p24 p26 p32 p33
  have eq := h.d10
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have b31 : (v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have n31 : (!v 31).toNat ≤ 1 := by cases v 31 <;> decide
  simp only [p24, p26, p32, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b232 (v : ℕ → Bool) (h : Assumptions v) : C232 v := by
  intro p24 p28 p31 p32
  have eq := h.d10
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b33 : (v 33).toNat ≤ 1 := by cases v 33 <;> decide
  have n33 : (!v 33).toNat ≤ 1 := by cases v 33 <;> decide
  simp only [p24, p28, p31, p32, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b233 (v : ℕ → Bool) (h : Assumptions v) : C233 v := by
  intro p24 p28 p31 p33
  have eq := h.d10
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b32 : (v 32).toNat ≤ 1 := by cases v 32 <;> decide
  have n32 : (!v 32).toNat ≤ 1 := by cases v 32 <;> decide
  simp only [p24, p28, p31, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b234 (v : ℕ → Bool) (h : Assumptions v) : C234 v := by
  intro p24 p28 p32 p33
  have eq := h.d10
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b31 : (v 31).toNat ≤ 1 := by cases v 31 <;> decide
  have n31 : (!v 31).toNat ≤ 1 := by cases v 31 <;> decide
  simp only [p24, p28, p32, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b235 (v : ℕ → Bool) (h : Assumptions v) : C235 v := by
  intro p24 p31 p32 p33
  have eq := h.d10
  have b26 : (v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have n26 : (!v 26).toNat ≤ 1 := by cases v 26 <;> decide
  have b28 : (v 28).toNat ≤ 1 := by cases v 28 <;> decide
  have n28 : (!v 28).toNat ≤ 1 := by cases v 28 <;> decide
  simp only [p24, p31, p32, p33, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b243 (v : ℕ → Bool) (h : Assumptions v) : C243 v := by
  intro p34 p12 p3
  have eq := h.g34
  simp [p34, p12, p3] at eq
private theorem b244 (v : ℕ → Bool) (h : Assumptions v) : C244 v := by
  intro p35 p34
  have eq := h.g35
  simp [p35, p34] at eq
private theorem b248 (v : ℕ → Bool) (h : Assumptions v) : C248 v := by
  intro p36 p12 p5
  have eq := h.g36
  simp [p36, p12, p5] at eq
private theorem b251 (v : ℕ → Bool) (h : Assumptions v) : C251 v := by
  intro p37 p14 p6
  have eq := h.g37
  simp [p37, p14, p6] at eq
private theorem b252 (v : ℕ → Bool) (h : Assumptions v) : C252 v := by
  intro p38 p36
  have eq := h.g38
  simp [p38, p36] at eq
private theorem b253 (v : ℕ → Bool) (h : Assumptions v) : C253 v := by
  intro p38 p37
  have eq := h.g38
  simp [p38, p37] at eq
private theorem b257 (v : ℕ → Bool) (h : Assumptions v) : C257 v := by
  intro p39 p12 p7
  have eq := h.g39
  simp [p39, p12, p7] at eq
private theorem b260 (v : ℕ → Bool) (h : Assumptions v) : C260 v := by
  intro p40 p14 p8
  have eq := h.g40
  simp [p40, p14, p8] at eq
private theorem b263 (v : ℕ → Bool) (h : Assumptions v) : C263 v := by
  intro p41 p16 p9
  have eq := h.g41
  simp [p41, p16, p9] at eq
private theorem b264 (v : ℕ → Bool) (h : Assumptions v) : C264 v := by
  intro p42 p39
  have eq := h.g42
  simp [p42, p39] at eq
private theorem b265 (v : ℕ → Bool) (h : Assumptions v) : C265 v := by
  intro p42 p40
  have eq := h.g42
  simp [p42, p40] at eq
private theorem b266 (v : ℕ → Bool) (h : Assumptions v) : C266 v := by
  intro p42 p41
  have eq := h.g42
  simp [p42, p41] at eq
private theorem b270 (v : ℕ → Bool) (h : Assumptions v) : C270 v := by
  intro p43 p14 p10
  have eq := h.g43
  simp [p43, p14, p10] at eq
private theorem b273 (v : ℕ → Bool) (h : Assumptions v) : C273 v := by
  intro p44 p16 p11
  have eq := h.g44
  simp [p44, p16, p11] at eq
private theorem b274 (v : ℕ → Bool) (h : Assumptions v) : C274 v := by
  intro p45 p43
  have eq := h.g45
  simp [p45, p43] at eq
private theorem b275 (v : ℕ → Bool) (h : Assumptions v) : C275 v := by
  intro p45 p44
  have eq := h.g45
  simp [p45, p44] at eq
private theorem b279 (v : ℕ → Bool) (h : Assumptions v) : C279 v := by
  intro p46 p45 p12
  have eq := h.g46
  simp [p46, p45, p12] at eq
private theorem b282 (v : ℕ → Bool) (h : Assumptions v) : C282 v := by
  intro p47 p12 p10
  have eq := h.g47
  simp [p47, p12, p10] at eq
private theorem b285 (v : ℕ → Bool) (h : Assumptions v) : C285 v := by
  intro p48 p16 p13
  have eq := h.g48
  simp [p48, p16, p13] at eq
private theorem b288 (v : ℕ → Bool) (h : Assumptions v) : C288 v := by
  intro p49 p19 p15
  have eq := h.g49
  simp [p49, p19, p15] at eq
private theorem b289 (v : ℕ → Bool) (h : Assumptions v) : C289 v := by
  intro p50 p47
  have eq := h.g50
  simp [p50, p47] at eq
private theorem b290 (v : ℕ → Bool) (h : Assumptions v) : C290 v := by
  intro p50 p48
  have eq := h.g50
  simp [p50, p48] at eq
private theorem b291 (v : ℕ → Bool) (h : Assumptions v) : C291 v := by
  intro p50 p49
  have eq := h.g50
  simp [p50, p49] at eq
private theorem b295 (v : ℕ → Bool) (h : Assumptions v) : C295 v := by
  intro p51 p50 p14
  have eq := h.g51
  simp [p51, p50, p14] at eq
private theorem b298 (v : ℕ → Bool) (h : Assumptions v) : C298 v := by
  intro p52 p12 p11
  have eq := h.g52
  simp [p52, p12, p11] at eq
private theorem b301 (v : ℕ → Bool) (h : Assumptions v) : C301 v := by
  intro p53 p14 p13
  have eq := h.g53
  simp [p53, p14, p13] at eq
private theorem b304 (v : ℕ → Bool) (h : Assumptions v) : C304 v := by
  intro p54 p19 p17
  have eq := h.g54
  simp [p54, p19, p17] at eq
private theorem b307 (v : ℕ → Bool) (h : Assumptions v) : C307 v := by
  intro p55 p20 p18
  have eq := h.g55
  simp [p55, p20, p18] at eq
private theorem b308 (v : ℕ → Bool) (h : Assumptions v) : C308 v := by
  intro p56 p52
  have eq := h.g56
  simp [p56, p52] at eq
private theorem b309 (v : ℕ → Bool) (h : Assumptions v) : C309 v := by
  intro p56 p53
  have eq := h.g56
  simp [p56, p53] at eq
private theorem b310 (v : ℕ → Bool) (h : Assumptions v) : C310 v := by
  intro p56 p54
  have eq := h.g56
  simp [p56, p54] at eq
private theorem b311 (v : ℕ → Bool) (h : Assumptions v) : C311 v := by
  intro p56 p55
  have eq := h.g56
  simp [p56, p55] at eq
private theorem b314 (v : ℕ → Bool) (h : Assumptions v) : C314 v := by
  intro p57 p16
  have eq := h.g57
  simp [p57, p16] at eq
private theorem b315 (v : ℕ → Bool) (h : Assumptions v) : C315 v := by
  intro p57 p56 p16
  have eq := h.g57
  simp [p57, p56, p16] at eq
private theorem b343 (v : ℕ → Bool) (h : Assumptions v) : C343 v := by
  intro p65 p14 p15
  have eq := h.g65
  simp [p65, p14, p15] at eq
private theorem b346 (v : ℕ → Bool) (h : Assumptions v) : C346 v := by
  intro p66 p16 p17
  have eq := h.g66
  simp [p66, p16, p17] at eq
private theorem b349 (v : ℕ → Bool) (h : Assumptions v) : C349 v := by
  intro p67 p20 p22
  have eq := h.g67
  simp [p67, p20, p22] at eq
private theorem b352 (v : ℕ → Bool) (h : Assumptions v) : C352 v := by
  intro p68 p21 p23
  have eq := h.g68
  simp [p68, p21, p23] at eq
private theorem b353 (v : ℕ → Bool) (h : Assumptions v) : C353 v := by
  intro p69 p65
  have eq := h.g69
  simp [p69, p65] at eq
private theorem b354 (v : ℕ → Bool) (h : Assumptions v) : C354 v := by
  intro p69 p66
  have eq := h.g69
  simp [p69, p66] at eq
private theorem b355 (v : ℕ → Bool) (h : Assumptions v) : C355 v := by
  intro p69 p67
  have eq := h.g69
  simp [p69, p67] at eq
private theorem b356 (v : ℕ → Bool) (h : Assumptions v) : C356 v := by
  intro p69 p68
  have eq := h.g69
  simp [p69, p68] at eq
private theorem b360 (v : ℕ → Bool) (h : Assumptions v) : C360 v := by
  intro p70 p69 p19
  have eq := h.g70
  simp [p70, p69, p19] at eq
private theorem b361 (v : ℕ → Bool) (h : Assumptions v) : C361 v := by
  intro p71 p16
  have eq := h.g71
  simp [p71, p16] at eq
private theorem b363 (v : ℕ → Bool) (h : Assumptions v) : C363 v := by
  intro p71 p16 p18
  have eq := h.g71
  simp [p71, p16, p18] at eq
private theorem b364 (v : ℕ → Bool) (h : Assumptions v) : C364 v := by
  intro p72 p19
  have eq := h.g72
  simp [p72, p19] at eq
private theorem b366 (v : ℕ → Bool) (h : Assumptions v) : C366 v := by
  intro p72 p19 p22
  have eq := h.g72
  simp [p72, p19, p22] at eq
private theorem b368 (v : ℕ → Bool) (h : Assumptions v) : C368 v := by
  intro p73 p25
  have eq := h.g73
  simp [p73, p25] at eq
private theorem b369 (v : ℕ → Bool) (h : Assumptions v) : C369 v := by
  intro p73 p21 p25
  have eq := h.g73
  simp [p73, p21, p25] at eq
private theorem b370 (v : ℕ → Bool) (h : Assumptions v) : C370 v := by
  intro p74 p71
  have eq := h.g74
  simp [p74, p71] at eq
private theorem b371 (v : ℕ → Bool) (h : Assumptions v) : C371 v := by
  intro p74 p72
  have eq := h.g74
  simp [p74, p72] at eq
private theorem b372 (v : ℕ → Bool) (h : Assumptions v) : C372 v := by
  intro p74 p73
  have eq := h.g74
  simp [p74, p73] at eq
private theorem b373 (v : ℕ → Bool) (h : Assumptions v) : C373 v := by
  intro p74 p71 p72 p73
  have eq := h.g74
  simp [p74, p71, p72, p73] at eq
private theorem b376 (v : ℕ → Bool) (h : Assumptions v) : C376 v := by
  intro p75 p74 p20
  have eq := h.g75
  simp [p75, p74, p20] at eq
private theorem b379 (v : ℕ → Bool) (h : Assumptions v) : C379 v := by
  intro p76 p19 p23
  have eq := h.g76
  simp [p76, p19, p23] at eq
private theorem b382 (v : ℕ → Bool) (h : Assumptions v) : C382 v := by
  intro p77 p20 p25
  have eq := h.g77
  simp [p77, p20, p25] at eq
private theorem b383 (v : ℕ → Bool) (h : Assumptions v) : C383 v := by
  intro p78 p76
  have eq := h.g78
  simp [p78, p76] at eq
private theorem b384 (v : ℕ → Bool) (h : Assumptions v) : C384 v := by
  intro p78 p77
  have eq := h.g78
  simp [p78, p77] at eq
private theorem b388 (v : ℕ → Bool) (h : Assumptions v) : C388 v := by
  intro p79 p78 p21
  have eq := h.g79
  simp [p79, p78, p21] at eq
private theorem b389 (v : ℕ → Bool) (h : Assumptions v) : C389 v := by
  intro p80 p19
  have eq := h.g80
  simp [p80, p19] at eq
private theorem b391 (v : ℕ → Bool) (h : Assumptions v) : C391 v := by
  intro p80 p19 p24
  have eq := h.g80
  simp [p80, p19, p24] at eq
private theorem b392 (v : ℕ → Bool) (h : Assumptions v) : C392 v := by
  intro p81 p20
  have eq := h.g81
  simp [p81, p20] at eq
private theorem b394 (v : ℕ → Bool) (h : Assumptions v) : C394 v := by
  intro p81 p20 p26
  have eq := h.g81
  simp [p81, p20, p26] at eq
private theorem b396 (v : ℕ → Bool) (h : Assumptions v) : C396 v := by
  intro p82 p28
  have eq := h.g82
  simp [p82, p28] at eq
private theorem b397 (v : ℕ → Bool) (h : Assumptions v) : C397 v := by
  intro p82 p21 p28
  have eq := h.g82
  simp [p82, p21, p28] at eq
private theorem b398 (v : ℕ → Bool) (h : Assumptions v) : C398 v := by
  intro p83 p80
  have eq := h.g83
  simp [p83, p80] at eq
private theorem b399 (v : ℕ → Bool) (h : Assumptions v) : C399 v := by
  intro p83 p81
  have eq := h.g83
  simp [p83, p81] at eq
private theorem b400 (v : ℕ → Bool) (h : Assumptions v) : C400 v := by
  intro p83 p82
  have eq := h.g83
  simp [p83, p82] at eq
private theorem b401 (v : ℕ → Bool) (h : Assumptions v) : C401 v := by
  intro p83 p80 p81 p82
  have eq := h.g83
  simp [p83, p80, p81, p82] at eq
private theorem b404 (v : ℕ → Bool) (h : Assumptions v) : C404 v := by
  intro p84 p20 p27
  have eq := h.g84
  simp [p84, p20, p27] at eq
private theorem b407 (v : ℕ → Bool) (h : Assumptions v) : C407 v := by
  intro p85 p21 p29
  have eq := h.g85
  simp [p85, p21, p29] at eq
private theorem b408 (v : ℕ → Bool) (h : Assumptions v) : C408 v := by
  intro p86 p84
  have eq := h.g86
  simp [p86, p84] at eq
private theorem b409 (v : ℕ → Bool) (h : Assumptions v) : C409 v := by
  intro p86 p85
  have eq := h.g86
  simp [p86, p85] at eq
private theorem b413 (v : ℕ → Bool) (h : Assumptions v) : C413 v := by
  intro p87 p21 p30
  have eq := h.g87
  simp [p87, p21, p30] at eq
private theorem b414 (v : ℕ → Bool) (h : Assumptions v) : C414 v := by
  intro p88 p87
  have eq := h.g88
  simp [p88, p87] at eq
private theorem b420 (v : ℕ → Bool) (h : Assumptions v) : C420 v := by
  intro p35 p38 p42 p70
  have eq := h.s6
  simp only [p35, p38, p42, p70, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b421 (v : ℕ → Bool) (h : Assumptions v) : C421 v := by
  intro p35 p38 p42 p75
  have eq := h.s6
  simp only [p35, p38, p42, p75, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b458 (v : ℕ → Bool) (h : Assumptions v) : C458 v := by
  intro p35 p38 p70 p83
  have eq := h.s6
  simp only [p35, p38, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b461 (v : ℕ → Bool) (h : Assumptions v) : C461 v := by
  intro p35 p38 p75 p79
  have eq := h.s6
  simp only [p35, p38, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b502 (v : ℕ → Bool) (h : Assumptions v) : C502 v := by
  intro p35 p42 p70 p79
  have eq := h.s6
  simp only [p35, p42, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b503 (v : ℕ → Bool) (h : Assumptions v) : C503 v := by
  intro p35 p42 p70 p83
  have eq := h.s6
  simp only [p35, p42, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b506 (v : ℕ → Bool) (h : Assumptions v) : C506 v := by
  intro p35 p42 p75 p79
  have eq := h.s6
  simp only [p35, p42, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b567 (v : ℕ → Bool) (h : Assumptions v) : C567 v := by
  intro p35 p51 p70 p83
  have eq := h.s6
  simp only [p35, p51, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b570 (v : ℕ → Bool) (h : Assumptions v) : C570 v := by
  intro p35 p51 p75 p79
  have eq := h.s6
  simp only [p35, p51, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b587 (v : ℕ → Bool) (h : Assumptions v) : C587 v := by
  intro p35 p57 p70 p79
  have eq := h.s6
  simp only [p35, p57, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b588 (v : ℕ → Bool) (h : Assumptions v) : C588 v := by
  intro p35 p57 p70 p83
  have eq := h.s6
  simp only [p35, p57, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b589 (v : ℕ → Bool) (h : Assumptions v) : C589 v := by
  intro p35 p57 p70 p86
  have eq := h.s6
  simp only [p35, p57, p70, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b591 (v : ℕ → Bool) (h : Assumptions v) : C591 v := by
  intro p35 p57 p75 p79
  have eq := h.s6
  simp only [p35, p57, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b617 (v : ℕ → Bool) (h : Assumptions v) : C617 v := by
  intro p35 p70 p75 p83
  have eq := h.s6
  simp only [p35, p70, p75, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b618 (v : ℕ → Bool) (h : Assumptions v) : C618 v := by
  intro p35 p70 p75 p86
  have eq := h.s6
  simp only [p35, p70, p75, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b619 (v : ℕ → Bool) (h : Assumptions v) : C619 v := by
  intro p35 p70 p75 p88
  have eq := h.s6
  simp only [p35, p70, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b620 (v : ℕ → Bool) (h : Assumptions v) : C620 v := by
  intro p35 p70 p79 p83
  have eq := h.s6
  simp only [p35, p70, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b621 (v : ℕ → Bool) (h : Assumptions v) : C621 v := by
  intro p35 p70 p79 p86
  have eq := h.s6
  simp only [p35, p70, p79, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b623 (v : ℕ → Bool) (h : Assumptions v) : C623 v := by
  intro p35 p70 p83 p86
  have eq := h.s6
  simp only [p35, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b624 (v : ℕ → Bool) (h : Assumptions v) : C624 v := by
  intro p35 p70 p83 p88
  have eq := h.s6
  simp only [p35, p70, p83, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b625 (v : ℕ → Bool) (h : Assumptions v) : C625 v := by
  intro p35 p70 p86 p88
  have eq := h.s6
  simp only [p35, p70, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b626 (v : ℕ → Bool) (h : Assumptions v) : C626 v := by
  intro p35 p75 p79 p83
  have eq := h.s6
  simp only [p35, p75, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b632 (v : ℕ → Bool) (h : Assumptions v) : C632 v := by
  intro p35 p79 p83 p86
  have eq := h.s6
  simp only [p35, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b667 (v : ℕ → Bool) (h : Assumptions v) : C667 v := by
  intro p38 p42 p70 p79
  have eq := h.s6
  simp only [p38, p42, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b668 (v : ℕ → Bool) (h : Assumptions v) : C668 v := by
  intro p38 p42 p70 p83
  have eq := h.s6
  simp only [p38, p42, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b671 (v : ℕ → Bool) (h : Assumptions v) : C671 v := by
  intro p38 p42 p75 p79
  have eq := h.s6
  simp only [p38, p42, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b707 (v : ℕ → Bool) (h : Assumptions v) : C707 v := by
  intro p38 p46 p75 p79
  have eq := h.s6
  simp only [p38, p46, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b732 (v : ℕ → Bool) (h : Assumptions v) : C732 v := by
  intro p38 p51 p70 p83
  have eq := h.s6
  simp only [p38, p51, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b735 (v : ℕ → Bool) (h : Assumptions v) : C735 v := by
  intro p38 p51 p75 p79
  have eq := h.s6
  simp only [p38, p51, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b752 (v : ℕ → Bool) (h : Assumptions v) : C752 v := by
  intro p38 p57 p70 p79
  have eq := h.s6
  simp only [p38, p57, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b753 (v : ℕ → Bool) (h : Assumptions v) : C753 v := by
  intro p38 p57 p70 p83
  have eq := h.s6
  simp only [p38, p57, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b754 (v : ℕ → Bool) (h : Assumptions v) : C754 v := by
  intro p38 p57 p70 p86
  have eq := h.s6
  simp only [p38, p57, p70, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b756 (v : ℕ → Bool) (h : Assumptions v) : C756 v := by
  intro p38 p57 p75 p79
  have eq := h.s6
  simp only [p38, p57, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b759 (v : ℕ → Bool) (h : Assumptions v) : C759 v := by
  intro p38 p57 p75 p88
  have eq := h.s6
  simp only [p38, p57, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b782 (v : ℕ → Bool) (h : Assumptions v) : C782 v := by
  intro p38 p70 p75 p83
  have eq := h.s6
  simp only [p38, p70, p75, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b783 (v : ℕ → Bool) (h : Assumptions v) : C783 v := by
  intro p38 p70 p75 p86
  have eq := h.s6
  simp only [p38, p70, p75, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b784 (v : ℕ → Bool) (h : Assumptions v) : C784 v := by
  intro p38 p70 p75 p88
  have eq := h.s6
  simp only [p38, p70, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b786 (v : ℕ → Bool) (h : Assumptions v) : C786 v := by
  intro p38 p70 p79 p86
  have eq := h.s6
  simp only [p38, p70, p79, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b788 (v : ℕ → Bool) (h : Assumptions v) : C788 v := by
  intro p38 p70 p83 p86
  have eq := h.s6
  simp only [p38, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b789 (v : ℕ → Bool) (h : Assumptions v) : C789 v := by
  intro p38 p70 p83 p88
  have eq := h.s6
  simp only [p38, p70, p83, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b790 (v : ℕ → Bool) (h : Assumptions v) : C790 v := by
  intro p38 p70 p86 p88
  have eq := h.s6
  simp only [p38, p70, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b791 (v : ℕ → Bool) (h : Assumptions v) : C791 v := by
  intro p38 p75 p79 p83
  have eq := h.s6
  simp only [p38, p75, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b797 (v : ℕ → Bool) (h : Assumptions v) : C797 v := by
  intro p38 p79 p83 p86
  have eq := h.s6
  simp only [p38, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b823 (v : ℕ → Bool) (h : Assumptions v) : C823 v := by
  intro p42 p46 p70 p79
  have eq := h.s6
  simp only [p42, p46, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b824 (v : ℕ → Bool) (h : Assumptions v) : C824 v := by
  intro p42 p46 p70 p83
  have eq := h.s6
  simp only [p42, p46, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b825 (v : ℕ → Bool) (h : Assumptions v) : C825 v := by
  intro p42 p46 p70 p86
  have eq := h.s6
  simp only [p42, p46, p70, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b827 (v : ℕ → Bool) (h : Assumptions v) : C827 v := by
  intro p42 p46 p75 p79
  have eq := h.s6
  simp only [p42, p46, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b851 (v : ℕ → Bool) (h : Assumptions v) : C851 v := by
  intro p42 p51 p70 p79
  have eq := h.s6
  simp only [p42, p51, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b852 (v : ℕ → Bool) (h : Assumptions v) : C852 v := by
  intro p42 p51 p70 p83
  have eq := h.s6
  simp only [p42, p51, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b853 (v : ℕ → Bool) (h : Assumptions v) : C853 v := by
  intro p42 p51 p70 p86
  have eq := h.s6
  simp only [p42, p51, p70, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b855 (v : ℕ → Bool) (h : Assumptions v) : C855 v := by
  intro p42 p51 p75 p79
  have eq := h.s6
  simp only [p42, p51, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b872 (v : ℕ → Bool) (h : Assumptions v) : C872 v := by
  intro p42 p57 p70 p79
  have eq := h.s6
  simp only [p42, p57, p70, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b873 (v : ℕ → Bool) (h : Assumptions v) : C873 v := by
  intro p42 p57 p70 p83
  have eq := h.s6
  simp only [p42, p57, p70, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b874 (v : ℕ → Bool) (h : Assumptions v) : C874 v := by
  intro p42 p57 p70 p86
  have eq := h.s6
  simp only [p42, p57, p70, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b876 (v : ℕ → Bool) (h : Assumptions v) : C876 v := by
  intro p42 p57 p75 p79
  have eq := h.s6
  simp only [p42, p57, p75, p79, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b879 (v : ℕ → Bool) (h : Assumptions v) : C879 v := by
  intro p42 p57 p75 p88
  have eq := h.s6
  simp only [p42, p57, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b902 (v : ℕ → Bool) (h : Assumptions v) : C902 v := by
  intro p42 p70 p75 p83
  have eq := h.s6
  simp only [p42, p70, p75, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b903 (v : ℕ → Bool) (h : Assumptions v) : C903 v := by
  intro p42 p70 p75 p86
  have eq := h.s6
  simp only [p42, p70, p75, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b904 (v : ℕ → Bool) (h : Assumptions v) : C904 v := by
  intro p42 p70 p75 p88
  have eq := h.s6
  simp only [p42, p70, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b906 (v : ℕ → Bool) (h : Assumptions v) : C906 v := by
  intro p42 p70 p79 p86
  have eq := h.s6
  simp only [p42, p70, p79, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b908 (v : ℕ → Bool) (h : Assumptions v) : C908 v := by
  intro p42 p70 p83 p86
  have eq := h.s6
  simp only [p42, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b909 (v : ℕ → Bool) (h : Assumptions v) : C909 v := by
  intro p42 p70 p83 p88
  have eq := h.s6
  simp only [p42, p70, p83, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b910 (v : ℕ → Bool) (h : Assumptions v) : C910 v := by
  intro p42 p70 p86 p88
  have eq := h.s6
  simp only [p42, p70, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b911 (v : ℕ → Bool) (h : Assumptions v) : C911 v := by
  intro p42 p75 p79 p83
  have eq := h.s6
  simp only [p42, p75, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b917 (v : ℕ → Bool) (h : Assumptions v) : C917 v := by
  intro p42 p79 p83 p86
  have eq := h.s6
  simp only [p42, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b938 (v : ℕ → Bool) (h : Assumptions v) : C938 v := by
  intro p46 p51 p70 p88
  have eq := h.s6
  simp only [p46, p51, p70, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b992 (v : ℕ → Bool) (h : Assumptions v) : C992 v := by
  intro p46 p70 p83 p86
  have eq := h.s6
  simp only [p46, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b994 (v : ℕ → Bool) (h : Assumptions v) : C994 v := by
  intro p46 p70 p86 p88
  have eq := h.s6
  simp only [p46, p70, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b995 (v : ℕ → Bool) (h : Assumptions v) : C995 v := by
  intro p46 p75 p79 p83
  have eq := h.s6
  simp only [p46, p75, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1001 (v : ℕ → Bool) (h : Assumptions v) : C1001 v := by
  intro p46 p79 p83 p86
  have eq := h.s6
  simp only [p46, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1019 (v : ℕ → Bool) (h : Assumptions v) : C1019 v := by
  intro p51 p57 p75 p88
  have eq := h.s6
  simp only [p51, p57, p75, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1048 (v : ℕ → Bool) (h : Assumptions v) : C1048 v := by
  intro p51 p70 p83 p86
  have eq := h.s6
  simp only [p51, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1051 (v : ℕ → Bool) (h : Assumptions v) : C1051 v := by
  intro p51 p75 p79 p83
  have eq := h.s6
  simp only [p51, p75, p79, p83, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1054 (v : ℕ → Bool) (h : Assumptions v) : C1054 v := by
  intro p51 p75 p83 p86
  have eq := h.s6
  simp only [p51, p75, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1055 (v : ℕ → Bool) (h : Assumptions v) : C1055 v := by
  intro p51 p75 p83 p88
  have eq := h.s6
  simp only [p51, p75, p83, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1057 (v : ℕ → Bool) (h : Assumptions v) : C1057 v := by
  intro p51 p79 p83 p86
  have eq := h.s6
  simp only [p51, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1081 (v : ℕ → Bool) (h : Assumptions v) : C1081 v := by
  intro p57 p70 p79 p86
  have eq := h.s6
  simp only [p57, p70, p79, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1083 (v : ℕ → Bool) (h : Assumptions v) : C1083 v := by
  intro p57 p70 p83 p86
  have eq := h.s6
  simp only [p57, p70, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1085 (v : ℕ → Bool) (h : Assumptions v) : C1085 v := by
  intro p57 p70 p86 p88
  have eq := h.s6
  simp only [p57, p70, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1089 (v : ℕ → Bool) (h : Assumptions v) : C1089 v := by
  intro p57 p75 p83 p86
  have eq := h.s6
  simp only [p57, p75, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1092 (v : ℕ → Bool) (h : Assumptions v) : C1092 v := by
  intro p57 p79 p83 p86
  have eq := h.s6
  simp only [p57, p79, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1095 (v : ℕ → Bool) (h : Assumptions v) : C1095 v := by
  intro p57 p83 p86 p88
  have eq := h.s6
  simp only [p57, p83, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1119 (v : ℕ → Bool) (h : Assumptions v) : C1119 v := by
  intro p70 p75 p83 p86
  have eq := h.s6
  simp only [p70, p75, p83, p86, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1120 (v : ℕ → Bool) (h : Assumptions v) : C1120 v := by
  intro p70 p75 p83 p88
  have eq := h.s6
  simp only [p70, p75, p83, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1129 (v : ℕ → Bool) (h : Assumptions v) : C1129 v := by
  intro p75 p83 p86 p88
  have eq := h.s6
  simp only [p75, p83, p86, p88, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1209 (v : ℕ → Bool) (h : Assumptions v) : C1209 v := by
  intro p89 p15
  have eq := h.g89
  simp [p89, p15] at eq
private theorem b1211 (v : ℕ → Bool) (h : Assumptions v) : C1211 v := by
  intro p89 p15 p6
  have eq := h.g89
  simp [p89, p15, p6] at eq
private theorem b1212 (v : ℕ → Bool) (h : Assumptions v) : C1212 v := by
  intro p90 p89
  have eq := h.g90
  simp [p90, p89] at eq
private theorem b1213 (v : ℕ → Bool) (h : Assumptions v) : C1213 v := by
  intro p90 p89
  have eq := h.g90
  simp [p90, p89] at eq
private theorem b1214 (v : ℕ → Bool) (h : Assumptions v) : C1214 v := by
  intro p91 p15
  have eq := h.g91
  simp [p91, p15] at eq
private theorem b1216 (v : ℕ → Bool) (h : Assumptions v) : C1216 v := by
  intro p91 p15 p8
  have eq := h.g91
  simp [p91, p15, p8] at eq
private theorem b1217 (v : ℕ → Bool) (h : Assumptions v) : C1217 v := by
  intro p92 p17
  have eq := h.g92
  simp [p92, p17] at eq
private theorem b1219 (v : ℕ → Bool) (h : Assumptions v) : C1219 v := by
  intro p92 p17 p9
  have eq := h.g92
  simp [p92, p17, p9] at eq
private theorem b1220 (v : ℕ → Bool) (h : Assumptions v) : C1220 v := by
  intro p93 p91
  have eq := h.g93
  simp [p93, p91] at eq
private theorem b1221 (v : ℕ → Bool) (h : Assumptions v) : C1221 v := by
  intro p93 p92
  have eq := h.g93
  simp [p93, p92] at eq
private theorem b1222 (v : ℕ → Bool) (h : Assumptions v) : C1222 v := by
  intro p93 p91 p92
  have eq := h.g93
  simp [p93, p91, p92] at eq
private theorem b1223 (v : ℕ → Bool) (h : Assumptions v) : C1223 v := by
  intro p94 p15
  have eq := h.g94
  simp [p94, p15] at eq
private theorem b1225 (v : ℕ → Bool) (h : Assumptions v) : C1225 v := by
  intro p94 p15 p10
  have eq := h.g94
  simp [p94, p15, p10] at eq
private theorem b1226 (v : ℕ → Bool) (h : Assumptions v) : C1226 v := by
  intro p95 p17
  have eq := h.g95
  simp [p95, p17] at eq
private theorem b1228 (v : ℕ → Bool) (h : Assumptions v) : C1228 v := by
  intro p95 p17 p11
  have eq := h.g95
  simp [p95, p17, p11] at eq
private theorem b1229 (v : ℕ → Bool) (h : Assumptions v) : C1229 v := by
  intro p96 p19
  have eq := h.g96
  simp [p96, p19] at eq
private theorem b1230 (v : ℕ → Bool) (h : Assumptions v) : C1230 v := by
  intro p96 p12
  have eq := h.g96
  simp [p96, p12] at eq
private theorem b1231 (v : ℕ → Bool) (h : Assumptions v) : C1231 v := by
  intro p96 p19 p12
  have eq := h.g96
  simp [p96, p19, p12] at eq
private theorem b1232 (v : ℕ → Bool) (h : Assumptions v) : C1232 v := by
  intro p97 p94
  have eq := h.g97
  simp [p97, p94] at eq
private theorem b1233 (v : ℕ → Bool) (h : Assumptions v) : C1233 v := by
  intro p97 p95
  have eq := h.g97
  simp [p97, p95] at eq
private theorem b1234 (v : ℕ → Bool) (h : Assumptions v) : C1234 v := by
  intro p97 p96
  have eq := h.g97
  simp [p97, p96] at eq
private theorem b1235 (v : ℕ → Bool) (h : Assumptions v) : C1235 v := by
  intro p97 p94 p95 p96
  have eq := h.g97
  simp [p97, p94, p95, p96] at eq
private theorem b1236 (v : ℕ → Bool) (h : Assumptions v) : C1236 v := by
  intro p98 p17
  have eq := h.g98
  simp [p98, p17] at eq
private theorem b1238 (v : ℕ → Bool) (h : Assumptions v) : C1238 v := by
  intro p98 p17 p13
  have eq := h.g98
  simp [p98, p17, p13] at eq
private theorem b1239 (v : ℕ → Bool) (h : Assumptions v) : C1239 v := by
  intro p99 p19
  have eq := h.g99
  simp [p99, p19] at eq
private theorem b1241 (v : ℕ → Bool) (h : Assumptions v) : C1241 v := by
  intro p99 p19 p14
  have eq := h.g99
  simp [p99, p19, p14] at eq
private theorem b1242 (v : ℕ → Bool) (h : Assumptions v) : C1242 v := by
  intro p100 p98
  have eq := h.g100
  simp [p100, p98] at eq
private theorem b1243 (v : ℕ → Bool) (h : Assumptions v) : C1243 v := by
  intro p100 p99
  have eq := h.g100
  simp [p100, p99] at eq
private theorem b1244 (v : ℕ → Bool) (h : Assumptions v) : C1244 v := by
  intro p100 p98 p99
  have eq := h.g100
  simp [p100, p98, p99] at eq
private theorem b1245 (v : ℕ → Bool) (h : Assumptions v) : C1245 v := by
  intro p101 p100
  have eq := h.g101
  simp [p101, p100] at eq
private theorem b1247 (v : ℕ → Bool) (h : Assumptions v) : C1247 v := by
  intro p101 p100 p15
  have eq := h.g101
  simp [p101, p100, p15] at eq
private theorem b1248 (v : ℕ → Bool) (h : Assumptions v) : C1248 v := by
  intro p102 p15
  have eq := h.g102
  simp [p102, p15] at eq
private theorem b1250 (v : ℕ → Bool) (h : Assumptions v) : C1250 v := by
  intro p102 p15 p13
  have eq := h.g102
  simp [p102, p15, p13] at eq
private theorem b1251 (v : ℕ → Bool) (h : Assumptions v) : C1251 v := by
  intro p103 p19
  have eq := h.g103
  simp [p103, p19] at eq
private theorem b1253 (v : ℕ → Bool) (h : Assumptions v) : C1253 v := by
  intro p103 p19 p16
  have eq := h.g103
  simp [p103, p19, p16] at eq
private theorem b1255 (v : ℕ → Bool) (h : Assumptions v) : C1255 v := by
  intro p104 p18
  have eq := h.g104
  simp [p104, p18] at eq
private theorem b1256 (v : ℕ → Bool) (h : Assumptions v) : C1256 v := by
  intro p104 p22 p18
  have eq := h.g104
  simp [p104, p22, p18] at eq
private theorem b1257 (v : ℕ → Bool) (h : Assumptions v) : C1257 v := by
  intro p105 p102
  have eq := h.g105
  simp [p105, p102] at eq
private theorem b1258 (v : ℕ → Bool) (h : Assumptions v) : C1258 v := by
  intro p105 p103
  have eq := h.g105
  simp [p105, p103] at eq
private theorem b1259 (v : ℕ → Bool) (h : Assumptions v) : C1259 v := by
  intro p105 p104
  have eq := h.g105
  simp [p105, p104] at eq
private theorem b1260 (v : ℕ → Bool) (h : Assumptions v) : C1260 v := by
  intro p105 p102 p103 p104
  have eq := h.g105
  simp [p105, p102, p103, p104] at eq
private theorem b1261 (v : ℕ → Bool) (h : Assumptions v) : C1261 v := by
  intro p106 p105
  have eq := h.g106
  simp [p106, p105] at eq
private theorem b1263 (v : ℕ → Bool) (h : Assumptions v) : C1263 v := by
  intro p106 p105 p17
  have eq := h.g106
  simp [p106, p105, p17] at eq
private theorem b1264 (v : ℕ → Bool) (h : Assumptions v) : C1264 v := by
  intro p107 p15
  have eq := h.g107
  simp [p107, p15] at eq
private theorem b1265 (v : ℕ → Bool) (h : Assumptions v) : C1265 v := by
  intro p107 p14
  have eq := h.g107
  simp [p107, p14] at eq
private theorem b1266 (v : ℕ → Bool) (h : Assumptions v) : C1266 v := by
  intro p107 p15 p14
  have eq := h.g107
  simp [p107, p15, p14] at eq
private theorem b1267 (v : ℕ → Bool) (h : Assumptions v) : C1267 v := by
  intro p108 p17
  have eq := h.g108
  simp [p108, p17] at eq
private theorem b1268 (v : ℕ → Bool) (h : Assumptions v) : C1268 v := by
  intro p108 p16
  have eq := h.g108
  simp [p108, p16] at eq
private theorem b1269 (v : ℕ → Bool) (h : Assumptions v) : C1269 v := by
  intro p108 p17 p16
  have eq := h.g108
  simp [p108, p17, p16] at eq
private theorem b1270 (v : ℕ → Bool) (h : Assumptions v) : C1270 v := by
  intro p109 p22
  have eq := h.g109
  simp [p109, p22] at eq
private theorem b1271 (v : ℕ → Bool) (h : Assumptions v) : C1271 v := by
  intro p109 p20
  have eq := h.g109
  simp [p109, p20] at eq
private theorem b1272 (v : ℕ → Bool) (h : Assumptions v) : C1272 v := by
  intro p109 p22 p20
  have eq := h.g109
  simp [p109, p22, p20] at eq
private theorem b1273 (v : ℕ → Bool) (h : Assumptions v) : C1273 v := by
  intro p110 p23
  have eq := h.g110
  simp [p110, p23] at eq
private theorem b1274 (v : ℕ → Bool) (h : Assumptions v) : C1274 v := by
  intro p110 p21
  have eq := h.g110
  simp [p110, p21] at eq
private theorem b1275 (v : ℕ → Bool) (h : Assumptions v) : C1275 v := by
  intro p110 p23 p21
  have eq := h.g110
  simp [p110, p23, p21] at eq
private theorem b1276 (v : ℕ → Bool) (h : Assumptions v) : C1276 v := by
  intro p111 p107
  have eq := h.g111
  simp [p111, p107] at eq
private theorem b1277 (v : ℕ → Bool) (h : Assumptions v) : C1277 v := by
  intro p111 p108
  have eq := h.g111
  simp [p111, p108] at eq
private theorem b1278 (v : ℕ → Bool) (h : Assumptions v) : C1278 v := by
  intro p111 p109
  have eq := h.g111
  simp [p111, p109] at eq
private theorem b1279 (v : ℕ → Bool) (h : Assumptions v) : C1279 v := by
  intro p111 p110
  have eq := h.g111
  simp [p111, p110] at eq
private theorem b1280 (v : ℕ → Bool) (h : Assumptions v) : C1280 v := by
  intro p111 p107 p108 p109 p110
  have eq := h.g111
  simp [p111, p107, p108, p109, p110] at eq
private theorem b1281 (v : ℕ → Bool) (h : Assumptions v) : C1281 v := by
  intro p112 p111
  have eq := h.g112
  simp [p112, p111] at eq
private theorem b1283 (v : ℕ → Bool) (h : Assumptions v) : C1283 v := by
  intro p112 p111 p19
  have eq := h.g112
  simp [p112, p111, p19] at eq
private theorem b1284 (v : ℕ → Bool) (h : Assumptions v) : C1284 v := by
  intro p113 p15
  have eq := h.g113
  simp [p113, p15] at eq
private theorem b1287 (v : ℕ → Bool) (h : Assumptions v) : C1287 v := by
  intro p114 p17
  have eq := h.g114
  simp [p114, p17] at eq
private theorem b1290 (v : ℕ → Bool) (h : Assumptions v) : C1290 v := by
  intro p115 p19
  have eq := h.g115
  simp [p115, p19] at eq
private theorem b1294 (v : ℕ → Bool) (h : Assumptions v) : C1294 v := by
  intro p116 p22
  have eq := h.g116
  simp [p116, p22] at eq
private theorem b1297 (v : ℕ → Bool) (h : Assumptions v) : C1297 v := by
  intro p117 p23
  have eq := h.g117
  simp [p117, p23] at eq
private theorem b1300 (v : ℕ → Bool) (h : Assumptions v) : C1300 v := by
  intro p118 p24
  have eq := h.g118
  simp [p118, p24] at eq
private theorem b1308 (v : ℕ → Bool) (h : Assumptions v) : C1308 v := by
  intro p119 p113 p114 p115 p116 p117 p118
  have eq := h.g119
  simp [p119, p113, p114, p115, p116, p117, p118] at eq
private theorem b1309 (v : ℕ → Bool) (h : Assumptions v) : C1309 v := by
  intro p120 p17
  have eq := h.g120
  simp [p120, p17] at eq
private theorem b1310 (v : ℕ → Bool) (h : Assumptions v) : C1310 v := by
  intro p120 p18
  have eq := h.g120
  simp [p120, p18] at eq
private theorem b1311 (v : ℕ → Bool) (h : Assumptions v) : C1311 v := by
  intro p120 p17 p18
  have eq := h.g120
  simp [p120, p17, p18] at eq
private theorem b1312 (v : ℕ → Bool) (h : Assumptions v) : C1312 v := by
  intro p121 p19
  have eq := h.g121
  simp [p121, p19] at eq
private theorem b1313 (v : ℕ → Bool) (h : Assumptions v) : C1313 v := by
  intro p121 p20
  have eq := h.g121
  simp [p121, p20] at eq
private theorem b1314 (v : ℕ → Bool) (h : Assumptions v) : C1314 v := by
  intro p121 p19 p20
  have eq := h.g121
  simp [p121, p19, p20] at eq
private theorem b1315 (v : ℕ → Bool) (h : Assumptions v) : C1315 v := by
  intro p122 p23
  have eq := h.g122
  simp [p122, p23] at eq
private theorem b1317 (v : ℕ → Bool) (h : Assumptions v) : C1317 v := by
  intro p122 p23 p25
  have eq := h.g122
  simp [p122, p23, p25] at eq
private theorem b1318 (v : ℕ → Bool) (h : Assumptions v) : C1318 v := by
  intro p123 p24
  have eq := h.g123
  simp [p123, p24] at eq
private theorem b1320 (v : ℕ → Bool) (h : Assumptions v) : C1320 v := by
  intro p123 p24 p26
  have eq := h.g123
  simp [p123, p24, p26] at eq
private theorem b1321 (v : ℕ → Bool) (h : Assumptions v) : C1321 v := by
  intro p124 p120
  have eq := h.g124
  simp [p124, p120] at eq
private theorem b1322 (v : ℕ → Bool) (h : Assumptions v) : C1322 v := by
  intro p124 p121
  have eq := h.g124
  simp [p124, p121] at eq
private theorem b1323 (v : ℕ → Bool) (h : Assumptions v) : C1323 v := by
  intro p124 p122
  have eq := h.g124
  simp [p124, p122] at eq
private theorem b1324 (v : ℕ → Bool) (h : Assumptions v) : C1324 v := by
  intro p124 p123
  have eq := h.g124
  simp [p124, p123] at eq
private theorem b1325 (v : ℕ → Bool) (h : Assumptions v) : C1325 v := by
  intro p124 p120 p121 p122 p123
  have eq := h.g124
  simp [p124, p120, p121, p122, p123] at eq
private theorem b1327 (v : ℕ → Bool) (h : Assumptions v) : C1327 v := by
  intro p125 p22
  have eq := h.g125
  simp [p125, p22] at eq
private theorem b1328 (v : ℕ → Bool) (h : Assumptions v) : C1328 v := by
  intro p125 p124 p22
  have eq := h.g125
  simp [p125, p124, p22] at eq
private theorem b1329 (v : ℕ → Bool) (h : Assumptions v) : C1329 v := by
  intro p126 p19
  have eq := h.g126
  simp [p126, p19] at eq
private theorem b1330 (v : ℕ → Bool) (h : Assumptions v) : C1330 v := by
  intro p126 p21
  have eq := h.g126
  simp [p126, p21] at eq
private theorem b1331 (v : ℕ → Bool) (h : Assumptions v) : C1331 v := by
  intro p126 p19 p21
  have eq := h.g126
  simp [p126, p19, p21] at eq
private theorem b1332 (v : ℕ → Bool) (h : Assumptions v) : C1332 v := by
  intro p127 p22
  have eq := h.g127
  simp [p127, p22] at eq
private theorem b1333 (v : ℕ → Bool) (h : Assumptions v) : C1333 v := by
  intro p127 p25
  have eq := h.g127
  simp [p127, p25] at eq
private theorem b1334 (v : ℕ → Bool) (h : Assumptions v) : C1334 v := by
  intro p127 p22 p25
  have eq := h.g127
  simp [p127, p22, p25] at eq
private theorem b1336 (v : ℕ → Bool) (h : Assumptions v) : C1336 v := by
  intro p128 p28
  have eq := h.g128
  simp [p128, p28] at eq
private theorem b1337 (v : ℕ → Bool) (h : Assumptions v) : C1337 v := by
  intro p128 p24 p28
  have eq := h.g128
  simp [p128, p24, p28] at eq
private theorem b1338 (v : ℕ → Bool) (h : Assumptions v) : C1338 v := by
  intro p129 p126
  have eq := h.g129
  simp [p129, p126] at eq
private theorem b1339 (v : ℕ → Bool) (h : Assumptions v) : C1339 v := by
  intro p129 p127
  have eq := h.g129
  simp [p129, p127] at eq
private theorem b1340 (v : ℕ → Bool) (h : Assumptions v) : C1340 v := by
  intro p129 p128
  have eq := h.g129
  simp [p129, p128] at eq
private theorem b1341 (v : ℕ → Bool) (h : Assumptions v) : C1341 v := by
  intro p129 p126 p127 p128
  have eq := h.g129
  simp [p129, p126, p127, p128] at eq
private theorem b1343 (v : ℕ → Bool) (h : Assumptions v) : C1343 v := by
  intro p130 p23
  have eq := h.g130
  simp [p130, p23] at eq
private theorem b1344 (v : ℕ → Bool) (h : Assumptions v) : C1344 v := by
  intro p130 p129 p23
  have eq := h.g130
  simp [p130, p129, p23] at eq
private theorem b1345 (v : ℕ → Bool) (h : Assumptions v) : C1345 v := by
  intro p131 p22
  have eq := h.g131
  simp [p131, p22] at eq
private theorem b1346 (v : ℕ → Bool) (h : Assumptions v) : C1346 v := by
  intro p131 p26
  have eq := h.g131
  simp [p131, p26] at eq
private theorem b1347 (v : ℕ → Bool) (h : Assumptions v) : C1347 v := by
  intro p131 p22 p26
  have eq := h.g131
  simp [p131, p22, p26] at eq
private theorem b1348 (v : ℕ → Bool) (h : Assumptions v) : C1348 v := by
  intro p132 p23
  have eq := h.g132
  simp [p132, p23] at eq
private theorem b1349 (v : ℕ → Bool) (h : Assumptions v) : C1349 v := by
  intro p132 p28
  have eq := h.g132
  simp [p132, p28] at eq
private theorem b1350 (v : ℕ → Bool) (h : Assumptions v) : C1350 v := by
  intro p132 p23 p28
  have eq := h.g132
  simp [p132, p23, p28] at eq
private theorem b1351 (v : ℕ → Bool) (h : Assumptions v) : C1351 v := by
  intro p133 p131
  have eq := h.g133
  simp [p133, p131] at eq
private theorem b1352 (v : ℕ → Bool) (h : Assumptions v) : C1352 v := by
  intro p133 p132
  have eq := h.g133
  simp [p133, p132] at eq
private theorem b1353 (v : ℕ → Bool) (h : Assumptions v) : C1353 v := by
  intro p133 p131 p132
  have eq := h.g133
  simp [p133, p131, p132] at eq
private theorem b1354 (v : ℕ → Bool) (h : Assumptions v) : C1354 v := by
  intro p134 p133
  have eq := h.g134
  simp [p134, p133] at eq
private theorem b1355 (v : ℕ → Bool) (h : Assumptions v) : C1355 v := by
  intro p134 p24
  have eq := h.g134
  simp [p134, p24] at eq
private theorem b1356 (v : ℕ → Bool) (h : Assumptions v) : C1356 v := by
  intro p134 p133 p24
  have eq := h.g134
  simp [p134, p133, p24] at eq
private theorem b1357 (v : ℕ → Bool) (h : Assumptions v) : C1357 v := by
  intro p135 p22
  have eq := h.g135
  simp [p135, p22] at eq
private theorem b1358 (v : ℕ → Bool) (h : Assumptions v) : C1358 v := by
  intro p135 p27
  have eq := h.g135
  simp [p135, p27] at eq
private theorem b1359 (v : ℕ → Bool) (h : Assumptions v) : C1359 v := by
  intro p135 p22 p27
  have eq := h.g135
  simp [p135, p22, p27] at eq
private theorem b1360 (v : ℕ → Bool) (h : Assumptions v) : C1360 v := by
  intro p136 p23
  have eq := h.g136
  simp [p136, p23] at eq
private theorem b1361 (v : ℕ → Bool) (h : Assumptions v) : C1361 v := by
  intro p136 p29
  have eq := h.g136
  simp [p136, p29] at eq
private theorem b1362 (v : ℕ → Bool) (h : Assumptions v) : C1362 v := by
  intro p136 p23 p29
  have eq := h.g136
  simp [p136, p23, p29] at eq
private theorem b1363 (v : ℕ → Bool) (h : Assumptions v) : C1363 v := by
  intro p137 p24
  have eq := h.g137
  simp [p137, p24] at eq
private theorem b1365 (v : ℕ → Bool) (h : Assumptions v) : C1365 v := by
  intro p137 p24 p31
  have eq := h.g137
  simp [p137, p24, p31] at eq
private theorem b1366 (v : ℕ → Bool) (h : Assumptions v) : C1366 v := by
  intro p138 p135
  have eq := h.g138
  simp [p138, p135] at eq
private theorem b1367 (v : ℕ → Bool) (h : Assumptions v) : C1367 v := by
  intro p138 p136
  have eq := h.g138
  simp [p138, p136] at eq
private theorem b1368 (v : ℕ → Bool) (h : Assumptions v) : C1368 v := by
  intro p138 p137
  have eq := h.g138
  simp [p138, p137] at eq
private theorem b1369 (v : ℕ → Bool) (h : Assumptions v) : C1369 v := by
  intro p138 p135 p136 p137
  have eq := h.g138
  simp [p138, p135, p136, p137] at eq
private theorem b1370 (v : ℕ → Bool) (h : Assumptions v) : C1370 v := by
  intro p139 p23
  have eq := h.g139
  simp [p139, p23] at eq
private theorem b1371 (v : ℕ → Bool) (h : Assumptions v) : C1371 v := by
  intro p139 p30
  have eq := h.g139
  simp [p139, p30] at eq
private theorem b1372 (v : ℕ → Bool) (h : Assumptions v) : C1372 v := by
  intro p139 p23 p30
  have eq := h.g139
  simp [p139, p23, p30] at eq
private theorem b1373 (v : ℕ → Bool) (h : Assumptions v) : C1373 v := by
  intro p140 p24
  have eq := h.g140
  simp [p140, p24] at eq
private theorem b1375 (v : ℕ → Bool) (h : Assumptions v) : C1375 v := by
  intro p140 p24 p32
  have eq := h.g140
  simp [p140, p24, p32] at eq
private theorem b1376 (v : ℕ → Bool) (h : Assumptions v) : C1376 v := by
  intro p141 p139
  have eq := h.g141
  simp [p141, p139] at eq
private theorem b1377 (v : ℕ → Bool) (h : Assumptions v) : C1377 v := by
  intro p141 p140
  have eq := h.g141
  simp [p141, p140] at eq
private theorem b1378 (v : ℕ → Bool) (h : Assumptions v) : C1378 v := by
  intro p141 p139 p140
  have eq := h.g141
  simp [p141, p139, p140] at eq
private theorem b1379 (v : ℕ → Bool) (h : Assumptions v) : C1379 v := by
  intro p142 p24
  have eq := h.g142
  simp [p142, p24] at eq
private theorem b1381 (v : ℕ → Bool) (h : Assumptions v) : C1381 v := by
  intro p142 p24 p33
  have eq := h.g142
  simp [p142, p24, p33] at eq
private theorem b1382 (v : ℕ → Bool) (h : Assumptions v) : C1382 v := by
  intro p143 p142
  have eq := h.g143
  simp [p143, p142] at eq
private theorem b1383 (v : ℕ → Bool) (h : Assumptions v) : C1383 v := by
  intro p143 p142
  have eq := h.g143
  simp [p143, p142] at eq
private theorem b1388 (v : ℕ → Bool) (h : Assumptions v) : C1388 v := by
  intro p90 p93 p97 p125
  have eq := h.s7
  simp only [p90, p93, p97, p125, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1389 (v : ℕ → Bool) (h : Assumptions v) : C1389 v := by
  intro p90 p93 p97 p130
  have eq := h.s7
  simp only [p90, p93, p97, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1391 (v : ℕ → Bool) (h : Assumptions v) : C1391 v := by
  intro p90 p93 p97 p138
  have eq := h.s7
  simp only [p90, p93, p97, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1393 (v : ℕ → Bool) (h : Assumptions v) : C1393 v := by
  intro p90 p93 p97 p143
  have eq := h.s7
  simp only [p90, p93, p97, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1406 (v : ℕ → Bool) (h : Assumptions v) : C1406 v := by
  intro p90 p93 p106 p130
  have eq := h.s7
  simp only [p90, p93, p106, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1407 (v : ℕ → Bool) (h : Assumptions v) : C1407 v := by
  intro p90 p93 p106 p134
  have eq := h.s7
  simp only [p90, p93, p106, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1408 (v : ℕ → Bool) (h : Assumptions v) : C1408 v := by
  intro p90 p93 p106 p138
  have eq := h.s7
  simp only [p90, p93, p106, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1410 (v : ℕ → Bool) (h : Assumptions v) : C1410 v := by
  intro p90 p93 p106 p143
  have eq := h.s7
  simp only [p90, p93, p106, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1413 (v : ℕ → Bool) (h : Assumptions v) : C1413 v := by
  intro p90 p93 p112 p130
  have eq := h.s7
  simp only [p90, p93, p112, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1414 (v : ℕ → Bool) (h : Assumptions v) : C1414 v := by
  intro p90 p93 p112 p134
  have eq := h.s7
  simp only [p90, p93, p112, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1415 (v : ℕ → Bool) (h : Assumptions v) : C1415 v := by
  intro p90 p93 p112 p138
  have eq := h.s7
  simp only [p90, p93, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1416 (v : ℕ → Bool) (h : Assumptions v) : C1416 v := by
  intro p90 p93 p112 p141
  have eq := h.s7
  simp only [p90, p93, p112, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1424 (v : ℕ → Bool) (h : Assumptions v) : C1424 v := by
  intro p90 p93 p125 p130
  have eq := h.s7
  simp only [p90, p93, p125, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1426 (v : ℕ → Bool) (h : Assumptions v) : C1426 v := by
  intro p90 p93 p125 p138
  have eq := h.s7
  simp only [p90, p93, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1427 (v : ℕ → Bool) (h : Assumptions v) : C1427 v := by
  intro p90 p93 p125 p141
  have eq := h.s7
  simp only [p90, p93, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1451 (v : ℕ → Bool) (h : Assumptions v) : C1451 v := by
  intro p90 p97 p106 p130
  have eq := h.s7
  simp only [p90, p97, p106, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1452 (v : ℕ → Bool) (h : Assumptions v) : C1452 v := by
  intro p90 p97 p106 p134
  have eq := h.s7
  simp only [p90, p97, p106, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1453 (v : ℕ → Bool) (h : Assumptions v) : C1453 v := by
  intro p90 p97 p106 p138
  have eq := h.s7
  simp only [p90, p97, p106, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1455 (v : ℕ → Bool) (h : Assumptions v) : C1455 v := by
  intro p90 p97 p106 p143
  have eq := h.s7
  simp only [p90, p97, p106, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1459 (v : ℕ → Bool) (h : Assumptions v) : C1459 v := by
  intro p90 p97 p112 p134
  have eq := h.s7
  simp only [p90, p97, p112, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1460 (v : ℕ → Bool) (h : Assumptions v) : C1460 v := by
  intro p90 p97 p112 p138
  have eq := h.s7
  simp only [p90, p97, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1461 (v : ℕ → Bool) (h : Assumptions v) : C1461 v := by
  intro p90 p97 p112 p141
  have eq := h.s7
  simp only [p90, p97, p112, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1469 (v : ℕ → Bool) (h : Assumptions v) : C1469 v := by
  intro p90 p97 p125 p130
  have eq := h.s7
  simp only [p90, p97, p125, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1470 (v : ℕ → Bool) (h : Assumptions v) : C1470 v := by
  intro p90 p97 p125 p134
  have eq := h.s7
  simp only [p90, p97, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1471 (v : ℕ → Bool) (h : Assumptions v) : C1471 v := by
  intro p90 p97 p125 p138
  have eq := h.s7
  simp only [p90, p97, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1472 (v : ℕ → Bool) (h : Assumptions v) : C1472 v := by
  intro p90 p97 p125 p141
  have eq := h.s7
  simp only [p90, p97, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1524 (v : ℕ → Bool) (h : Assumptions v) : C1524 v := by
  intro p90 p106 p112 p138
  have eq := h.s7
  simp only [p90, p106, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1534 (v : ℕ → Bool) (h : Assumptions v) : C1534 v := by
  intro p90 p106 p125 p134
  have eq := h.s7
  simp only [p90, p106, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1538 (v : ℕ → Bool) (h : Assumptions v) : C1538 v := by
  intro p90 p106 p130 p134
  have eq := h.s7
  simp only [p90, p106, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1539 (v : ℕ → Bool) (h : Assumptions v) : C1539 v := by
  intro p90 p106 p130 p138
  have eq := h.s7
  simp only [p90, p106, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1555 (v : ℕ → Bool) (h : Assumptions v) : C1555 v := by
  intro p90 p112 p125 p134
  have eq := h.s7
  simp only [p90, p112, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1556 (v : ℕ → Bool) (h : Assumptions v) : C1556 v := by
  intro p90 p112 p125 p138
  have eq := h.s7
  simp only [p90, p112, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1557 (v : ℕ → Bool) (h : Assumptions v) : C1557 v := by
  intro p90 p112 p125 p141
  have eq := h.s7
  simp only [p90, p112, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1559 (v : ℕ → Bool) (h : Assumptions v) : C1559 v := by
  intro p90 p112 p130 p134
  have eq := h.s7
  simp only [p90, p112, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1560 (v : ℕ → Bool) (h : Assumptions v) : C1560 v := by
  intro p90 p112 p130 p138
  have eq := h.s7
  simp only [p90, p112, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1563 (v : ℕ → Bool) (h : Assumptions v) : C1563 v := by
  intro p90 p112 p134 p138
  have eq := h.s7
  simp only [p90, p112, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1564 (v : ℕ → Bool) (h : Assumptions v) : C1564 v := by
  intro p90 p112 p134 p141
  have eq := h.s7
  simp only [p90, p112, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1566 (v : ℕ → Bool) (h : Assumptions v) : C1566 v := by
  intro p90 p112 p138 p141
  have eq := h.s7
  simp only [p90, p112, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1567 (v : ℕ → Bool) (h : Assumptions v) : C1567 v := by
  intro p90 p112 p138 p143
  have eq := h.s7
  simp only [p90, p112, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1568 (v : ℕ → Bool) (h : Assumptions v) : C1568 v := by
  intro p90 p112 p141 p143
  have eq := h.s7
  simp only [p90, p112, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1588 (v : ℕ → Bool) (h : Assumptions v) : C1588 v := by
  intro p90 p125 p134 p138
  have eq := h.s7
  simp only [p90, p125, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1591 (v : ℕ → Bool) (h : Assumptions v) : C1591 v := by
  intro p90 p125 p138 p141
  have eq := h.s7
  simp only [p90, p125, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1598 (v : ℕ → Bool) (h : Assumptions v) : C1598 v := by
  intro p90 p130 p138 p143
  have eq := h.s7
  simp only [p90, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1600 (v : ℕ → Bool) (h : Assumptions v) : C1600 v := by
  intro p90 p134 p138 p141
  have eq := h.s7
  simp only [p90, p134, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1603 (v : ℕ → Bool) (h : Assumptions v) : C1603 v := by
  intro p90 p138 p141 p143
  have eq := h.s7
  simp only [p90, p138, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1608 (v : ℕ → Bool) (h : Assumptions v) : C1608 v := by
  intro p93 p97 p101 p130
  have eq := h.s7
  simp only [p93, p97, p101, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1609 (v : ℕ → Bool) (h : Assumptions v) : C1609 v := by
  intro p93 p97 p101 p134
  have eq := h.s7
  simp only [p93, p97, p101, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1610 (v : ℕ → Bool) (h : Assumptions v) : C1610 v := by
  intro p93 p97 p101 p138
  have eq := h.s7
  simp only [p93, p97, p101, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1616 (v : ℕ → Bool) (h : Assumptions v) : C1616 v := by
  intro p93 p97 p106 p130
  have eq := h.s7
  simp only [p93, p97, p106, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1617 (v : ℕ → Bool) (h : Assumptions v) : C1617 v := by
  intro p93 p97 p106 p134
  have eq := h.s7
  simp only [p93, p97, p106, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1618 (v : ℕ → Bool) (h : Assumptions v) : C1618 v := by
  intro p93 p97 p106 p138
  have eq := h.s7
  simp only [p93, p97, p106, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1620 (v : ℕ → Bool) (h : Assumptions v) : C1620 v := by
  intro p93 p97 p106 p143
  have eq := h.s7
  simp only [p93, p97, p106, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1623 (v : ℕ → Bool) (h : Assumptions v) : C1623 v := by
  intro p93 p97 p112 p130
  have eq := h.s7
  simp only [p93, p97, p112, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1624 (v : ℕ → Bool) (h : Assumptions v) : C1624 v := by
  intro p93 p97 p112 p134
  have eq := h.s7
  simp only [p93, p97, p112, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1625 (v : ℕ → Bool) (h : Assumptions v) : C1625 v := by
  intro p93 p97 p112 p138
  have eq := h.s7
  simp only [p93, p97, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1634 (v : ℕ → Bool) (h : Assumptions v) : C1634 v := by
  intro p93 p97 p125 p130
  have eq := h.s7
  simp only [p93, p97, p125, p130, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1635 (v : ℕ → Bool) (h : Assumptions v) : C1635 v := by
  intro p93 p97 p125 p134
  have eq := h.s7
  simp only [p93, p97, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1636 (v : ℕ → Bool) (h : Assumptions v) : C1636 v := by
  intro p93 p97 p125 p138
  have eq := h.s7
  simp only [p93, p97, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1637 (v : ℕ → Bool) (h : Assumptions v) : C1637 v := by
  intro p93 p97 p125 p141
  have eq := h.s7
  simp only [p93, p97, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1638 (v : ℕ → Bool) (h : Assumptions v) : C1638 v := by
  intro p93 p97 p125 p143
  have eq := h.s7
  simp only [p93, p97, p125, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1639 (v : ℕ → Bool) (h : Assumptions v) : C1639 v := by
  intro p93 p97 p130 p134
  have eq := h.s7
  simp only [p93, p97, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1640 (v : ℕ → Bool) (h : Assumptions v) : C1640 v := by
  intro p93 p97 p130 p138
  have eq := h.s7
  simp only [p93, p97, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1643 (v : ℕ → Bool) (h : Assumptions v) : C1643 v := by
  intro p93 p97 p134 p138
  have eq := h.s7
  simp only [p93, p97, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1644 (v : ℕ → Bool) (h : Assumptions v) : C1644 v := by
  intro p93 p97 p134 p141
  have eq := h.s7
  simp only [p93, p97, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1646 (v : ℕ → Bool) (h : Assumptions v) : C1646 v := by
  intro p93 p97 p138 p141
  have eq := h.s7
  simp only [p93, p97, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1671 (v : ℕ → Bool) (h : Assumptions v) : C1671 v := by
  intro p93 p101 p125 p134
  have eq := h.s7
  simp only [p93, p101, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1672 (v : ℕ → Bool) (h : Assumptions v) : C1672 v := by
  intro p93 p101 p125 p138
  have eq := h.s7
  simp only [p93, p101, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1673 (v : ℕ → Bool) (h : Assumptions v) : C1673 v := by
  intro p93 p101 p125 p141
  have eq := h.s7
  simp only [p93, p101, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1674 (v : ℕ → Bool) (h : Assumptions v) : C1674 v := by
  intro p93 p101 p125 p143
  have eq := h.s7
  simp only [p93, p101, p125, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1675 (v : ℕ → Bool) (h : Assumptions v) : C1675 v := by
  intro p93 p101 p130 p134
  have eq := h.s7
  simp only [p93, p101, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1676 (v : ℕ → Bool) (h : Assumptions v) : C1676 v := by
  intro p93 p101 p130 p138
  have eq := h.s7
  simp only [p93, p101, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1679 (v : ℕ → Bool) (h : Assumptions v) : C1679 v := by
  intro p93 p101 p134 p138
  have eq := h.s7
  simp only [p93, p101, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1682 (v : ℕ → Bool) (h : Assumptions v) : C1682 v := by
  intro p93 p101 p138 p141
  have eq := h.s7
  simp only [p93, p101, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1689 (v : ℕ → Bool) (h : Assumptions v) : C1689 v := by
  intro p93 p106 p112 p138
  have eq := h.s7
  simp only [p93, p106, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1703 (v : ℕ → Bool) (h : Assumptions v) : C1703 v := by
  intro p93 p106 p130 p134
  have eq := h.s7
  simp only [p93, p106, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1704 (v : ℕ → Bool) (h : Assumptions v) : C1704 v := by
  intro p93 p106 p130 p138
  have eq := h.s7
  simp only [p93, p106, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1720 (v : ℕ → Bool) (h : Assumptions v) : C1720 v := by
  intro p93 p112 p125 p134
  have eq := h.s7
  simp only [p93, p112, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1721 (v : ℕ → Bool) (h : Assumptions v) : C1721 v := by
  intro p93 p112 p125 p138
  have eq := h.s7
  simp only [p93, p112, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1722 (v : ℕ → Bool) (h : Assumptions v) : C1722 v := by
  intro p93 p112 p125 p141
  have eq := h.s7
  simp only [p93, p112, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1724 (v : ℕ → Bool) (h : Assumptions v) : C1724 v := by
  intro p93 p112 p130 p134
  have eq := h.s7
  simp only [p93, p112, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1725 (v : ℕ → Bool) (h : Assumptions v) : C1725 v := by
  intro p93 p112 p130 p138
  have eq := h.s7
  simp only [p93, p112, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1727 (v : ℕ → Bool) (h : Assumptions v) : C1727 v := by
  intro p93 p112 p130 p143
  have eq := h.s7
  simp only [p93, p112, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1728 (v : ℕ → Bool) (h : Assumptions v) : C1728 v := by
  intro p93 p112 p134 p138
  have eq := h.s7
  simp only [p93, p112, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1729 (v : ℕ → Bool) (h : Assumptions v) : C1729 v := by
  intro p93 p112 p134 p141
  have eq := h.s7
  simp only [p93, p112, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1731 (v : ℕ → Bool) (h : Assumptions v) : C1731 v := by
  intro p93 p112 p138 p141
  have eq := h.s7
  simp only [p93, p112, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1732 (v : ℕ → Bool) (h : Assumptions v) : C1732 v := by
  intro p93 p112 p138 p143
  have eq := h.s7
  simp only [p93, p112, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1733 (v : ℕ → Bool) (h : Assumptions v) : C1733 v := by
  intro p93 p112 p141 p143
  have eq := h.s7
  simp only [p93, p112, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1750 (v : ℕ → Bool) (h : Assumptions v) : C1750 v := by
  intro p93 p125 p130 p138
  have eq := h.s7
  simp only [p93, p125, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1751 (v : ℕ → Bool) (h : Assumptions v) : C1751 v := by
  intro p93 p125 p130 p141
  have eq := h.s7
  simp only [p93, p125, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1753 (v : ℕ → Bool) (h : Assumptions v) : C1753 v := by
  intro p93 p125 p134 p138
  have eq := h.s7
  simp only [p93, p125, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1756 (v : ℕ → Bool) (h : Assumptions v) : C1756 v := by
  intro p93 p125 p138 p141
  have eq := h.s7
  simp only [p93, p125, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1757 (v : ℕ → Bool) (h : Assumptions v) : C1757 v := by
  intro p93 p125 p138 p143
  have eq := h.s7
  simp only [p93, p125, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1758 (v : ℕ → Bool) (h : Assumptions v) : C1758 v := by
  intro p93 p125 p141 p143
  have eq := h.s7
  simp only [p93, p125, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1763 (v : ℕ → Bool) (h : Assumptions v) : C1763 v := by
  intro p93 p130 p138 p143
  have eq := h.s7
  simp only [p93, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1764 (v : ℕ → Bool) (h : Assumptions v) : C1764 v := by
  intro p93 p130 p141 p143
  have eq := h.s7
  simp only [p93, p130, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1765 (v : ℕ → Bool) (h : Assumptions v) : C1765 v := by
  intro p93 p134 p138 p141
  have eq := h.s7
  simp only [p93, p134, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1773 (v : ℕ → Bool) (h : Assumptions v) : C1773 v := by
  intro p97 p101 p106 p134
  have eq := h.s7
  simp only [p97, p101, p106, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1774 (v : ℕ → Bool) (h : Assumptions v) : C1774 v := by
  intro p97 p101 p106 p138
  have eq := h.s7
  simp only [p97, p101, p106, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1776 (v : ℕ → Bool) (h : Assumptions v) : C1776 v := by
  intro p97 p101 p106 p143
  have eq := h.s7
  simp only [p97, p101, p106, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1791 (v : ℕ → Bool) (h : Assumptions v) : C1791 v := by
  intro p97 p101 p125 p134
  have eq := h.s7
  simp only [p97, p101, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1792 (v : ℕ → Bool) (h : Assumptions v) : C1792 v := by
  intro p97 p101 p125 p138
  have eq := h.s7
  simp only [p97, p101, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1793 (v : ℕ → Bool) (h : Assumptions v) : C1793 v := by
  intro p97 p101 p125 p141
  have eq := h.s7
  simp only [p97, p101, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1794 (v : ℕ → Bool) (h : Assumptions v) : C1794 v := by
  intro p97 p101 p125 p143
  have eq := h.s7
  simp only [p97, p101, p125, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1795 (v : ℕ → Bool) (h : Assumptions v) : C1795 v := by
  intro p97 p101 p130 p134
  have eq := h.s7
  simp only [p97, p101, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1796 (v : ℕ → Bool) (h : Assumptions v) : C1796 v := by
  intro p97 p101 p130 p138
  have eq := h.s7
  simp only [p97, p101, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1799 (v : ℕ → Bool) (h : Assumptions v) : C1799 v := by
  intro p97 p101 p134 p138
  have eq := h.s7
  simp only [p97, p101, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1800 (v : ℕ → Bool) (h : Assumptions v) : C1800 v := by
  intro p97 p101 p134 p141
  have eq := h.s7
  simp only [p97, p101, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1802 (v : ℕ → Bool) (h : Assumptions v) : C1802 v := by
  intro p97 p101 p138 p141
  have eq := h.s7
  simp only [p97, p101, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1803 (v : ℕ → Bool) (h : Assumptions v) : C1803 v := by
  intro p97 p101 p138 p143
  have eq := h.s7
  simp only [p97, p101, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1804 (v : ℕ → Bool) (h : Assumptions v) : C1804 v := by
  intro p97 p101 p141 p143
  have eq := h.s7
  simp only [p97, p101, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1809 (v : ℕ → Bool) (h : Assumptions v) : C1809 v := by
  intro p97 p106 p112 p138
  have eq := h.s7
  simp only [p97, p106, p112, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1819 (v : ℕ → Bool) (h : Assumptions v) : C1819 v := by
  intro p97 p106 p125 p134
  have eq := h.s7
  simp only [p97, p106, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1820 (v : ℕ → Bool) (h : Assumptions v) : C1820 v := by
  intro p97 p106 p125 p138
  have eq := h.s7
  simp only [p97, p106, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1821 (v : ℕ → Bool) (h : Assumptions v) : C1821 v := by
  intro p97 p106 p125 p141
  have eq := h.s7
  simp only [p97, p106, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1822 (v : ℕ → Bool) (h : Assumptions v) : C1822 v := by
  intro p97 p106 p125 p143
  have eq := h.s7
  simp only [p97, p106, p125, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1823 (v : ℕ → Bool) (h : Assumptions v) : C1823 v := by
  intro p97 p106 p130 p134
  have eq := h.s7
  simp only [p97, p106, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1824 (v : ℕ → Bool) (h : Assumptions v) : C1824 v := by
  intro p97 p106 p130 p138
  have eq := h.s7
  simp only [p97, p106, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1825 (v : ℕ → Bool) (h : Assumptions v) : C1825 v := by
  intro p97 p106 p130 p141
  have eq := h.s7
  simp only [p97, p106, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1826 (v : ℕ → Bool) (h : Assumptions v) : C1826 v := by
  intro p97 p106 p130 p143
  have eq := h.s7
  simp only [p97, p106, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1827 (v : ℕ → Bool) (h : Assumptions v) : C1827 v := by
  intro p97 p106 p134 p138
  have eq := h.s7
  simp only [p97, p106, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1828 (v : ℕ → Bool) (h : Assumptions v) : C1828 v := by
  intro p97 p106 p134 p141
  have eq := h.s7
  simp only [p97, p106, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1830 (v : ℕ → Bool) (h : Assumptions v) : C1830 v := by
  intro p97 p106 p138 p141
  have eq := h.s7
  simp only [p97, p106, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1831 (v : ℕ → Bool) (h : Assumptions v) : C1831 v := by
  intro p97 p106 p138 p143
  have eq := h.s7
  simp only [p97, p106, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1840 (v : ℕ → Bool) (h : Assumptions v) : C1840 v := by
  intro p97 p112 p125 p134
  have eq := h.s7
  simp only [p97, p112, p125, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1841 (v : ℕ → Bool) (h : Assumptions v) : C1841 v := by
  intro p97 p112 p125 p138
  have eq := h.s7
  simp only [p97, p112, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1842 (v : ℕ → Bool) (h : Assumptions v) : C1842 v := by
  intro p97 p112 p125 p141
  have eq := h.s7
  simp only [p97, p112, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1844 (v : ℕ → Bool) (h : Assumptions v) : C1844 v := by
  intro p97 p112 p130 p134
  have eq := h.s7
  simp only [p97, p112, p130, p134, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1845 (v : ℕ → Bool) (h : Assumptions v) : C1845 v := by
  intro p97 p112 p130 p138
  have eq := h.s7
  simp only [p97, p112, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1846 (v : ℕ → Bool) (h : Assumptions v) : C1846 v := by
  intro p97 p112 p130 p141
  have eq := h.s7
  simp only [p97, p112, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1847 (v : ℕ → Bool) (h : Assumptions v) : C1847 v := by
  intro p97 p112 p130 p143
  have eq := h.s7
  simp only [p97, p112, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1848 (v : ℕ → Bool) (h : Assumptions v) : C1848 v := by
  intro p97 p112 p134 p138
  have eq := h.s7
  simp only [p97, p112, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1849 (v : ℕ → Bool) (h : Assumptions v) : C1849 v := by
  intro p97 p112 p134 p141
  have eq := h.s7
  simp only [p97, p112, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1851 (v : ℕ → Bool) (h : Assumptions v) : C1851 v := by
  intro p97 p112 p138 p141
  have eq := h.s7
  simp only [p97, p112, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1852 (v : ℕ → Bool) (h : Assumptions v) : C1852 v := by
  intro p97 p112 p138 p143
  have eq := h.s7
  simp only [p97, p112, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1853 (v : ℕ → Bool) (h : Assumptions v) : C1853 v := by
  intro p97 p112 p141 p143
  have eq := h.s7
  simp only [p97, p112, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1870 (v : ℕ → Bool) (h : Assumptions v) : C1870 v := by
  intro p97 p125 p130 p138
  have eq := h.s7
  simp only [p97, p125, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1871 (v : ℕ → Bool) (h : Assumptions v) : C1871 v := by
  intro p97 p125 p130 p141
  have eq := h.s7
  simp only [p97, p125, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1872 (v : ℕ → Bool) (h : Assumptions v) : C1872 v := by
  intro p97 p125 p130 p143
  have eq := h.s7
  simp only [p97, p125, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1873 (v : ℕ → Bool) (h : Assumptions v) : C1873 v := by
  intro p97 p125 p134 p138
  have eq := h.s7
  simp only [p97, p125, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1874 (v : ℕ → Bool) (h : Assumptions v) : C1874 v := by
  intro p97 p125 p134 p141
  have eq := h.s7
  simp only [p97, p125, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1876 (v : ℕ → Bool) (h : Assumptions v) : C1876 v := by
  intro p97 p125 p138 p141
  have eq := h.s7
  simp only [p97, p125, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1877 (v : ℕ → Bool) (h : Assumptions v) : C1877 v := by
  intro p97 p125 p138 p143
  have eq := h.s7
  simp only [p97, p125, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1878 (v : ℕ → Bool) (h : Assumptions v) : C1878 v := by
  intro p97 p125 p141 p143
  have eq := h.s7
  simp only [p97, p125, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1879 (v : ℕ → Bool) (h : Assumptions v) : C1879 v := by
  intro p97 p130 p134 p138
  have eq := h.s7
  simp only [p97, p130, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1882 (v : ℕ → Bool) (h : Assumptions v) : C1882 v := by
  intro p97 p130 p138 p141
  have eq := h.s7
  simp only [p97, p130, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1883 (v : ℕ → Bool) (h : Assumptions v) : C1883 v := by
  intro p97 p130 p138 p143
  have eq := h.s7
  simp only [p97, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1884 (v : ℕ → Bool) (h : Assumptions v) : C1884 v := by
  intro p97 p130 p141 p143
  have eq := h.s7
  simp only [p97, p130, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1885 (v : ℕ → Bool) (h : Assumptions v) : C1885 v := by
  intro p97 p134 p138 p141
  have eq := h.s7
  simp only [p97, p134, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1888 (v : ℕ → Bool) (h : Assumptions v) : C1888 v := by
  intro p97 p138 p141 p143
  have eq := h.s7
  simp only [p97, p138, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1904 (v : ℕ → Bool) (h : Assumptions v) : C1904 v := by
  intro p101 p106 p125 p138
  have eq := h.s7
  simp only [p101, p106, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1905 (v : ℕ → Bool) (h : Assumptions v) : C1905 v := by
  intro p101 p106 p125 p141
  have eq := h.s7
  simp only [p101, p106, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1908 (v : ℕ → Bool) (h : Assumptions v) : C1908 v := by
  intro p101 p106 p130 p138
  have eq := h.s7
  simp only [p101, p106, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1909 (v : ℕ → Bool) (h : Assumptions v) : C1909 v := by
  intro p101 p106 p130 p141
  have eq := h.s7
  simp only [p101, p106, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1910 (v : ℕ → Bool) (h : Assumptions v) : C1910 v := by
  intro p101 p106 p130 p143
  have eq := h.s7
  simp only [p101, p106, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1911 (v : ℕ → Bool) (h : Assumptions v) : C1911 v := by
  intro p101 p106 p134 p138
  have eq := h.s7
  simp only [p101, p106, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1912 (v : ℕ → Bool) (h : Assumptions v) : C1912 v := by
  intro p101 p106 p134 p141
  have eq := h.s7
  simp only [p101, p106, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1914 (v : ℕ → Bool) (h : Assumptions v) : C1914 v := by
  intro p101 p106 p138 p141
  have eq := h.s7
  simp only [p101, p106, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1925 (v : ℕ → Bool) (h : Assumptions v) : C1925 v := by
  intro p101 p112 p125 p138
  have eq := h.s7
  simp only [p101, p112, p125, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1926 (v : ℕ → Bool) (h : Assumptions v) : C1926 v := by
  intro p101 p112 p125 p141
  have eq := h.s7
  simp only [p101, p112, p125, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1929 (v : ℕ → Bool) (h : Assumptions v) : C1929 v := by
  intro p101 p112 p130 p138
  have eq := h.s7
  simp only [p101, p112, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1930 (v : ℕ → Bool) (h : Assumptions v) : C1930 v := by
  intro p101 p112 p130 p141
  have eq := h.s7
  simp only [p101, p112, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1931 (v : ℕ → Bool) (h : Assumptions v) : C1931 v := by
  intro p101 p112 p130 p143
  have eq := h.s7
  simp only [p101, p112, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1932 (v : ℕ → Bool) (h : Assumptions v) : C1932 v := by
  intro p101 p112 p134 p138
  have eq := h.s7
  simp only [p101, p112, p134, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1933 (v : ℕ → Bool) (h : Assumptions v) : C1933 v := by
  intro p101 p112 p134 p141
  have eq := h.s7
  simp only [p101, p112, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1935 (v : ℕ → Bool) (h : Assumptions v) : C1935 v := by
  intro p101 p112 p138 p141
  have eq := h.s7
  simp only [p101, p112, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1936 (v : ℕ → Bool) (h : Assumptions v) : C1936 v := by
  intro p101 p112 p138 p143
  have eq := h.s7
  simp only [p101, p112, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1954 (v : ℕ → Bool) (h : Assumptions v) : C1954 v := by
  intro p101 p125 p130 p138
  have eq := h.s7
  simp only [p101, p125, p130, p138, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1955 (v : ℕ → Bool) (h : Assumptions v) : C1955 v := by
  intro p101 p125 p130 p141
  have eq := h.s7
  simp only [p101, p125, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1956 (v : ℕ → Bool) (h : Assumptions v) : C1956 v := by
  intro p101 p125 p130 p143
  have eq := h.s7
  simp only [p101, p125, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1958 (v : ℕ → Bool) (h : Assumptions v) : C1958 v := by
  intro p101 p125 p134 p141
  have eq := h.s7
  simp only [p101, p125, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1960 (v : ℕ → Bool) (h : Assumptions v) : C1960 v := by
  intro p101 p125 p138 p141
  have eq := h.s7
  simp only [p101, p125, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1961 (v : ℕ → Bool) (h : Assumptions v) : C1961 v := by
  intro p101 p125 p138 p143
  have eq := h.s7
  simp only [p101, p125, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1962 (v : ℕ → Bool) (h : Assumptions v) : C1962 v := by
  intro p101 p125 p141 p143
  have eq := h.s7
  simp only [p101, p125, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1966 (v : ℕ → Bool) (h : Assumptions v) : C1966 v := by
  intro p101 p130 p138 p141
  have eq := h.s7
  simp only [p101, p130, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1967 (v : ℕ → Bool) (h : Assumptions v) : C1967 v := by
  intro p101 p130 p138 p143
  have eq := h.s7
  simp only [p101, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1968 (v : ℕ → Bool) (h : Assumptions v) : C1968 v := by
  intro p101 p130 p141 p143
  have eq := h.s7
  simp only [p101, p130, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1969 (v : ℕ → Bool) (h : Assumptions v) : C1969 v := by
  intro p101 p134 p138 p141
  have eq := h.s7
  simp only [p101, p134, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1986 (v : ℕ → Bool) (h : Assumptions v) : C1986 v := by
  intro p106 p112 p130 p141
  have eq := h.s7
  simp only [p106, p112, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1987 (v : ℕ → Bool) (h : Assumptions v) : C1987 v := by
  intro p106 p112 p130 p143
  have eq := h.s7
  simp only [p106, p112, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1991 (v : ℕ → Bool) (h : Assumptions v) : C1991 v := by
  intro p106 p112 p138 p141
  have eq := h.s7
  simp only [p106, p112, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b1992 (v : ℕ → Bool) (h : Assumptions v) : C1992 v := by
  intro p106 p112 p138 p143
  have eq := h.s7
  simp only [p106, p112, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2011 (v : ℕ → Bool) (h : Assumptions v) : C2011 v := by
  intro p106 p125 p130 p141
  have eq := h.s7
  simp only [p106, p125, p130, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2012 (v : ℕ → Bool) (h : Assumptions v) : C2012 v := by
  intro p106 p125 p130 p143
  have eq := h.s7
  simp only [p106, p125, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2014 (v : ℕ → Bool) (h : Assumptions v) : C2014 v := by
  intro p106 p125 p134 p141
  have eq := h.s7
  simp only [p106, p125, p134, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2016 (v : ℕ → Bool) (h : Assumptions v) : C2016 v := by
  intro p106 p125 p138 p141
  have eq := h.s7
  simp only [p106, p125, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2017 (v : ℕ → Bool) (h : Assumptions v) : C2017 v := by
  intro p106 p125 p138 p143
  have eq := h.s7
  simp only [p106, p125, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2018 (v : ℕ → Bool) (h : Assumptions v) : C2018 v := by
  intro p106 p125 p141 p143
  have eq := h.s7
  simp only [p106, p125, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2022 (v : ℕ → Bool) (h : Assumptions v) : C2022 v := by
  intro p106 p130 p138 p141
  have eq := h.s7
  simp only [p106, p130, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2023 (v : ℕ → Bool) (h : Assumptions v) : C2023 v := by
  intro p106 p130 p138 p143
  have eq := h.s7
  simp only [p106, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2024 (v : ℕ → Bool) (h : Assumptions v) : C2024 v := by
  intro p106 p130 p141 p143
  have eq := h.s7
  simp only [p106, p130, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2025 (v : ℕ → Bool) (h : Assumptions v) : C2025 v := by
  intro p106 p134 p138 p141
  have eq := h.s7
  simp only [p106, p134, p138, p141, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2028 (v : ℕ → Bool) (h : Assumptions v) : C2028 v := by
  intro p106 p138 p141 p143
  have eq := h.s7
  simp only [p106, p138, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2047 (v : ℕ → Bool) (h : Assumptions v) : C2047 v := by
  intro p112 p125 p130 p143
  have eq := h.s7
  simp only [p112, p125, p130, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2052 (v : ℕ → Bool) (h : Assumptions v) : C2052 v := by
  intro p112 p125 p138 p143
  have eq := h.s7
  simp only [p112, p125, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2053 (v : ℕ → Bool) (h : Assumptions v) : C2053 v := by
  intro p112 p125 p141 p143
  have eq := h.s7
  simp only [p112, p125, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2058 (v : ℕ → Bool) (h : Assumptions v) : C2058 v := by
  intro p112 p130 p138 p143
  have eq := h.s7
  simp only [p112, p130, p138, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2059 (v : ℕ → Bool) (h : Assumptions v) : C2059 v := by
  intro p112 p130 p141 p143
  have eq := h.s7
  simp only [p112, p130, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2063 (v : ℕ → Bool) (h : Assumptions v) : C2063 v := by
  intro p112 p138 p141 p143
  have eq := h.s7
  simp only [p112, p138, p141, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2101 (v : ℕ → Bool) (h : Assumptions v) : C2101 v := by
  intro p90 p93 p97 p101 p106 p112 p119 p125 p130 p134 p143
  have eq := h.s7
  have b138 : (v 138).toNat ≤ 1 := by cases v 138 <;> decide
  have n138 : (!v 138).toNat ≤ 1 := by cases v 138 <;> decide
  have b141 : (v 141).toNat ≤ 1 := by cases v 141 <;> decide
  have n141 : (!v 141).toNat ≤ 1 := by cases v 141 <;> decide
  simp only [p90, p93, p97, p101, p106, p112, p119, p125, p130, p134, p143, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at eq
  omega
private theorem b2177 (v : ℕ → Bool) (h : Assumptions v) : C2177 v := by
  intro p21 p23 p24 p25 p26 p27
  have eq := h.ct
  simp_all
private theorem b2178 (v : ℕ → Bool) (h : Assumptions v) : C2178 v := by
  intro p21 p23 p24 p25 p26 p27
  have eq := h.cf
  simp_all


set_option maxHeartbeats 12000000 in
private theorem impossible (v : ℕ → Bool) (h : Assumptions v) : False := by

  have c18 : Valid v L18 := b18 v h

  have c20 : Valid v L20 := b20 v h

  have c21 : Valid v L21 := b21 v h

  have c23 : Valid v L23 := b23 v h

  have c24 : Valid v L24 := b24 v h

  have c25 : Valid v L25 := b25 v h

  have c27 : Valid v L27 := b27 v h

  have c28 : Valid v L28 := b28 v h

  have c29 : Valid v L29 := b29 v h

  have c47 : Valid v L47 := b47 v h

  have c48 : Valid v L48 := b48 v h

  have c49 : Valid v L49 := b49 v h

  have c50 : Valid v L50 := b50 v h

  have c51 : Valid v L51 := b51 v h

  have c52 : Valid v L52 := b52 v h

  have c53 : Valid v L53 := b53 v h

  have c54 : Valid v L54 := b54 v h

  have c55 : Valid v L55 := b55 v h

  have c57 : Valid v L57 := b57 v h

  have c58 : Valid v L58 := b58 v h

  have c59 : Valid v L59 := b59 v h

  have c60 : Valid v L60 := b60 v h

  have c75 : Valid v L75 := b75 v h

  have c76 : Valid v L76 := b76 v h

  have c77 : Valid v L77 := b77 v h

  have c79 : Valid v L79 := b79 v h

  have c80 : Valid v L80 := b80 v h

  have c81 : Valid v L81 := b81 v h

  have c82 : Valid v L82 := b82 v h

  have c83 : Valid v L83 := b83 v h

  have c84 : Valid v L84 := b84 v h

  have c85 : Valid v L85 := b85 v h

  have c86 : Valid v L86 := b86 v h

  have c87 : Valid v L87 := b87 v h

  have c88 : Valid v L88 := b88 v h

  have c89 : Valid v L89 := b89 v h

  have c90 : Valid v L90 := b90 v h

  have c91 : Valid v L91 := b91 v h

  have c92 : Valid v L92 := b92 v h

  have c93 : Valid v L93 := b93 v h

  have c96 : Valid v L96 := b96 v h

  have c97 : Valid v L97 := b97 v h

  have c99 : Valid v L99 := b99 v h

  have c101 : Valid v L101 := b101 v h

  have c102 : Valid v L102 := b102 v h

  have c103 : Valid v L103 := b103 v h

  have c104 : Valid v L104 := b104 v h

  have c105 : Valid v L105 := b105 v h

  have c106 : Valid v L106 := b106 v h

  have c108 : Valid v L108 := b108 v h

  have c109 : Valid v L109 := b109 v h

  have c110 : Valid v L110 := b110 v h

  have c111 : Valid v L111 := b111 v h

  have c112 : Valid v L112 := b112 v h

  have c113 : Valid v L113 := b113 v h

  have c114 : Valid v L114 := b114 v h

  have c115 : Valid v L115 := b115 v h

  have c116 : Valid v L116 := b116 v h

  have c117 : Valid v L117 := b117 v h

  have c118 : Valid v L118 := b118 v h

  have c119 : Valid v L119 := b119 v h

  have c120 : Valid v L120 := b120 v h

  have c121 : Valid v L121 := b121 v h

  have c122 : Valid v L122 := b122 v h

  have c123 : Valid v L123 := b123 v h

  have c124 : Valid v L124 := b124 v h

  have c125 : Valid v L125 := b125 v h

  have c126 : Valid v L126 := b126 v h

  have c127 : Valid v L127 := b127 v h

  have c128 : Valid v L128 := b128 v h

  have c129 : Valid v L129 := b129 v h

  have c130 : Valid v L130 := b130 v h

  have c131 : Valid v L131 := b131 v h

  have c132 : Valid v L132 := b132 v h

  have c133 : Valid v L133 := b133 v h

  have c134 : Valid v L134 := b134 v h

  have c135 : Valid v L135 := b135 v h

  have c136 : Valid v L136 := b136 v h

  have c137 : Valid v L137 := b137 v h

  have c138 : Valid v L138 := b138 v h

  have c139 : Valid v L139 := b139 v h

  have c140 : Valid v L140 := b140 v h

  have c141 : Valid v L141 := b141 v h

  have c142 : Valid v L142 := b142 v h

  have c143 : Valid v L143 := b143 v h

  have c144 : Valid v L144 := b144 v h

  have c145 : Valid v L145 := b145 v h

  have c146 : Valid v L146 := b146 v h

  have c147 : Valid v L147 := b147 v h

  have c148 : Valid v L148 := b148 v h

  have c149 : Valid v L149 := b149 v h

  have c150 : Valid v L150 := b150 v h

  have c151 : Valid v L151 := b151 v h

  have c152 : Valid v L152 := b152 v h

  have c153 : Valid v L153 := b153 v h

  have c161 : Valid v L161 := b161 v h

  have c162 : Valid v L162 := b162 v h

  have c163 : Valid v L163 := b163 v h

  have c166 : Valid v L166 := b166 v h

  have c167 : Valid v L167 := b167 v h

  have c168 : Valid v L168 := b168 v h

  have c169 : Valid v L169 := b169 v h

  have c170 : Valid v L170 := b170 v h

  have c171 : Valid v L171 := b171 v h

  have c172 : Valid v L172 := b172 v h

  have c173 : Valid v L173 := b173 v h

  have c174 : Valid v L174 := b174 v h

  have c176 : Valid v L176 := b176 v h

  have c177 : Valid v L177 := b177 v h

  have c178 : Valid v L178 := b178 v h

  have c179 : Valid v L179 := b179 v h

  have c180 : Valid v L180 := b180 v h

  have c181 : Valid v L181 := b181 v h

  have c188 : Valid v L188 := b188 v h

  have c196 : Valid v L196 := b196 v h

  have c197 : Valid v L197 := b197 v h

  have c198 : Valid v L198 := b198 v h

  have c199 : Valid v L199 := b199 v h

  have c200 : Valid v L200 := b200 v h

  have c201 : Valid v L201 := b201 v h

  have c202 : Valid v L202 := b202 v h

  have c203 : Valid v L203 := b203 v h

  have c204 : Valid v L204 := b204 v h

  have c205 : Valid v L205 := b205 v h

  have c206 : Valid v L206 := b206 v h

  have c207 : Valid v L207 := b207 v h

  have c208 : Valid v L208 := b208 v h

  have c209 : Valid v L209 := b209 v h

  have c210 : Valid v L210 := b210 v h

  have c226 : Valid v L226 := b226 v h

  have c227 : Valid v L227 := b227 v h

  have c228 : Valid v L228 := b228 v h

  have c229 : Valid v L229 := b229 v h

  have c230 : Valid v L230 := b230 v h

  have c231 : Valid v L231 := b231 v h

  have c232 : Valid v L232 := b232 v h

  have c233 : Valid v L233 := b233 v h

  have c234 : Valid v L234 := b234 v h

  have c235 : Valid v L235 := b235 v h

  have c243 : Valid v L243 := b243 v h

  have c244 : Valid v L244 := b244 v h

  have c248 : Valid v L248 := b248 v h

  have c251 : Valid v L251 := b251 v h

  have c252 : Valid v L252 := b252 v h

  have c253 : Valid v L253 := b253 v h

  have c257 : Valid v L257 := b257 v h

  have c260 : Valid v L260 := b260 v h

  have c263 : Valid v L263 := b263 v h

  have c264 : Valid v L264 := b264 v h

  have c265 : Valid v L265 := b265 v h

  have c266 : Valid v L266 := b266 v h

  have c270 : Valid v L270 := b270 v h

  have c273 : Valid v L273 := b273 v h

  have c274 : Valid v L274 := b274 v h

  have c275 : Valid v L275 := b275 v h

  have c279 : Valid v L279 := b279 v h

  have c282 : Valid v L282 := b282 v h

  have c285 : Valid v L285 := b285 v h

  have c288 : Valid v L288 := b288 v h

  have c289 : Valid v L289 := b289 v h

  have c290 : Valid v L290 := b290 v h

  have c291 : Valid v L291 := b291 v h

  have c295 : Valid v L295 := b295 v h

  have c298 : Valid v L298 := b298 v h

  have c301 : Valid v L301 := b301 v h

  have c304 : Valid v L304 := b304 v h

  have c307 : Valid v L307 := b307 v h

  have c308 : Valid v L308 := b308 v h

  have c309 : Valid v L309 := b309 v h

  have c310 : Valid v L310 := b310 v h

  have c311 : Valid v L311 := b311 v h

  have c314 : Valid v L314 := b314 v h

  have c315 : Valid v L315 := b315 v h

  have c343 : Valid v L343 := b343 v h

  have c346 : Valid v L346 := b346 v h

  have c349 : Valid v L349 := b349 v h

  have c352 : Valid v L352 := b352 v h

  have c353 : Valid v L353 := b353 v h

  have c354 : Valid v L354 := b354 v h

  have c355 : Valid v L355 := b355 v h

  have c356 : Valid v L356 := b356 v h

  have c360 : Valid v L360 := b360 v h

  have c361 : Valid v L361 := b361 v h

  have c363 : Valid v L363 := b363 v h

  have c364 : Valid v L364 := b364 v h

  have c366 : Valid v L366 := b366 v h

  have c368 : Valid v L368 := b368 v h

  have c369 : Valid v L369 := b369 v h

  have c370 : Valid v L370 := b370 v h

  have c371 : Valid v L371 := b371 v h

  have c372 : Valid v L372 := b372 v h

  have c373 : Valid v L373 := b373 v h

  have c376 : Valid v L376 := b376 v h

  have c379 : Valid v L379 := b379 v h

  have c382 : Valid v L382 := b382 v h

  have c383 : Valid v L383 := b383 v h

  have c384 : Valid v L384 := b384 v h

  have c388 : Valid v L388 := b388 v h

  have c389 : Valid v L389 := b389 v h

  have c391 : Valid v L391 := b391 v h

  have c392 : Valid v L392 := b392 v h

  have c394 : Valid v L394 := b394 v h

  have c396 : Valid v L396 := b396 v h

  have c397 : Valid v L397 := b397 v h

  have c398 : Valid v L398 := b398 v h

  have c399 : Valid v L399 := b399 v h

  have c400 : Valid v L400 := b400 v h

  have c401 : Valid v L401 := b401 v h

  have c404 : Valid v L404 := b404 v h

  have c407 : Valid v L407 := b407 v h

  have c408 : Valid v L408 := b408 v h

  have c409 : Valid v L409 := b409 v h

  have c413 : Valid v L413 := b413 v h

  have c414 : Valid v L414 := b414 v h

  have c420 : Valid v L420 := b420 v h

  have c421 : Valid v L421 := b421 v h

  have c458 : Valid v L458 := b458 v h

  have c461 : Valid v L461 := b461 v h

  have c502 : Valid v L502 := b502 v h

  have c503 : Valid v L503 := b503 v h

  have c506 : Valid v L506 := b506 v h

  have c567 : Valid v L567 := b567 v h

  have c570 : Valid v L570 := b570 v h

  have c587 : Valid v L587 := b587 v h

  have c588 : Valid v L588 := b588 v h

  have c589 : Valid v L589 := b589 v h

  have c591 : Valid v L591 := b591 v h

  have c617 : Valid v L617 := b617 v h

  have c618 : Valid v L618 := b618 v h

  have c619 : Valid v L619 := b619 v h

  have c620 : Valid v L620 := b620 v h

  have c621 : Valid v L621 := b621 v h

  have c623 : Valid v L623 := b623 v h

  have c624 : Valid v L624 := b624 v h

  have c625 : Valid v L625 := b625 v h

  have c626 : Valid v L626 := b626 v h

  have c632 : Valid v L632 := b632 v h

  have c667 : Valid v L667 := b667 v h

  have c668 : Valid v L668 := b668 v h

  have c671 : Valid v L671 := b671 v h

  have c707 : Valid v L707 := b707 v h

  have c732 : Valid v L732 := b732 v h

  have c735 : Valid v L735 := b735 v h

  have c752 : Valid v L752 := b752 v h

  have c753 : Valid v L753 := b753 v h

  have c754 : Valid v L754 := b754 v h

  have c756 : Valid v L756 := b756 v h

  have c759 : Valid v L759 := b759 v h

  have c782 : Valid v L782 := b782 v h

  have c783 : Valid v L783 := b783 v h

  have c784 : Valid v L784 := b784 v h

  have c786 : Valid v L786 := b786 v h

  have c788 : Valid v L788 := b788 v h

  have c789 : Valid v L789 := b789 v h

  have c790 : Valid v L790 := b790 v h

  have c791 : Valid v L791 := b791 v h

  have c797 : Valid v L797 := b797 v h

  have c823 : Valid v L823 := b823 v h

  have c824 : Valid v L824 := b824 v h

  have c825 : Valid v L825 := b825 v h

  have c827 : Valid v L827 := b827 v h

  have c851 : Valid v L851 := b851 v h

  have c852 : Valid v L852 := b852 v h

  have c853 : Valid v L853 := b853 v h

  have c855 : Valid v L855 := b855 v h

  have c872 : Valid v L872 := b872 v h

  have c873 : Valid v L873 := b873 v h

  have c874 : Valid v L874 := b874 v h

  have c876 : Valid v L876 := b876 v h

  have c879 : Valid v L879 := b879 v h

  have c902 : Valid v L902 := b902 v h

  have c903 : Valid v L903 := b903 v h

  have c904 : Valid v L904 := b904 v h

  have c906 : Valid v L906 := b906 v h

  have c908 : Valid v L908 := b908 v h

  have c909 : Valid v L909 := b909 v h

  have c910 : Valid v L910 := b910 v h

  have c911 : Valid v L911 := b911 v h

  have c917 : Valid v L917 := b917 v h

  have c938 : Valid v L938 := b938 v h

  have c992 : Valid v L992 := b992 v h

  have c994 : Valid v L994 := b994 v h

  have c995 : Valid v L995 := b995 v h

  have c1001 : Valid v L1001 := b1001 v h

  have c1019 : Valid v L1019 := b1019 v h

  have c1048 : Valid v L1048 := b1048 v h

  have c1051 : Valid v L1051 := b1051 v h

  have c1054 : Valid v L1054 := b1054 v h

  have c1055 : Valid v L1055 := b1055 v h

  have c1057 : Valid v L1057 := b1057 v h

  have c1081 : Valid v L1081 := b1081 v h

  have c1083 : Valid v L1083 := b1083 v h

  have c1085 : Valid v L1085 := b1085 v h

  have c1089 : Valid v L1089 := b1089 v h

  have c1092 : Valid v L1092 := b1092 v h

  have c1095 : Valid v L1095 := b1095 v h

  have c1119 : Valid v L1119 := b1119 v h

  have c1120 : Valid v L1120 := b1120 v h

  have c1129 : Valid v L1129 := b1129 v h

  have c1209 : Valid v L1209 := b1209 v h

  have c1211 : Valid v L1211 := b1211 v h

  have c1212 : Valid v L1212 := b1212 v h

  have c1213 : Valid v L1213 := b1213 v h

  have c1214 : Valid v L1214 := b1214 v h

  have c1216 : Valid v L1216 := b1216 v h

  have c1217 : Valid v L1217 := b1217 v h

  have c1219 : Valid v L1219 := b1219 v h

  have c1220 : Valid v L1220 := b1220 v h

  have c1221 : Valid v L1221 := b1221 v h

  have c1222 : Valid v L1222 := b1222 v h

  have c1223 : Valid v L1223 := b1223 v h

  have c1225 : Valid v L1225 := b1225 v h

  have c1226 : Valid v L1226 := b1226 v h

  have c1228 : Valid v L1228 := b1228 v h

  have c1229 : Valid v L1229 := b1229 v h

  have c1230 : Valid v L1230 := b1230 v h

  have c1231 : Valid v L1231 := b1231 v h

  have c1232 : Valid v L1232 := b1232 v h

  have c1233 : Valid v L1233 := b1233 v h

  have c1234 : Valid v L1234 := b1234 v h

  have c1235 : Valid v L1235 := b1235 v h

  have c1236 : Valid v L1236 := b1236 v h

  have c1238 : Valid v L1238 := b1238 v h

  have c1239 : Valid v L1239 := b1239 v h

  have c1241 : Valid v L1241 := b1241 v h

  have c1242 : Valid v L1242 := b1242 v h

  have c1243 : Valid v L1243 := b1243 v h

  have c1244 : Valid v L1244 := b1244 v h

  have c1245 : Valid v L1245 := b1245 v h

  have c1247 : Valid v L1247 := b1247 v h

  have c1248 : Valid v L1248 := b1248 v h

  have c1250 : Valid v L1250 := b1250 v h

  have c1251 : Valid v L1251 := b1251 v h

  have c1253 : Valid v L1253 := b1253 v h

  have c1255 : Valid v L1255 := b1255 v h

  have c1256 : Valid v L1256 := b1256 v h

  have c1257 : Valid v L1257 := b1257 v h

  have c1258 : Valid v L1258 := b1258 v h

  have c1259 : Valid v L1259 := b1259 v h

  have c1260 : Valid v L1260 := b1260 v h

  have c1261 : Valid v L1261 := b1261 v h

  have c1263 : Valid v L1263 := b1263 v h

  have c1264 : Valid v L1264 := b1264 v h

  have c1265 : Valid v L1265 := b1265 v h

  have c1266 : Valid v L1266 := b1266 v h

  have c1267 : Valid v L1267 := b1267 v h

  have c1268 : Valid v L1268 := b1268 v h

  have c1269 : Valid v L1269 := b1269 v h

  have c1270 : Valid v L1270 := b1270 v h

  have c1271 : Valid v L1271 := b1271 v h

  have c1272 : Valid v L1272 := b1272 v h

  have c1273 : Valid v L1273 := b1273 v h

  have c1274 : Valid v L1274 := b1274 v h

  have c1275 : Valid v L1275 := b1275 v h

  have c1276 : Valid v L1276 := b1276 v h

  have c1277 : Valid v L1277 := b1277 v h

  have c1278 : Valid v L1278 := b1278 v h

  have c1279 : Valid v L1279 := b1279 v h

  have c1280 : Valid v L1280 := b1280 v h

  have c1281 : Valid v L1281 := b1281 v h

  have c1283 : Valid v L1283 := b1283 v h

  have c1284 : Valid v L1284 := b1284 v h

  have c1287 : Valid v L1287 := b1287 v h

  have c1290 : Valid v L1290 := b1290 v h

  have c1294 : Valid v L1294 := b1294 v h

  have c1297 : Valid v L1297 := b1297 v h

  have c1300 : Valid v L1300 := b1300 v h

  have c1308 : Valid v L1308 := b1308 v h

  have c1309 : Valid v L1309 := b1309 v h

  have c1310 : Valid v L1310 := b1310 v h

  have c1311 : Valid v L1311 := b1311 v h

  have c1312 : Valid v L1312 := b1312 v h

  have c1313 : Valid v L1313 := b1313 v h

  have c1314 : Valid v L1314 := b1314 v h

  have c1315 : Valid v L1315 := b1315 v h

  have c1317 : Valid v L1317 := b1317 v h

  have c1318 : Valid v L1318 := b1318 v h

  have c1320 : Valid v L1320 := b1320 v h

  have c1321 : Valid v L1321 := b1321 v h

  have c1322 : Valid v L1322 := b1322 v h

  have c1323 : Valid v L1323 := b1323 v h

  have c1324 : Valid v L1324 := b1324 v h

  have c1325 : Valid v L1325 := b1325 v h

  have c1327 : Valid v L1327 := b1327 v h

  have c1328 : Valid v L1328 := b1328 v h

  have c1329 : Valid v L1329 := b1329 v h

  have c1330 : Valid v L1330 := b1330 v h

  have c1331 : Valid v L1331 := b1331 v h

  have c1332 : Valid v L1332 := b1332 v h

  have c1333 : Valid v L1333 := b1333 v h

  have c1334 : Valid v L1334 := b1334 v h

  have c1336 : Valid v L1336 := b1336 v h

  have c1337 : Valid v L1337 := b1337 v h

  have c1338 : Valid v L1338 := b1338 v h

  have c1339 : Valid v L1339 := b1339 v h

  have c1340 : Valid v L1340 := b1340 v h

  have c1341 : Valid v L1341 := b1341 v h

  have c1343 : Valid v L1343 := b1343 v h

  have c1344 : Valid v L1344 := b1344 v h

  have c1345 : Valid v L1345 := b1345 v h

  have c1346 : Valid v L1346 := b1346 v h

  have c1347 : Valid v L1347 := b1347 v h

  have c1348 : Valid v L1348 := b1348 v h

  have c1349 : Valid v L1349 := b1349 v h

  have c1350 : Valid v L1350 := b1350 v h

  have c1351 : Valid v L1351 := b1351 v h

  have c1352 : Valid v L1352 := b1352 v h

  have c1353 : Valid v L1353 := b1353 v h

  have c1354 : Valid v L1354 := b1354 v h

  have c1355 : Valid v L1355 := b1355 v h

  have c1356 : Valid v L1356 := b1356 v h

  have c1357 : Valid v L1357 := b1357 v h

  have c1358 : Valid v L1358 := b1358 v h

  have c1359 : Valid v L1359 := b1359 v h

  have c1360 : Valid v L1360 := b1360 v h

  have c1361 : Valid v L1361 := b1361 v h

  have c1362 : Valid v L1362 := b1362 v h

  have c1363 : Valid v L1363 := b1363 v h

  have c1365 : Valid v L1365 := b1365 v h

  have c1366 : Valid v L1366 := b1366 v h

  have c1367 : Valid v L1367 := b1367 v h

  have c1368 : Valid v L1368 := b1368 v h

  have c1369 : Valid v L1369 := b1369 v h

  have c1370 : Valid v L1370 := b1370 v h

  have c1371 : Valid v L1371 := b1371 v h

  have c1372 : Valid v L1372 := b1372 v h

  have c1373 : Valid v L1373 := b1373 v h

  have c1375 : Valid v L1375 := b1375 v h

  have c1376 : Valid v L1376 := b1376 v h

  have c1377 : Valid v L1377 := b1377 v h

  have c1378 : Valid v L1378 := b1378 v h

  have c1379 : Valid v L1379 := b1379 v h

  have c1381 : Valid v L1381 := b1381 v h

  have c1382 : Valid v L1382 := b1382 v h

  have c1383 : Valid v L1383 := b1383 v h

  have c1388 : Valid v L1388 := b1388 v h

  have c1389 : Valid v L1389 := b1389 v h

  have c1391 : Valid v L1391 := b1391 v h

  have c1393 : Valid v L1393 := b1393 v h

  have c1406 : Valid v L1406 := b1406 v h

  have c1407 : Valid v L1407 := b1407 v h

  have c1408 : Valid v L1408 := b1408 v h

  have c1410 : Valid v L1410 := b1410 v h

  have c1413 : Valid v L1413 := b1413 v h

  have c1414 : Valid v L1414 := b1414 v h

  have c1415 : Valid v L1415 := b1415 v h

  have c1416 : Valid v L1416 := b1416 v h

  have c1424 : Valid v L1424 := b1424 v h

  have c1426 : Valid v L1426 := b1426 v h

  have c1427 : Valid v L1427 := b1427 v h

  have c1451 : Valid v L1451 := b1451 v h

  have c1452 : Valid v L1452 := b1452 v h

  have c1453 : Valid v L1453 := b1453 v h

  have c1455 : Valid v L1455 := b1455 v h

  have c1459 : Valid v L1459 := b1459 v h

  have c1460 : Valid v L1460 := b1460 v h

  have c1461 : Valid v L1461 := b1461 v h

  have c1469 : Valid v L1469 := b1469 v h

  have c1470 : Valid v L1470 := b1470 v h

  have c1471 : Valid v L1471 := b1471 v h

  have c1472 : Valid v L1472 := b1472 v h

  have c1524 : Valid v L1524 := b1524 v h

  have c1534 : Valid v L1534 := b1534 v h

  have c1538 : Valid v L1538 := b1538 v h

  have c1539 : Valid v L1539 := b1539 v h

  have c1555 : Valid v L1555 := b1555 v h

  have c1556 : Valid v L1556 := b1556 v h

  have c1557 : Valid v L1557 := b1557 v h

  have c1559 : Valid v L1559 := b1559 v h

  have c1560 : Valid v L1560 := b1560 v h

  have c1563 : Valid v L1563 := b1563 v h

  have c1564 : Valid v L1564 := b1564 v h

  have c1566 : Valid v L1566 := b1566 v h

  have c1567 : Valid v L1567 := b1567 v h

  have c1568 : Valid v L1568 := b1568 v h

  have c1588 : Valid v L1588 := b1588 v h

  have c1591 : Valid v L1591 := b1591 v h

  have c1598 : Valid v L1598 := b1598 v h

  have c1600 : Valid v L1600 := b1600 v h

  have c1603 : Valid v L1603 := b1603 v h

  have c1608 : Valid v L1608 := b1608 v h

  have c1609 : Valid v L1609 := b1609 v h

  have c1610 : Valid v L1610 := b1610 v h

  have c1616 : Valid v L1616 := b1616 v h

  have c1617 : Valid v L1617 := b1617 v h

  have c1618 : Valid v L1618 := b1618 v h

  have c1620 : Valid v L1620 := b1620 v h

  have c1623 : Valid v L1623 := b1623 v h

  have c1624 : Valid v L1624 := b1624 v h

  have c1625 : Valid v L1625 := b1625 v h

  have c1634 : Valid v L1634 := b1634 v h

  have c1635 : Valid v L1635 := b1635 v h

  have c1636 : Valid v L1636 := b1636 v h

  have c1637 : Valid v L1637 := b1637 v h

  have c1638 : Valid v L1638 := b1638 v h

  have c1639 : Valid v L1639 := b1639 v h

  have c1640 : Valid v L1640 := b1640 v h

  have c1643 : Valid v L1643 := b1643 v h

  have c1644 : Valid v L1644 := b1644 v h

  have c1646 : Valid v L1646 := b1646 v h

  have c1671 : Valid v L1671 := b1671 v h

  have c1672 : Valid v L1672 := b1672 v h

  have c1673 : Valid v L1673 := b1673 v h

  have c1674 : Valid v L1674 := b1674 v h

  have c1675 : Valid v L1675 := b1675 v h

  have c1676 : Valid v L1676 := b1676 v h

  have c1679 : Valid v L1679 := b1679 v h

  have c1682 : Valid v L1682 := b1682 v h

  have c1689 : Valid v L1689 := b1689 v h

  have c1703 : Valid v L1703 := b1703 v h

  have c1704 : Valid v L1704 := b1704 v h

  have c1720 : Valid v L1720 := b1720 v h

  have c1721 : Valid v L1721 := b1721 v h

  have c1722 : Valid v L1722 := b1722 v h

  have c1724 : Valid v L1724 := b1724 v h

  have c1725 : Valid v L1725 := b1725 v h

  have c1727 : Valid v L1727 := b1727 v h

  have c1728 : Valid v L1728 := b1728 v h

  have c1729 : Valid v L1729 := b1729 v h

  have c1731 : Valid v L1731 := b1731 v h

  have c1732 : Valid v L1732 := b1732 v h

  have c1733 : Valid v L1733 := b1733 v h

  have c1750 : Valid v L1750 := b1750 v h

  have c1751 : Valid v L1751 := b1751 v h

  have c1753 : Valid v L1753 := b1753 v h

  have c1756 : Valid v L1756 := b1756 v h

  have c1757 : Valid v L1757 := b1757 v h

  have c1758 : Valid v L1758 := b1758 v h

  have c1763 : Valid v L1763 := b1763 v h

  have c1764 : Valid v L1764 := b1764 v h

  have c1765 : Valid v L1765 := b1765 v h

  have c1773 : Valid v L1773 := b1773 v h

  have c1774 : Valid v L1774 := b1774 v h

  have c1776 : Valid v L1776 := b1776 v h

  have c1791 : Valid v L1791 := b1791 v h

  have c1792 : Valid v L1792 := b1792 v h

  have c1793 : Valid v L1793 := b1793 v h

  have c1794 : Valid v L1794 := b1794 v h

  have c1795 : Valid v L1795 := b1795 v h

  have c1796 : Valid v L1796 := b1796 v h

  have c1799 : Valid v L1799 := b1799 v h

  have c1800 : Valid v L1800 := b1800 v h

  have c1802 : Valid v L1802 := b1802 v h

  have c1803 : Valid v L1803 := b1803 v h

  have c1804 : Valid v L1804 := b1804 v h

  have c1809 : Valid v L1809 := b1809 v h

  have c1819 : Valid v L1819 := b1819 v h

  have c1820 : Valid v L1820 := b1820 v h

  have c1821 : Valid v L1821 := b1821 v h

  have c1822 : Valid v L1822 := b1822 v h

  have c1823 : Valid v L1823 := b1823 v h

  have c1824 : Valid v L1824 := b1824 v h

  have c1825 : Valid v L1825 := b1825 v h

  have c1826 : Valid v L1826 := b1826 v h

  have c1827 : Valid v L1827 := b1827 v h

  have c1828 : Valid v L1828 := b1828 v h

  have c1830 : Valid v L1830 := b1830 v h

  have c1831 : Valid v L1831 := b1831 v h

  have c1840 : Valid v L1840 := b1840 v h

  have c1841 : Valid v L1841 := b1841 v h

  have c1842 : Valid v L1842 := b1842 v h

  have c1844 : Valid v L1844 := b1844 v h

  have c1845 : Valid v L1845 := b1845 v h

  have c1846 : Valid v L1846 := b1846 v h

  have c1847 : Valid v L1847 := b1847 v h

  have c1848 : Valid v L1848 := b1848 v h

  have c1849 : Valid v L1849 := b1849 v h

  have c1851 : Valid v L1851 := b1851 v h

  have c1852 : Valid v L1852 := b1852 v h

  have c1853 : Valid v L1853 := b1853 v h

  have c1870 : Valid v L1870 := b1870 v h

  have c1871 : Valid v L1871 := b1871 v h

  have c1872 : Valid v L1872 := b1872 v h

  have c1873 : Valid v L1873 := b1873 v h

  have c1874 : Valid v L1874 := b1874 v h

  have c1876 : Valid v L1876 := b1876 v h

  have c1877 : Valid v L1877 := b1877 v h

  have c1878 : Valid v L1878 := b1878 v h

  have c1879 : Valid v L1879 := b1879 v h

  have c1882 : Valid v L1882 := b1882 v h

  have c1883 : Valid v L1883 := b1883 v h

  have c1884 : Valid v L1884 := b1884 v h

  have c1885 : Valid v L1885 := b1885 v h

  have c1888 : Valid v L1888 := b1888 v h

  have c1904 : Valid v L1904 := b1904 v h

  have c1905 : Valid v L1905 := b1905 v h

  have c1908 : Valid v L1908 := b1908 v h

  have c1909 : Valid v L1909 := b1909 v h

  have c1910 : Valid v L1910 := b1910 v h

  have c1911 : Valid v L1911 := b1911 v h

  have c1912 : Valid v L1912 := b1912 v h

  have c1914 : Valid v L1914 := b1914 v h

  have c1925 : Valid v L1925 := b1925 v h

  have c1926 : Valid v L1926 := b1926 v h

  have c1929 : Valid v L1929 := b1929 v h

  have c1930 : Valid v L1930 := b1930 v h

  have c1931 : Valid v L1931 := b1931 v h

  have c1932 : Valid v L1932 := b1932 v h

  have c1933 : Valid v L1933 := b1933 v h

  have c1935 : Valid v L1935 := b1935 v h

  have c1936 : Valid v L1936 := b1936 v h

  have c1954 : Valid v L1954 := b1954 v h

  have c1955 : Valid v L1955 := b1955 v h

  have c1956 : Valid v L1956 := b1956 v h

  have c1958 : Valid v L1958 := b1958 v h

  have c1960 : Valid v L1960 := b1960 v h

  have c1961 : Valid v L1961 := b1961 v h

  have c1962 : Valid v L1962 := b1962 v h

  have c1966 : Valid v L1966 := b1966 v h

  have c1967 : Valid v L1967 := b1967 v h

  have c1968 : Valid v L1968 := b1968 v h

  have c1969 : Valid v L1969 := b1969 v h

  have c1986 : Valid v L1986 := b1986 v h

  have c1987 : Valid v L1987 := b1987 v h

  have c1991 : Valid v L1991 := b1991 v h

  have c1992 : Valid v L1992 := b1992 v h

  have c2011 : Valid v L2011 := b2011 v h

  have c2012 : Valid v L2012 := b2012 v h

  have c2014 : Valid v L2014 := b2014 v h

  have c2016 : Valid v L2016 := b2016 v h

  have c2017 : Valid v L2017 := b2017 v h

  have c2018 : Valid v L2018 := b2018 v h

  have c2022 : Valid v L2022 := b2022 v h

  have c2023 : Valid v L2023 := b2023 v h

  have c2024 : Valid v L2024 := b2024 v h

  have c2025 : Valid v L2025 := b2025 v h

  have c2028 : Valid v L2028 := b2028 v h

  have c2047 : Valid v L2047 := b2047 v h

  have c2052 : Valid v L2052 := b2052 v h

  have c2053 : Valid v L2053 := b2053 v h

  have c2058 : Valid v L2058 := b2058 v h

  have c2059 : Valid v L2059 := b2059 v h

  have c2063 : Valid v L2063 := b2063 v h

  have c2101 : Valid v L2101 := b2101 v h

  have c2177 : Valid v L2177 := b2177 v h

  have c2178 : Valid v L2178 := b2178 v h

  have c2180 := check_sound v _ _ t2180 ⟨c314,c591,c756,c876,c114,c244,c252,c264,c243,c248,c257,c18,trivial⟩

  have c2181 := check_sound v _ _ t2181 ⟨c257,c248,c243,c18,trivial⟩

  have c2182 := check_sound v _ _ t2182 ⟨c266,c265,c111,c114,c260,c251,c263,c49,c83,trivial⟩

  have c2183 := check_sound v _ _ t2183 ⟨c264,c2180,c252,c253,c2182,c257,c248,c2181,c27,c28,c244,c282,c298,c570,c289,c308,c295,c315,c91,trivial⟩

  have c2184 := check_sound v _ _ t2184 ⟨c114,c279,c263,c275,c80,c273,trivial⟩

  have c2185 := check_sound v _ _ t2185 ⟨c2180,c264,c266,c2183,c461,c707,c735,c244,c2184,c257,c243,c23,c24,c282,c298,c289,c308,c295,c315,c91,trivial⟩

  have c2186 := check_sound v _ _ t2186 ⟨c111,c114,c279,c251,c274,c275,c270,c273,c52,c87,trivial⟩

  have c2187 := check_sound v _ _ t2187 ⟨c379,c366,c383,c371,c388,c376,c2180,c2185,c506,c671,c827,c855,c244,c252,c253,c2186,c243,c248,c20,c21,c282,c298,c289,c308,c295,c315,c91,trivial⟩

  have c2188 := check_sound v _ _ t2188 ⟨c1359,c173,c177,c1256,c1259,c2187,c115,c119,c1231,c1241,c127,c131,c1234,c1243,c1263,c1773,c1247,trivial⟩

  have c2191 := check_sound v _ _ t2191 ⟨c1355,c143,c1283,c1555,c1720,c1840,c1212,c1220,c1232,c1211,c1216,c1225,c48,trivial⟩

  have c2193 := check_sound v _ _ t2193 ⟨c1791,c1470,c1635,c1247,c1212,c1220,c1211,c1216,c51,trivial⟩

  have c2194 := check_sound v _ _ t2194 ⟨c1241,c1243,c2193,c1232,c122,c1225,c1263,c54,c1534,c1211,c1212,trivial⟩

  have c2195 := check_sound v _ _ t2195 ⟨c1275,c1279,c2191,c1355,c1241,c1243,c2193,c1233,c1234,c1231,c113,c1253,c1258,c2194,c140,c1247,c1228,c1671,c79,c1221,c1219,trivial⟩

  have c2196 := check_sound v _ _ t2196 ⟨c1367,c1366,c1362,c1372,c208,c201,c1317,c1275,c1323,c1279,c2188,c1328,c2191,c2195,c110,c117,c1231,c1253,c1234,c1258,c1791,c1635,c1819,c1221,c1263,c1219,c122,c82,c1247,c1238,c1242,trivial⟩

  have c2197 := check_sound v _ _ t2197 ⟨c1355,c141,c1354,c1348,c1353,c1345,c85,c82,c173,c1238,c1334,c1242,c1339,c1247,c1344,c1795,trivial⟩

  have c2198 := check_sound v _ _ t2198 ⟨c1355,c141,c1354,c1348,c1353,c1345,c2197,c1219,c1221,c1609,c1639,c1247,c1344,c1242,c1339,c1238,c1334,c90,c173,trivial⟩

  have c2199 := check_sound v _ _ t2199 ⟨c1355,c144,c141,c1354,c1348,c1353,c1345,c2198,c1233,c1234,c1228,c1231,c89,c109,c168,trivial⟩

  have c2200 := check_sound v _ _ t2200 ⟨c1354,c1348,c1353,c1345,c1355,c141,c144,c2199,c106,c117,c116,c1231,c1331,c168,c1234,c1338,c1344,c1639,c1795,c1221,c1247,c1219,c1242,c84,c1238,trivial⟩

  have c2201 := check_sound v _ _ t2201 ⟨c2200,c1266,c1276,c1354,c1348,c1353,c1345,c1315,c1355,c1318,c1312,c1283,c1325,c1310,c173,c1334,c1339,c1344,c1559,c1844,c1724,c1212,c1232,c1220,c1211,c1225,c1216,c48,trivial⟩

  have c2202 := check_sound v _ _ t2202 ⟨c2200,c1354,c1348,c1353,c1345,c1315,c1355,c1318,c2201,c121,c1309,c1325,c1313,c168,c177,c1256,c1334,c1259,c1339,c1263,c1344,c1703,c1538,c1823,c1220,c1212,c1232,c1216,c1211,c1225,c48,trivial⟩

  have c2203 := check_sound v _ _ t2203 ⟨c1355,c148,c1314,c119,c116,c109,c1331,c1253,c1231,c1338,c1258,c1234,c1344,c1263,c1823,trivial⟩

  have c2204 := check_sound v _ _ t2204 ⟨c1459,c1624,c1212,c1220,c1221,c1211,c1216,c1219,c50,c84,trivial⟩

  have c2205 := check_sound v _ _ t2205 ⟨c2204,c1232,c1233,c1225,c1228,c81,c88,c1219,c53,c1221,c1211,c1414,c1212,trivial⟩

  have c2206 := check_sound v _ _ t2206 ⟨c1354,c1348,c1353,c1345,c2200,c1266,c1276,c2202,c1321,c1322,c2203,c121,c1311,c1283,c2205,trivial⟩

  have c2207 := check_sound v _ _ t2207 ⟨c1277,c1278,c1269,c1272,c101,trivial⟩

  have c2208 := check_sound v _ _ t2208 ⟨c2206,c1354,c1348,c1353,c1345,c121,c2207,c1283,c2205,c173,c1334,c1339,c1344,c1559,c1844,c1724,c1212,c1232,c1220,c1211,c1225,c1216,c48,trivial⟩

  have c2209 := check_sound v _ _ t2209 ⟨c2208,c2206,c1355,c144,c1241,c1243,c1247,c1354,c1348,c1353,c1345,c173,c168,c1334,c1339,c1344,c1795,c1675,c1233,c1234,c1221,c1228,c1231,c1219,c112,c79,trivial⟩

  have c2210 := check_sound v _ _ t2210 ⟨c1233,c1234,c1228,c1231,c89,c81,c113,c1219,c1331,c1221,c1338,c1675,c1344,trivial⟩

  have c2211 := check_sound v _ _ t2211 ⟨c2206,c1354,c1348,c1353,c1345,c1355,c2208,c144,c1241,c1243,c1247,c2209,c2210,c2198,c1795,c1344,c1338,c1339,c1331,c1334,c120,c177,trivial⟩

  have c2212 := check_sound v _ _ t2212 ⟨c1452,c1617,c1212,c1220,c1211,c1216,c51,trivial⟩

  have c2213 := check_sound v _ _ t2213 ⟨c2212,c1232,c1225,c54,c58,c1211,c1216,c1212,c1220,c1407,trivial⟩

  have c2214 := check_sound v _ _ t2214 ⟨c1366,c1354,c1355,c2196,c1348,c1353,c1345,c1359,c2206,c2211,c141,c148,c2213,c1263,c1257,c1258,c1259,c1250,c1253,c1256,c75,trivial⟩

  have c2215 := check_sound v _ _ t2215 ⟨c1451,c1616,c1212,c1220,c1211,c1216,c51,trivial⟩

  have c2216 := check_sound v _ _ t2216 ⟨c2215,c1232,c1225,c54,c58,c1211,c1216,c1212,c1220,c1406,trivial⟩

  have c2217 := check_sound v _ _ t2217 ⟨c1356,c148,c149,c1351,c1347,c174,c178,c180,c1256,c1334,c1259,c1339,c1263,c1344,c2216,c119,c116,c109,c352,c1231,c356,c1234,c360,c1451,c1616,c1212,c1220,c1211,c1216,c48,c50,c87,c83,c25,c29,c263,c243,c248,c266,c244,c252,c420,trivial⟩

  have c2218 := check_sound v _ _ t2218 ⟨c1365,c1381,c1375,c235,trivial⟩

  have c2219 := check_sound v _ _ t2219 ⟨c141,c149,c2217,c1359,trivial⟩

  have c2220 := check_sound v _ _ t2220 ⟨c1362,c1372,c1350,c209,trivial⟩

  have c2221 := check_sound v _ _ t2221 ⟨c119,c117,c349,c169,c404,c90,c85,c355,c408,c285,c263,c360,c290,c266,c295,c853,trivial⟩

  have c2222 := check_sound v _ _ t2222 ⟨c92,c89,c85,c273,c263,c275,c266,c279,c825,trivial⟩

  have c2223 := check_sound v _ _ t2223 ⟨c153,c307,c349,c404,c311,c355,c408,c360,c2222,c113,c315,c589,c754,c874,c244,c252,c264,c2181,trivial⟩

  have c2224 := check_sound v _ _ t2224 ⟨c265,c266,c260,c263,c59,c82,trivial⟩

  have c2225 := check_sound v _ _ t2225 ⟨c59,c55,c1216,c1211,c1220,c1212,c1388,trivial⟩

  have c2226 := check_sound v _ _ t2226 ⟨c2221,c2223,c1311,c169,c1321,c120,c115,c1328,c363,c1231,c370,c1234,c376,c2224,c2225,c86,c82,c1219,c1221,c1388,c1212,c1211,c54,c25,c29,c243,c248,c244,c252,c421,trivial⟩

  have c2227 := check_sound v _ _ t2227 ⟨c2226,c163,c349,c394,c404,c355,c399,c408,c360,c623,c788,c908,c244,c252,c264,c2181,c110,c113,c2224,trivial⟩

  have c2228 := check_sound v _ _ t2228 ⟨c1359,c150,c2227,trivial⟩

  have c2229 := check_sound v _ _ t2229 ⟨c349,c394,c170,c92,c355,c399,c89,c360,c824,c273,c279,c275,trivial⟩

  have c2230 := check_sound v _ _ t2230 ⟨c2224,c2229,c152,c115,c1311,c363,c1231,c1321,c370,c1234,c1328,c376,c2225,c86,c82,c1219,c1221,c1388,c1212,c1211,c54,c25,c29,c243,c248,c244,c252,c421,trivial⟩

  have c2231 := check_sound v _ _ t2231 ⟨c120,c113,c349,c394,c170,c355,c399,c307,c360,c311,c315,c588,c753,c873,c244,c252,c264,c2181,trivial⟩

  have c2232 := check_sound v _ _ t2232 ⟨c2230,c119,c349,c394,c170,c355,c399,c90,c85,c360,c285,c263,c290,c266,c295,c852,trivial⟩

  have c2233 := check_sound v _ _ t2233 ⟨c2228,c2177,c1347,c150,c2231,c2232,trivial⟩

  have c2234 := check_sound v _ _ t2234 ⟨c2233,c145,c1359,c1347,c180,trivial⟩

  have c2235 := check_sound v _ _ t2235 ⟨c205,c210,c2234,trivial⟩

  have c2236 := check_sound v _ _ t2236 ⟨c144,c119,c120,c115,c1241,c85,c1231,c1243,c1219,c1234,c1247,c1221,c1608,trivial⟩

  have c2237 := check_sound v _ _ t2237 ⟨c89,c85,c1228,c1219,c1233,c1221,c1623,trivial⟩

  have c2238 := check_sound v _ _ t2238 ⟨c1623,c1413,c1232,c1212,c1225,c1211,c54,trivial⟩

  have c2239 := check_sound v _ _ t2239 ⟨c1347,c1334,c174,c178,c1339,c1272,c1344,c1278,c2236,c121,c1283,c2237,c118,c2238,c1220,c1221,c1216,c1219,c59,c84,trivial⟩

  have c2240 := check_sound v _ _ t2240 ⟨c117,c120,c113,c349,c1314,c382,c1231,c355,c1322,c384,c1234,c360,c1328,c388,c2225,c301,c309,c315,c752,c587,c872,c252,c244,c264,c2181,trivial⟩

  have c2241 := check_sound v _ _ t2241 ⟨c2240,c349,c92,c382,c355,c384,c360,c388,c667,c823,c253,c279,c251,c274,c54,c270,trivial⟩

  have c2242 := check_sound v _ _ t2242 ⟨c2240,c2224,c2241,c151,c115,c1311,c363,c1231,c1321,c370,c1234,c1328,c376,c2225,c86,c82,c1219,c1221,c1388,c1212,c1211,c54,c25,c29,c243,c248,c244,c252,c421,trivial⟩

  have c2243 := check_sound v _ _ t2243 ⟨c851,c502,c667,c295,c244,c252,c289,c243,c248,c282,c20,trivial⟩

  have c2244 := check_sound v _ _ t2244 ⟨c2239,c145,c150,c2240,c2242,c119,c110,c349,c382,c355,c384,c360,c388,c2243,c264,c266,c257,c263,c85,c79,c171,c24,c394,c243,c399,c244,c620,trivial⟩

  have c2245 := check_sound v _ _ t2245 ⟨c2234,c2244,c1359,c145,c150,c162,c2242,c349,c404,c382,c110,c355,c408,c384,c360,c388,c621,c906,c786,c244,c264,c252,c2181,trivial⟩

  have c2246 := check_sound v _ _ t2246 ⟨c257,c243,c2181,c23,c252,c282,c732,c289,c295,trivial⟩

  have c2247 := check_sound v _ _ t2247 ⟨c257,c2246,c244,c458,c567,c252,c295,c248,c289,c27,c282,trivial⟩

  have c2248 := check_sound v _ _ t2248 ⟨c2247,c264,c852,c503,c668,c295,c244,c252,c289,c243,c248,c282,c20,trivial⟩

  have c2249 := check_sound v _ _ t2249 ⟨c852,c908,c295,c408,c290,c404,c285,c170,c90,trivial⟩

  have c2250 := check_sound v _ _ t2250 ⟨c2249,c266,c263,c85,c82,c170,c285,c404,c290,c408,c295,c1048,trivial⟩

  have c2251 := check_sound v _ _ t2251 ⟨c2248,c109,c106,c2250,trivial⟩

  have c2252 := check_sound v _ _ t2252 ⟨c58,c51,c1225,c1211,c1232,c1212,c1469,trivial⟩

  have c2253 := check_sound v _ _ t2253 ⟨c2252,c1216,c1220,c1424,c1634,c1212,c1232,c1211,c1225,c54,trivial⟩

  have c2254 := check_sound v _ _ t2254 ⟨c121,c2253,c1328,c1322,c1314,c376,c902,c617,c782,c264,c2224,c244,c252,c112,c2181,trivial⟩

  have c2255 := check_sound v _ _ t2255 ⟨c1359,c1347,c180,trivial⟩

  have c2256 := check_sound v _ _ t2256 ⟨c2245,c352,c356,c2235,c204,c397,c369,c400,c372,c2255,c145,c150,c1331,c360,c1338,c2251,c1344,c2254,trivial⟩

  have c2257 := check_sound v _ _ t2257 ⟨c2253,c1328,c1322,c1314,c376,c903,c618,c783,c264,c2224,c244,c252,c112,c2181,trivial⟩

  have c2259 := check_sound v _ _ t2259 ⟨c376,c109,c903,c618,c783,c264,c244,c252,c2181,trivial⟩

  have c2260 := check_sound v _ _ t2260 ⟨c99,c315,c589,c754,c244,c252,c2181,trivial⟩

  have c2261 := check_sound v _ _ t2261 ⟨c307,c311,c264,c266,c2260,c106,c85,c263,trivial⟩

  have c2262 := check_sound v _ _ t2262 ⟨c2245,c352,c356,c369,c2255,c372,c145,c150,c1331,c360,c1338,c1344,c2257,c2251,c399,c2259,c394,c169,c307,c311,c2261,c874,c853,c315,c295,c90,c290,c285,trivial⟩

  have c2263 := check_sound v _ _ t2263 ⟨c263,c273,c79,trivial⟩

  have c2264 := check_sound v _ _ t2264 ⟨c360,c623,c788,c908,c992,c244,c252,c253,c264,c265,c266,c2181,c279,c274,c275,c2263,c106,c251,c260,c270,c47,trivial⟩

  have c2265 := check_sound v _ _ t2265 ⟨c2245,c352,c356,c2256,c407,c409,c2262,c203,c397,c400,c2264,c150,c304,c1359,c1347,c1334,c366,c310,c174,c178,c1339,c371,c1272,c1344,c376,c1278,c1089,c1283,c315,c2237,trivial⟩

  have c2266 := check_sound v _ _ t2266 ⟨c2245,c2265,c413,c414,c144,c150,c288,c304,c1359,c1347,c2255,c366,c291,c310,c174,c178,c1334,c371,c1272,c1339,c376,c1278,c1344,c1283,c2237,c315,c759,c879,c1019,c253,c265,c295,c251,c260,c51,trivial⟩

  have c2267 := check_sound v _ _ t2267 ⟨c112,c376,c904,c619,c784,c264,c244,c252,c2181,trivial⟩

  have c2268 := check_sound v _ _ t2268 ⟨c361,c2245,c2266,c1331,c1338,c1344,c352,c356,c360,c364,c2265,c413,c414,c373,c368,c2255,c2262,c145,c408,c2267,c1314,c404,c1322,c179,c1328,c394,c2253,c399,c2251,trivial⟩

  have c2269 := check_sound v _ _ t2269 ⟨c1331,c1338,c1344,c352,c356,c360,c145,c1328,c2253,c106,c1231,c2248,c1234,c400,c1469,c1634,c397,c1212,c1220,c1221,c202,c1211,c1216,c1219,c407,c48,c50,c77,c409,c25,c625,c243,c244,trivial⟩

  have c2270 := check_sound v _ _ t2270 ⟨c2245,c2268,c372,c369,c2266,c2265,c413,c414,c1314,c1322,c2269,c1359,c1347,c178,trivial⟩

  have c2271 := check_sound v _ _ t2271 ⟨c625,c790,c910,c244,c252,c264,c2181,trivial⟩

  have c2272 := check_sound v _ _ t2272 ⟨c2245,c352,c356,c2266,c360,c2265,c413,c414,c2268,c372,c369,c2270,c112,c2271,c409,c407,c202,c397,c400,c789,c909,c624,c252,c264,c244,c2181,trivial⟩

  have c2273 := check_sound v _ _ t2273 ⟨c93,c2248,c400,c397,c202,c369,c372,c376,c904,c619,c784,c264,c244,c252,c2181,trivial⟩

  have c2274 := check_sound v _ _ t2274 ⟨c2272,c266,c2224,c263,c145,c85,c1359,c1347,c174,trivial⟩

  have c2275 := check_sound v _ _ t2275 ⟨c2272,c2245,c352,c356,c2266,c360,c2265,c413,c414,c2273,c109,c2274,c904,c909,c376,c400,c372,c397,c369,c202,trivial⟩

  have c2276 := check_sound v _ _ t2276 ⟨c2245,c352,c356,c2266,c360,c2265,c413,c414,c2275,c407,c409,c910,c2271,c2274,c109,trivial⟩

  have c2277 := check_sound v _ _ t2277 ⟨c263,c2263,c82,c275,c285,c279,c290,c938,c295,trivial⟩

  have c2278 := check_sound v _ _ t2278 ⟨c2245,c352,c356,c2265,c413,c414,c2266,c360,c2272,c2276,c103,c99,c2277,c266,c909,c910,c399,c400,c408,c409,c394,c397,c404,c407,c202,c179,trivial⟩

  have c2279 := check_sound v _ _ t2279 ⟨c1377,c1376,c1366,c1367,c1368,c2214,c2218,c1356,c1351,c1352,c2220,c2219,c2278,trivial⟩

  have c2280 := check_sound v _ _ t2280 ⟨c89,c85,c1228,c1219,c1233,c1221,c1640,trivial⟩

  have c2281 := check_sound v _ _ t2281 ⟨c352,c356,c360,c2264,c1085,c400,c414,c397,c413,c203,trivial⟩

  have c2282 := check_sound v _ _ t2282 ⟨c1357,c121,c1358,c176,c404,c167,c382,c1334,c408,c307,c384,c1339,c311,c1344,c2280,c315,c2281,c388,c117,c1081,c343,c360,c353,trivial⟩

  have c2283 := check_sound v _ _ t2283 ⟨c120,c112,c116,c1331,c1231,c1241,c1338,c1234,c1243,c1344,c1796,c1247,trivial⟩

  have c2284 := check_sound v _ _ t2284 ⟨c1796,c1676,c1233,c1221,c1228,c1219,c79,trivial⟩

  have c2285 := check_sound v _ _ t2285 ⟨c2284,c1247,c1242,c1238,c86,c82,c1228,c1219,c1233,c1221,c1640,trivial⟩

  have c2286 := check_sound v _ _ t2286 ⟨c1357,c121,c2282,c2283,c2285,c1344,c1338,c1339,c1331,c1334,c119,c115,c172,c1241,c1231,c85,c1243,c1234,c1219,c1247,c1610,c1221,trivial⟩

  have c2288 := check_sound v _ _ t2288 ⟨c1560,c1845,c1725,c1212,c1232,c1220,c1211,c1225,c1216,c48,trivial⟩

  have c2289 := check_sound v _ _ t2289 ⟨c1232,c1233,c1225,c1228,c88,c81,c53,c1219,c1211,c1221,c1212,c1415,trivial⟩

  have c2290 := check_sound v _ _ t2290 ⟨c2289,c1460,c1625,c1212,c1220,c1221,c1211,c1216,c1219,c50,c84,trivial⟩

  have c2291 := check_sound v _ _ t2291 ⟨c2288,c1344,c1339,c1334,c172,c2290,trivial⟩

  have c2292 := check_sound v _ _ t2292 ⟨c1360,c1363,c1369,c1357,c2286,c144,c2291,c1283,c1276,c2207,c1266,trivial⟩

  have c2293 := check_sound v _ _ t2293 ⟨c1276,c2207,c1266,trivial⟩

  have c2294 := check_sound v _ _ t2294 ⟨c1360,c1363,c1369,c1357,c2292,c1347,c1351,c1356,c144,c2293,c1283,c1563,c1728,c1848,c1212,c1220,c1232,c1211,c1216,c1225,c48,trivial⟩

  have c2295 := check_sound v _ _ t2295 ⟨c112,c113,c404,c394,c352,c408,c399,c356,c2264,trivial⟩

  have c2296 := check_sound v _ _ t2296 ⟨c1264,c1273,c2295,c1268,c2285,c1280,c1344,c1271,c1338,c115,c1331,trivial⟩

  have c2297 := check_sound v _ _ t2297 ⟨c1799,c1879,c1643,c1247,c1344,c1221,c1242,c1243,c1338,c1219,c1238,c1241,c1331,c82,c117,trivial⟩

  have c2298 := check_sound v _ _ t2298 ⟨c1360,c1363,c1369,c1358,c1357,c2292,c1347,c1351,c1356,c2294,c121,c2297,c1233,c1234,c1228,c1231,c2295,c2296,c2285,c89,c1278,c1344,c1272,c1339,c166,c1334,trivial⟩

  have c2299 := check_sound v _ _ t2299 ⟨c1338,c1339,c1331,c1334,c115,c110,c176,c2213,c1347,c1356,c1351,trivial⟩

  have c2300 := check_sound v _ _ t2300 ⟨c1539,c1824,c1704,c1212,c1232,c1220,c1211,c1225,c1216,c48,trivial⟩

  have c2301 := check_sound v _ _ t2301 ⟨c2298,c148,c141,c1360,c1363,c1369,c1357,c2300,c1344,c1338,c1339,c2299,c1331,c1334,c1231,c1234,c1827,c1453,c1618,c1356,c1212,c1220,c1351,c1211,c1216,c1347,c51,c176,c119,trivial⟩

  have c2302 := check_sound v _ _ t2302 ⟨c1360,c1363,c1369,c1357,c2298,c141,c148,c2301,c1263,c1257,c1258,c1259,c1250,c1253,c1256,c75,trivial⟩

  have c2303 := check_sound v _ _ t2303 ⟨c128,c1253,c1328,c1870,c2253,c1234,c106,c1231,trivial⟩

  have c2304 := check_sound v _ _ t2304 ⟨c2302,c1320,c1324,c2288,c2300,c1263,c1258,c1259,c2303,c146,c1283,c1256,c1278,c167,c1272,trivial⟩

  have c2305 := check_sound v _ _ t2305 ⟨c1258,c1259,c1253,c1256,c2283,c167,trivial⟩

  have c2306 := check_sound v _ _ t2306 ⟨c2302,c1337,c1340,c1344,c2304,c137,c139,c2305,c1263,c1908,c1824,c1247,c1234,c1243,c1231,c1241,c109,c106,c110,c178,c404,c176,c167,c346,c408,c203,c354,c413,c360,c414,c910,c994,c266,c279,c263,c275,c80,c273,trivial⟩

  have c2308 := check_sound v _ _ t2308 ⟨c1929,c1845,c1725,c1247,c1233,c1221,c1242,c1228,c1219,c1238,c77,trivial⟩

  have c2309 := check_sound v _ _ t2309 ⟨c2285,c1269,c1277,c2308,c1283,c132,c1328,c1750,c1870,c1954,c1221,c1233,c1247,c1219,c1228,c1242,c77,c1238,trivial⟩

  have c2310 := check_sound v _ _ t2310 ⟨c2309,c2288,c123,c125,c1283,c1328,c1276,c2253,c1266,trivial⟩

  have c2311 := check_sound v _ _ t2311 ⟨c2279,c1377,c2302,c1381,c1375,c231,c234,c1320,c1337,c1324,c1340,c1344,c2306,c2310,trivial⟩

  have c2312 := check_sound v _ _ t2312 ⟨c1376,c2311,c1372,c2279,c1377,c1381,c1375,c126,c133,c134,c231,c234,c1320,c200,c1324,c1275,c1328,c1279,c1283,c1721,c1841,c1925,c1221,c1233,c1247,c1219,c1228,c1242,c77,c1238,trivial⟩

  have c2313 := check_sound v _ _ t2313 ⟨c143,c172,c176,c2187,trivial⟩

  have c2314 := check_sound v _ _ t2314 ⟨c120,c115,c85,c1231,c1219,c1234,c1221,c1636,trivial⟩

  have c2315 := check_sound v _ _ t2315 ⟨c2314,c179,c2221,c2223,trivial⟩

  have c2316 := check_sound v _ _ t2316 ⟨c2313,c131,c1328,c2315,c169,c115,c119,c1231,c1241,c1234,c1243,c1792,c1247,trivial⟩

  have c2317 := check_sound v _ _ t2317 ⟨c200,c207,c1275,c1279,c2316,c124,c122,c1328,c1283,c1556,c1721,c1841,c1212,c1220,c1232,c1211,c1216,c1225,c48,trivial⟩

  have c2318 := check_sound v _ _ t2318 ⟨c124,c122,c1328,c1588,c1753,c2191,c1212,c1220,c1276,c1211,c1216,c1266,c51,trivial⟩

  have c2319 := check_sound v _ _ t2319 ⟨c1277,c1278,c1279,c1269,c1272,c1275,c105,trivial⟩

  have c2320 := check_sound v _ _ t2320 ⟨c1848,c1932,c1233,c1247,c1228,c1242,c77,c1238,trivial⟩

  have c2321 := check_sound v _ _ t2321 ⟨c1351,c1352,c1347,c1350,c2317,trivial⟩

  have c2322 := check_sound v _ _ t2322 ⟨c2320,c1728,c1219,c1221,trivial⟩

  have c2323 := check_sound v _ _ t2323 ⟨c143,c2319,c1283,c2322,c1356,c1352,c2321,c1350,c1323,c207,c1317,trivial⟩

  have c2324 := check_sound v _ _ t2324 ⟨c1636,c1672,c1234,c1247,c1231,c1243,c110,c1241,trivial⟩

  have c2325 := check_sound v _ _ t2325 ⟨c1233,c1234,c1228,c1231,c79,c113,trivial⟩

  have c2326 := check_sound v _ _ t2326 ⟨c131,c200,c207,c1317,c1323,c1328,c2324,c1221,c1219,c2325,c1792,c1247,c1242,c1243,c1238,c1241,c82,c117,trivial⟩

  have c2327 := check_sound v _ _ t2327 ⟨c1799,c1873,c1247,c1328,c1242,c1321,c1238,c1311,c84,trivial⟩

  have c2328 := check_sound v _ _ t2328 ⟨c2302,c1350,c1352,c1356,c1363,c131,c1357,c1369,c1361,c2327,c1233,c1234,c2325,c1228,c1231,c397,c407,c79,c106,c400,c409,c343,c2264,c353,trivial⟩

  have c2329 := check_sound v _ _ t2329 ⟨c2302,c131,c1350,c1352,c1356,c2328,c1219,c1221,c1643,c1679,c1753,c1233,c1247,c1328,c1228,c1242,c1321,c1238,c1311,c88,trivial⟩

  have c2330 := check_sound v _ _ t2330 ⟨c1646,c1682,c1756,c1233,c1247,c1328,c1228,c1242,c1321,c1238,c1311,c88,trivial⟩

  have c2331 := check_sound v _ _ t2331 ⟨c2302,c131,c2329,c2326,c1372,c1376,c2330,c1221,c1219,c1233,c2325,c1228,c196,c77,c1317,c1238,c1323,c1242,c1328,c1247,c1960,trivial⟩

  have c2332 := check_sound v _ _ t2332 ⟨c2302,c131,c2329,c2326,c1372,c1376,c2330,c1221,c1219,c2331,c1802,c1876,c1247,c1328,c1242,c1321,c1238,c1311,c84,trivial⟩

  have c2333 := check_sound v _ _ t2333 ⟨c132,c1321,c1322,c1324,c1311,c1314,c1320,c152,trivial⟩

  have c2334 := check_sound v _ _ t2334 ⟨c1876,c1877,c2311,c1382,trivial⟩

  have c2335 := check_sound v _ _ t2335 ⟨c2332,c133,c132,c2333,c1328,c2310,c1344,c2334,c1338,c1331,c2325,c2324,c1219,c1221,trivial⟩

  have c2336 := check_sound v _ _ t2336 ⟨c1673,c1674,c2279,c1382,trivial⟩

  have c2337 := check_sound v _ _ t2337 ⟨c1234,c1231,c1233,c1228,c1242,c1243,c1238,c1241,c86,c106,trivial⟩

  have c2338 := check_sound v _ _ t2338 ⟨c123,c133,c2337,c1247,c2336,c1221,c1219,c2325,c1331,c1338,c1344,c1955,c1956,c2279,c1382,trivial⟩

  have c2339 := check_sound v _ _ t2339 ⟨c1793,c1794,c2279,c1382,trivial⟩

  have c2340 := check_sound v _ _ t2340 ⟨c1345,c1328,c1321,c1322,c1323,c2333,c1311,c1314,c2278,c151,c1317,trivial⟩

  have c2341 := check_sound v _ _ t2341 ⟨c132,c131,c1373,c1379,c1370,c2311,c1378,trivial⟩

  have c2342 := check_sound v _ _ t2342 ⟨c2335,c1366,c1367,c2341,c2340,c2336,c2339,c1221,c2338,c1219,c1379,c145,c2325,c2279,c1362,c1958,c199,c1356,c1350,c1352,trivial⟩

  have c2343 := check_sound v _ _ t2343 ⟨c1233,c1228,c1232,c1225,c79,c77,c1269,c53,c1277,c1211,c1283,c1212,c1557,trivial⟩

  have c2344 := check_sound v _ _ t2344 ⟨c1232,c1225,c2343,c1219,c1221,c1722,c1427,c1283,c1212,c1276,c1211,c1266,c54,trivial⟩

  have c2345 := check_sound v _ _ t2345 ⟨c1232,c1233,c1225,c1228,c2344,c1328,c1321,c1311,c81,c88,c89,c1219,c53,c1269,c1221,c1211,c1277,c1212,c1283,c1416,trivial⟩

  have c2346 := check_sound v _ _ t2346 ⟨c1646,c1644,c1367,c1356,c1362,c1352,c206,c1350,trivial⟩

  have c2347 := check_sound v _ _ t2347 ⟨c1321,c1323,c1311,c1317,c2346,c1220,c1221,c1216,c1219,c84,c85,c50,c1269,c1211,c1277,c1212,c1283,c1461,trivial⟩

  have c2348 := check_sound v _ _ t2348 ⟨c143,c1345,c1357,c2278,c2345,c2347,c1328,c1472,c1842,c1637,c1212,c1283,c1220,c1211,c1276,c1216,c51,c1266,trivial⟩

  have c2349 := check_sound v _ _ t2349 ⟨c1471,c1841,c1212,c1283,c1211,c1276,c51,c1266,trivial⟩

  have c2350 := check_sound v _ _ t2350 ⟨c1321,c1323,c1311,c1317,c2290,c198,c1283,c1275,c1279,trivial⟩

  have c2351 := check_sound v _ _ t2351 ⟨c1636,c2349,c1220,c1216,trivial⟩

  have c2352 := check_sound v _ _ t2352 ⟨c1357,c1345,c1379,c2278,c143,c2348,c1376,c2279,c1372,c2350,c1328,c2318,c1356,c2351,c1352,c1232,c1350,c1225,c200,c1275,c1279,c1283,c1556,c1721,c1212,c1220,c1211,c1216,c48,trivial⟩

  have c2353 := check_sound v _ _ t2353 ⟨c1556,c1721,c1212,c1220,c1211,c1216,c48,trivial⟩

  have c2354 := check_sound v _ _ t2354 ⟨c2351,c1232,c1225,c2353,c1283,c1276,c1266,c54,c58,c1211,c1216,c1212,c1220,c1426,trivial⟩

  have c2355 := check_sound v _ _ t2355 ⟨c1377,c1375,c1376,c2354,c1367,c1368,c2279,c1365,c1382,c232,c1349,c1337,c2220,c1340,c1344,c2253,c2047,c1266,c1283,c1276,trivial⟩

  have c2356 := check_sound v _ _ t2356 ⟨c1598,c1763,c1212,c1220,c1211,c1216,c51,trivial⟩

  have c2357 := check_sound v _ _ t2357 ⟨c1339,c1340,c1337,c227,c1320,c1324,c1328,c1272,c1334,c176,trivial⟩

  have c2358 := check_sound v _ _ t2358 ⟨c1372,c1275,c130,c200,c1332,c1336,c1341,trivial⟩

  have c2359 := check_sound v _ _ t2359 ⟨c1276,c1266,c1279,c1278,c1376,c1377,c1375,c2357,c2358,c2311,c1344,c1382,c2356,trivial⟩

  have c2360 := check_sound v _ _ t2360 ⟨c1366,c1368,c1365,c229,c1320,c1324,c1328,c1272,c1359,c178,trivial⟩

  have c2363 := check_sound v _ _ t2363 ⟨c1269,c2285,trivial⟩

  have c2364 := check_sound v _ _ t2364 ⟨c1883,c2023,c1234,c1263,c1231,c1258,c106,c1253,trivial⟩

  have c2365 := check_sound v _ _ t2365 ⟨c1343,c2364,c1382,c2311,c1882,c2022,c1234,c1263,c1231,c1258,c106,c1253,trivial⟩

  have c2366 := check_sound v _ _ t2366 ⟨c1343,c2363,c137,c2365,c1241,c1243,c1247,c1966,c1967,c2311,c1382,trivial⟩

  have c2367 := check_sound v _ _ t2367 ⟨c1343,c1381,c2311,c230,c1909,c174,c1263,c1256,c1259,trivial⟩

  have c2368 := check_sound v _ _ t2368 ⟨c2367,c1382,c1910,c1968,c1263,c1377,c1259,c1375,c1256,c229,c174,trivial⟩

  have c2369 := check_sound v _ _ t2369 ⟨c1366,c1359,c1327,c1368,c1343,c1370,c2214,c2219,c1365,c2360,c229,c1271,c174,c109,c1256,c1231,c1259,c1234,c1263,c1826,trivial⟩

  have c2370 := check_sound v _ _ t2370 ⟨c1343,c1370,c2214,c1366,c2219,c2369,c1375,c1377,c1884,c2024,c1234,c1263,c1231,c1258,c106,c1253,trivial⟩

  have c2371 := check_sound v _ _ t2371 ⟨c1343,c1370,c2214,c1368,c1366,c2219,c139,c1365,c1359,c2368,c1247,c1243,c1241,c2370,c1382,c1381,c2311,c230,c178,c174,c109,c1256,c1231,c1259,c1234,c1263,c1825,trivial⟩

  have c2372 := check_sound v _ _ t2372 ⟨c1366,c1343,c2371,c2341,c2340,c145,c2338,c1872,c1871,c1382,c2311,trivial⟩

  have c2373 := check_sound v _ _ t2373 ⟨c2341,c1343,c1370,c2311,c1378,c1373,c1381,c1366,c1368,c1359,c1365,c230,c178,c174,c1272,c1278,c1283,c1930,c1846,c1247,c1233,c1242,c1228,c1238,c88,trivial⟩

  have c2374 := check_sound v _ _ t2374 ⟨c2341,c2373,c2366,c2308,c1277,c1283,trivial⟩

  have c2375 := check_sound v _ _ t2375 ⟨c2335,c2372,trivial⟩

  have c2376 := check_sound v _ _ t2376 ⟨c1343,c2375,c142,c2374,c1382,c1931,c1847,c1727,c1247,c1233,c1221,c1242,c1228,c1219,c1238,c77,trivial⟩

  have c2377 := check_sound v _ _ t2377 ⟨c1272,c1327,c1366,c1359,c2360,c1375,c168,c1377,c85,c1764,c1219,c1221,trivial⟩

  have c2378 := check_sound v _ _ t2378 ⟨c1343,c2375,c144,c142,c2374,c1382,c2376,c1283,c1277,c1278,c1269,c2377,c2366,trivial⟩

  have c2379 := check_sound v _ _ t2379 ⟨c1343,c2378,c1267,c137,c2366,c2372,trivial⟩

  have c2380 := check_sound v _ _ t2380 ⟨c2379,c128,c2253,c2216,c1328,c1263,c1322,c1324,c1257,c1258,c1314,c1320,c1250,c1253,c152,c75,trivial⟩

  have c2381 := check_sound v _ _ t2381 ⟨c116,c106,c1314,c1231,c1322,c1234,c1328,c1872,trivial⟩

  have c2382 := check_sound v _ _ t2382 ⟨c1343,c1370,c2214,c1366,c2219,c2380,c2379,c128,c1270,c2381,c1253,c1258,c1263,c2012,c2024,c2360,c1377,c1375,trivial⟩

  have c2383 := check_sound v _ _ t2383 ⟨c2379,c1343,c1370,c1366,c1368,c2214,c2219,c1365,c128,c2382,c1382,c2311,c1381,c230,c1320,c1324,c1328,c2011,c1871,c1751,c1263,c1232,c1220,c1257,c1225,c1216,c1250,c57,trivial⟩

  have c2384 := check_sound v _ _ t2384 ⟨c1343,c2383,c2302,c2365,c2380,trivial⟩

  have c2385 := check_sound v _ _ t2385 ⟨c1343,c2384,c146,c2379,c2288,c2300,c1283,c1263,c1276,c1278,c1257,c1259,c1266,c1272,c1250,c1256,c101,c75,trivial⟩

  have c2386 := check_sound v _ _ t2386 ⟨c2379,c2216,c1263,c1257,c1250,c60,c59,c55,c1225,c1216,c1211,c1232,c1220,c1212,c1389,trivial⟩

  have c2387 := check_sound v _ _ t2387 ⟨c2384,c2379,c2386,c1266,c1276,c1283,c1343,c148,c2385,c1368,c1365,c229,c230,c1375,c1381,c1377,c1382,c2059,trivial⟩

  have c2388 := check_sound v _ _ t2388 ⟨c2379,c1343,c2384,c146,c2385,c1366,c1359,c2386,c1266,c1276,c1283,c2387,c174,c1256,c1259,c1263,c1986,c1987,c2311,c1382,trivial⟩

  have c2389 := check_sound v _ _ t2389 ⟨c1370,c1373,c1379,c1378,c2311,trivial⟩

  have c2390 := check_sound v _ _ t2390 ⟨c2388,c2379,c1343,c2389,c123,c1329,c125,c1270,c1377,c2355,c2311,c1375,c1382,c2360,c2058,c2359,c1283,trivial⟩

  have c2391 := check_sound v _ _ t2391 ⟨c1343,c2379,c2388,c2389,c125,c123,c2390,c2345,c1882,c1871,c1884,c1368,c1328,c1382,c1365,c1324,c1381,c1320,c230,trivial⟩

  have c2392 := check_sound v _ _ t2392 ⟨c2354,c1283,c1328,c1278,c1334,c1272,c176,trivial⟩

  have c2393 := check_sound v _ _ t2393 ⟨c2391,c2389,c1344,c1340,c1337,c1338,c123,c128,c1331,c1328,c181,c2016,c2240,c1263,c1253,c1258,trivial⟩

  have c2394 := check_sound v _ _ t2394 ⟨c2391,c2389,c1344,c1381,c1339,c1340,c1337,c228,c233,c1320,c1365,c1324,c1368,c2393,c2354,c2392,c1328,c1991,c125,c1334,c1263,c172,c1259,c1256,trivial⟩

  have c2395 := check_sound v _ _ t2395 ⟨c1731,c1851,c1566,c1220,c1232,c1212,c1216,c1225,c1211,c48,trivial⟩

  have c2396 := check_sound v _ _ t2396 ⟨c2395,c1368,c1365,c230,c1320,c1324,c1328,c1842,c1557,c1722,c1232,c1212,c1220,c1225,c1211,c1216,c48,trivial⟩

  have c2397 := check_sound v _ _ t2397 ⟨c1367,c1368,c1362,c1365,c199,c233,trivial⟩

  have c2398 := check_sound v _ _ t2398 ⟨c2394,c1381,c130,c129,c2396,c1283,c1276,c1279,c1266,c1275,c104,c2397,c2354,c1328,c1323,c1324,c1317,c1320,c161,trivial⟩

  have c2399 := check_sound v _ _ t2399 ⟨c1600,c1885,c1765,c1212,c1232,c1220,c1211,c1225,c1216,c48,trivial⟩

  have c2400 := check_sound v _ _ t2400 ⟨c1317,c1323,c1333,c127,c1347,c2392,trivial⟩

  have c2401 := check_sound v _ _ t2401 ⟨c1876,c1591,c1756,c1232,c1212,c1220,c1225,c1211,c1216,c48,trivial⟩

  have c2402 := check_sound v _ _ t2402 ⟨c2401,c2395,c1328,c1322,c1323,c1317,c196,c1275,c1279,c1283,c122,c1314,c2240,c115,c1253,c1231,c1258,c1234,c1263,c1830,trivial⟩

  have c2403 := check_sound v _ _ t2403 ⟨c2395,c2399,c1356,c1351,c1352,c1350,c2402,c127,c2400,c1283,c196,c1279,c1275,trivial⟩

  have c2404 := check_sound v _ _ t2404 ⟨c1729,c1849,c1564,c1220,c1232,c1212,c1216,c1225,c1211,c48,trivial⟩

  have c2405 := check_sound v _ _ t2405 ⟨c1351,c1352,c2255,c1350,c206,trivial⟩

  have c2406 := check_sound v _ _ t2406 ⟨c2403,c1367,c1362,c1366,c127,c2405,c1356,c2404,c1283,c1276,c1278,c1279,c1266,c1272,c1275,c104,trivial⟩

  have c2407 := check_sound v _ _ t2407 ⟨c2352,c147,trivial⟩

  have c2408 := check_sound v _ _ t2408 ⟨c1276,c1279,c1266,c1275,c2213,c197,c1263,c1317,c1257,c1323,c1250,c1328,c60,c1874,c1225,c1232,trivial⟩

  have c2409 := check_sound v _ _ t2409 ⟨c1267,c1270,c1274,c197,c1280,c1317,c1265,c1323,c1328,c2014,c1874,c1263,c1234,c1258,c1231,c1253,c106,trivial⟩

  have c2410 := check_sound v _ _ t2410 ⟨c2406,c2407,c122,c1345,c2403,c1367,c1362,c1373,c1378,c1371,c1356,c1353,c1349,c2408,c2409,c188,c2240,c1253,c1258,c1263,c1828,c2213,c1234,c110,c1231,trivial⟩

  have c2411 := check_sound v _ _ t2411 ⟨c110,c117,c1231,c1253,c1234,c1258,c1821,c1263,trivial⟩

  have c2412 := check_sound v _ _ t2412 ⟨c1821,c2225,c1263,c1250,c1257,trivial⟩

  have c2413 := check_sound v _ _ t2413 ⟨c2412,c1232,c1225,c54,c58,c1211,c1216,c1212,c1220,c1427,trivial⟩

  have c2414 := check_sound v _ _ t2414 ⟨c2403,c1367,c1362,c2406,c2407,c122,c2410,c1352,c1350,c199,c206,c1317,c1323,c1328,c2411,c2413,trivial⟩

  have c2415 := check_sound v _ _ t2415 ⟨c2394,c2398,c2414,trivial⟩

  have c2418 := check_sound v _ _ t2418 ⟨c1800,c1912,c1234,c1263,c1231,c1258,c113,c1253,trivial⟩

  have c2419 := check_sound v _ _ t2419 ⟨c115,c113,c178,c1253,c1359,c1258,c1366,c1263,c1914,trivial⟩

  have c2420 := check_sound v _ _ t2420 ⟨c2418,c1356,c1351,c1347,c2419,c1231,c1234,c1802,c1366,c1367,c2405,c1362,trivial⟩

  have c2421 := check_sound v _ _ t2421 ⟨c1373,c1378,c1371,c413,c414,c1231,c2271,c1234,c409,c1802,c1800,c407,c1366,c1356,c2405,trivial⟩

  have c2422 := check_sound v _ _ t2422 ⟨c1366,c1367,c1359,c1362,c199,c197,c397,c369,c177,c400,c372,c1120,c376,trivial⟩

  have c2423 := check_sound v _ _ t2423 ⟨c138,c140,c1373,c1378,c1371,c343,c1241,c353,c1243,c360,c1247,c2420,c413,c414,c2421,c2422,c1969,c1914,c1356,c1263,c1351,c1258,c1259,c1347,c1253,c1256,c112,c167,trivial⟩

  have c2424 := check_sound v _ _ t2424 ⟨c1830,c2025,c1234,c1356,c1231,c1351,c1352,c109,c1347,c1350,c176,c196,trivial⟩

  have c2425 := check_sound v _ _ t2425 ⟨c2424,c1263,c1258,c1259,c1253,c1256,c116,c106,c167,c1231,c1347,c1234,c1351,c1885,c1356,trivial⟩

  have c2426 := check_sound v _ _ t2426 ⟨c1373,c1378,c1371,c413,c414,c2425,c1366,c1367,c2422,c1359,c1362,c360,c197,c354,c177,c346,c116,trivial⟩

  have c2427 := check_sound v _ _ t2427 ⟨c2426,c110,c117,c1231,c1253,c1234,c1258,c1263,c1830,c1828,c1366,c1367,c1356,c1362,c2405,trivial⟩

  have c2428 := check_sound v _ _ t2428 ⟨c140,c138,c2423,c2427,trivial⟩

  have c2429 := check_sound v _ _ t2429 ⟨c2428,c2335,c2341,c2342,c1366,c1367,c2340,c1247,c1362,c1242,c1243,c2337,c1238,c1241,c1874,c1637,c1356,c1221,c1352,c1219,c1350,c82,c199,c117,trivial⟩

  have c2430 := check_sound v _ _ t2430 ⟨c2389,c1379,c2415,c2429,c2428,c143,c2319,c1283,c1933,c1729,c1849,c1247,c1221,c1233,c1242,c1219,c1228,c1238,c77,trivial⟩

  have c2431 := check_sound v _ _ t2431 ⟨c2389,c1379,c2415,c2429,c2428,c143,c2319,c1283,c1935,c1731,c1851,c1247,c1221,c1233,c1242,c1219,c1228,c1238,c77,trivial⟩

  have c2432 := check_sound v _ _ t2432 ⟨c2429,c143,c2430,c1356,c2431,c1366,c1367,c2405,c1362,trivial⟩

  have c2433 := check_sound v _ _ t2433 ⟨c1379,c2389,c2415,c2432,trivial⟩

  have c2434 := check_sound v _ _ t2434 ⟨c136,c1283,c1926,c1842,c1722,c1247,c1233,c1221,c1242,c1228,c1219,c1238,c77,trivial⟩

  have c2435 := check_sound v _ _ t2435 ⟨c2433,c1366,c1367,c1368,c2397,c1362,c1365,c1275,c233,c230,c1279,c206,c1346,c1320,c2255,c1324,c1328,c2434,c133,c2411,c1241,c1243,c1247,c2339,c1905,c1234,c1263,c1231,c1258,c113,c1253,trivial⟩

  have c2436 := check_sound v _ _ t2436 ⟨c1960,c1914,c1328,c1263,c1322,c1258,c1314,c1253,c112,trivial⟩

  have c2437 := check_sound v _ _ t2437 ⟨c2335,c2436,c1247,c1243,c1241,c109,c106,c1314,c1253,c1322,c1258,c1328,c1263,c2016,trivial⟩

  have c2438 := check_sound v _ _ t2438 ⟨c2433,c2335,c135,c2437,c1231,c1234,c1802,c1876,c1830,c1247,c1328,c1263,c1243,c1322,c1258,c1241,c1314,c1253,c116,trivial⟩

  have c2439 := check_sound v _ _ t2439 ⟨c77,c82,c1228,c1269,c1233,c1277,c1851,c1283,trivial⟩

  have c2440 := check_sound v _ _ t2440 ⟨c136,c2330,c1221,c1219,c2439,c1238,c1242,c1247,c1960,c1802,c1328,c1233,c1321,c1228,c1311,c81,trivial⟩

  have c2441 := check_sound v _ _ t2441 ⟨c91,c97,c295,c376,c1051,trivial⟩

  have c2442 := check_sound v _ _ t2442 ⟨c376,c111,c791,c911,c253,c265,c251,c260,c49,trivial⟩

  have c2443 := check_sound v _ _ t2443 ⟨c366,c371,c2433,c134,c379,c383,c391,c398,c1275,c388,c1279,c1283,c1991,c1263,c1259,c1256,c75,c285,c290,c2441,c2442,c101,c168,c295,c404,c1057,c408,trivial⟩

  have c2444 := check_sound v _ _ t2444 ⟨c105,c102,c285,c376,c290,c295,c1055,c1054,c414,c409,c413,c407,c201,trivial⟩

  have c2445 := check_sound v _ _ t2445 ⟨c408,c409,c404,c407,c177,c197,trivial⟩

  have c2446 := check_sound v _ _ t2446 ⟨c366,c371,c2433,c134,c391,c398,c2443,c2444,c75,c1256,c1259,c1263,c1991,c1283,c1278,c1272,c307,c311,c315,c2445,c1095,c414,c413,c200,c198,c228,c176,trivial⟩

  have c2447 := check_sound v _ _ t2447 ⟨c2391,c1271,c1239,c134,c1236,c1244,c1245,c1300,c1294,c1290,c1297,c1284,c1287,c1308,c1229,c1223,c1226,c1235,c1214,c1217,c1222,c1267,c1327,c391,c398,c1251,c1209,c1213,c1264,c1248,c1355,c1274,c105,c2445,c1280,c1281,c2101,c1261,c1260,c1255,c307,c311,c315,c1095,c414,c413,c200,c198,c228,c176,trivial⟩

  have c2448 := check_sound v _ _ t2448 ⟨c108,c315,c301,c309,trivial⟩

  have c2449 := check_sound v _ _ t2449 ⟨c2433,c1381,c2435,c2438,c2440,c2446,c134,c379,c383,c391,c398,c1383,c2447,c1275,c388,c1279,c1283,c1991,c1263,c1259,c1256,c168,c404,c408,c917,c1092,c632,c1001,c797,c264,c266,c244,c252,c2181,c279,c275,c2448,c263,c273,c76,trivial⟩

  have c2450 := check_sound v _ _ t2450 ⟨c388,c791,c911,c626,c995,c252,c264,c266,c244,c2181,c114,c279,c263,c275,c76,c273,trivial⟩

  have c2453 := check_sound v _ _ t2453 ⟨c199,c197,c228,c172,trivial⟩

  have c2454 := check_sound v _ _ t2454 ⟨c2433,c1381,c2435,c2438,c391,c379,c398,c383,c2440,c134,c366,c371,c2446,c2449,c1272,c376,c1278,c1283,c1991,c1263,c1259,c1256,c2450,c2453,c407,c409,c1129,c414,c413,c200,c198,c228,c172,trivial⟩

  have c2455 := check_sound v _ _ t2455 ⟨c2063,c2440,c1283,c1272,c1278,trivial⟩

  have c2456 := check_sound v _ _ t2456 ⟨c2454,c1382,c2433,c2455,c1366,c1367,c1368,c1362,c1365,c199,c197,c226,c1317,c1346,c1323,c2255,c1328,c136,c2434,c1758,c1277,c1221,c1269,c1219,c82,trivial⟩

  have c2457 := check_sound v _ _ t2457 ⟨c2454,c1382,c2433,c389,c133,c135,c2438,c401,c1368,c396,c1365,c226,c1320,c1324,c1328,c2018,c1962,c1878,c1263,c1247,c1234,c1258,c1243,c1231,c1253,c1241,c106,trivial⟩

  have c2458 := check_sound v _ _ t2458 ⟨c392,c2454,c1382,c2433,c2457,c2455,c2456,c1366,c1367,c1368,c1362,c1365,c199,c197,c226,c1317,c369,c1346,c1323,c372,c2255,c1328,c2444,c136,c2434,c1269,c1277,trivial⟩

  have c2459 := check_sound v _ _ t2459 ⟨c2433,c2458,c398,c400,c391,c397,c2438,c199,c1367,c1362,trivial⟩

  have c2460 := check_sound v _ _ t2460 ⟨c119,c115,c1241,c1231,c1243,c1234,c1247,c1804,trivial⟩

  have c2461 := check_sound v _ _ t2461 ⟨c1317,c1323,c1328,c1359,c2187,c173,trivial⟩

  have c2462 := check_sound v _ _ t2462 ⟨c2454,c1382,c2433,c2459,c1275,c1279,c2460,c2455,c1283,c1366,c1367,c1368,c2053,c1362,c1365,c2461,c206,c226,c1320,c1324,c1328,c1359,c2187,c174,trivial⟩

  have c2463 := check_sound v _ _ t2463 ⟨c1320,c1324,c1328,c1359,c178,trivial⟩

  have c2464 := check_sound v _ _ t2464 ⟨c2433,c2053,c2063,c1366,c1367,c1368,c1362,c1365,c2463,c226,c206,c1317,c1323,c1328,c1359,c177,trivial⟩

  have c2465 := check_sound v _ _ t2465 ⟨c1366,c1367,c1368,c2463,c1362,c1365,c226,c199,trivial⟩

  have c2466 := check_sound v _ _ t2466 ⟨c2454,c1382,c2462,c2464,c2433,c1283,c1277,c1279,c1275,c105,c1269,c136,c1327,c2465,c2028,c1263,c1259,c1256,c168,c166,c167,c2178,trivial⟩

  have c2467 := check_sound v _ _ t2467 ⟨c2433,c2454,c1382,c2462,c2466,c133,c135,c1314,c1322,c1328,c2018,c1962,c1878,c1263,c1247,c1234,c1258,c1243,c1231,c1253,c1241,c106,trivial⟩

  have c2468 := check_sound v _ _ t2468 ⟨c2391,c2433,c2467,c1344,c1340,c1337,c1357,c142,c139,c2335,c2340,c1368,c2338,c1365,c1878,c233,c1382,c1381,trivial⟩

  have c2469 := check_sound v _ _ t2469 ⟨c2391,c2467,c1344,c1338,c2433,c1340,c1337,c1339,c2468,c1334,c181,c1331,c137,c176,c177,c228,c1359,c105,c1381,c1366,c1269,c1382,c2063,c1277,c1283,trivial⟩

  have c2470 := check_sound v _ _ t2470 ⟨c1366,c1368,c1359,c1365,c180,c226,trivial⟩

  have c2471 := check_sound v _ _ t2471 ⟨c2391,c2433,c2467,c1344,c1338,c1339,c1340,c1337,c2468,c1334,c181,c1331,c137,c2469,c1272,c1278,c1283,c2470,c1935,c1731,c1247,c1221,c1242,c1219,c1238,c2439,trivial⟩

  have c2472 := check_sound v _ _ t2472 ⟨c2391,c2471,c2415,c1382,c2433,c130,c128,c1344,c1339,c1340,c1334,c1337,c2470,c2063,c1888,c1603,c1283,c1232,c1212,c1276,c1225,c1211,c1266,c54,trivial⟩

  have c2473 := check_sound v _ _ t2473 ⟨c2471,c2415,c1382,c2063,c1888,c1603,c1283,c1232,c1212,c1276,c1225,c1211,c1266,c54,trivial⟩

  have c2474 := check_sound v _ _ t2474 ⟨c2471,c1276,c1266,c1279,c2473,c1367,c2472,c146,c2413,c1362,c1275,c1328,c197,c1323,c1317,trivial⟩

  have c2475 := check_sound v _ _ t2475 ⟨c2391,c2433,c2473,c1368,c1365,c2472,c2471,c2415,c1382,c126,c2345,c1344,c1878,c1340,c1328,c1337,c1324,c226,c1320,trivial⟩

  have c2476 := check_sound v _ _ t2476 ⟨c2471,c2415,c1382,c1568,c1733,c1853,c1212,c1220,c1232,c1211,c1216,c1225,c48,trivial⟩

  have c2477 := check_sound v _ _ t2477 ⟨c2476,c2475,c1283,c2474,trivial⟩

  have c2478 := check_sound v _ _ t2478 ⟨c2391,c2433,c2471,c2415,c1382,c2472,c2477,c123,c129,c1344,c1338,c1340,c1331,c1337,c181,c2240,c1253,c1258,c1263,c2018,c2028,c1328,c1368,c1324,c1365,c1320,c226,trivial⟩

  have c2479 := check_sound v _ _ t2479 ⟨c2478,c1376,trivial⟩

  have c2480 := check_sound v _ _ t2480 ⟨c2478,c1377,trivial⟩

  have c2481 := check_sound v _ _ t2481 ⟨c2478,c1408,c1410,c2279,c1382,trivial⟩

  have c2482 := check_sound v _ _ t2482 ⟨c54,c58,c60,c1211,c1216,c1250,c1212,c1220,c1257,c1263,c2481,trivial⟩

  have c2483 := check_sound v _ _ t2483 ⟨c2478,c1391,c1393,c2279,c1382,trivial⟩

  have c2484 := check_sound v _ _ t2484 ⟨c2478,c1453,c1455,c2279,c1382,trivial⟩

  have c2485 := check_sound v _ _ t2485 ⟨c2482,c1225,c1232,c2483,c1220,c1216,c59,c1250,c1257,c1263,c2484,trivial⟩

  have c2486 := check_sound v _ _ t2486 ⟨c2478,c1618,c1620,c2279,c1382,trivial⟩

  have c2487 := check_sound v _ _ t2487 ⟨c2482,c1225,c1232,c2485,c1212,c1211,c55,c51,c1250,c1216,c1257,c1220,c1263,c2486,trivial⟩

  have c2488 := check_sound v _ _ t2488 ⟨c1266,c2487,trivial⟩

  have c2489 := check_sound v _ _ t2489 ⟨c2478,c1774,c1776,c2279,c1382,trivial⟩

  have c2490 := check_sound v _ _ t2490 ⟨c2478,c2479,c1279,c1278,c2311,c2279,c1372,c1275,c1792,c198,c96,c1317,c1272,c1323,c1328,trivial⟩

  have c2491 := check_sound v _ _ t2491 ⟨c2480,c1276,c2488,c1223,c1226,c1278,c1235,c1230,c2490,c1379,c1382,c1375,c1803,c1794,c2360,trivial⟩

  have c2492 := check_sound v _ _ t2492 ⟨c2480,c2479,c1375,c1367,c1368,c2360,c1365,c1327,c232,c139,c1349,c2220,trivial⟩

  have c2493 := check_sound v _ _ t2493 ⟨c2480,c2391,c2479,c1276,c2488,c1279,c1278,c1383,c1379,c1375,c2492,c1961,c2357,c1344,c1372,c1275,c135,c198,c1328,c1317,c1323,trivial⟩

  have c2494 := check_sound v _ _ t2494 ⟨c2478,c2479,c1276,c2488,c1279,c343,c1241,c353,c1243,c360,c1247,c2491,c1234,c1231,c2493,c1382,c2311,c1372,c1275,c201,c200,c407,c397,c409,c400,c908,c992,c788,c265,c279,c253,c260,c274,c251,c270,c47,trivial⟩

  have c2495 := check_sound v _ _ t2495 ⟨c2391,c1344,trivial⟩

  have c2496 := check_sound v _ _ t2496 ⟨c2479,c1372,trivial⟩

  have c2497 := check_sound v _ _ t2497 ⟨c2480,c1375,trivial⟩

  have c2577 := check_sound v _ _ t2577 ⟨c2479,c2220,trivial⟩

  have c2578 := check_sound v _ _ t2578 ⟨c2478,c2279,trivial⟩

  have c2579 := check_sound v _ _ t2579 ⟨c2478,c2311,trivial⟩

  have c2580 := check_sound v _ _ t2580 ⟨c2478,c2312,trivial⟩

  have c2581 := check_sound v _ _ t2581 ⟨c2478,c2355,trivial⟩

  have c2583 := check_sound v _ _ t2583 ⟨c2478,c2359,trivial⟩

  have c2584 := check_sound v _ _ t2584 ⟨c106,c346,c354,c360,c908,c992,c1048,c266,c279,c295,c263,c275,c290,c273,c285,c76,trivial⟩

  have c2585 := check_sound v _ _ t2585 ⟨c2579,c2578,c2496,c1275,c198,c201,c200,c407,c1350,c397,c409,c1352,c400,c2584,c1231,c2248,c1234,c360,c354,c355,c346,c116,c349,c135,c166,c1356,c1256,c1827,c1259,c1263,trivial⟩

  have c2586 := check_sound v _ _ t2586 ⟨c1278,c1276,c2488,c1279,c2494,c2585,c1379,c2492,c2497,c1382,c1831,c1877,c1263,c2357,c1258,c2495,c1253,c2496,c1275,c135,c116,c200,c1357,c2463,c227,trivial⟩

  have c2587 := check_sound v _ _ t2587 ⟨c1279,c1278,c1276,c2488,c2494,c2585,c1379,c1382,c2492,c2586,c1234,c1231,c106,c110,c109,c1253,c1331,c1314,c1258,c1338,c1322,c1263,c2495,c2017,c135,c1328,trivial⟩

  have c2588 := check_sound v _ _ t2588 ⟨c2587,c2341,c1357,c2340,c1277,c1269,c2342,c2335,c1247,c2578,c1242,c2337,c1382,c1238,c1638,c82,c1221,c1219,trivial⟩

  have c2589 := check_sound v _ _ t2589 ⟨c123,c122,c2389,trivial⟩

  have c2590 := check_sound v _ _ t2590 ⟨c2587,c2588,c2589,trivial⟩

  have c2591 := check_sound v _ _ t2591 ⟨c2335,c1368,c2578,c1379,c2497,c133,c1365,c2495,c232,c1340,c1337,trivial⟩

  have c2592 := check_sound v _ _ t2592 ⟨c2589,c2591,trivial⟩

  have c2593 := check_sound v _ _ t2593 ⟨c2592,c2389,c2495,c139,c1338,c1339,c1340,c1331,c1334,c1337,c181,trivial⟩

  have c2594 := check_sound v _ _ t2594 ⟨c2497,c2592,c1340,c2357,c1337,c234,c1381,c1382,c1877,c2017,c1234,c1263,c1231,c1258,c113,c1253,trivial⟩

  have c2596 := check_sound v _ _ t2596 ⟨c2593,c135,c2496,c2590,c2592,c1267,c1264,c1270,c1280,c1274,c1330,c1332,c2492,c2594,c1341,c1336,c207,c1317,c1323,c1328,c1820,c1904,c1234,c1247,c1231,c1243,c110,c1241,trivial⟩

  have c2597 := check_sound v _ _ t2597 ⟨c2593,c2496,c1264,c2592,c1267,c2590,c135,c1270,c1332,c1280,c2492,c1274,c1330,c2594,c1341,c1336,c207,c1317,c1323,c1328,c2596,c1263,c1258,c1253,c113,c117,c1231,c1241,c1234,c1243,c1792,c1247,trivial⟩

  have c2598 := check_sound v _ _ t2598 ⟨c2592,c2597,c140,c1258,c1259,c1253,c1256,c117,c120,c75,c167,c168,c343,c301,c394,c404,c353,c309,c399,c408,c360,c315,c1083,trivial⟩

  have c2599 := check_sound v _ _ t2599 ⟨c2592,c2598,c1263,c2597,c1379,c2578,c140,c2593,c2496,c1827,c2489,c1356,c1247,c1351,c1352,c1243,c1347,c1350,c1241,c207,c119,c176,trivial⟩

  have c2600 := check_sound v _ _ t2600 ⟨c2597,c1379,c2578,c2592,c140,c2593,c2496,c2598,c1263,c2599,c1234,c1231,c110,c115,c1241,c1243,c1247,c1911,c1356,c1351,c1352,c1347,c1350,c176,c207,trivial⟩

  have c2601 := check_sound v _ _ t2601 ⟨c2592,c1267,c2590,c1264,c2593,c2496,c2597,c1379,c2600,c1274,c198,c201,c200,c1280,c2585,c369,c407,c397,c1271,c343,c372,c409,c400,c353,c376,c360,c1119,trivial⟩

  have c2602 := check_sound v _ _ t2602 ⟨c2592,c2601,c2487,c1274,c1331,c2585,c1338,c1379,c2495,c129,trivial⟩

  have c2603 := check_sound v _ _ t2603 ⟨c2592,c2601,c2487,c2602,c117,c1253,c1258,c1263,c110,c1231,c1234,c119,c1314,c1322,c129,c128,c2579,c1328,c1382,c1822,trivial⟩

  have c2604 := check_sound v _ _ t2604 ⟨c2592,c2601,c2487,c2602,c119,c110,c117,c1314,c1231,c1253,c1322,c1234,c1258,c1263,c2603,c1379,c2389,c2578,c127,c1820,c1328,trivial⟩

  have c2612 := check_sound v _ _ t2612 ⟨c2604,c1329,trivial⟩

  have c2613 := check_sound v _ _ t2613 ⟨c2604,c2389,c2407,c124,c2488,c1276,c1283,c1379,c2578,c1524,c1689,c1809,c1212,c1220,c1232,c1211,c1216,c1225,c48,trivial⟩

  have c2614 := check_sound v _ _ t2614 ⟨c2604,c2389,c2407,c124,c2613,c1263,c1257,c1250,c2488,c1276,c1283,c1379,c2578,c57,c53,c1216,c1211,c1220,c1212,c1415,trivial⟩

  have c2615 := check_sound v _ _ t2615 ⟨c2604,c1379,c2389,c2407,c2578,c124,c2488,c1276,c1283,c2613,c1263,c1257,c1250,c2614,c1225,c1232,c1460,c1625,c1212,c1220,c1211,c1216,c50,trivial⟩

  have c2616 := check_sound v _ _ t2616 ⟨c2612,c2604,c2615,c2581,c2583,c1283,c48,c50,c1225,c1250,c1232,c1257,c1809,c1852,c1263,c1382,c2580,trivial⟩

  have c2617 := check_sound v _ _ t2617 ⟨c2612,c2604,c2615,c2581,c2583,c1283,c2616,c1211,c1212,c1524,c1567,c1460,c1382,c1232,c2580,c1225,c1263,c57,c1257,c1250,trivial⟩

  have c2618 := check_sound v _ _ t2618 ⟨c2604,c2612,c2583,c1283,c2617,c1216,c1220,c1689,c1732,c1625,c1415,c1382,c1232,c1212,c2580,c1225,c1211,c1263,c53,c1257,c1250,trivial⟩

  have c2619 := check_sound v _ _ t2619 ⟨c2604,c2615,c2497,c2581,c2618,c1368,c2360,c1365,c1270,c232,c130,c1337,c2495,c1340,trivial⟩

  have c2628 := check_sound v _ _ t2628 ⟨c2497,c1367,c1368,c1365,c232,c1349,c1337,c2577,c1340,c2495,trivial⟩

  have c2629 := check_sound v _ _ t2629 ⟨c2604,c2619,c2628,c2497,c2495,c2579,c142,c137,c1382,c1327,c2357,c1278,c1283,c1936,c1852,c1732,c1247,c1233,c1221,c1242,c1228,c1219,c1238,c77,trivial⟩

  have c2630 := check_sound v _ _ t2630 ⟨c2497,c1340,c1337,c227,c1320,c1324,c234,c1381,c1382,c1339,c2629,c2628,c1992,c2052,c1328,c134,c1334,c1263,c172,c1259,c1256,trivial⟩

  have c2631 := check_sound v _ _ t2631 ⟨c2604,c2619,c2628,c2497,c1340,c1337,c234,c1381,c1382,c2630,c1283,c1277,c1278,c2357,c1327,c1757,c1877,c136,c1221,c1233,c1228,c1219,c1269,c79,trivial⟩

  have c2632 := check_sound v _ _ t2632 ⟨c2612,c2631,c2629,c2496,c198,c200,c1333,c1336,c1341,trivial⟩

  have c2633 := check_sound v _ _ t2633 ⟨c2612,c2604,c2629,c2632,c1275,c1279,c1283,c379,c383,c388,c2631,c2628,c391,c398,c2497,c1336,c234,c227,c1341,c1381,c1332,c1382,c134,c366,c1992,c1263,c371,c1259,c1256,c167,c376,c2450,c791,c911,c626,c2442,c252,c264,c244,c2181,trivial⟩

  have c2634 := check_sound v _ _ t2634 ⟨c2604,c2629,c379,c383,c2632,c388,c391,c398,c376,c2450,c791,c911,c626,c2442,c252,c264,c244,c2181,trivial⟩

  have c2635 := check_sound v _ _ t2635 ⟨c2619,c2604,c2629,c2496,c2633,c207,c2632,c1275,c1279,c1283,c2628,c2497,c136,c366,c371,c2634,c166,c176,c1256,c231,c1259,c1381,c1263,c1382,c1992,trivial⟩

  have c2636 := check_sound v _ _ t2636 ⟨c2604,c2628,c2629,c2496,c2632,c1275,c1279,c1283,c2633,c207,c1317,c1323,c2635,c134,c2580,c1328,c1382,c2052,trivial⟩

  have c2642 := check_sound v _ _ t2642 ⟨c2636,c1379,trivial⟩

  have c2643 := check_sound v _ _ t2643 ⟨c2636,c2389,trivial⟩

  have c2644 := check_sound v _ _ t2644 ⟨c2636,c2619,c2604,c138,trivial⟩

  have c2647 := check_sound v _ _ t2647 ⟨c2642,c2578,trivial⟩

  have c2650 := check_sound v _ _ t2650 ⟨c2643,c2496,trivial⟩

  have c2656 := check_sound v _ _ t2656 ⟨c2650,c2644,c2647,c2619,c2604,c2636,c2643,c2323,trivial⟩

  exact c2656
end WidthResolution

namespace ThreeMasks
private def tally (p : ℤ → Bool) : List ℤ → ℕ
 | [] => 0
 | i::l => (p i).toNat + tally p l

private theorem tally_length (p : ℤ → Bool) (l : List ℤ) : tally p l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [tally,hx,ih,Nat.add_comm]

private theorem tally_of_count (p : ℤ → Bool) (l : List ℤ) (hl : l.length < 16) (hc : count p l = 3) : tally p l = 3 := by
  rw [tally_length]
  rw [count_eq] at hc
  have H := congrArg BitVec.toNat hc
  have hlt : (l.filter p).length < 16 := lt_of_le_of_lt (List.length_filter_le ..) hl
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using H

private def u1 (a : Row) : Bool := arcBit a 0 0
private def u2 (a : Row) : Bool := arcBit a 0 1
private def u3 (a : Row) : Bool := arcBit a 0 2
private def u4 (a : Row) : Bool := arcBit a 1 0
private def u5 (a : Row) : Bool := arcBit a 1 1
private def u6 (a : Row) : Bool := arcBit a 1 2
private def u7 (a : Row) : Bool := arcBit a 2 0
private def u8 (a : Row) : Bool := arcBit a 2 1
private def u9 (a : Row) : Bool := arcBit a 2 2
private def u10 (a : Row) : Bool := arcBit a 3 0
private def u11 (a : Row) : Bool := arcBit a 3 1
private def u12 (a : Row) : Bool := arcBit a 3 2
private def u13 (a : Row) : Bool := arcBit a 4 0
private def u14 (a : Row) : Bool := arcBit a 4 1
private def u15 (a : Row) : Bool := arcBit a 4 2
private def u16 (a : Row) : Bool := arcBit a 5 0
private def u17 (a : Row) : Bool := arcBit a 5 1
private def u18 (a : Row) : Bool := arcBit a 5 2
private def u19 (a : Row) : Bool := arcBit a 6 0
private def u20 (a : Row) : Bool := arcBit a 6 1
private def u21 (a : Row) : Bool := arcBit a 6 2
private def u22 (a : Row) : Bool := arcBit a 7 0
private def u23 (a : Row) : Bool := arcBit a 7 1
private def u24 (a : Row) : Bool := arcBit a 7 2
private def u25 (a : Row) : Bool := arcBit a 8 0
private def u26 (a : Row) : Bool := arcBit a 8 1
private def u27 (a : Row) : Bool := arcBit a 8 2
private def u28 (a : Row) : Bool := arcBit a 9 0
private def u29 (a : Row) : Bool := arcBit a 9 1
private def u30 (a : Row) : Bool := arcBit a 9 2
private def u31 (a : Row) : Bool := arcBit a 10 0
private def u32 (a : Row) : Bool := arcBit a 10 1
private def u33 (a : Row) : Bool := arcBit a 10 2
private def u34 (a : Row) : Bool := !(u12 a) && !(u3 a)
private def u35 (a : Row) : Bool := !(u34 a)
private def u36 (a : Row) : Bool := !(u12 a) && !(u5 a)
private def u37 (a : Row) : Bool := !(u14 a) && !(u6 a)
private def u38 (a : Row) : Bool := !(u36 a) && !(u37 a)
private def u39 (a : Row) : Bool := !(u12 a) && !(u7 a)
private def u40 (a : Row) : Bool := !(u14 a) && !(u8 a)
private def u41 (a : Row) : Bool := !(u16 a) && !(u9 a)
private def u42 (a : Row) : Bool := !(u39 a) && !(u40 a) && !(u41 a)
private def u43 (a : Row) : Bool := !(u14 a) && !(u10 a)
private def u44 (a : Row) : Bool := !(u16 a) && !(u11 a)
private def u45 (a : Row) : Bool := !(u43 a) && !(u44 a)
private def u46 (a : Row) : Bool := !(u45 a) && (u12 a)
private def u47 (a : Row) : Bool := !(u12 a) && (u10 a)
private def u48 (a : Row) : Bool := !(u16 a) && !(u13 a)
private def u49 (a : Row) : Bool := (u19 a) && !(u15 a)
private def u50 (a : Row) : Bool := !(u47 a) && !(u48 a) && !(u49 a)
private def u51 (a : Row) : Bool := !(u50 a) && (u14 a)
private def u52 (a : Row) : Bool := !(u12 a) && (u11 a)
private def u53 (a : Row) : Bool := !(u14 a) && (u13 a)
private def u54 (a : Row) : Bool := (u19 a) && !(u17 a)
private def u55 (a : Row) : Bool := (u20 a) && !(u18 a)
private def u56 (a : Row) : Bool := !(u52 a) && !(u53 a) && !(u54 a) && !(u55 a)
private def u57 (a : Row) : Bool := !(u56 a) && (u16 a)
private def u58 (a : Row) : Bool := !(u12 a) && (u12 a)
private def u59 (a : Row) : Bool := !(u14 a) && (u14 a)
private def u60 (a : Row) : Bool := !(u16 a) && (u16 a)
private def u61 (a : Row) : Bool := (u19 a) && !(u19 a)
private def u62 (a : Row) : Bool := (u20 a) && !(u20 a)
private def u63 (a : Row) : Bool := (u21 a) && !(u21 a)
private def u64 (a : Row) : Bool := !(u58 a) && !(u59 a) && !(u60 a) && !(u61 a) && !(u62 a) && !(u63 a)
private def u65 (a : Row) : Bool := !(u14 a) && (u15 a)
private def u66 (a : Row) : Bool := !(u16 a) && (u17 a)
private def u67 (a : Row) : Bool := (u20 a) && !(u22 a)
private def u68 (a : Row) : Bool := (u21 a) && !(u23 a)
private def u69 (a : Row) : Bool := !(u65 a) && !(u66 a) && !(u67 a) && !(u68 a)
private def u70 (a : Row) : Bool := !(u69 a) && !(u19 a)
private def u71 (a : Row) : Bool := !(u16 a) && (u18 a)
private def u72 (a : Row) : Bool := (u19 a) && (u22 a)
private def u73 (a : Row) : Bool := (u21 a) && !(u25 a)
private def u74 (a : Row) : Bool := !(u71 a) && !(u72 a) && !(u73 a)
private def u75 (a : Row) : Bool := !(u74 a) && !(u20 a)
private def u76 (a : Row) : Bool := (u19 a) && (u23 a)
private def u77 (a : Row) : Bool := (u20 a) && (u25 a)
private def u78 (a : Row) : Bool := !(u76 a) && !(u77 a)
private def u79 (a : Row) : Bool := !(u78 a) && !(u21 a)
private def u80 (a : Row) : Bool := (u19 a) && (u24 a)
private def u81 (a : Row) : Bool := (u20 a) && (u26 a)
private def u82 (a : Row) : Bool := (u21 a) && (u28 a)
private def u83 (a : Row) : Bool := !(u80 a) && !(u81 a) && !(u82 a)
private def u84 (a : Row) : Bool := (u20 a) && (u27 a)
private def u85 (a : Row) : Bool := (u21 a) && (u29 a)
private def u86 (a : Row) : Bool := !(u84 a) && !(u85 a)
private def u87 (a : Row) : Bool := (u21 a) && (u30 a)
private def u88 (a : Row) : Bool := !(u87 a)
private def u89 (a : Row) : Bool := !(u15 a) && !(u6 a)
private def u90 (a : Row) : Bool := !(u89 a)
private def u91 (a : Row) : Bool := !(u15 a) && !(u8 a)
private def u92 (a : Row) : Bool := !(u17 a) && !(u9 a)
private def u93 (a : Row) : Bool := !(u91 a) && !(u92 a)
private def u94 (a : Row) : Bool := !(u15 a) && !(u10 a)
private def u95 (a : Row) : Bool := !(u17 a) && !(u11 a)
private def u96 (a : Row) : Bool := !(u19 a) && !(u12 a)
private def u97 (a : Row) : Bool := !(u94 a) && !(u95 a) && !(u96 a)
private def u98 (a : Row) : Bool := !(u17 a) && !(u13 a)
private def u99 (a : Row) : Bool := !(u19 a) && !(u14 a)
private def u100 (a : Row) : Bool := !(u98 a) && !(u99 a)
private def u101 (a : Row) : Bool := !(u100 a) && (u15 a)
private def u102 (a : Row) : Bool := !(u15 a) && (u13 a)
private def u103 (a : Row) : Bool := !(u19 a) && !(u16 a)
private def u104 (a : Row) : Bool := (u22 a) && !(u18 a)
private def u105 (a : Row) : Bool := !(u102 a) && !(u103 a) && !(u104 a)
private def u106 (a : Row) : Bool := !(u105 a) && (u17 a)
private def u107 (a : Row) : Bool := !(u15 a) && (u14 a)
private def u108 (a : Row) : Bool := !(u17 a) && (u16 a)
private def u109 (a : Row) : Bool := (u22 a) && !(u20 a)
private def u110 (a : Row) : Bool := (u23 a) && !(u21 a)
private def u111 (a : Row) : Bool := !(u107 a) && !(u108 a) && !(u109 a) && !(u110 a)
private def u112 (a : Row) : Bool := !(u111 a) && (u19 a)
private def u113 (a : Row) : Bool := !(u15 a) && (u15 a)
private def u114 (a : Row) : Bool := !(u17 a) && (u17 a)
private def u115 (a : Row) : Bool := !(u19 a) && (u19 a)
private def u116 (a : Row) : Bool := (u22 a) && !(u22 a)
private def u117 (a : Row) : Bool := (u23 a) && !(u23 a)
private def u118 (a : Row) : Bool := (u24 a) && !(u24 a)
private def u119 (a : Row) : Bool := !(u113 a) && !(u114 a) && !(u115 a) && !(u116 a) && !(u117 a) && !(u118 a)
private def u120 (a : Row) : Bool := !(u17 a) && (u18 a)
private def u121 (a : Row) : Bool := !(u19 a) && (u20 a)
private def u122 (a : Row) : Bool := (u23 a) && !(u25 a)
private def u123 (a : Row) : Bool := (u24 a) && !(u26 a)
private def u124 (a : Row) : Bool := !(u120 a) && !(u121 a) && !(u122 a) && !(u123 a)
private def u125 (a : Row) : Bool := !(u124 a) && !(u22 a)
private def u126 (a : Row) : Bool := !(u19 a) && (u21 a)
private def u127 (a : Row) : Bool := (u22 a) && (u25 a)
private def u128 (a : Row) : Bool := (u24 a) && !(u28 a)
private def u129 (a : Row) : Bool := !(u126 a) && !(u127 a) && !(u128 a)
private def u130 (a : Row) : Bool := !(u129 a) && !(u23 a)
private def u131 (a : Row) : Bool := (u22 a) && (u26 a)
private def u132 (a : Row) : Bool := (u23 a) && (u28 a)
private def u133 (a : Row) : Bool := !(u131 a) && !(u132 a)
private def u134 (a : Row) : Bool := !(u133 a) && !(u24 a)
private def u135 (a : Row) : Bool := (u22 a) && (u27 a)
private def u136 (a : Row) : Bool := (u23 a) && (u29 a)
private def u137 (a : Row) : Bool := (u24 a) && (u31 a)
private def u138 (a : Row) : Bool := !(u135 a) && !(u136 a) && !(u137 a)
private def u139 (a : Row) : Bool := (u23 a) && (u30 a)
private def u140 (a : Row) : Bool := (u24 a) && (u32 a)
private def u141 (a : Row) : Bool := !(u139 a) && !(u140 a)
private def u142 (a : Row) : Bool := (u24 a) && (u33 a)
private def u143 (a : Row) : Bool := !(u142 a)
private def vals (a : Row) : ℕ → Bool
 | 1 => u1 a
 | 2 => u2 a
 | 3 => u3 a
 | 4 => u4 a
 | 5 => u5 a
 | 6 => u6 a
 | 7 => u7 a
 | 8 => u8 a
 | 9 => u9 a
 | 10 => u10 a
 | 11 => u11 a
 | 12 => u12 a
 | 13 => u13 a
 | 14 => u14 a
 | 15 => u15 a
 | 16 => u16 a
 | 17 => u17 a
 | 18 => u18 a
 | 19 => u19 a
 | 20 => u20 a
 | 21 => u21 a
 | 22 => u22 a
 | 23 => u23 a
 | 24 => u24 a
 | 25 => u25 a
 | 26 => u26 a
 | 27 => u27 a
 | 28 => u28 a
 | 29 => u29 a
 | 30 => u30 a
 | 31 => u31 a
 | 32 => u32 a
 | 33 => u33 a
 | 34 => u34 a
 | 35 => u35 a
 | 36 => u36 a
 | 37 => u37 a
 | 38 => u38 a
 | 39 => u39 a
 | 40 => u40 a
 | 41 => u41 a
 | 42 => u42 a
 | 43 => u43 a
 | 44 => u44 a
 | 45 => u45 a
 | 46 => u46 a
 | 47 => u47 a
 | 48 => u48 a
 | 49 => u49 a
 | 50 => u50 a
 | 51 => u51 a
 | 52 => u52 a
 | 53 => u53 a
 | 54 => u54 a
 | 55 => u55 a
 | 56 => u56 a
 | 57 => u57 a
 | 58 => u58 a
 | 59 => u59 a
 | 60 => u60 a
 | 61 => u61 a
 | 62 => u62 a
 | 63 => u63 a
 | 64 => u64 a
 | 65 => u65 a
 | 66 => u66 a
 | 67 => u67 a
 | 68 => u68 a
 | 69 => u69 a
 | 70 => u70 a
 | 71 => u71 a
 | 72 => u72 a
 | 73 => u73 a
 | 74 => u74 a
 | 75 => u75 a
 | 76 => u76 a
 | 77 => u77 a
 | 78 => u78 a
 | 79 => u79 a
 | 80 => u80 a
 | 81 => u81 a
 | 82 => u82 a
 | 83 => u83 a
 | 84 => u84 a
 | 85 => u85 a
 | 86 => u86 a
 | 87 => u87 a
 | 88 => u88 a
 | 89 => u89 a
 | 90 => u90 a
 | 91 => u91 a
 | 92 => u92 a
 | 93 => u93 a
 | 94 => u94 a
 | 95 => u95 a
 | 96 => u96 a
 | 97 => u97 a
 | 98 => u98 a
 | 99 => u99 a
 | 100 => u100 a
 | 101 => u101 a
 | 102 => u102 a
 | 103 => u103 a
 | 104 => u104 a
 | 105 => u105 a
 | 106 => u106 a
 | 107 => u107 a
 | 108 => u108 a
 | 109 => u109 a
 | 110 => u110 a
 | 111 => u111 a
 | 112 => u112 a
 | 113 => u113 a
 | 114 => u114 a
 | 115 => u115 a
 | 116 => u116 a
 | 117 => u117 a
 | 118 => u118 a
 | 119 => u119 a
 | 120 => u120 a
 | 121 => u121 a
 | 122 => u122 a
 | 123 => u123 a
 | 124 => u124 a
 | 125 => u125 a
 | 126 => u126 a
 | 127 => u127 a
 | 128 => u128 a
 | 129 => u129 a
 | 130 => u130 a
 | 131 => u131 a
 | 132 => u132 a
 | 133 => u133 a
 | 134 => u134 a
 | 135 => u135 a
 | 136 => u136 a
 | 137 => u137 a
 | 138 => u138 a
 | 139 => u139 a
 | 140 => u140 a
 | 141 => u141 a
 | 142 => u142 a
 | 143 => u143 a
 | _ => false
set_option maxHeartbeats 2000000 in
private theorem eq6h0 (a : Row) : twice a 6 (-6) = !(u35 a) := by
  norm_num [twice,one,step,near,Int.toNat,u3, u12, u34, u35,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h1 (a : Row) : twice a 6 (-5) = !(u38 a) := by
  norm_num [twice,one,step,near,Int.toNat,u5, u6, u12, u14, u36, u37, u38,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h2 (a : Row) : twice a 6 (-4) = !(u42 a) := by
  norm_num [twice,one,step,near,Int.toNat,u7, u8, u9, u12, u14, u16, u39, u40, u41, u42,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h3 (a : Row) : twice a 6 (-3) = (u46 a) := by
  norm_num [twice,one,step,near,Int.toNat,u10, u11, u12, u14, u16, u43, u44, u45, u46,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h4 (a : Row) : twice a 6 (-2) = (u51 a) := by
  norm_num [twice,one,step,near,Int.toNat,u10, u12, u13, u14, u15, u16, u19, u47, u48, u49, u50, u51,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h5 (a : Row) : twice a 6 (-1) = (u57 a) := by
  norm_num [twice,one,step,near,Int.toNat,u11, u12, u13, u14, u16, u17, u18, u19, u20, u52, u53, u54, u55, u56, u57,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h6 (a : Row) : twice a 6 (0) = !(u64 a) := by
  norm_num [twice,one,step,near,Int.toNat,u12, u14, u16, u19, u20, u21, u58, u59, u60, u61, u62, u63, u64,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h7 (a : Row) : twice a 6 (1) = (u70 a) := by
  norm_num [twice,one,step,near,Int.toNat,u14, u15, u16, u17, u19, u20, u21, u22, u23, u65, u66, u67, u68, u69, u70,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h8 (a : Row) : twice a 6 (2) = (u75 a) := by
  norm_num [twice,one,step,near,Int.toNat,u16, u18, u19, u20, u21, u22, u25, u71, u72, u73, u74, u75,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h9 (a : Row) : twice a 6 (3) = (u79 a) := by
  norm_num [twice,one,step,near,Int.toNat,u19, u20, u21, u23, u25, u76, u77, u78, u79,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h10 (a : Row) : twice a 6 (4) = !(u83 a) := by
  norm_num [twice,one,step,near,Int.toNat,u19, u20, u21, u24, u26, u28, u80, u81, u82, u83,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h11 (a : Row) : twice a 6 (5) = !(u86 a) := by
  norm_num [twice,one,step,near,Int.toNat,u20, u21, u27, u29, u84, u85, u86,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq6h12 (a : Row) : twice a 6 (6) = !(u88 a) := by
  norm_num [twice,one,step,near,Int.toNat,u21, u30, u87, u88,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h0 (a : Row) : twice a 7 (-6) = !(u90 a) := by
  norm_num [twice,one,step,near,Int.toNat,u6, u15, u89, u90,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h1 (a : Row) : twice a 7 (-5) = !(u93 a) := by
  norm_num [twice,one,step,near,Int.toNat,u8, u9, u15, u17, u91, u92, u93,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h2 (a : Row) : twice a 7 (-4) = !(u97 a) := by
  norm_num [twice,one,step,near,Int.toNat,u10, u11, u12, u15, u17, u19, u94, u95, u96, u97,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h3 (a : Row) : twice a 7 (-3) = (u101 a) := by
  norm_num [twice,one,step,near,Int.toNat,u13, u14, u15, u17, u19, u98, u99, u100, u101,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h4 (a : Row) : twice a 7 (-2) = (u106 a) := by
  norm_num [twice,one,step,near,Int.toNat,u13, u15, u16, u17, u18, u19, u22, u102, u103, u104, u105, u106,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h5 (a : Row) : twice a 7 (-1) = (u112 a) := by
  norm_num [twice,one,step,near,Int.toNat,u14, u15, u16, u17, u19, u20, u21, u22, u23, u107, u108, u109, u110, u111, u112,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h6 (a : Row) : twice a 7 (0) = !(u119 a) := by
  norm_num [twice,one,step,near,Int.toNat,u15, u17, u19, u22, u23, u24, u113, u114, u115, u116, u117, u118, u119,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h7 (a : Row) : twice a 7 (1) = (u125 a) := by
  norm_num [twice,one,step,near,Int.toNat,u17, u18, u19, u20, u22, u23, u24, u25, u26, u120, u121, u122, u123, u124, u125,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h8 (a : Row) : twice a 7 (2) = (u130 a) := by
  norm_num [twice,one,step,near,Int.toNat,u19, u21, u22, u23, u24, u25, u28, u126, u127, u128, u129, u130,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h9 (a : Row) : twice a 7 (3) = (u134 a) := by
  norm_num [twice,one,step,near,Int.toNat,u22, u23, u24, u26, u28, u131, u132, u133, u134,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h10 (a : Row) : twice a 7 (4) = !(u138 a) := by
  norm_num [twice,one,step,near,Int.toNat,u22, u23, u24, u27, u29, u31, u135, u136, u137, u138,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h11 (a : Row) : twice a 7 (5) = !(u141 a) := by
  norm_num [twice,one,step,near,Int.toNat,u23, u24, u30, u32, u139, u140, u141,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
set_option maxHeartbeats 2000000 in
private theorem eq7h12 (a : Row) : twice a 7 (6) = !(u143 a) := by
  norm_num [twice,one,step,near,Int.toNat,u24, u33, u142, u143,Bool.not_and,Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] <;> rfl
theorem masks_satisfy (a : Row) (H : ∀ i : ℤ, 3 ≤ i → (off a i).card = 3 ∧
    (6 ≤ i → (second a i).card = 3) ∧ crossing a i true ∧ crossing a i false) :
    WidthResolution.Assumptions (vals a) := by
  constructor
  · have h := tally_of_count (one a 3) near (by decide) (degree_code (H 3 (by decide)).1)
    change (!(u3 a)).toNat + (!(u5 a)).toNat + (!(u7 a)).toNat + ((u10 a)).toNat + ((u11 a)).toNat + ((u12 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u3, u5, u7, u10, u11, u12] at h ⊢
    exact h
  · have h := tally_of_count (one a 4) near (by decide) (degree_code (H 4 (by decide)).1)
    change (!(u6 a)).toNat + (!(u8 a)).toNat + (!(u10 a)).toNat + ((u13 a)).toNat + ((u14 a)).toNat + ((u15 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u6, u8, u10, u13, u14, u15] at h ⊢
    exact h
  · have h := tally_of_count (one a 5) near (by decide) (degree_code (H 5 (by decide)).1)
    change (!(u9 a)).toNat + (!(u11 a)).toNat + (!(u13 a)).toNat + ((u16 a)).toNat + ((u17 a)).toNat + ((u18 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u9, u11, u13, u16, u17, u18] at h ⊢
    exact h
  · have h := tally_of_count (one a 6) near (by decide) (degree_code (H 6 (by decide)).1)
    change (!(u12 a)).toNat + (!(u14 a)).toNat + (!(u16 a)).toNat + ((u19 a)).toNat + ((u20 a)).toNat + ((u21 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u12, u14, u16, u19, u20, u21] at h ⊢
    exact h
  · have h := tally_of_count (one a 7) near (by decide) (degree_code (H 7 (by decide)).1)
    change (!(u15 a)).toNat + (!(u17 a)).toNat + (!(u19 a)).toNat + ((u22 a)).toNat + ((u23 a)).toNat + ((u24 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u15, u17, u19, u22, u23, u24] at h ⊢
    exact h
  · have h := tally_of_count (one a 8) near (by decide) (degree_code (H 8 (by decide)).1)
    change (!(u18 a)).toNat + (!(u20 a)).toNat + (!(u22 a)).toNat + ((u25 a)).toNat + ((u26 a)).toNat + ((u27 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u18, u20, u22, u25, u26, u27] at h ⊢
    exact h
  · have h := tally_of_count (one a 9) near (by decide) (degree_code (H 9 (by decide)).1)
    change (!(u21 a)).toNat + (!(u23 a)).toNat + (!(u25 a)).toNat + ((u28 a)).toNat + ((u29 a)).toNat + ((u30 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u21, u23, u25, u28, u29, u30] at h ⊢
    exact h
  · have h := tally_of_count (one a 10) near (by decide) (degree_code (H 10 (by decide)).1)
    change (!(u24 a)).toNat + (!(u26 a)).toNat + (!(u28 a)).toNat + ((u31 a)).toNat + ((u32 a)).toNat + ((u33 a)).toNat = 3
    norm_num [tally,near,one,step,Int.toNat,Nat.add_assoc, u24, u26, u28, u31, u32, u33] at h ⊢
    exact h
  · have h := tally_of_count (twice a 6) far (by decide) (second_code ((H 6 (by decide)).2.1 (by decide)))
    change (!(u35 a)).toNat + (!(u38 a)).toNat + (!(u42 a)).toNat + ((u46 a)).toNat + ((u51 a)).toNat + ((u57 a)).toNat + (!(u64 a)).toNat + ((u70 a)).toNat + ((u75 a)).toNat + ((u79 a)).toNat + (!(u83 a)).toNat + (!(u86 a)).toNat + (!(u88 a)).toNat = 3
    simpa only [tally,far,Nat.add_zero,Nat.add_assoc, eq6h0, eq6h1, eq6h2, eq6h3, eq6h4, eq6h5, eq6h6, eq6h7, eq6h8, eq6h9, eq6h10, eq6h11, eq6h12] using h
  · have h := tally_of_count (twice a 7) far (by decide) (second_code ((H 7 (by decide)).2.1 (by decide)))
    change (!(u90 a)).toNat + (!(u93 a)).toNat + (!(u97 a)).toNat + ((u101 a)).toNat + ((u106 a)).toNat + ((u112 a)).toNat + (!(u119 a)).toNat + ((u125 a)).toNat + ((u130 a)).toNat + ((u134 a)).toNat + (!(u138 a)).toNat + (!(u141 a)).toNat + (!(u143 a)).toNat = 3
    simpa only [tally,far,Nat.add_zero,Nat.add_assoc, eq7h0, eq7h1, eq7h2, eq7h3, eq7h4, eq7h5, eq7h6, eq7h7, eq7h8, eq7h9, eq7h10, eq7h11, eq7h12] using h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cut_code (H 8 (by decide)).2.2.1
  · exact cut_code (H 8 (by decide)).2.2.2
theorem no_row (a : Row) (H : ∀ i : ℤ, 3 ≤ i → (off a i).card = 3 ∧
    (6 ≤ i → (second a i).card = 3) ∧ crossing a i true ∧ crossing a i false) : False :=
  WidthResolution.impossible _ (masks_satisfy a H)
end ThreeMasks


namespace WidthThreeBridge

open ThreeMasks
open OMA.S_mse_4941096 (exampleGraph)

private def encode (p q r : Bool) : Fin 8 :=
  ⟨p.toNat + 2*q.toNat + 4*r.toNat, by cases p <;> cases q <;> cases r <;> decide⟩

private theorem bits (p q r : Bool) :
    (encode p q r).val.testBit 0 = p ∧ (encode p q r).val.testBit 1 = q ∧
    (encode p q r).val.testBit 2 = r := by cases p <;> cases q <;> cases r <;> decide

private def rows (out : ℤ → Finset ℤ) (T : ℤ) : Row := fun i =>
  encode (decide (T+i+1 ∈ out (T+i))) (decide (T+i+2 ∈ out (T+i)))
    (decide (T+i+3 ∈ out (T+i)))

private theorem bit_edge (out : ℤ → Finset ℤ) (T i d : ℤ) (h₁ : 1 ≤ d) (h₃ : d ≤ 3) :
    ((rows out T i).val.testBit (d.toNat-1) = true) ↔ T+i+d ∈ out (T+i) := by
  have h := bits (decide (T+i+1 ∈ out (T+i))) (decide (T+i+2 ∈ out (T+i)))
    (decide (T+i+3 ∈ out (T+i)))
  interval_cases d
  · rw [show (1 : ℤ).toNat - 1 = 0 by decide]
    simpa only [rows, decide_eq_true_eq] using (congrArg (· = true) h.1).to_iff
  · rw [show (2 : ℤ).toNat - 1 = 1 by decide]
    simpa only [rows, decide_eq_true_eq] using (congrArg (· = true) h.2.1).to_iff
  · rw [show (3 : ℤ).toNat - 1 = 2 by decide]
    simpa only [rows, decide_eq_true_eq] using (congrArg (· = true) h.2.2).to_iff

/-- Any directed path from inside a set to outside it traverses a directed cut edge. -/
private theorem leaves {r : ℤ → ℤ → Prop} (P : ℤ → Prop) {s t : ℤ}
    (p : Relation.ReflTransGen r s t) (hs : P s) (ht : ¬ P t) :
    ∃ x y, P x ∧ ¬ P y ∧ r x y := by
  induction p with
  | refl => exact False.elim (ht hs)
  | @tail x y _ edge ih =>
    by_cases hx : P x
    · exact ⟨x,y,hx,ht,edge⟩
    · exact ih hx

theorem graph_rows (out : ℤ → Finset ℤ) (hg : exampleGraph out)
    (width : ∀ x y, y ∈ out x → x-3 ≤ y ∧ y ≤ x+3)
    (ray : ∃ T : ℤ, ∀ x ≥ T, (out x).card = 3 ∧
       ∀ d : ℤ, 1 ≤ d → d ≤ 3 → x+d ∈ out x ∨ x ∈ out (x+d)) :
    ∃ a : Row, ∀ i : ℤ, 3 ≤ i →
      (off a i).card = 3 ∧ (6 ≤ i → (ThreeMasks.second a i).card = 3) ∧
      crossing a i true ∧ crossing a i false := by
  obtain ⟨noloop, asymm, conn, _, same⟩ := hg
  obtain ⟨T, good⟩ := ray
  let a := rows out T
  have off_iff (i d : ℤ) (hi : 3 ≤ i) :
      d ∈ off a i ↔ T+i+d ∈ out (T+i) := by
    simp only [off,Finset.mem_filter,Finset.mem_Icc]
    by_cases pos : 0 < d
    · simp only [step, if_pos pos]
      constructor
      · rintro ⟨⟨_,h⟩,_,e⟩
        exact (bit_edge out T i d (by omega) h).mp e
      · intro hd
        obtain ⟨_,h⟩ := width _ _ hd
        exact ⟨⟨by omega,by omega⟩,by omega,(bit_edge out T i d (by omega) (by omega)).mpr hd⟩
    by_cases zero : d = 0
    · subst d
      simp [noloop]
    simp only [step, if_neg pos, Bool.not_eq_true']
    have hneg : d < 0 := by omega
    have move : T+(i+d)+ -d = T+i := by omega
    constructor
    · rintro ⟨⟨lower,_⟩,_,hb⟩
      have h := (good (T+(i+d)) (by omega)).2 (-d) (by omega) (by omega)
      rw [add_assoc T i d]
      simpa only [move] using h.resolve_left (fun he => by
        have ht := (bit_edge out T (i+d) (-d) (by omega) (by omega)).mpr he
        simp_all [a, arcBit])
    · intro hd
      obtain ⟨lower,_⟩ := width _ _ hd
      refine ⟨⟨by omega,by omega⟩,by omega,?_⟩
      apply Bool.eq_false_iff.mpr
      intro hb
      have he := (bit_edge out T (i+d) (-d) (by omega) (by omega)).mp hb
      rw [move] at he
      exact asymm _ _ hd (by simpa only [add_assoc] using he)
  have second_iff (i d : ℤ) (hi : 6 ≤ i) :
      d ∈ ThreeMasks.second a i ↔ T+i+d ∈ OMA.S_mse_4941096.second out (T+i) := by
    simp only [ThreeMasks.second, OMA.S_mse_4941096.second,Finset.mem_sdiff,
      Finset.mem_biUnion,Finset.mem_image]
    rw [off_iff i d (by omega)]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨u,hu,w,hw,rfl⟩
      have bounds := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1)
      refine ⟨T+i+u,(off_iff i u (by omega)).mp hu,?_⟩
      have e := (off_iff (i+u) w (by omega)).mp hw
      simpa only [add_assoc] using e
    · rintro ⟨v,hv,hw⟩
      let u := v-(T+i)
      let w := T+i+d-v
      have eqv : T+i+u = v := by dsimp [u]; omega
      have eqv' : T+(i+u) = v := by dsimp [u]; omega
      have equ : u+w = d := by dsimp [u,w]; omega
      have lower := (width _ _ hv).1
      refine ⟨u,(off_iff i u (by omega)).mpr (by rwa [eqv]),w,?_,equ⟩
      apply (off_iff (i+u) w (by dsimp [u]; omega)).mpr
      simpa only [eqv',show v+w = T+i+d by dsimp [w]; omega] using hw
  have image_card (i : ℤ) (s q : Finset ℤ) (rel : ∀ d, d ∈ s ↔ T+i+d ∈ q) :
      s.card = q.card := by
    have eq : s.image (fun d => T+i+d) = q := by
      ext x
      constructor
      · intro hx
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        exact (rel d).mp hd
      · intro hx
        have h : T+i+(x-(T+i)) = x := by omega
        exact Finset.mem_image.mpr ⟨_,(rel _).mpr (by rwa [h]),h⟩
    rw [← eq, Finset.card_image_of_injective _ (fun x y h => by omega)]
  refine ⟨a, fun i hi => ⟨?_,?_,?_,?_⟩⟩
  · exact (image_card i _ _ (fun d => off_iff i d hi)).trans (good _ (by omega)).1
  · intro h6
    exact ((image_card i _ _ (fun d => second_iff i d h6)).trans (same _).symm).trans
      (good _ (by omega)).1
  · obtain ⟨x,y,hx,hy,e⟩ := leaves (fun v => v ≤ T+i) (conn (T+i) (T+i+1)) (by omega) (by omega)
    obtain ⟨_,bd⟩ := width _ _ e
    have clean : 0 < y-x := by omega
    refine ⟨x-T,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      y-x,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,?_⟩
    simp only [step,if_pos clean]
    apply (bit_edge out T (x-T) (y-x) (by omega) (by omega)).mpr
    simpa only [show T+(x-T)=x by omega, show x+(y-x)=y by omega] using e
  · obtain ⟨x,y,hx,hy,e⟩ := leaves (fun v => T+i < v) (conn (T+i+1) (T+i)) (by omega) (by omega)
    obtain ⟨bd,_⟩ := width _ _ e
    have clean : 0 < x-y := by omega
    refine ⟨y-T,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      x-y,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,?_⟩
    simp only [step,if_pos clean]
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (bit_edge out T (y-T) (x-y) (by omega) (by omega)).mp h
    exact asymm _ _ e (by simpa only [show T+(y-T)=y by omega, show y+(x-y)=x by omega] using he)

end WidthThreeBridge


theorem OMA.solution : OMA.R_mse_4941096_R4.H1 := by
  intro out hg width
  obtain ⟨t, reg, orient⟩ :=
    WidthThreePatch.exists_clean_ray out hg.1 hg.2.1 width
      (OMA.R_mse_4941096_R4.all_degrees_ge_three hg)
  obtain ⟨a, ha⟩ := WidthThreeBridge.graph_rows out hg width
    ⟨t, fun x hx => ⟨reg x hx, fun d hd hd' => orient x hx (x+d) (by omega) (by omega)⟩⟩
  exact ThreeMasks.no_row a ha
