import OMAStatements.S_oeis_a281910
import Mathlib

namespace LittlewoodSeven

structure State where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  deriving DecidableEq, BEq, Repr

def start : State := ⟨0,0,0,0,0,0,0⟩

def step (x : State) (s : ℤ) : State :=
  let a := x.x0+s
  let b := x.x1+a
  let c := x.x2+b
  let d := x.x3+c
  let e := x.x4+d
  let f := x.x5+e
  ⟨a,b,c,d,e,f,x.x6+f⟩

def run (f : ℕ → ℤ) : ℕ → State
  | 0 => start
  | n+1 => step (run f n) (f n)

end LittlewoodSeven


namespace LittlewoodSeven

private def Below (a b : State) : Prop :=
  a.x0 ≤ b.x0 ∧ a.x1 ≤ b.x1 ∧ a.x2 ≤ b.x2 ∧ a.x3 ≤ b.x3 ∧
    a.x4 ≤ b.x4 ∧ a.x5 ≤ b.x5 ∧ a.x6 ≤ b.x6

private theorem below_refl (a : State) : Below a a := by simp [Below]

private theorem step_below {a b : State} {r s : ℤ} (h : Below a b) (hrs : r ≤ s) :
    Below (step a r) (step b s) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Below,step]
  omega

/-- Bounds from always using the negative and the positive sign, respectively. -/
private def looks : ℕ → State → State → Bool
  | 0, _, _ => true
  | n+1, lo, hi => decide (lo.x6 ≤ 2123 ∧ -2123 ≤ hi.x6) &&
      looks n (step lo (-1)) (step hi 1)

private theorem looks_sound (f : ℕ → ℤ) (signs : ∀ n, f n = 1 ∨ f n = -1)
    (bounds : ∀ n, |(run f n).x6| ≤ 2123) :
    ∀ k n lo hi, Below lo (run f n) → Below (run f n) hi → looks k lo hi = true := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n lo hi hlo hhi
    have a := (abs_le.mp (bounds n))
    have z := signs n
    have lo6 := hlo.2.2.2.2.2.2
    have hi6 := hhi.2.2.2.2.2.2
    simp only [looks, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih (n+1) _ _ (step_below hlo (by omega)) (step_below hhi (by omega))⟩

private def level : ℕ → List State
  | 0 => [start]
  | n+1 => (level n).flatMap fun x =>
      [step x 1, step x (-1)].filter fun z => looks 41 z z

private theorem run_mem (f : ℕ → ℤ) (signs : ∀ n, f n = 1 ∨ f n = -1)
    (bounds : ∀ n, |(run f n).x6| ≤ 2123) : ∀ n, run f n ∈ level n := by
  intro n
  induction n with
  | zero => simp [run,level]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨run f n, ih, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rcases signs n with h | h <;> simp [run,h]
    · exact looks_sound f signs bounds 41 (n+1) _ _ (below_refl _) (below_refl _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem empty_level : level 110 = [] := by decide +kernel

theorem lower (f : ℕ → ℤ) (signs : ∀ n, f n = 1 ∨ f n = -1) :
    ¬ ∀ n, |(run f n).x6| ≤ 2123 := by
  intro bounds
  simpa only [empty_level, List.not_mem_nil] using run_mem f signs bounds 110

end LittlewoodSeven


namespace LittlewoodSeven

def sign (b : Bool) : ℤ := if b then 1 else -1

private def Arc (u v : State) : Prop :=
  |u.x6| ≤ 2124 ∧ ∃ b : Bool, v = step u (sign b)

private abbrev Reach := Relation.ReflTransGen Arc

private def tick (acc : State × Bool) (b : Bool) : State × Bool :=
  (step acc.1 (sign b), acc.2 && decide (|acc.1.x6| ≤ 2124))

private theorem tick_reach (s : State) (acc : State × Bool) (b : Bool) (h : Reach s acc.1)
    (ok : (tick acc b).2 = true) : Reach s (tick acc b).1 := by
  obtain ⟨_,ha⟩ := Bool.and_eq_true_iff.mp ok
  exact h.tail ⟨of_decide_eq_true ha, b, rfl⟩

private theorem fold_back {α : Type} (g : State × Bool → α → State × Bool)
    (prev : ∀ a b, (g a b).2 = true → a.2 = true)
    (l : List α) (a : State × Bool) (hok : (l.foldl g a).2 = true) : a.2 = true := by
  induction l generalizing a with
  | nil => exact hok
  | cons b l ih => exact prev a b (ih (g a b) hok)

private theorem fold_reach {α : Type} (g : State × Bool → α → State × Bool)
    (prev : ∀ a b, (g a b).2 = true → a.2 = true)
    (keeps : ∀ s a b, Reach s a.1 → (g a b).2 = true → Reach s (g a b).1)
    (l : List α) (s : State) (a : State × Bool) (h : Reach s a.1)
    (hok : (l.foldl g a).2 = true) : a.2 = true ∧ Reach s (l.foldl g a).1 := by
  induction l generalizing a with
  | nil => exact ⟨hok,h⟩
  | cons b l ih =>
    have hgb := fold_back g prev l (g a b) hok
    exact ⟨prev a b hgb, (ih _ (keeps s a b h hgb) hok).2⟩

private def packet (a : State × Bool) (p : ℕ × ℕ) : State × Bool :=
  ((List.range p.1).map fun j => p.2.testBit j).foldl tick a

private theorem packet_reach (a : State × Bool) (p : ℕ × ℕ) (s : State)
    (h : Reach s a.1) (hok : (packet a p).2 = true) :
    a.2 = true ∧ Reach s (packet a p).1 :=
  fold_reach tick (fun _ _ he => (Bool.and_eq_true_iff.mp he).1) tick_reach _ _ _ h hok

def execute (x : State) (pieces : List (ℕ × ℕ)) : State × Bool :=
  pieces.foldl packet (x,true)

private theorem execution_reaches {x : State} {pieces : List (ℕ × ℕ)} {z : State}
    (h : execute x pieces = (z,true)) : Reach x z := by
  have ok : (execute x pieces).2 = true := by simp [h]
  obtain ⟨_,hr⟩ := fold_reach packet
    (fun a p e => (packet_reach a p a.1 .refl e).1)
    (fun s a p h e => (packet_reach a p s h e).2) pieces x (x,true) .refl ok
  change Reach x (execute x pieces).1 at hr
  simpa only [h] using hr

theorem upper_from_cycle {a : State} {first : Bool} {initialWord loop : List (ℕ × ℕ)}
    (hp : execute start initialWord = (a,true)) (ha : |a.x6| ≤ 2124)
    (hc : execute (step a (sign first)) loop = (a,true)) :
    ∃ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) ∧ ∀ n, |(run f n).x6| ≤ 2124 := by
  let I (s : State) := Reach s a
  have next (s : State) (hs : I s) : |s.x6| ≤ 2124 ∧ ∃ b : Bool, I (step s (sign b)) := by
    rcases hs.cases_head with rfl | ⟨t,⟨bound,b,rfl⟩,ht⟩
    · exact ⟨ha,first,execution_reaches hc⟩
    · exact ⟨bound,b,ht⟩
  classical
  let input (s : State) := if h : I s then (next s h).2.choose else false
  let generate : ℕ → State := Nat.rec start (fun _ s => step s (sign (input s)))
  have inv : ∀ n, I (generate n) := by
    intro n
    induction n with
    | zero => exact execution_reaches hp
    | succ n ih =>
      change I (step (generate n) (sign (input (generate n))))
      simpa only [input, dif_pos ih] using (next _ ih).2.choose_spec
  let f (n : ℕ) := sign (input (generate n))
  have eq : ∀ n, run f n = generate n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [run,ih]; rfl
  refine ⟨f, ?_, ?_⟩
  · intro n
    change sign (input (generate n)) = 1 ∨ sign (input (generate n)) = -1
    cases input (generate n) <;> simp [sign]
  · intro n
    rw [eq n]
    exact (next _ (inv n)).1

end LittlewoodSeven

namespace LittlewoodSeven

/-- Packed signs of the finite approach to the periodic orbit, low bit first. -/
private def initialWord : List (ℕ × ℕ) := [(128,0x6c8e6966a372939a6a935d1687e235a9),(128,0x4ec5995a99995c3744d9742f258eac35),(128,0x7784e8eb0ea39c3b13a95aa8d72566a),(128,0x166a58f16a566696a3a6a566696998ed),
  (128,0xbb435a966a8cf84e5c4f1a8bb435742f),(128,0x8ec93a8f433cc33d13a7135e0cea96a8),(128,0x6639729556c8e695ac2e9c94eb0daa56),(128,0xa63a8f433ca94dcc4bca637258f28d6c),
  (128,0x36a9a58f1969a371a5666966c1f507c6),(128,0xa53cc4d6b13aa3a6a8bad11ed1935d19),(128,0xaf852f84bcc357255ac34f84dc39c63a),(128,0x5b0bd233b2a1ee0b724f2637256993e0),
  (128,0x8cf84e8eac2f2372658dd22f23a6a3c5),(128,0xa3a96a4eac4bb259695c8bcc2eb1371a),(128,0xdc3aa58f16a56666a58ec570d6b22ea9),(128,0xc94ec3c8bd14ec8e5744bd0da99a39b0),
  (128,0x1dc7155a95c8e8de0cea96a8bc9a568e),(128,0x56a371a565b0dc565aa64de0af84e3b8),(39,0x30e5b14eaa)]

/-- The periodic word following the separately displayed first sign. -/
private def loop : List (ℕ × ℕ) := [(128,0xc5a39c3c639c3c595c3aa3c565c3c639),(128,0x63c39c63c3a6a3c55c3a9a3c39c63c39),(31,0x43c63a5c)]

private def anchor : State := ⟨-1,-2,2,16,4,-150,652⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem prefix_ok : execute start initialWord = (anchor,true) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem loop_ok : execute (step anchor (sign true)) loop = (anchor,true) := by decide +kernel

theorem upper : ∃ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) ∧ ∀ n, |(run f n).x6| ≤ 2124 :=
  upper_from_cycle prefix_ok (by decide) loop_ok

end LittlewoodSeven


namespace LittlewoodSeven

open PowerSeries

private theorem cumulative_mul (u v : ℕ → ℤ) (h0 : u 0 = 0)
    (hs : ∀ n, u (n + 1) = u n + v n) :
    mk (fun n => u (n + 1)) * (1 - X) = mk v := by
  rw [mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [map_sub, coeff_zero_mul_X, coeff_mk, sub_zero, hs, h0, zero_add]
  | succ n => simp only [map_sub, coeff_succ_mul_X, coeff_mk]; rw [hs (n + 1)]; omega

private noncomputable def series (f : ℕ → ℤ) (c : State → ℤ) :=
  mk (fun n => c (run f (n + 1)))

theorem run_series_mul (f : ℕ → ℤ) :
    mk (fun n => (run f (n + 1)).x6) * (1 - X) ^ 7 = mk f := by
  let b : PowerSeries ℤ := 1 - X
  have h0 : series f State.x0 * b = mk f :=
    cumulative_mul (fun n => (run f n).x0) f rfl (fun _ => rfl)
  have h1 : series f State.x1 * b = series f State.x0 :=
    cumulative_mul (fun n => (run f n).x1) _ rfl (fun _ => rfl)
  have h2 : series f State.x2 * b = series f State.x1 :=
    cumulative_mul (fun n => (run f n).x2) _ rfl (fun _ => rfl)
  have h3 : series f State.x3 * b = series f State.x2 :=
    cumulative_mul (fun n => (run f n).x3) _ rfl (fun _ => rfl)
  have h4 : series f State.x4 * b = series f State.x3 :=
    cumulative_mul (fun n => (run f n).x4) _ rfl (fun _ => rfl)
  have h5 : series f State.x5 * b = series f State.x4 :=
    cumulative_mul (fun n => (run f n).x5) _ rfl (fun _ => rfl)
  have h6 : series f State.x6 * b = series f State.x5 :=
    cumulative_mul (fun n => (run f n).x6) _ rfl (fun _ => rfl)
  change series f State.x6 * b ^ 7 = mk f
  calc
    _ = series f State.x6 * b * b * b * b * b * b * b := by ring
    _ = _ := by rw [h6, h5, h4, h3, h2, h1, h0]

theorem achievable_iff (M : ℕ) : OMA.S_oeis_a281910.Achievable 7 M ↔
    ∃ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) ∧ ∀ n, |(run f n).x6| ≤ (M : ℤ) := by
  constructor
  · rintro ⟨f, hf, q, hq, hbound⟩
    have hn : (1 - X : PowerSeries ℤ) ≠ 0 := by
      intro h
      have hh := congrArg (constantCoeff (R := ℤ)) h
      simp at hh
    have heq : q = mk (fun n => (run f (n + 1)).x6) :=
      mul_right_cancel₀ (pow_ne_zero 7 hn) (hq.trans (run_series_mul f).symm)
    refine ⟨f, hf, ?_⟩
    rintro (_ | n)
    · simp [run, start]
    · simpa [heq] using hbound n
  · rintro ⟨f, hf, hbound⟩
    refine ⟨f, hf, mk (fun n => (run f (n + 1)).x6), run_series_mul f, ?_⟩
    intro n
    simpa using hbound (n + 1)

end LittlewoodSeven


open OMA.S_oeis_a281910
open LittlewoodSeven

theorem OMA.solution : type_of% @OMA.S_oeis_a281910.main := by
  change sInf {M : ℕ | Achievable 7 M} = 2124
  have ht : Achievable 7 2124 := (achievable_iff _).mpr upper
  apply Nat.le_antisymm (Nat.sInf_le ht)
  apply le_csInf ⟨2124,ht⟩
  intro M hM
  by_contra! less
  obtain ⟨f,hs,hb⟩ := (achievable_iff M).mp hM
  exact lower f hs fun n => by specialize hb n; omega

