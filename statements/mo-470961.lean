import Mathlib

/-!
# First passage for a lazy nearest-neighbor walk on the natural numbers

Source: https://mathoverflow.net/questions/470961

The upward and downward probabilities away from zero are u=(p+q)/2
and v=(p-q)/2. The holding probability is 1-u-v. The source gives the
upward transition twice; the second one is read as the downward transition.

At zero let w be the probability of moving to one. Taking w=u suppresses
a proposed negative step, while w=u+v reflects it into a positive step.
The formula holds for every positive w at most one. The walk stops on
reaching the integer target T. The killed one-step transition operator
gives survival n i = P_i(tau_T > n) for initial states i<T. Thus hitMass
n i is P_i(tau_T = n+1) and the sum of the survival probabilities is the
expected hitting time.

The theorem gives the normalized hitting law, the exact expectation, the
closed forms for zero and nonzero drift, and the effect of adding laziness.
For positive drift, the final estimate shows that the mean starting at zero
has order min(T^2/p, T/q) under either boundary convention. If all
transition probabilities are zero, a target strictly above the start is
never reached.
-/

namespace OMA.S_mo_470961
open Finset

def alive (T i : ℕ) : ℝ := if i<T then 1 else 0

def kernel (T : ℕ) (u v w : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i<T then
    if i=0 then w*f 1+(1-w)*f 0
    else u*f (i+1)+v*f (i-1)+(1-u-v)*f i
  else 0

def survival (T : ℕ) (u v w : ℝ) : ℕ → ℕ → ℝ
  | 0 => alive T
  | n+1 => kernel T u v w (survival T u v w n)

noncomputable def gap (u v w : ℝ) (j : ℕ) : ℝ :=
  (v/u)^j/w + (∑ k ∈ range j, (v/u)^k)/u

noncomputable def potential (T : ℕ) (u v w : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Ico i T, gap u v w j

def hitMass (T : ℕ) (u v w : ℝ) (n i : ℕ) : ℝ :=
  survival T u v w n i - survival T u v w (n+1) i

theorem main :
    (∀ (T i : ℕ) (u v w : ℝ), 0<u → 0 ≤ v → u+v ≤ 1 → 0<w → w ≤ 1 →
      HasSum (fun n => survival T u v w n i) (potential T u v w i) ∧
      (∀ n, 0 ≤ hitMass T u v w n i) ∧
      (i<T → HasSum (fun n => hitMass T u v w n i) 1)) ∧
    (∀ (T : ℕ) (u w : ℝ), 0<u → 0<w →
      potential T u u w 0 = T/w + (T:ℝ)*(T-1)/(2*u)) ∧
    (∀ (T : ℕ) (u v w : ℝ), 0<u → 0<w → u≠v →
      potential T u v w 0 = T/(u-v)+(1/w-1/(u-v))*(1-(v/u)^T)/(1-v/u)) ∧
    (∀ (T i : ℕ) (c u v w : ℝ), 0<c →
      potential T (c*u) (c*v) (c*w) i = potential T u v w i / c) ∧
    (∀ (T : ℕ) (u v w : ℝ), 0<T → 0<u → 0 ≤ v → v<u → u ≤ w → w ≤ u+v →
      min ((T:ℝ)^2/(u+v)) (T/(u-v))/3 ≤ potential T u v w 0 ∧
      potential T u v w 0 ≤ 2*min ((T:ℝ)^2/(u+v)) (T/(u-v))) ∧
    (∀ (T i n : ℕ), i<T → survival T 0 0 0 n i=1) := by
  sorry

end OMA.S_mo_470961
