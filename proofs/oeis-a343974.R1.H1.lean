import OMAReductions.R_oeis_a343974_R1

open OMA.S_oeis_a343974

private lemma prime_at_zero {p : ℕ} (hp : p.Prime) (h : p % 3 = 0) : p = 3 := by
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a343974_R1.H1 := by
  intro k hk he
  have even := Nat.even_iff.mp he
  simp only [Finset.disjoint_left, goldbachPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h disj
    have h₃ : k - (k-3) = 3 := by omega
    have h₅ : k+2 - (k-3) = 5 := by omega
    have odd := Nat.odd_iff.mpr (show (k-3)%2=1 by omega)
    apply disj (a := k-3)
    · exact ⟨by omega, h, odd, (by rw [h₃]; decide), (by rw [h₃]; decide)⟩
    · exact ⟨by omega, h, odd, (by rw [h₅]; decide), (by rw [h₅]; decide)⟩
  · rintro hk₆ hn p ⟨hpk, hp, _, hq, _⟩ ⟨_, _, _, hr, _⟩
    have qmin := hq.two_le
    have split : p%3=0 ∨ (k-p)%3=0 ∨ (k+2-p)%3=0 := by omega
    rcases split with a | b | c
    · exact hn (prime_at_zero hp a ▸ hq)
    · have eq : p = k-3 := by have := prime_at_zero hq b; omega
      exact hn (eq ▸ hp)
    · have := prime_at_zero hr c
      omega
