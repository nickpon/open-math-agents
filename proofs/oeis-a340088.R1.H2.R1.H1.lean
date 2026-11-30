import OMAReductions.R_oeis_a340088_R1_H2_R1

/-! The Lucas certificate checker is adapted from the merged proof of OeisA231577.conjecture.R1.H1.R1.H2. -/
namespace InfinitarySieve
namespace Pratt

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2+1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2+1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end Pratt
private abbrev P := Nat.Prime
private abbrev Certified := {p : ℕ // p.Prime} × ℕ
private def F {p : ℕ} (hp : P p) (e : ℕ) : Certified := (⟨p,hp⟩,e)
private def entries (xs : List Certified) := xs.map (fun r => (r.1.val,r.2))
private theorem luc {p : ℕ} (a : ℕ) (xs : List Certified)
    (h : Pratt.chk p a (entries xs) = true ∧ 1<p) : P p := by
  apply Pratt.pratt _ _ _ h.1 h.2
  intro z hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
  exact v.1.property
private theorem p2 : P 2 := by decide +kernel
private theorem p3 : P 3 := by decide +kernel
private theorem p5 : P 5 := by decide +kernel
private theorem p7 : P 7 := by decide +kernel
private theorem p11 : P 11 := by decide +kernel
private theorem p13 : P 13 := by decide +kernel
private theorem p17 : P 17 := by decide +kernel
private theorem p19 : P 19 := by decide +kernel
private theorem p23 : P 23 := by decide +kernel
private theorem p29 : P 29 := by decide +kernel
private theorem p31 : P 31 := by decide +kernel
private theorem p37 : P 37 := by decide +kernel
private theorem p41 : P 41 := by decide +kernel
private theorem p43 : P 43 := by decide +kernel
private theorem p47 : P 47 := by decide +kernel
private theorem p53 : P 53 := by decide +kernel
private theorem p59 : P 59 := by decide +kernel
private theorem p61 : P 61 := by decide +kernel
private theorem p67 : P 67 := by decide +kernel
private theorem p71 : P 71 := by decide +kernel
private theorem p73 : P 73 := by decide +kernel
private theorem p79 : P 79 := by decide +kernel
private theorem p83 : P 83 := by decide +kernel
private theorem p89 : P 89 := by decide +kernel
private theorem p97 : P 97 := by decide +kernel
private theorem p101 : P 101 := by decide +kernel
private theorem p103 : P 103 := by decide +kernel
private theorem p107 : P 107 := by decide +kernel
private theorem p109 : P 109 := by decide +kernel
private theorem p113 : P 113 := by decide +kernel
private theorem p127 : P 127 := by decide +kernel
private theorem p131 : P 131 := by decide +kernel
private theorem p137 : P 137 := by decide +kernel
private theorem p139 : P 139 := by decide +kernel
private theorem p149 : P 149 := by decide +kernel
private theorem p151 : P 151 := by decide +kernel
private theorem p157 : P 157 := by decide +kernel
private theorem p163 : P 163 := by decide +kernel
private theorem p167 : P 167 := by decide +kernel
private theorem p173 : P 173 := by decide +kernel
private theorem p179 : P 179 := by decide +kernel
private theorem p181 : P 181 := by decide +kernel
private theorem p191 : P 191 := by decide +kernel
private theorem p193 : P 193 := by decide +kernel
private theorem p197 : P 197 := by decide +kernel
private theorem p199 : P 199 := by decide +kernel
private theorem p211 : P 211 := by decide +kernel
private theorem p223 : P 223 := by decide +kernel
private theorem p227 : P 227 := by decide +kernel
private theorem p229 : P 229 := by decide +kernel
private theorem p233 : P 233 := by decide +kernel
private theorem p239 : P 239 := by decide +kernel
private theorem p241 : P 241 := by decide +kernel
private theorem p251 : P 251 := by decide +kernel
private theorem p257 : P 257 := by decide +kernel
private theorem p263 : P 263 := by decide +kernel
private theorem p269 : P 269 := by decide +kernel
private theorem p271 : P 271 := by decide +kernel
private theorem p277 : P 277 := by decide +kernel
private theorem p281 : P 281 := by decide +kernel
private theorem p283 : P 283 := by decide +kernel
private theorem p293 : P 293 := by decide +kernel
private theorem p307 : P 307 := by decide +kernel
private theorem p311 : P 311 := by decide +kernel
private theorem p313 : P 313 := by decide +kernel
private theorem p317 : P 317 := by decide +kernel
private theorem p331 : P 331 := by decide +kernel
private theorem p337 : P 337 := by decide +kernel
private theorem p347 : P 347 := by decide +kernel
private theorem p349 : P 349 := by decide +kernel
private theorem p353 : P 353 := by decide +kernel
private theorem p359 : P 359 := by decide +kernel
private theorem p367 : P 367 := by decide +kernel
private theorem p373 : P 373 := by decide +kernel
private theorem p379 : P 379 := by decide +kernel
private theorem p383 : P 383 := by decide +kernel
private theorem p389 : P 389 := by decide +kernel
private theorem p397 : P 397 := by decide +kernel
private theorem p401 : P 401 := by decide +kernel
private theorem p409 : P 409 := by decide +kernel
private theorem p419 : P 419 := by decide +kernel
private theorem p421 : P 421 := by decide +kernel
private theorem p431 : P 431 := by decide +kernel
private theorem p433 : P 433 := by decide +kernel
private theorem p439 : P 439 := by decide +kernel
private theorem p443 : P 443 := by decide +kernel
private theorem p449 : P 449 := by decide +kernel
private theorem p457 : P 457 := by decide +kernel
private theorem p461 : P 461 := by decide +kernel
private theorem p463 : P 463 := by decide +kernel
private theorem p467 : P 467 := by decide +kernel
private theorem p479 : P 479 := by decide +kernel
private theorem p487 : P 487 := by decide +kernel
private theorem p491 : P 491 := by decide +kernel
private theorem p499 : P 499 := by decide +kernel
private theorem p503 : P 503 := luc 5 [F p2 1,F p251 1] (by decide +kernel)
private theorem p509 : P 509 := luc 2 [F p2 2,F p127 1] (by decide +kernel)
private theorem p521 : P 521 := luc 3 [F p2 3,F p5 1,F p13 1] (by decide +kernel)
private theorem p523 : P 523 := luc 2 [F p2 1,F p3 2,F p29 1] (by decide +kernel)
private theorem p541 : P 541 := luc 2 [F p2 2,F p3 3,F p5 1] (by decide +kernel)
private theorem p547 : P 547 := luc 2 [F p2 1,F p3 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p557 : P 557 := luc 2 [F p2 2,F p139 1] (by decide +kernel)
private theorem p563 : P 563 := luc 2 [F p2 1,F p281 1] (by decide +kernel)
private theorem p569 : P 569 := luc 3 [F p2 3,F p71 1] (by decide +kernel)
private theorem p571 : P 571 := luc 3 [F p2 1,F p3 1,F p5 1,F p19 1] (by decide +kernel)
private theorem p577 : P 577 := luc 5 [F p2 6,F p3 2] (by decide +kernel)
private theorem p587 : P 587 := luc 2 [F p2 1,F p293 1] (by decide +kernel)
private theorem p593 : P 593 := luc 3 [F p2 4,F p37 1] (by decide +kernel)
private theorem p599 : P 599 := luc 7 [F p2 1,F p13 1,F p23 1] (by decide +kernel)
private theorem p601 : P 601 := luc 7 [F p2 3,F p3 1,F p5 2] (by decide +kernel)
private theorem p607 : P 607 := luc 3 [F p2 1,F p3 1,F p101 1] (by decide +kernel)
private theorem p613 : P 613 := luc 2 [F p2 2,F p3 2,F p17 1] (by decide +kernel)
private theorem p617 : P 617 := luc 3 [F p2 3,F p7 1,F p11 1] (by decide +kernel)
private theorem p619 : P 619 := luc 2 [F p2 1,F p3 1,F p103 1] (by decide +kernel)
private theorem p631 : P 631 := luc 3 [F p2 1,F p3 2,F p5 1,F p7 1] (by decide +kernel)
private theorem p641 : P 641 := luc 3 [F p2 7,F p5 1] (by decide +kernel)
private theorem p643 : P 643 := luc 11 [F p2 1,F p3 1,F p107 1] (by decide +kernel)
private theorem p647 : P 647 := luc 5 [F p2 1,F p17 1,F p19 1] (by decide +kernel)
private theorem p653 : P 653 := luc 2 [F p2 2,F p163 1] (by decide +kernel)
private theorem p659 : P 659 := luc 2 [F p2 1,F p7 1,F p47 1] (by decide +kernel)
private theorem p661 : P 661 := luc 2 [F p2 2,F p3 1,F p5 1,F p11 1] (by decide +kernel)
private theorem p673 : P 673 := luc 5 [F p2 5,F p3 1,F p7 1] (by decide +kernel)
private theorem p677 : P 677 := luc 2 [F p2 2,F p13 2] (by decide +kernel)
private theorem p683 : P 683 := luc 5 [F p2 1,F p11 1,F p31 1] (by decide +kernel)
private theorem p691 : P 691 := luc 3 [F p2 1,F p3 1,F p5 1,F p23 1] (by decide +kernel)
private theorem p701 : P 701 := luc 2 [F p2 2,F p5 2,F p7 1] (by decide +kernel)
private theorem p709 : P 709 := luc 2 [F p2 2,F p3 1,F p59 1] (by decide +kernel)
private theorem p719 : P 719 := luc 11 [F p2 1,F p359 1] (by decide +kernel)
private theorem p727 : P 727 := luc 5 [F p2 1,F p3 1,F p11 2] (by decide +kernel)
private theorem p733 : P 733 := luc 6 [F p2 2,F p3 1,F p61 1] (by decide +kernel)
private theorem p739 : P 739 := luc 3 [F p2 1,F p3 2,F p41 1] (by decide +kernel)
private theorem p743 : P 743 := luc 5 [F p2 1,F p7 1,F p53 1] (by decide +kernel)
private theorem p751 : P 751 := luc 3 [F p2 1,F p3 1,F p5 3] (by decide +kernel)
private theorem p757 : P 757 := luc 2 [F p2 2,F p3 3,F p7 1] (by decide +kernel)
private theorem p761 : P 761 := luc 6 [F p2 3,F p5 1,F p19 1] (by decide +kernel)
private theorem p769 : P 769 := luc 11 [F p2 8,F p3 1] (by decide +kernel)
private theorem p773 : P 773 := luc 2 [F p2 2,F p193 1] (by decide +kernel)
private theorem p787 : P 787 := luc 2 [F p2 1,F p3 1,F p131 1] (by decide +kernel)
private theorem p797 : P 797 := luc 2 [F p2 2,F p199 1] (by decide +kernel)
private theorem p809 : P 809 := luc 3 [F p2 3,F p101 1] (by decide +kernel)
private theorem p811 : P 811 := luc 3 [F p2 1,F p3 4,F p5 1] (by decide +kernel)
private theorem p821 : P 821 := luc 2 [F p2 2,F p5 1,F p41 1] (by decide +kernel)
private theorem p823 : P 823 := luc 3 [F p2 1,F p3 1,F p137 1] (by decide +kernel)
private theorem p827 : P 827 := luc 2 [F p2 1,F p7 1,F p59 1] (by decide +kernel)
private theorem p829 : P 829 := luc 2 [F p2 2,F p3 2,F p23 1] (by decide +kernel)
private theorem p839 : P 839 := luc 11 [F p2 1,F p419 1] (by decide +kernel)
private theorem p853 : P 853 := luc 2 [F p2 2,F p3 1,F p71 1] (by decide +kernel)
private theorem p857 : P 857 := luc 3 [F p2 3,F p107 1] (by decide +kernel)
private theorem p859 : P 859 := luc 2 [F p2 1,F p3 1,F p11 1,F p13 1] (by decide +kernel)
private theorem p863 : P 863 := luc 5 [F p2 1,F p431 1] (by decide +kernel)
private theorem p877 : P 877 := luc 2 [F p2 2,F p3 1,F p73 1] (by decide +kernel)
private theorem p881 : P 881 := luc 3 [F p2 4,F p5 1,F p11 1] (by decide +kernel)
private theorem p883 : P 883 := luc 2 [F p2 1,F p3 2,F p7 2] (by decide +kernel)
private theorem p887 : P 887 := luc 5 [F p2 1,F p443 1] (by decide +kernel)
private theorem p907 : P 907 := luc 2 [F p2 1,F p3 1,F p151 1] (by decide +kernel)
private theorem p911 : P 911 := luc 17 [F p2 1,F p5 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p919 : P 919 := luc 7 [F p2 1,F p3 3,F p17 1] (by decide +kernel)
private theorem p929 : P 929 := luc 3 [F p2 5,F p29 1] (by decide +kernel)
private theorem p937 : P 937 := luc 5 [F p2 3,F p3 2,F p13 1] (by decide +kernel)
private theorem p941 : P 941 := luc 2 [F p2 2,F p5 1,F p47 1] (by decide +kernel)
private theorem p947 : P 947 := luc 2 [F p2 1,F p11 1,F p43 1] (by decide +kernel)
private theorem p953 : P 953 := luc 3 [F p2 3,F p7 1,F p17 1] (by decide +kernel)
private theorem p967 : P 967 := luc 5 [F p2 1,F p3 1,F p7 1,F p23 1] (by decide +kernel)
private theorem p971 : P 971 := luc 6 [F p2 1,F p5 1,F p97 1] (by decide +kernel)
private theorem p977 : P 977 := luc 3 [F p2 4,F p61 1] (by decide +kernel)
private theorem p983 : P 983 := luc 5 [F p2 1,F p491 1] (by decide +kernel)
private theorem p991 : P 991 := luc 6 [F p2 1,F p3 2,F p5 1,F p11 1] (by decide +kernel)
private theorem p997 : P 997 := luc 7 [F p2 2,F p3 1,F p83 1] (by decide +kernel)
private theorem p1009 : P 1009 := luc 11 [F p2 4,F p3 2,F p7 1] (by decide +kernel)
private theorem p1013 : P 1013 := luc 3 [F p2 2,F p11 1,F p23 1] (by decide +kernel)
private theorem p1019 : P 1019 := luc 2 [F p2 1,F p509 1] (by decide +kernel)
private theorem p1021 : P 1021 := luc 10 [F p2 2,F p3 1,F p5 1,F p17 1] (by decide +kernel)
private theorem p1031 : P 1031 := luc 14 [F p2 1,F p5 1,F p103 1] (by decide +kernel)
private theorem p1033 : P 1033 := luc 5 [F p2 3,F p3 1,F p43 1] (by decide +kernel)
private theorem p1039 : P 1039 := luc 3 [F p2 1,F p3 1,F p173 1] (by decide +kernel)
private theorem p1049 : P 1049 := luc 3 [F p2 3,F p131 1] (by decide +kernel)
private theorem p1051 : P 1051 := luc 7 [F p2 1,F p3 1,F p5 2,F p7 1] (by decide +kernel)
private theorem p1061 : P 1061 := luc 2 [F p2 2,F p5 1,F p53 1] (by decide +kernel)
private theorem p1063 : P 1063 := luc 3 [F p2 1,F p3 2,F p59 1] (by decide +kernel)
private theorem p1069 : P 1069 := luc 6 [F p2 2,F p3 1,F p89 1] (by decide +kernel)
private theorem p1087 : P 1087 := luc 3 [F p2 1,F p3 1,F p181 1] (by decide +kernel)
private theorem p1091 : P 1091 := luc 2 [F p2 1,F p5 1,F p109 1] (by decide +kernel)
private theorem p1093 : P 1093 := luc 5 [F p2 2,F p3 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p1097 : P 1097 := luc 3 [F p2 3,F p137 1] (by decide +kernel)
private theorem p1103 : P 1103 := luc 5 [F p2 1,F p19 1,F p29 1] (by decide +kernel)
private theorem p1109 : P 1109 := luc 2 [F p2 2,F p277 1] (by decide +kernel)
private theorem p1117 : P 1117 := luc 2 [F p2 2,F p3 2,F p31 1] (by decide +kernel)
private theorem p1123 : P 1123 := luc 2 [F p2 1,F p3 1,F p11 1,F p17 1] (by decide +kernel)
private theorem p1129 : P 1129 := luc 11 [F p2 3,F p3 1,F p47 1] (by decide +kernel)
private theorem p1151 : P 1151 := luc 17 [F p2 1,F p5 2,F p23 1] (by decide +kernel)
private theorem p1153 : P 1153 := luc 5 [F p2 7,F p3 2] (by decide +kernel)
private theorem p1171 : P 1171 := luc 2 [F p2 1,F p3 2,F p5 1,F p13 1] (by decide +kernel)
private theorem p1181 : P 1181 := luc 7 [F p2 2,F p5 1,F p59 1] (by decide +kernel)
private theorem p1187 : P 1187 := luc 2 [F p2 1,F p593 1] (by decide +kernel)
private theorem p1193 : P 1193 := luc 3 [F p2 3,F p149 1] (by decide +kernel)
private theorem p1201 : P 1201 := luc 11 [F p2 4,F p3 1,F p5 2] (by decide +kernel)
private theorem p1213 : P 1213 := luc 2 [F p2 2,F p3 1,F p101 1] (by decide +kernel)
private theorem p1223 : P 1223 := luc 5 [F p2 1,F p13 1,F p47 1] (by decide +kernel)
private theorem p1229 : P 1229 := luc 2 [F p2 2,F p307 1] (by decide +kernel)
private theorem p1231 : P 1231 := luc 3 [F p2 1,F p3 1,F p5 1,F p41 1] (by decide +kernel)
private theorem p1237 : P 1237 := luc 2 [F p2 2,F p3 1,F p103 1] (by decide +kernel)
private theorem p1249 : P 1249 := luc 7 [F p2 5,F p3 1,F p13 1] (by decide +kernel)
private theorem p1259 : P 1259 := luc 2 [F p2 1,F p17 1,F p37 1] (by decide +kernel)
private theorem p1277 : P 1277 := luc 2 [F p2 2,F p11 1,F p29 1] (by decide +kernel)
private theorem p1283 : P 1283 := luc 2 [F p2 1,F p641 1] (by decide +kernel)
private theorem p1289 : P 1289 := luc 6 [F p2 3,F p7 1,F p23 1] (by decide +kernel)
private theorem p1291 : P 1291 := luc 2 [F p2 1,F p3 1,F p5 1,F p43 1] (by decide +kernel)
private theorem p1297 : P 1297 := luc 10 [F p2 4,F p3 4] (by decide +kernel)
private theorem p1301 : P 1301 := luc 2 [F p2 2,F p5 2,F p13 1] (by decide +kernel)
private theorem p1303 : P 1303 := luc 6 [F p2 1,F p3 1,F p7 1,F p31 1] (by decide +kernel)
private theorem p1307 : P 1307 := luc 2 [F p2 1,F p653 1] (by decide +kernel)
private theorem p1319 : P 1319 := luc 13 [F p2 1,F p659 1] (by decide +kernel)
private theorem p1327 : P 1327 := luc 3 [F p2 1,F p3 1,F p13 1,F p17 1] (by decide +kernel)
private theorem p1361 : P 1361 := luc 3 [F p2 4,F p5 1,F p17 1] (by decide +kernel)
private theorem p1367 : P 1367 := luc 5 [F p2 1,F p683 1] (by decide +kernel)
private theorem p1373 : P 1373 := luc 2 [F p2 2,F p7 3] (by decide +kernel)
private theorem p1381 : P 1381 := luc 2 [F p2 2,F p3 1,F p5 1,F p23 1] (by decide +kernel)
private theorem p1399 : P 1399 := luc 13 [F p2 1,F p3 1,F p233 1] (by decide +kernel)
private theorem p1409 : P 1409 := luc 3 [F p2 7,F p11 1] (by decide +kernel)
private theorem p1423 : P 1423 := luc 3 [F p2 1,F p3 2,F p79 1] (by decide +kernel)
private theorem p1427 : P 1427 := luc 2 [F p2 1,F p23 1,F p31 1] (by decide +kernel)
private theorem p1429 : P 1429 := luc 6 [F p2 2,F p3 1,F p7 1,F p17 1] (by decide +kernel)
private theorem p1433 : P 1433 := luc 3 [F p2 3,F p179 1] (by decide +kernel)
private theorem p1439 : P 1439 := luc 7 [F p2 1,F p719 1] (by decide +kernel)
private theorem p1447 : P 1447 := luc 3 [F p2 1,F p3 1,F p241 1] (by decide +kernel)
private theorem p1451 : P 1451 := luc 2 [F p2 1,F p5 2,F p29 1] (by decide +kernel)
private theorem p1453 : P 1453 := luc 2 [F p2 2,F p3 1,F p11 2] (by decide +kernel)
private theorem p1459 : P 1459 := luc 3 [F p2 1,F p3 6] (by decide +kernel)
private theorem p1471 : P 1471 := luc 6 [F p2 1,F p3 1,F p5 1,F p7 2] (by decide +kernel)
private theorem p1481 : P 1481 := luc 3 [F p2 3,F p5 1,F p37 1] (by decide +kernel)
private theorem p1483 : P 1483 := luc 2 [F p2 1,F p3 1,F p13 1,F p19 1] (by decide +kernel)
private theorem p1487 : P 1487 := luc 5 [F p2 1,F p743 1] (by decide +kernel)
private theorem p1489 : P 1489 := luc 14 [F p2 4,F p3 1,F p31 1] (by decide +kernel)
private theorem p1493 : P 1493 := luc 2 [F p2 2,F p373 1] (by decide +kernel)
private theorem p1499 : P 1499 := luc 2 [F p2 1,F p7 1,F p107 1] (by decide +kernel)
private theorem p1511 : P 1511 := luc 11 [F p2 1,F p5 1,F p151 1] (by decide +kernel)
private theorem p1523 : P 1523 := luc 2 [F p2 1,F p761 1] (by decide +kernel)
private theorem p1531 : P 1531 := luc 2 [F p2 1,F p3 2,F p5 1,F p17 1] (by decide +kernel)
private theorem p1543 : P 1543 := luc 5 [F p2 1,F p3 1,F p257 1] (by decide +kernel)
private theorem p1549 : P 1549 := luc 2 [F p2 2,F p3 2,F p43 1] (by decide +kernel)
private theorem p1553 : P 1553 := luc 3 [F p2 4,F p97 1] (by decide +kernel)
private theorem p1559 : P 1559 := luc 19 [F p2 1,F p19 1,F p41 1] (by decide +kernel)
private theorem p1567 : P 1567 := luc 3 [F p2 1,F p3 3,F p29 1] (by decide +kernel)
private theorem p1579 : P 1579 := luc 3 [F p2 1,F p3 1,F p263 1] (by decide +kernel)
private theorem p1583 : P 1583 := luc 5 [F p2 1,F p7 1,F p113 1] (by decide +kernel)
private theorem p1597 : P 1597 := luc 11 [F p2 2,F p3 1,F p7 1,F p19 1] (by decide +kernel)
private theorem p1601 : P 1601 := luc 3 [F p2 6,F p5 2] (by decide +kernel)
private theorem p1607 : P 1607 := luc 5 [F p2 1,F p11 1,F p73 1] (by decide +kernel)
private theorem p1609 : P 1609 := luc 7 [F p2 3,F p3 1,F p67 1] (by decide +kernel)
private theorem p1613 : P 1613 := luc 3 [F p2 2,F p13 1,F p31 1] (by decide +kernel)
private theorem p1619 : P 1619 := luc 2 [F p2 1,F p809 1] (by decide +kernel)
private theorem p1621 : P 1621 := luc 2 [F p2 2,F p3 4,F p5 1] (by decide +kernel)
private theorem p1627 : P 1627 := luc 3 [F p2 1,F p3 1,F p271 1] (by decide +kernel)
private theorem p1637 : P 1637 := luc 2 [F p2 2,F p409 1] (by decide +kernel)
private theorem p1657 : P 1657 := luc 11 [F p2 3,F p3 2,F p23 1] (by decide +kernel)
private theorem p1663 : P 1663 := luc 3 [F p2 1,F p3 1,F p277 1] (by decide +kernel)
private theorem p1667 : P 1667 := luc 2 [F p2 1,F p7 2,F p17 1] (by decide +kernel)
private theorem p1669 : P 1669 := luc 2 [F p2 2,F p3 1,F p139 1] (by decide +kernel)
private theorem p1693 : P 1693 := luc 2 [F p2 2,F p3 2,F p47 1] (by decide +kernel)
private theorem p1699 : P 1699 := luc 3 [F p2 1,F p3 1,F p283 1] (by decide +kernel)
private theorem p1709 : P 1709 := luc 3 [F p2 2,F p7 1,F p61 1] (by decide +kernel)
private theorem p1721 : P 1721 := luc 3 [F p2 3,F p5 1,F p43 1] (by decide +kernel)
private theorem p1723 : P 1723 := luc 3 [F p2 1,F p3 1,F p7 1,F p41 1] (by decide +kernel)
private theorem p1733 : P 1733 := luc 2 [F p2 2,F p433 1] (by decide +kernel)
private theorem p1741 : P 1741 := luc 2 [F p2 2,F p3 1,F p5 1,F p29 1] (by decide +kernel)
private theorem p1747 : P 1747 := luc 2 [F p2 1,F p3 2,F p97 1] (by decide +kernel)
private theorem p1759 : P 1759 := luc 6 [F p2 1,F p3 1,F p293 1] (by decide +kernel)
private theorem p1777 : P 1777 := luc 5 [F p2 4,F p3 1,F p37 1] (by decide +kernel)
private theorem p1783 : P 1783 := luc 10 [F p2 1,F p3 4,F p11 1] (by decide +kernel)
private theorem p1787 : P 1787 := luc 2 [F p2 1,F p19 1,F p47 1] (by decide +kernel)
private theorem p1789 : P 1789 := luc 6 [F p2 2,F p3 1,F p149 1] (by decide +kernel)
private theorem p1801 : P 1801 := luc 11 [F p2 3,F p3 2,F p5 2] (by decide +kernel)
private theorem p1811 : P 1811 := luc 6 [F p2 1,F p5 1,F p181 1] (by decide +kernel)
private theorem p1823 : P 1823 := luc 5 [F p2 1,F p911 1] (by decide +kernel)
private theorem p1861 : P 1861 := luc 2 [F p2 2,F p3 1,F p5 1,F p31 1] (by decide +kernel)
private theorem p1867 : P 1867 := luc 2 [F p2 1,F p3 1,F p311 1] (by decide +kernel)
private theorem p1879 : P 1879 := luc 6 [F p2 1,F p3 1,F p313 1] (by decide +kernel)
private theorem p1889 : P 1889 := luc 3 [F p2 5,F p59 1] (by decide +kernel)
private theorem p1901 : P 1901 := luc 2 [F p2 2,F p5 2,F p19 1] (by decide +kernel)
private theorem p1907 : P 1907 := luc 2 [F p2 1,F p953 1] (by decide +kernel)
private theorem p1913 : P 1913 := luc 3 [F p2 3,F p239 1] (by decide +kernel)
private theorem p1931 : P 1931 := luc 2 [F p2 1,F p5 1,F p193 1] (by decide +kernel)
private theorem p1933 : P 1933 := luc 5 [F p2 2,F p3 1,F p7 1,F p23 1] (by decide +kernel)
private theorem p1949 : P 1949 := luc 2 [F p2 2,F p487 1] (by decide +kernel)
private theorem p1951 : P 1951 := luc 3 [F p2 1,F p3 1,F p5 2,F p13 1] (by decide +kernel)
private theorem p1973 : P 1973 := luc 2 [F p2 2,F p17 1,F p29 1] (by decide +kernel)
private theorem p1979 : P 1979 := luc 2 [F p2 1,F p23 1,F p43 1] (by decide +kernel)
private theorem p1987 : P 1987 := luc 2 [F p2 1,F p3 1,F p331 1] (by decide +kernel)
private theorem p1993 : P 1993 := luc 5 [F p2 3,F p3 1,F p83 1] (by decide +kernel)
private theorem p1997 : P 1997 := luc 2 [F p2 2,F p499 1] (by decide +kernel)
private theorem p2003 : P 2003 := luc 5 [F p2 1,F p7 1,F p11 1,F p13 1] (by decide +kernel)
private theorem p2011 : P 2011 := luc 3 [F p2 1,F p3 1,F p5 1,F p67 1] (by decide +kernel)
private theorem p2017 : P 2017 := luc 5 [F p2 5,F p3 2,F p7 1] (by decide +kernel)
private theorem p2029 : P 2029 := luc 2 [F p2 2,F p3 1,F p13 2] (by decide +kernel)
private theorem p2039 : P 2039 := luc 7 [F p2 1,F p1019 1] (by decide +kernel)
private theorem p2053 : P 2053 := luc 2 [F p2 2,F p3 3,F p19 1] (by decide +kernel)
private theorem p2063 : P 2063 := luc 5 [F p2 1,F p1031 1] (by decide +kernel)
private theorem p2069 : P 2069 := luc 2 [F p2 2,F p11 1,F p47 1] (by decide +kernel)
private theorem p2083 : P 2083 := luc 2 [F p2 1,F p3 1,F p347 1] (by decide +kernel)
private theorem p2087 : P 2087 := luc 5 [F p2 1,F p7 1,F p149 1] (by decide +kernel)
private theorem p2099 : P 2099 := luc 2 [F p2 1,F p1049 1] (by decide +kernel)
private theorem p2111 : P 2111 := luc 7 [F p2 1,F p5 1,F p211 1] (by decide +kernel)
private theorem p2113 : P 2113 := luc 5 [F p2 6,F p3 1,F p11 1] (by decide +kernel)
private theorem p2129 : P 2129 := luc 3 [F p2 4,F p7 1,F p19 1] (by decide +kernel)
private theorem p2131 : P 2131 := luc 2 [F p2 1,F p3 1,F p5 1,F p71 1] (by decide +kernel)
private theorem p2141 : P 2141 := luc 2 [F p2 2,F p5 1,F p107 1] (by decide +kernel)
private theorem p2143 : P 2143 := luc 3 [F p2 1,F p3 2,F p7 1,F p17 1] (by decide +kernel)
private theorem p2153 : P 2153 := luc 3 [F p2 3,F p269 1] (by decide +kernel)
private theorem p2161 : P 2161 := luc 23 [F p2 4,F p3 3,F p5 1] (by decide +kernel)
private theorem p2179 : P 2179 := luc 7 [F p2 1,F p3 2,F p11 2] (by decide +kernel)
private theorem p2203 : P 2203 := luc 5 [F p2 1,F p3 1,F p367 1] (by decide +kernel)
private theorem p2207 : P 2207 := luc 5 [F p2 1,F p1103 1] (by decide +kernel)
private theorem p2221 : P 2221 := luc 2 [F p2 2,F p3 1,F p5 1,F p37 1] (by decide +kernel)
private theorem p2239 : P 2239 := luc 3 [F p2 1,F p3 1,F p373 1] (by decide +kernel)
private theorem p2243 : P 2243 := luc 2 [F p2 1,F p19 1,F p59 1] (by decide +kernel)
private theorem p2251 : P 2251 := luc 7 [F p2 1,F p3 2,F p5 3] (by decide +kernel)
private theorem p2267 : P 2267 := luc 2 [F p2 1,F p11 1,F p103 1] (by decide +kernel)
private theorem p2269 : P 2269 := luc 2 [F p2 2,F p3 4,F p7 1] (by decide +kernel)
private theorem p2273 : P 2273 := luc 3 [F p2 5,F p71 1] (by decide +kernel)
private theorem p2281 : P 2281 := luc 7 [F p2 3,F p3 1,F p5 1,F p19 1] (by decide +kernel)
private theorem p2287 : P 2287 := luc 19 [F p2 1,F p3 2,F p127 1] (by decide +kernel)
private theorem p2293 : P 2293 := luc 2 [F p2 2,F p3 1,F p191 1] (by decide +kernel)
private theorem p2297 : P 2297 := luc 5 [F p2 3,F p7 1,F p41 1] (by decide +kernel)
private theorem p2309 : P 2309 := luc 2 [F p2 2,F p577 1] (by decide +kernel)
private theorem p2311 : P 2311 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p11 1] (by decide +kernel)
private theorem p2333 : P 2333 := luc 2 [F p2 2,F p11 1,F p53 1] (by decide +kernel)
private theorem p2339 : P 2339 := luc 2 [F p2 1,F p7 1,F p167 1] (by decide +kernel)
private theorem p2341 : P 2341 := luc 7 [F p2 2,F p3 2,F p5 1,F p13 1] (by decide +kernel)
private theorem p2347 : P 2347 := luc 3 [F p2 1,F p3 1,F p17 1,F p23 1] (by decide +kernel)
private theorem p2351 : P 2351 := luc 13 [F p2 1,F p5 2,F p47 1] (by decide +kernel)
private theorem p2357 : P 2357 := luc 2 [F p2 2,F p19 1,F p31 1] (by decide +kernel)
private theorem p2371 : P 2371 := luc 2 [F p2 1,F p3 1,F p5 1,F p79 1] (by decide +kernel)
private theorem p2393 : P 2393 := luc 3 [F p2 3,F p13 1,F p23 1] (by decide +kernel)
private theorem p2399 : P 2399 := luc 11 [F p2 1,F p11 1,F p109 1] (by decide +kernel)
private theorem p2423 : P 2423 := luc 5 [F p2 1,F p7 1,F p173 1] (by decide +kernel)
private theorem p2441 : P 2441 := luc 6 [F p2 3,F p5 1,F p61 1] (by decide +kernel)
private theorem p2447 : P 2447 := luc 5 [F p2 1,F p1223 1] (by decide +kernel)
private theorem p2459 : P 2459 := luc 2 [F p2 1,F p1229 1] (by decide +kernel)
private theorem p2467 : P 2467 := luc 2 [F p2 1,F p3 2,F p137 1] (by decide +kernel)
private theorem p2477 : P 2477 := luc 2 [F p2 2,F p619 1] (by decide +kernel)
private theorem p2503 : P 2503 := luc 3 [F p2 1,F p3 2,F p139 1] (by decide +kernel)
private theorem p2521 : P 2521 := luc 17 [F p2 3,F p3 2,F p5 1,F p7 1] (by decide +kernel)
private theorem p2531 : P 2531 := luc 2 [F p2 1,F p5 1,F p11 1,F p23 1] (by decide +kernel)
private theorem p2539 : P 2539 := luc 2 [F p2 1,F p3 3,F p47 1] (by decide +kernel)
private theorem p2543 : P 2543 := luc 5 [F p2 1,F p31 1,F p41 1] (by decide +kernel)
private theorem p2549 : P 2549 := luc 2 [F p2 2,F p7 2,F p13 1] (by decide +kernel)
private theorem p2557 : P 2557 := luc 2 [F p2 2,F p3 2,F p71 1] (by decide +kernel)
private theorem p2579 : P 2579 := luc 2 [F p2 1,F p1289 1] (by decide +kernel)
private theorem p2591 : P 2591 := luc 7 [F p2 1,F p5 1,F p7 1,F p37 1] (by decide +kernel)
private theorem p2593 : P 2593 := luc 7 [F p2 5,F p3 4] (by decide +kernel)
private theorem p2609 : P 2609 := luc 3 [F p2 4,F p163 1] (by decide +kernel)
private theorem p2617 : P 2617 := luc 5 [F p2 3,F p3 1,F p109 1] (by decide +kernel)
private theorem p2621 : P 2621 := luc 2 [F p2 2,F p5 1,F p131 1] (by decide +kernel)
private theorem p2633 : P 2633 := luc 3 [F p2 3,F p7 1,F p47 1] (by decide +kernel)
private theorem p2647 : P 2647 := luc 3 [F p2 1,F p3 3,F p7 2] (by decide +kernel)
private theorem p2657 : P 2657 := luc 3 [F p2 5,F p83 1] (by decide +kernel)
private theorem p2659 : P 2659 := luc 2 [F p2 1,F p3 1,F p443 1] (by decide +kernel)
private theorem p2677 : P 2677 := luc 2 [F p2 2,F p3 1,F p223 1] (by decide +kernel)
private theorem p2683 : P 2683 := luc 2 [F p2 1,F p3 2,F p149 1] (by decide +kernel)
private theorem p2689 : P 2689 := luc 19 [F p2 7,F p3 1,F p7 1] (by decide +kernel)
private theorem p2693 : P 2693 := luc 2 [F p2 2,F p673 1] (by decide +kernel)
private theorem p2711 : P 2711 := luc 7 [F p2 1,F p5 1,F p271 1] (by decide +kernel)
private theorem p2713 : P 2713 := luc 5 [F p2 3,F p3 1,F p113 1] (by decide +kernel)
private theorem p2719 : P 2719 := luc 3 [F p2 1,F p3 2,F p151 1] (by decide +kernel)
private theorem p2729 : P 2729 := luc 3 [F p2 3,F p11 1,F p31 1] (by decide +kernel)
private theorem p2731 : P 2731 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p2753 : P 2753 := luc 3 [F p2 6,F p43 1] (by decide +kernel)
private theorem p2767 : P 2767 := luc 3 [F p2 1,F p3 1,F p461 1] (by decide +kernel)
private theorem p2777 : P 2777 := luc 3 [F p2 3,F p347 1] (by decide +kernel)
private theorem p2801 : P 2801 := luc 3 [F p2 4,F p5 2,F p7 1] (by decide +kernel)
private theorem p2803 : P 2803 := luc 2 [F p2 1,F p3 1,F p467 1] (by decide +kernel)
private theorem p2819 : P 2819 := luc 2 [F p2 1,F p1409 1] (by decide +kernel)
private theorem p2833 : P 2833 := luc 5 [F p2 4,F p3 1,F p59 1] (by decide +kernel)
private theorem p2851 : P 2851 := luc 2 [F p2 1,F p3 1,F p5 2,F p19 1] (by decide +kernel)
private theorem p2879 : P 2879 := luc 7 [F p2 1,F p1439 1] (by decide +kernel)
private theorem p2887 : P 2887 := luc 5 [F p2 1,F p3 1,F p13 1,F p37 1] (by decide +kernel)
private theorem p2897 : P 2897 := luc 3 [F p2 4,F p181 1] (by decide +kernel)
private theorem p2903 : P 2903 := luc 5 [F p2 1,F p1451 1] (by decide +kernel)
private theorem p2909 : P 2909 := luc 2 [F p2 2,F p727 1] (by decide +kernel)
private theorem p2917 : P 2917 := luc 5 [F p2 2,F p3 6] (by decide +kernel)
private theorem p2953 : P 2953 := luc 13 [F p2 3,F p3 2,F p41 1] (by decide +kernel)
private theorem p2957 : P 2957 := luc 2 [F p2 2,F p739 1] (by decide +kernel)
private theorem p2963 : P 2963 := luc 2 [F p2 1,F p1481 1] (by decide +kernel)
private theorem p2969 : P 2969 := luc 3 [F p2 3,F p7 1,F p53 1] (by decide +kernel)
private theorem p2971 : P 2971 := luc 10 [F p2 1,F p3 3,F p5 1,F p11 1] (by decide +kernel)
private theorem p3001 : P 3001 := luc 14 [F p2 3,F p3 1,F p5 3] (by decide +kernel)
private theorem p3023 : P 3023 := luc 5 [F p2 1,F p1511 1] (by decide +kernel)
private theorem p3037 : P 3037 := luc 2 [F p2 2,F p3 1,F p11 1,F p23 1] (by decide +kernel)
private theorem p3041 : P 3041 := luc 3 [F p2 5,F p5 1,F p19 1] (by decide +kernel)
private theorem p3049 : P 3049 := luc 11 [F p2 3,F p3 1,F p127 1] (by decide +kernel)
private theorem p3061 : P 3061 := luc 6 [F p2 2,F p3 2,F p5 1,F p17 1] (by decide +kernel)
private theorem p3067 : P 3067 := luc 2 [F p2 1,F p3 1,F p7 1,F p73 1] (by decide +kernel)
private theorem p3079 : P 3079 := luc 6 [F p2 1,F p3 4,F p19 1] (by decide +kernel)
private theorem p3089 : P 3089 := luc 3 [F p2 4,F p193 1] (by decide +kernel)
private theorem p3109 : P 3109 := luc 6 [F p2 2,F p3 1,F p7 1,F p37 1] (by decide +kernel)
private theorem p3121 : P 3121 := luc 7 [F p2 4,F p3 1,F p5 1,F p13 1] (by decide +kernel)
private theorem p3137 : P 3137 := luc 3 [F p2 6,F p7 2] (by decide +kernel)
private theorem p3169 : P 3169 := luc 7 [F p2 5,F p3 2,F p11 1] (by decide +kernel)
private theorem p3181 : P 3181 := luc 7 [F p2 2,F p3 1,F p5 1,F p53 1] (by decide +kernel)
private theorem p3203 : P 3203 := luc 2 [F p2 1,F p1601 1] (by decide +kernel)
private theorem p3209 : P 3209 := luc 3 [F p2 3,F p401 1] (by decide +kernel)
private theorem p3217 : P 3217 := luc 5 [F p2 4,F p3 1,F p67 1] (by decide +kernel)
private theorem p3251 : P 3251 := luc 6 [F p2 1,F p5 3,F p13 1] (by decide +kernel)
private theorem p3253 : P 3253 := luc 2 [F p2 2,F p3 1,F p271 1] (by decide +kernel)
private theorem p3257 : P 3257 := luc 3 [F p2 3,F p11 1,F p37 1] (by decide +kernel)
private theorem p3259 : P 3259 := luc 3 [F p2 1,F p3 2,F p181 1] (by decide +kernel)
private theorem p3271 : P 3271 := luc 3 [F p2 1,F p3 1,F p5 1,F p109 1] (by decide +kernel)
private theorem p3299 : P 3299 := luc 2 [F p2 1,F p17 1,F p97 1] (by decide +kernel)
private theorem p3301 : P 3301 := luc 6 [F p2 2,F p3 1,F p5 2,F p11 1] (by decide +kernel)
private theorem p3313 : P 3313 := luc 10 [F p2 4,F p3 2,F p23 1] (by decide +kernel)
private theorem p3319 : P 3319 := luc 6 [F p2 1,F p3 1,F p7 1,F p79 1] (by decide +kernel)
private theorem p3323 : P 3323 := luc 2 [F p2 1,F p11 1,F p151 1] (by decide +kernel)
private theorem p3329 : P 3329 := luc 3 [F p2 8,F p13 1] (by decide +kernel)
private theorem p3343 : P 3343 := luc 5 [F p2 1,F p3 1,F p557 1] (by decide +kernel)
private theorem p3347 : P 3347 := luc 2 [F p2 1,F p7 1,F p239 1] (by decide +kernel)
private theorem p3361 : P 3361 := luc 22 [F p2 5,F p3 1,F p5 1,F p7 1] (by decide +kernel)
private theorem p3371 : P 3371 := luc 2 [F p2 1,F p5 1,F p337 1] (by decide +kernel)
private theorem p3373 : P 3373 := luc 5 [F p2 2,F p3 1,F p281 1] (by decide +kernel)
private theorem p3389 : P 3389 := luc 3 [F p2 2,F p7 1,F p11 2] (by decide +kernel)
private theorem p3413 : P 3413 := luc 2 [F p2 2,F p853 1] (by decide +kernel)
private theorem p3433 : P 3433 := luc 5 [F p2 3,F p3 1,F p11 1,F p13 1] (by decide +kernel)
private theorem p3449 : P 3449 := luc 3 [F p2 3,F p431 1] (by decide +kernel)
private theorem p3457 : P 3457 := luc 7 [F p2 7,F p3 3] (by decide +kernel)
private theorem p3461 : P 3461 := luc 2 [F p2 2,F p5 1,F p173 1] (by decide +kernel)
private theorem p3463 : P 3463 := luc 3 [F p2 1,F p3 1,F p577 1] (by decide +kernel)
private theorem p3467 : P 3467 := luc 2 [F p2 1,F p1733 1] (by decide +kernel)
private theorem p3469 : P 3469 := luc 2 [F p2 2,F p3 1,F p17 2] (by decide +kernel)
private theorem p3491 : P 3491 := luc 2 [F p2 1,F p5 1,F p349 1] (by decide +kernel)
private theorem p3499 : P 3499 := luc 2 [F p2 1,F p3 1,F p11 1,F p53 1] (by decide +kernel)
private theorem p3529 : P 3529 := luc 17 [F p2 3,F p3 2,F p7 2] (by decide +kernel)
private theorem p3541 : P 3541 := luc 7 [F p2 2,F p3 1,F p5 1,F p59 1] (by decide +kernel)
private theorem p3581 : P 3581 := luc 2 [F p2 2,F p5 1,F p179 1] (by decide +kernel)
private theorem p3583 : P 3583 := luc 3 [F p2 1,F p3 2,F p199 1] (by decide +kernel)
private theorem p3607 : P 3607 := luc 5 [F p2 1,F p3 1,F p601 1] (by decide +kernel)
private theorem p3631 : P 3631 := luc 15 [F p2 1,F p3 1,F p5 1,F p11 2] (by decide +kernel)
private theorem p3637 : P 3637 := luc 2 [F p2 2,F p3 2,F p101 1] (by decide +kernel)
private theorem p3659 : P 3659 := luc 2 [F p2 1,F p31 1,F p59 1] (by decide +kernel)
private theorem p3671 : P 3671 := luc 13 [F p2 1,F p5 1,F p367 1] (by decide +kernel)
private theorem p3677 : P 3677 := luc 2 [F p2 2,F p919 1] (by decide +kernel)
private theorem p3691 : P 3691 := luc 2 [F p2 1,F p3 2,F p5 1,F p41 1] (by decide +kernel)
private theorem p3697 : P 3697 := luc 5 [F p2 4,F p3 1,F p7 1,F p11 1] (by decide +kernel)
private theorem p3701 : P 3701 := luc 2 [F p2 2,F p5 2,F p37 1] (by decide +kernel)
private theorem p3719 : P 3719 := luc 7 [F p2 1,F p11 1,F p13 2] (by decide +kernel)
private theorem p3739 : P 3739 := luc 7 [F p2 1,F p3 1,F p7 1,F p89 1] (by decide +kernel)
private theorem p3761 : P 3761 := luc 3 [F p2 4,F p5 1,F p47 1] (by decide +kernel)
private theorem p3767 : P 3767 := luc 5 [F p2 1,F p7 1,F p269 1] (by decide +kernel)
private theorem p3779 : P 3779 := luc 2 [F p2 1,F p1889 1] (by decide +kernel)
private theorem p3793 : P 3793 := luc 5 [F p2 4,F p3 1,F p79 1] (by decide +kernel)
private theorem p3797 : P 3797 := luc 2 [F p2 2,F p13 1,F p73 1] (by decide +kernel)
private theorem p3821 : P 3821 := luc 3 [F p2 2,F p5 1,F p191 1] (by decide +kernel)
private theorem p3853 : P 3853 := luc 2 [F p2 2,F p3 2,F p107 1] (by decide +kernel)
private theorem p3863 : P 3863 := luc 5 [F p2 1,F p1931 1] (by decide +kernel)
private theorem p3877 : P 3877 := luc 2 [F p2 2,F p3 1,F p17 1,F p19 1] (by decide +kernel)
private theorem p3881 : P 3881 := luc 13 [F p2 3,F p5 1,F p97 1] (by decide +kernel)
private theorem p3943 : P 3943 := luc 3 [F p2 1,F p3 3,F p73 1] (by decide +kernel)
private theorem p3947 : P 3947 := luc 2 [F p2 1,F p1973 1] (by decide +kernel)
private theorem p3967 : P 3967 := luc 6 [F p2 1,F p3 1,F p661 1] (by decide +kernel)
private theorem p3989 : P 3989 := luc 2 [F p2 2,F p997 1] (by decide +kernel)
private theorem p4001 : P 4001 := luc 3 [F p2 5,F p5 3] (by decide +kernel)
private theorem p4007 : P 4007 := luc 5 [F p2 1,F p2003 1] (by decide +kernel)
private theorem p4013 : P 4013 := luc 2 [F p2 2,F p17 1,F p59 1] (by decide +kernel)
private theorem p4021 : P 4021 := luc 2 [F p2 2,F p3 1,F p5 1,F p67 1] (by decide +kernel)
private theorem p4051 : P 4051 := luc 10 [F p2 1,F p3 4,F p5 2] (by decide +kernel)
private theorem p4057 : P 4057 := luc 5 [F p2 3,F p3 1,F p13 2] (by decide +kernel)
private theorem p4073 : P 4073 := luc 3 [F p2 3,F p509 1] (by decide +kernel)
private theorem p4093 : P 4093 := luc 2 [F p2 2,F p3 1,F p11 1,F p31 1] (by decide +kernel)
private theorem p4099 : P 4099 := luc 2 [F p2 1,F p3 1,F p683 1] (by decide +kernel)
private theorem p4133 : P 4133 := luc 2 [F p2 2,F p1033 1] (by decide +kernel)
private theorem p4157 : P 4157 := luc 2 [F p2 2,F p1039 1] (by decide +kernel)
private theorem p4159 : P 4159 := luc 3 [F p2 1,F p3 3,F p7 1,F p11 1] (by decide +kernel)
private theorem p4201 : P 4201 := luc 11 [F p2 3,F p3 1,F p5 2,F p7 1] (by decide +kernel)
private theorem p4219 : P 4219 := luc 2 [F p2 1,F p3 1,F p19 1,F p37 1] (by decide +kernel)
private theorem p4229 : P 4229 := luc 2 [F p2 2,F p7 1,F p151 1] (by decide +kernel)
private theorem p4241 : P 4241 := luc 3 [F p2 4,F p5 1,F p53 1] (by decide +kernel)
private theorem p4253 : P 4253 := luc 2 [F p2 2,F p1063 1] (by decide +kernel)
private theorem p4259 : P 4259 := luc 2 [F p2 1,F p2129 1] (by decide +kernel)
private theorem p4289 : P 4289 := luc 3 [F p2 6,F p67 1] (by decide +kernel)
private theorem p4297 : P 4297 := luc 5 [F p2 3,F p3 1,F p179 1] (by decide +kernel)
private theorem p4327 : P 4327 := luc 3 [F p2 1,F p3 1,F p7 1,F p103 1] (by decide +kernel)
private theorem p4337 : P 4337 := luc 3 [F p2 4,F p271 1] (by decide +kernel)
private theorem p4363 : P 4363 := luc 2 [F p2 1,F p3 1,F p727 1] (by decide +kernel)
private theorem p4409 : P 4409 := luc 3 [F p2 3,F p19 1,F p29 1] (by decide +kernel)
private theorem p4423 : P 4423 := luc 3 [F p2 1,F p3 1,F p11 1,F p67 1] (by decide +kernel)
private theorem p4441 : P 4441 := luc 21 [F p2 3,F p3 1,F p5 1,F p37 1] (by decide +kernel)
private theorem p4451 : P 4451 := luc 2 [F p2 1,F p5 2,F p89 1] (by decide +kernel)
private theorem p4457 : P 4457 := luc 3 [F p2 3,F p557 1] (by decide +kernel)
private theorem p4463 : P 4463 := luc 5 [F p2 1,F p23 1,F p97 1] (by decide +kernel)
private theorem p4481 : P 4481 := luc 3 [F p2 7,F p5 1,F p7 1] (by decide +kernel)
private theorem p4493 : P 4493 := luc 2 [F p2 2,F p1123 1] (by decide +kernel)
private theorem p4513 : P 4513 := luc 7 [F p2 5,F p3 1,F p47 1] (by decide +kernel)
private theorem p4547 : P 4547 := luc 2 [F p2 1,F p2273 1] (by decide +kernel)
private theorem p4549 : P 4549 := luc 6 [F p2 2,F p3 1,F p379 1] (by decide +kernel)
private theorem p4561 : P 4561 := luc 11 [F p2 4,F p3 1,F p5 1,F p19 1] (by decide +kernel)
private theorem p4567 : P 4567 := luc 3 [F p2 1,F p3 1,F p761 1] (by decide +kernel)
private theorem p4591 : P 4591 := luc 11 [F p2 1,F p3 3,F p5 1,F p17 1] (by decide +kernel)
private theorem p4597 : P 4597 := luc 5 [F p2 2,F p3 1,F p383 1] (by decide +kernel)
private theorem p4603 : P 4603 := luc 2 [F p2 1,F p3 1,F p13 1,F p59 1] (by decide +kernel)
private theorem p4637 : P 4637 := luc 2 [F p2 2,F p19 1,F p61 1] (by decide +kernel)
private theorem p4643 : P 4643 := luc 5 [F p2 1,F p11 1,F p211 1] (by decide +kernel)
private theorem p4649 : P 4649 := luc 3 [F p2 3,F p7 1,F p83 1] (by decide +kernel)
private theorem p4663 : P 4663 := luc 3 [F p2 1,F p3 2,F p7 1,F p37 1] (by decide +kernel)
private theorem p4679 : P 4679 := luc 11 [F p2 1,F p2339 1] (by decide +kernel)
private theorem p4703 : P 4703 := luc 5 [F p2 1,F p2351 1] (by decide +kernel)
private theorem p4723 : P 4723 := luc 2 [F p2 1,F p3 1,F p787 1] (by decide +kernel)
private theorem p4733 : P 4733 := luc 5 [F p2 2,F p7 1,F p13 2] (by decide +kernel)
private theorem p4751 : P 4751 := luc 19 [F p2 1,F p5 3,F p19 1] (by decide +kernel)
private theorem p4787 : P 4787 := luc 2 [F p2 1,F p2393 1] (by decide +kernel)
private theorem p4789 : P 4789 := luc 2 [F p2 2,F p3 2,F p7 1,F p19 1] (by decide +kernel)
private theorem p4793 : P 4793 := luc 3 [F p2 3,F p599 1] (by decide +kernel)
private theorem p4801 : P 4801 := luc 7 [F p2 6,F p3 1,F p5 2] (by decide +kernel)
private theorem p4817 : P 4817 := luc 3 [F p2 4,F p7 1,F p43 1] (by decide +kernel)
private theorem p4831 : P 4831 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p23 1] (by decide +kernel)
private theorem p4871 : P 4871 := luc 11 [F p2 1,F p5 1,F p487 1] (by decide +kernel)
private theorem p4903 : P 4903 := luc 3 [F p2 1,F p3 1,F p19 1,F p43 1] (by decide +kernel)
private theorem p4909 : P 4909 := luc 6 [F p2 2,F p3 1,F p409 1] (by decide +kernel)
private theorem p4919 : P 4919 := luc 13 [F p2 1,F p2459 1] (by decide +kernel)
private theorem p4931 : P 4931 := luc 6 [F p2 1,F p5 1,F p17 1,F p29 1] (by decide +kernel)
private theorem p4933 : P 4933 := luc 2 [F p2 2,F p3 2,F p137 1] (by decide +kernel)
private theorem p4943 : P 4943 := luc 7 [F p2 1,F p7 1,F p353 1] (by decide +kernel)
private theorem p4951 : P 4951 := luc 6 [F p2 1,F p3 2,F p5 2,F p11 1] (by decide +kernel)
private theorem p4967 : P 4967 := luc 5 [F p2 1,F p13 1,F p191 1] (by decide +kernel)
private theorem p4969 : P 4969 := luc 11 [F p2 3,F p3 3,F p23 1] (by decide +kernel)
private theorem p4973 : P 4973 := luc 2 [F p2 2,F p11 1,F p113 1] (by decide +kernel)
private theorem p4987 : P 4987 := luc 2 [F p2 1,F p3 2,F p277 1] (by decide +kernel)
private theorem p5003 : P 5003 := luc 2 [F p2 1,F p41 1,F p61 1] (by decide +kernel)
private theorem p5011 : P 5011 := luc 2 [F p2 1,F p3 1,F p5 1,F p167 1] (by decide +kernel)
private theorem p5021 : P 5021 := luc 3 [F p2 2,F p5 1,F p251 1] (by decide +kernel)
private theorem p5023 : P 5023 := luc 3 [F p2 1,F p3 4,F p31 1] (by decide +kernel)
private theorem p5039 : P 5039 := luc 11 [F p2 1,F p11 1,F p229 1] (by decide +kernel)
private theorem p5051 : P 5051 := luc 2 [F p2 1,F p5 2,F p101 1] (by decide +kernel)
private theorem p5059 : P 5059 := luc 2 [F p2 1,F p3 2,F p281 1] (by decide +kernel)
private theorem p5077 : P 5077 := luc 2 [F p2 2,F p3 3,F p47 1] (by decide +kernel)
private theorem p5081 : P 5081 := luc 3 [F p2 3,F p5 1,F p127 1] (by decide +kernel)
private theorem p5087 : P 5087 := luc 5 [F p2 1,F p2543 1] (by decide +kernel)
private theorem p5099 : P 5099 := luc 2 [F p2 1,F p2549 1] (by decide +kernel)
private theorem p5107 : P 5107 := luc 2 [F p2 1,F p3 1,F p23 1,F p37 1] (by decide +kernel)
private theorem p5147 : P 5147 := luc 2 [F p2 1,F p31 1,F p83 1] (by decide +kernel)
private theorem p5153 : P 5153 := luc 5 [F p2 5,F p7 1,F p23 1] (by decide +kernel)
private theorem p5167 : P 5167 := luc 6 [F p2 1,F p3 2,F p7 1,F p41 1] (by decide +kernel)
private theorem p5171 : P 5171 := luc 2 [F p2 1,F p5 1,F p11 1,F p47 1] (by decide +kernel)
private theorem p5179 : P 5179 := luc 2 [F p2 1,F p3 1,F p863 1] (by decide +kernel)
private theorem p5189 : P 5189 := luc 2 [F p2 2,F p1297 1] (by decide +kernel)
private theorem p5197 : P 5197 := luc 7 [F p2 2,F p3 1,F p433 1] (by decide +kernel)
private theorem p5227 : P 5227 := luc 2 [F p2 1,F p3 1,F p13 1,F p67 1] (by decide +kernel)
private theorem p5233 : P 5233 := luc 10 [F p2 4,F p3 1,F p109 1] (by decide +kernel)
private theorem p5237 : P 5237 := luc 3 [F p2 2,F p7 1,F p11 1,F p17 1] (by decide +kernel)
private theorem p5261 : P 5261 := luc 2 [F p2 2,F p5 1,F p263 1] (by decide +kernel)
private theorem p5281 : P 5281 := luc 7 [F p2 5,F p3 1,F p5 1,F p11 1] (by decide +kernel)
private theorem p5309 : P 5309 := luc 2 [F p2 2,F p1327 1] (by decide +kernel)
private theorem p5333 : P 5333 := luc 2 [F p2 2,F p31 1,F p43 1] (by decide +kernel)
private theorem p5351 : P 5351 := luc 11 [F p2 1,F p5 2,F p107 1] (by decide +kernel)
private theorem p5387 : P 5387 := luc 2 [F p2 1,F p2693 1] (by decide +kernel)
private theorem p5393 : P 5393 := luc 3 [F p2 4,F p337 1] (by decide +kernel)
private theorem p5413 : P 5413 := luc 5 [F p2 2,F p3 1,F p11 1,F p41 1] (by decide +kernel)
private theorem p5431 : P 5431 := luc 3 [F p2 1,F p3 1,F p5 1,F p181 1] (by decide +kernel)
private theorem p5441 : P 5441 := luc 3 [F p2 6,F p5 1,F p17 1] (by decide +kernel)
private theorem p5449 : P 5449 := luc 7 [F p2 3,F p3 1,F p227 1] (by decide +kernel)
private theorem p5507 : P 5507 := luc 2 [F p2 1,F p2753 1] (by decide +kernel)
private theorem p5519 : P 5519 := luc 13 [F p2 1,F p31 1,F p89 1] (by decide +kernel)
private theorem p5521 : P 5521 := luc 11 [F p2 4,F p3 1,F p5 1,F p23 1] (by decide +kernel)
private theorem p5563 : P 5563 := luc 2 [F p2 1,F p3 3,F p103 1] (by decide +kernel)
private theorem p5573 : P 5573 := luc 2 [F p2 2,F p7 1,F p199 1] (by decide +kernel)
private theorem p5639 : P 5639 := luc 7 [F p2 1,F p2819 1] (by decide +kernel)
private theorem p5651 : P 5651 := luc 2 [F p2 1,F p5 2,F p113 1] (by decide +kernel)
private theorem p5657 : P 5657 := luc 3 [F p2 3,F p7 1,F p101 1] (by decide +kernel)
private theorem p5659 : P 5659 := luc 2 [F p2 1,F p3 1,F p23 1,F p41 1] (by decide +kernel)
private theorem p5689 : P 5689 := luc 11 [F p2 3,F p3 2,F p79 1] (by decide +kernel)
private theorem p5693 : P 5693 := luc 2 [F p2 2,F p1423 1] (by decide +kernel)
private theorem p5701 : P 5701 := luc 2 [F p2 2,F p3 1,F p5 2,F p19 1] (by decide +kernel)
private theorem p5711 : P 5711 := luc 19 [F p2 1,F p5 1,F p571 1] (by decide +kernel)
private theorem p5717 : P 5717 := luc 2 [F p2 2,F p1429 1] (by decide +kernel)
private theorem p5741 : P 5741 := luc 2 [F p2 2,F p5 1,F p7 1,F p41 1] (by decide +kernel)
private theorem p5743 : P 5743 := luc 10 [F p2 1,F p3 2,F p11 1,F p29 1] (by decide +kernel)
private theorem p5783 : P 5783 := luc 7 [F p2 1,F p7 2,F p59 1] (by decide +kernel)
private theorem p5801 : P 5801 := luc 3 [F p2 3,F p5 2,F p29 1] (by decide +kernel)
private theorem p5813 : P 5813 := luc 2 [F p2 2,F p1453 1] (by decide +kernel)
private theorem p5821 : P 5821 := luc 6 [F p2 2,F p3 1,F p5 1,F p97 1] (by decide +kernel)
private theorem p5827 : P 5827 := luc 2 [F p2 1,F p3 1,F p971 1] (by decide +kernel)
private theorem p5839 : P 5839 := luc 6 [F p2 1,F p3 1,F p7 1,F p139 1] (by decide +kernel)
private theorem p5869 : P 5869 := luc 2 [F p2 2,F p3 2,F p163 1] (by decide +kernel)
private theorem p5881 : P 5881 := luc 31 [F p2 3,F p3 1,F p5 1,F p7 2] (by decide +kernel)
private theorem p5923 : P 5923 := luc 2 [F p2 1,F p3 2,F p7 1,F p47 1] (by decide +kernel)
private theorem p5927 : P 5927 := luc 5 [F p2 1,F p2963 1] (by decide +kernel)
private theorem p5953 : P 5953 := luc 7 [F p2 6,F p3 1,F p31 1] (by decide +kernel)
private theorem p6007 : P 6007 := luc 3 [F p2 1,F p3 1,F p7 1,F p11 1,F p13 1] (by decide +kernel)
private theorem p6047 : P 6047 := luc 5 [F p2 1,F p3023 1] (by decide +kernel)
private theorem p6053 : P 6053 := luc 2 [F p2 2,F p17 1,F p89 1] (by decide +kernel)
private theorem p6089 : P 6089 := luc 3 [F p2 3,F p761 1] (by decide +kernel)
private theorem p6091 : P 6091 := luc 7 [F p2 1,F p3 1,F p5 1,F p7 1,F p29 1] (by decide +kernel)
private theorem p6113 : P 6113 := luc 3 [F p2 5,F p191 1] (by decide +kernel)
private theorem p6121 : P 6121 := luc 7 [F p2 3,F p3 2,F p5 1,F p17 1] (by decide +kernel)
private theorem p6133 : P 6133 := luc 5 [F p2 2,F p3 1,F p7 1,F p73 1] (by decide +kernel)
private theorem p6173 : P 6173 := luc 2 [F p2 2,F p1543 1] (by decide +kernel)
private theorem p6199 : P 6199 := luc 3 [F p2 1,F p3 1,F p1033 1] (by decide +kernel)
private theorem p6229 : P 6229 := luc 2 [F p2 2,F p3 2,F p173 1] (by decide +kernel)
private theorem p6247 : P 6247 := luc 5 [F p2 1,F p3 2,F p347 1] (by decide +kernel)
private theorem p6263 : P 6263 := luc 5 [F p2 1,F p31 1,F p101 1] (by decide +kernel)
private theorem p6269 : P 6269 := luc 2 [F p2 2,F p1567 1] (by decide +kernel)
private theorem p6277 : P 6277 := luc 2 [F p2 2,F p3 1,F p523 1] (by decide +kernel)
private theorem p6301 : P 6301 := luc 10 [F p2 2,F p3 2,F p5 2,F p7 1] (by decide +kernel)
private theorem p6311 : P 6311 := luc 7 [F p2 1,F p5 1,F p631 1] (by decide +kernel)
private theorem p6323 : P 6323 := luc 2 [F p2 1,F p29 1,F p109 1] (by decide +kernel)
private theorem p6329 : P 6329 := luc 3 [F p2 3,F p7 1,F p113 1] (by decide +kernel)
private theorem p6361 : P 6361 := luc 19 [F p2 3,F p3 1,F p5 1,F p53 1] (by decide +kernel)
private theorem p6373 : P 6373 := luc 2 [F p2 2,F p3 3,F p59 1] (by decide +kernel)
private theorem p6389 : P 6389 := luc 2 [F p2 2,F p1597 1] (by decide +kernel)
private theorem p6397 : P 6397 := luc 2 [F p2 2,F p3 1,F p13 1,F p41 1] (by decide +kernel)
private theorem p6421 : P 6421 := luc 6 [F p2 2,F p3 1,F p5 1,F p107 1] (by decide +kernel)
private theorem p6427 : P 6427 := luc 3 [F p2 1,F p3 3,F p7 1,F p17 1] (by decide +kernel)
private theorem p6449 : P 6449 := luc 3 [F p2 4,F p13 1,F p31 1] (by decide +kernel)
private theorem p6481 : P 6481 := luc 7 [F p2 4,F p3 4,F p5 1] (by decide +kernel)
private theorem p6521 : P 6521 := luc 6 [F p2 3,F p5 1,F p163 1] (by decide +kernel)
private theorem p6563 : P 6563 := luc 5 [F p2 1,F p17 1,F p193 1] (by decide +kernel)
private theorem p6619 : P 6619 := luc 2 [F p2 1,F p3 1,F p1103 1] (by decide +kernel)
private theorem p6673 : P 6673 := luc 5 [F p2 4,F p3 1,F p139 1] (by decide +kernel)
private theorem p6679 : P 6679 := luc 7 [F p2 1,F p3 2,F p7 1,F p53 1] (by decide +kernel)
private theorem p6763 : P 6763 := luc 2 [F p2 1,F p3 1,F p7 2,F p23 1] (by decide +kernel)
private theorem p6779 : P 6779 := luc 2 [F p2 1,F p3389 1] (by decide +kernel)
private theorem p6791 : P 6791 := luc 7 [F p2 1,F p5 1,F p7 1,F p97 1] (by decide +kernel)
private theorem p6827 : P 6827 := luc 2 [F p2 1,F p3413 1] (by decide +kernel)
private theorem p6841 : P 6841 := luc 22 [F p2 3,F p3 2,F p5 1,F p19 1] (by decide +kernel)
private theorem p6871 : P 6871 := luc 3 [F p2 1,F p3 1,F p5 1,F p229 1] (by decide +kernel)
private theorem p6911 : P 6911 := luc 7 [F p2 1,F p5 1,F p691 1] (by decide +kernel)
private theorem p6917 : P 6917 := luc 2 [F p2 2,F p7 1,F p13 1,F p19 1] (by decide +kernel)
private theorem p6949 : P 6949 := luc 2 [F p2 2,F p3 2,F p193 1] (by decide +kernel)
private theorem p6967 : P 6967 := luc 5 [F p2 1,F p3 4,F p43 1] (by decide +kernel)
private theorem p6983 : P 6983 := luc 5 [F p2 1,F p3491 1] (by decide +kernel)
private theorem p7027 : P 7027 := luc 2 [F p2 1,F p3 1,F p1171 1] (by decide +kernel)
private theorem p7127 : P 7127 := luc 5 [F p2 1,F p7 1,F p509 1] (by decide +kernel)
private theorem p7193 : P 7193 := luc 3 [F p2 3,F p29 1,F p31 1] (by decide +kernel)
private theorem p7229 : P 7229 := luc 2 [F p2 2,F p13 1,F p139 1] (by decide +kernel)
private theorem p7243 : P 7243 := luc 2 [F p2 1,F p3 1,F p17 1,F p71 1] (by decide +kernel)
private theorem p7349 : P 7349 := luc 2 [F p2 2,F p11 1,F p167 1] (by decide +kernel)
private theorem p7351 : P 7351 := luc 6 [F p2 1,F p3 1,F p5 2,F p7 2] (by decide +kernel)
private theorem p7369 : P 7369 := luc 7 [F p2 3,F p3 1,F p307 1] (by decide +kernel)
private theorem p7457 : P 7457 := luc 3 [F p2 5,F p233 1] (by decide +kernel)
private theorem p7481 : P 7481 := luc 6 [F p2 3,F p5 1,F p11 1,F p17 1] (by decide +kernel)
private theorem p7529 : P 7529 := luc 3 [F p2 3,F p941 1] (by decide +kernel)
private theorem p7547 : P 7547 := luc 2 [F p2 1,F p7 3,F p11 1] (by decide +kernel)
private theorem p7559 : P 7559 := luc 13 [F p2 1,F p3779 1] (by decide +kernel)
private theorem p7583 : P 7583 := luc 5 [F p2 1,F p17 1,F p223 1] (by decide +kernel)
private theorem p7589 : P 7589 := luc 2 [F p2 2,F p7 1,F p271 1] (by decide +kernel)
private theorem p7621 : P 7621 := luc 2 [F p2 2,F p3 1,F p5 1,F p127 1] (by decide +kernel)
private theorem p7673 : P 7673 := luc 3 [F p2 3,F p7 1,F p137 1] (by decide +kernel)
private theorem p7691 : P 7691 := luc 2 [F p2 1,F p5 1,F p769 1] (by decide +kernel)
private theorem p7699 : P 7699 := luc 3 [F p2 1,F p3 1,F p1283 1] (by decide +kernel)
private theorem p7717 : P 7717 := luc 2 [F p2 2,F p3 1,F p643 1] (by decide +kernel)
private theorem p7817 : P 7817 := luc 3 [F p2 3,F p977 1] (by decide +kernel)
private theorem p7841 : P 7841 := luc 12 [F p2 5,F p5 1,F p7 2] (by decide +kernel)
private theorem p7867 : P 7867 := luc 3 [F p2 1,F p3 2,F p19 1,F p23 1] (by decide +kernel)
private theorem p7873 : P 7873 := luc 5 [F p2 6,F p3 1,F p41 1] (by decide +kernel)
private theorem p7879 : P 7879 := luc 3 [F p2 1,F p3 1,F p13 1,F p101 1] (by decide +kernel)
private theorem p7883 : P 7883 := luc 2 [F p2 1,F p7 1,F p563 1] (by decide +kernel)
private theorem p7901 : P 7901 := luc 2 [F p2 2,F p5 2,F p79 1] (by decide +kernel)
private theorem p7919 : P 7919 := luc 7 [F p2 1,F p37 1,F p107 1] (by decide +kernel)
private theorem p7933 : P 7933 := luc 2 [F p2 2,F p3 1,F p661 1] (by decide +kernel)
private theorem p7937 : P 7937 := luc 3 [F p2 8,F p31 1] (by decide +kernel)
private theorem p7949 : P 7949 := luc 2 [F p2 2,F p1987 1] (by decide +kernel)
private theorem p7993 : P 7993 := luc 5 [F p2 3,F p3 3,F p37 1] (by decide +kernel)
private theorem p8017 : P 8017 := luc 5 [F p2 4,F p3 1,F p167 1] (by decide +kernel)
private theorem p8053 : P 8053 := luc 2 [F p2 2,F p3 1,F p11 1,F p61 1] (by decide +kernel)
private theorem p8093 : P 8093 := luc 2 [F p2 2,F p7 1,F p17 2] (by decide +kernel)
private theorem p8123 : P 8123 := luc 2 [F p2 1,F p31 1,F p131 1] (by decide +kernel)
private theorem p8147 : P 8147 := luc 2 [F p2 1,F p4073 1] (by decide +kernel)
private theorem p8171 : P 8171 := luc 2 [F p2 1,F p5 1,F p19 1,F p43 1] (by decide +kernel)
private theorem p8179 : P 8179 := luc 2 [F p2 1,F p3 1,F p29 1,F p47 1] (by decide +kernel)
private theorem p8219 : P 8219 := luc 2 [F p2 1,F p7 1,F p587 1] (by decide +kernel)
private theorem p8221 : P 8221 := luc 2 [F p2 2,F p3 1,F p5 1,F p137 1] (by decide +kernel)
private theorem p8233 : P 8233 := luc 10 [F p2 3,F p3 1,F p7 3] (by decide +kernel)
private theorem p8243 : P 8243 := luc 2 [F p2 1,F p13 1,F p317 1] (by decide +kernel)
private theorem p8353 : P 8353 := luc 5 [F p2 5,F p3 2,F p29 1] (by decide +kernel)
private theorem p8363 : P 8363 := luc 2 [F p2 1,F p37 1,F p113 1] (by decide +kernel)
private theorem p8369 : P 8369 := luc 3 [F p2 4,F p523 1] (by decide +kernel)
private theorem p8443 : P 8443 := luc 2 [F p2 1,F p3 2,F p7 1,F p67 1] (by decide +kernel)
private theorem p8447 : P 8447 := luc 5 [F p2 1,F p41 1,F p103 1] (by decide +kernel)
private theorem p8467 : P 8467 := luc 2 [F p2 1,F p3 1,F p17 1,F p83 1] (by decide +kernel)
private theorem p8501 : P 8501 := luc 7 [F p2 2,F p5 3,F p17 1] (by decide +kernel)
private theorem p8513 : P 8513 := luc 5 [F p2 6,F p7 1,F p19 1] (by decide +kernel)
private theorem p8537 : P 8537 := luc 3 [F p2 3,F p11 1,F p97 1] (by decide +kernel)
private theorem p8539 : P 8539 := luc 2 [F p2 1,F p3 1,F p1423 1] (by decide +kernel)
private theorem p8609 : P 8609 := luc 3 [F p2 5,F p269 1] (by decide +kernel)
private theorem p8627 : P 8627 := luc 2 [F p2 1,F p19 1,F p227 1] (by decide +kernel)
private theorem p8629 : P 8629 := luc 6 [F p2 2,F p3 1,F p719 1] (by decide +kernel)
private theorem p8647 : P 8647 := luc 3 [F p2 1,F p3 1,F p11 1,F p131 1] (by decide +kernel)
private theorem p8681 : P 8681 := luc 15 [F p2 3,F p5 1,F p7 1,F p31 1] (by decide +kernel)
private theorem p8689 : P 8689 := luc 13 [F p2 4,F p3 1,F p181 1] (by decide +kernel)
private theorem p8707 : P 8707 := luc 5 [F p2 1,F p3 1,F p1451 1] (by decide +kernel)
private theorem p8713 : P 8713 := luc 5 [F p2 3,F p3 2,F p11 2] (by decide +kernel)
private theorem p8719 : P 8719 := luc 3 [F p2 1,F p3 1,F p1453 1] (by decide +kernel)
private theorem p8737 : P 8737 := luc 5 [F p2 5,F p3 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p8803 : P 8803 := luc 2 [F p2 1,F p3 3,F p163 1] (by decide +kernel)
private theorem p8837 : P 8837 := luc 2 [F p2 2,F p47 2] (by decide +kernel)
private theorem p8861 : P 8861 := luc 2 [F p2 2,F p5 1,F p443 1] (by decide +kernel)
private theorem p8893 : P 8893 := luc 5 [F p2 2,F p3 2,F p13 1,F p19 1] (by decide +kernel)
private theorem p8963 : P 8963 := luc 2 [F p2 1,F p4481 1] (by decide +kernel)
private theorem p9001 : P 9001 := luc 7 [F p2 3,F p3 2,F p5 3] (by decide +kernel)
private theorem p9041 : P 9041 := luc 3 [F p2 4,F p5 1,F p113 1] (by decide +kernel)
private theorem p9043 : P 9043 := luc 3 [F p2 1,F p3 1,F p11 1,F p137 1] (by decide +kernel)
private theorem p9127 : P 9127 := luc 3 [F p2 1,F p3 3,F p13 2] (by decide +kernel)
private theorem p9173 : P 9173 := luc 2 [F p2 2,F p2293 1] (by decide +kernel)
private theorem p9209 : P 9209 := luc 3 [F p2 3,F p1151 1] (by decide +kernel)
private theorem p9241 : P 9241 := luc 13 [F p2 3,F p3 1,F p5 1,F p7 1,F p11 1] (by decide +kernel)
private theorem p9283 : P 9283 := luc 2 [F p2 1,F p3 1,F p7 1,F p13 1,F p17 1] (by decide +kernel)
private theorem p9319 : P 9319 := luc 3 [F p2 1,F p3 1,F p1553 1] (by decide +kernel)
private theorem p9323 : P 9323 := luc 2 [F p2 1,F p59 1,F p79 1] (by decide +kernel)
private theorem p9371 : P 9371 := luc 2 [F p2 1,F p5 1,F p937 1] (by decide +kernel)
private theorem p9377 : P 9377 := luc 3 [F p2 5,F p293 1] (by decide +kernel)
private theorem p9397 : P 9397 := luc 2 [F p2 2,F p3 4,F p29 1] (by decide +kernel)
private theorem p9413 : P 9413 := luc 3 [F p2 2,F p13 1,F p181 1] (by decide +kernel)
private theorem p9419 : P 9419 := luc 2 [F p2 1,F p17 1,F p277 1] (by decide +kernel)
private theorem p9433 : P 9433 := luc 5 [F p2 3,F p3 2,F p131 1] (by decide +kernel)
private theorem p9467 : P 9467 := luc 2 [F p2 1,F p4733 1] (by decide +kernel)
private theorem p9479 : P 9479 := luc 7 [F p2 1,F p7 1,F p677 1] (by decide +kernel)
private theorem p9497 : P 9497 := luc 3 [F p2 3,F p1187 1] (by decide +kernel)
private theorem p9539 : P 9539 := luc 2 [F p2 1,F p19 1,F p251 1] (by decide +kernel)
private theorem p9601 : P 9601 := luc 13 [F p2 7,F p3 1,F p5 2] (by decide +kernel)
private theorem p9643 : P 9643 := luc 2 [F p2 1,F p3 1,F p1607 1] (by decide +kernel)
private theorem p9649 : P 9649 := luc 7 [F p2 4,F p3 2,F p67 1] (by decide +kernel)
private theorem p9721 : P 9721 := luc 7 [F p2 3,F p3 5,F p5 1] (by decide +kernel)
private theorem p9743 : P 9743 := luc 5 [F p2 1,F p4871 1] (by decide +kernel)
private theorem p9767 : P 9767 := luc 5 [F p2 1,F p19 1,F p257 1] (by decide +kernel)
private theorem p9791 : P 9791 := luc 11 [F p2 1,F p5 1,F p11 1,F p89 1] (by decide +kernel)
private theorem p9817 : P 9817 := luc 5 [F p2 3,F p3 1,F p409 1] (by decide +kernel)
private theorem p9829 : P 9829 := luc 10 [F p2 2,F p3 3,F p7 1,F p13 1] (by decide +kernel)
private theorem p9839 : P 9839 := luc 7 [F p2 1,F p4919 1] (by decide +kernel)
private theorem p9857 : P 9857 := luc 5 [F p2 7,F p7 1,F p11 1] (by decide +kernel)
private theorem p9901 : P 9901 := luc 2 [F p2 2,F p3 2,F p5 2,F p11 1] (by decide +kernel)
private theorem p9923 : P 9923 := luc 2 [F p2 1,F p11 2,F p41 1] (by decide +kernel)
private theorem p9941 : P 9941 := luc 2 [F p2 2,F p5 1,F p7 1,F p71 1] (by decide +kernel)
private theorem p9973 : P 9973 := luc 11 [F p2 2,F p3 2,F p277 1] (by decide +kernel)
private theorem p10007 : P 10007 := luc 5 [F p2 1,F p5003 1] (by decide +kernel)
private theorem p10061 : P 10061 := luc 3 [F p2 2,F p5 1,F p503 1] (by decide +kernel)
private theorem p10067 : P 10067 := luc 2 [F p2 1,F p7 1,F p719 1] (by decide +kernel)
private theorem p10069 : P 10069 := luc 2 [F p2 2,F p3 1,F p839 1] (by decide +kernel)
private theorem p10093 : P 10093 := luc 2 [F p2 2,F p3 1,F p29 2] (by decide +kernel)
private theorem p10111 : P 10111 := luc 12 [F p2 1,F p3 1,F p5 1,F p337 1] (by decide +kernel)
private theorem p10139 : P 10139 := luc 2 [F p2 1,F p37 1,F p137 1] (by decide +kernel)
private theorem p10151 : P 10151 := luc 7 [F p2 1,F p5 2,F p7 1,F p29 1] (by decide +kernel)
private theorem p10163 : P 10163 := luc 2 [F p2 1,F p5081 1] (by decide +kernel)
private theorem p10177 : P 10177 := luc 7 [F p2 6,F p3 1,F p53 1] (by decide +kernel)
private theorem p10181 : P 10181 := luc 2 [F p2 2,F p5 1,F p509 1] (by decide +kernel)
private theorem p10243 : P 10243 := luc 7 [F p2 1,F p3 2,F p569 1] (by decide +kernel)
private theorem p10253 : P 10253 := luc 2 [F p2 2,F p11 1,F p233 1] (by decide +kernel)
private theorem p10271 : P 10271 := luc 7 [F p2 1,F p5 1,F p13 1,F p79 1] (by decide +kernel)
private theorem p10321 : P 10321 := luc 7 [F p2 4,F p3 1,F p5 1,F p43 1] (by decide +kernel)
private theorem p10331 : P 10331 := luc 2 [F p2 1,F p5 1,F p1033 1] (by decide +kernel)
private theorem p10337 : P 10337 := luc 3 [F p2 5,F p17 1,F p19 1] (by decide +kernel)
private theorem p10429 : P 10429 := luc 7 [F p2 2,F p3 1,F p11 1,F p79 1] (by decide +kernel)
private theorem p10459 : P 10459 := luc 2 [F p2 1,F p3 2,F p7 1,F p83 1] (by decide +kernel)
private theorem p10477 : P 10477 := luc 2 [F p2 2,F p3 3,F p97 1] (by decide +kernel)
private theorem p10487 : P 10487 := luc 5 [F p2 1,F p7 2,F p107 1] (by decide +kernel)
private theorem p10567 : P 10567 := luc 6 [F p2 1,F p3 2,F p587 1] (by decide +kernel)
private theorem p10589 : P 10589 := luc 2 [F p2 2,F p2647 1] (by decide +kernel)
private theorem p10601 : P 10601 := luc 3 [F p2 3,F p5 2,F p53 1] (by decide +kernel)
private theorem p10631 : P 10631 := luc 11 [F p2 1,F p5 1,F p1063 1] (by decide +kernel)
private theorem p10657 : P 10657 := luc 7 [F p2 5,F p3 2,F p37 1] (by decide +kernel)
private theorem p10663 : P 10663 := luc 3 [F p2 1,F p3 1,F p1777 1] (by decide +kernel)
private theorem p10687 : P 10687 := luc 5 [F p2 1,F p3 1,F p13 1,F p137 1] (by decide +kernel)
private theorem p10691 : P 10691 := luc 2 [F p2 1,F p5 1,F p1069 1] (by decide +kernel)
private theorem p10723 : P 10723 := luc 2 [F p2 1,F p3 1,F p1787 1] (by decide +kernel)
private theorem p10733 : P 10733 := luc 2 [F p2 2,F p2683 1] (by decide +kernel)
private theorem p10739 : P 10739 := luc 6 [F p2 1,F p7 1,F p13 1,F p59 1] (by decide +kernel)
private theorem p10771 : P 10771 := luc 3 [F p2 1,F p3 1,F p5 1,F p359 1] (by decide +kernel)
private theorem p10781 : P 10781 := luc 10 [F p2 2,F p5 1,F p7 2,F p11 1] (by decide +kernel)
private theorem p10847 : P 10847 := luc 5 [F p2 1,F p11 1,F p17 1,F p29 1] (by decide +kernel)
private theorem p10867 : P 10867 := luc 2 [F p2 1,F p3 1,F p1811 1] (by decide +kernel)
private theorem p10889 : P 10889 := luc 3 [F p2 3,F p1361 1] (by decide +kernel)
private theorem p10937 : P 10937 := luc 3 [F p2 3,F p1367 1] (by decide +kernel)
private theorem p10939 : P 10939 := luc 3 [F p2 1,F p3 1,F p1823 1] (by decide +kernel)
private theorem p10949 : P 10949 := luc 2 [F p2 2,F p7 1,F p17 1,F p23 1] (by decide +kernel)
private theorem p11047 : P 11047 := luc 3 [F p2 1,F p3 1,F p7 1,F p263 1] (by decide +kernel)
private theorem p11071 : P 11071 := luc 3 [F p2 1,F p3 3,F p5 1,F p41 1] (by decide +kernel)
private theorem p11113 : P 11113 := luc 13 [F p2 3,F p3 1,F p463 1] (by decide +kernel)
private theorem p11149 : P 11149 := luc 10 [F p2 2,F p3 1,F p929 1] (by decide +kernel)
private theorem p11159 : P 11159 := luc 7 [F p2 1,F p7 1,F p797 1] (by decide +kernel)
private theorem p11171 : P 11171 := luc 2 [F p2 1,F p5 1,F p1117 1] (by decide +kernel)
private theorem p11177 : P 11177 := luc 3 [F p2 3,F p11 1,F p127 1] (by decide +kernel)
private theorem p11257 : P 11257 := luc 10 [F p2 3,F p3 1,F p7 1,F p67 1] (by decide +kernel)
private theorem p11273 : P 11273 := luc 3 [F p2 3,F p1409 1] (by decide +kernel)
private theorem p11287 : P 11287 := luc 3 [F p2 1,F p3 3,F p11 1,F p19 1] (by decide +kernel)
private theorem p11321 : P 11321 := luc 3 [F p2 3,F p5 1,F p283 1] (by decide +kernel)
private theorem p11369 : P 11369 := luc 3 [F p2 3,F p7 2,F p29 1] (by decide +kernel)
private theorem p11393 : P 11393 := luc 3 [F p2 7,F p89 1] (by decide +kernel)
private theorem p11423 : P 11423 := luc 5 [F p2 1,F p5711 1] (by decide +kernel)
private theorem p11443 : P 11443 := luc 2 [F p2 1,F p3 1,F p1907 1] (by decide +kernel)
private theorem p11467 : P 11467 := luc 5 [F p2 1,F p3 2,F p7 2,F p13 1] (by decide +kernel)
private theorem p11483 : P 11483 := luc 2 [F p2 1,F p5741 1] (by decide +kernel)
private theorem p11489 : P 11489 := luc 3 [F p2 5,F p359 1] (by decide +kernel)
private theorem p11503 : P 11503 := luc 3 [F p2 1,F p3 4,F p71 1] (by decide +kernel)
private theorem p11519 : P 11519 := luc 7 [F p2 1,F p13 1,F p443 1] (by decide +kernel)
private theorem p11527 : P 11527 := luc 5 [F p2 1,F p3 1,F p17 1,F p113 1] (by decide +kernel)
private theorem p11579 : P 11579 := luc 2 [F p2 1,F p7 1,F p827 1] (by decide +kernel)
private theorem p11677 : P 11677 := luc 2 [F p2 2,F p3 1,F p7 1,F p139 1] (by decide +kernel)
private theorem p11719 : P 11719 := luc 6 [F p2 1,F p3 3,F p7 1,F p31 1] (by decide +kernel)
private theorem p11783 : P 11783 := luc 5 [F p2 1,F p43 1,F p137 1] (by decide +kernel)
private theorem p11801 : P 11801 := luc 3 [F p2 3,F p5 2,F p59 1] (by decide +kernel)
private theorem p11821 : P 11821 := luc 2 [F p2 2,F p3 1,F p5 1,F p197 1] (by decide +kernel)
private theorem p11827 : P 11827 := luc 2 [F p2 1,F p3 4,F p73 1] (by decide +kernel)
private theorem p11831 : P 11831 := luc 7 [F p2 1,F p5 1,F p7 1,F p13 2] (by decide +kernel)
private theorem p11903 : P 11903 := luc 5 [F p2 1,F p11 1,F p541 1] (by decide +kernel)
private theorem p11933 : P 11933 := luc 2 [F p2 2,F p19 1,F p157 1] (by decide +kernel)
private theorem p11941 : P 11941 := luc 10 [F p2 2,F p3 1,F p5 1,F p199 1] (by decide +kernel)
private theorem p11953 : P 11953 := luc 5 [F p2 4,F p3 2,F p83 1] (by decide +kernel)
private theorem p11981 : P 11981 := luc 2 [F p2 2,F p5 1,F p599 1] (by decide +kernel)
private theorem p12097 : P 12097 := luc 5 [F p2 6,F p3 3,F p7 1] (by decide +kernel)
private theorem p12109 : P 12109 := luc 6 [F p2 2,F p3 1,F p1009 1] (by decide +kernel)
private theorem p12113 : P 12113 := luc 3 [F p2 4,F p757 1] (by decide +kernel)
private theorem p12161 : P 12161 := luc 3 [F p2 7,F p5 1,F p19 1] (by decide +kernel)
private theorem p12277 : P 12277 := luc 2 [F p2 2,F p3 2,F p11 1,F p31 1] (by decide +kernel)
private theorem p12289 : P 12289 := luc 11 [F p2 12,F p3 1] (by decide +kernel)
private theorem p12323 : P 12323 := luc 2 [F p2 1,F p61 1,F p101 1] (by decide +kernel)
private theorem p12347 : P 12347 := luc 2 [F p2 1,F p6173 1] (by decide +kernel)
private theorem p12377 : P 12377 := luc 6 [F p2 3,F p7 1,F p13 1,F p17 1] (by decide +kernel)
private theorem p12379 : P 12379 := luc 2 [F p2 1,F p3 1,F p2063 1] (by decide +kernel)
private theorem p12421 : P 12421 := luc 7 [F p2 2,F p3 3,F p5 1,F p23 1] (by decide +kernel)
private theorem p12433 : P 12433 := luc 13 [F p2 4,F p3 1,F p7 1,F p37 1] (by decide +kernel)
private theorem p12457 : P 12457 := luc 10 [F p2 3,F p3 2,F p173 1] (by decide +kernel)
private theorem p12517 : P 12517 := luc 6 [F p2 2,F p3 1,F p7 1,F p149 1] (by decide +kernel)
private theorem p12539 : P 12539 := luc 2 [F p2 1,F p6269 1] (by decide +kernel)
private theorem p12601 : P 12601 := luc 11 [F p2 3,F p3 2,F p5 2,F p7 1] (by decide +kernel)
private theorem p12613 : P 12613 := luc 2 [F p2 2,F p3 1,F p1051 1] (by decide +kernel)
private theorem p12647 : P 12647 := luc 5 [F p2 1,F p6323 1] (by decide +kernel)
private theorem p12659 : P 12659 := luc 2 [F p2 1,F p6329 1] (by decide +kernel)
private theorem p12697 : P 12697 := luc 7 [F p2 3,F p3 1,F p23 2] (by decide +kernel)
private theorem p12809 : P 12809 := luc 3 [F p2 3,F p1601 1] (by decide +kernel)
private theorem p12841 : P 12841 := luc 21 [F p2 3,F p3 1,F p5 1,F p107 1] (by decide +kernel)
private theorem p12893 : P 12893 := luc 3 [F p2 2,F p11 1,F p293 1] (by decide +kernel)
private theorem p12899 : P 12899 := luc 2 [F p2 1,F p6449 1] (by decide +kernel)
private theorem p12923 : P 12923 := luc 2 [F p2 1,F p7 1,F p13 1,F p71 1] (by decide +kernel)
private theorem p12953 : P 12953 := luc 3 [F p2 3,F p1619 1] (by decide +kernel)
private theorem p13037 : P 13037 := luc 2 [F p2 2,F p3259 1] (by decide +kernel)
private theorem p13049 : P 13049 := luc 3 [F p2 3,F p7 1,F p233 1] (by decide +kernel)
private theorem p13063 : P 13063 := luc 5 [F p2 1,F p3 1,F p7 1,F p311 1] (by decide +kernel)
private theorem p13099 : P 13099 := luc 3 [F p2 1,F p3 1,F p37 1,F p59 1] (by decide +kernel)
private theorem p13109 : P 13109 := luc 2 [F p2 2,F p29 1,F p113 1] (by decide +kernel)
private theorem p13127 : P 13127 := luc 5 [F p2 1,F p6563 1] (by decide +kernel)
private theorem p13151 : P 13151 := luc 13 [F p2 1,F p5 2,F p263 1] (by decide +kernel)
private theorem p13183 : P 13183 := luc 3 [F p2 1,F p3 1,F p13 3] (by decide +kernel)
private theorem p13249 : P 13249 := luc 7 [F p2 6,F p3 2,F p23 1] (by decide +kernel)
private theorem p13267 : P 13267 := luc 3 [F p2 1,F p3 2,F p11 1,F p67 1] (by decide +kernel)
private theorem p13291 : P 13291 := luc 2 [F p2 1,F p3 1,F p5 1,F p443 1] (by decide +kernel)
private theorem p13451 : P 13451 := luc 2 [F p2 1,F p5 2,F p269 1] (by decide +kernel)
private theorem p13613 : P 13613 := luc 2 [F p2 2,F p41 1,F p83 1] (by decide +kernel)
private theorem p13649 : P 13649 := luc 3 [F p2 4,F p853 1] (by decide +kernel)
private theorem p13679 : P 13679 := luc 7 [F p2 1,F p7 1,F p977 1] (by decide +kernel)
private theorem p13709 : P 13709 := luc 2 [F p2 2,F p23 1,F p149 1] (by decide +kernel)
private theorem p13759 : P 13759 := luc 6 [F p2 1,F p3 1,F p2293 1] (by decide +kernel)
private theorem p13879 : P 13879 := luc 6 [F p2 1,F p3 3,F p257 1] (by decide +kernel)
private theorem p13907 : P 13907 := luc 2 [F p2 1,F p17 1,F p409 1] (by decide +kernel)
private theorem p13913 : P 13913 := luc 3 [F p2 3,F p37 1,F p47 1] (by decide +kernel)
private theorem p13997 : P 13997 := luc 2 [F p2 2,F p3499 1] (by decide +kernel)
private theorem p13999 : P 13999 := luc 3 [F p2 1,F p3 1,F p2333 1] (by decide +kernel)
private theorem p14011 : P 14011 := luc 2 [F p2 1,F p3 1,F p5 1,F p467 1] (by decide +kernel)
private theorem p14071 : P 14071 := luc 7 [F p2 1,F p3 1,F p5 1,F p7 1,F p67 1] (by decide +kernel)
private theorem p14083 : P 14083 := luc 3 [F p2 1,F p3 1,F p2347 1] (by decide +kernel)
private theorem p14143 : P 14143 := luc 3 [F p2 1,F p3 1,F p2357 1] (by decide +kernel)
private theorem p14173 : P 14173 := luc 2 [F p2 2,F p3 1,F p1181 1] (by decide +kernel)
private theorem p14197 : P 14197 := luc 11 [F p2 2,F p3 1,F p7 1,F p13 2] (by decide +kernel)
private theorem p14293 : P 14293 := luc 6 [F p2 2,F p3 2,F p397 1] (by decide +kernel)
private theorem p14369 : P 14369 := luc 3 [F p2 5,F p449 1] (by decide +kernel)
private theorem p14387 : P 14387 := luc 2 [F p2 1,F p7193 1] (by decide +kernel)
private theorem p14401 : P 14401 := luc 11 [F p2 6,F p3 2,F p5 2] (by decide +kernel)
private theorem p14621 : P 14621 := luc 2 [F p2 2,F p5 1,F p17 1,F p43 1] (by decide +kernel)
private theorem p14683 : P 14683 := luc 3 [F p2 1,F p3 1,F p2447 1] (by decide +kernel)
private theorem p14717 : P 14717 := luc 2 [F p2 2,F p13 1,F p283 1] (by decide +kernel)
private theorem p14747 : P 14747 := luc 2 [F p2 1,F p73 1,F p101 1] (by decide +kernel)
private theorem p14771 : P 14771 := luc 2 [F p2 1,F p5 1,F p7 1,F p211 1] (by decide +kernel)
private theorem p14813 : P 14813 := luc 2 [F p2 2,F p7 1,F p23 2] (by decide +kernel)
private theorem p14827 : P 14827 := luc 2 [F p2 1,F p3 1,F p7 1,F p353 1] (by decide +kernel)
private theorem p14831 : P 14831 := luc 11 [F p2 1,F p5 1,F p1483 1] (by decide +kernel)
private theorem p14879 : P 14879 := luc 7 [F p2 1,F p43 1,F p173 1] (by decide +kernel)
private theorem p14891 : P 14891 := luc 2 [F p2 1,F p5 1,F p1489 1] (by decide +kernel)
private theorem p14897 : P 14897 := luc 3 [F p2 4,F p7 2,F p19 1] (by decide +kernel)
private theorem p14957 : P 14957 := luc 2 [F p2 2,F p3739 1] (by decide +kernel)
private theorem p15013 : P 15013 := luc 2 [F p2 2,F p3 3,F p139 1] (by decide +kernel)
private theorem p15061 : P 15061 := luc 2 [F p2 2,F p3 1,F p5 1,F p251 1] (by decide +kernel)
private theorem p15121 : P 15121 := luc 11 [F p2 4,F p3 3,F p5 1,F p7 1] (by decide +kernel)
private theorem p15149 : P 15149 := luc 2 [F p2 2,F p7 1,F p541 1] (by decide +kernel)
private theorem p15173 : P 15173 := luc 2 [F p2 2,F p3793 1] (by decide +kernel)
private theorem p15233 : P 15233 := luc 3 [F p2 7,F p7 1,F p17 1] (by decide +kernel)
private theorem p15329 : P 15329 := luc 3 [F p2 5,F p479 1] (by decide +kernel)
private theorem p15377 : P 15377 := luc 3 [F p2 4,F p31 2] (by decide +kernel)
private theorem p15383 : P 15383 := luc 5 [F p2 1,F p7691 1] (by decide +kernel)
private theorem p15413 : P 15413 := luc 2 [F p2 2,F p3853 1] (by decide +kernel)
private theorem p15467 : P 15467 := luc 5 [F p2 1,F p11 1,F p19 1,F p37 1] (by decide +kernel)
private theorem p15541 : P 15541 := luc 6 [F p2 2,F p3 1,F p5 1,F p7 1,F p37 1] (by decide +kernel)
private theorem p15551 : P 15551 := luc 7 [F p2 1,F p5 2,F p311 1] (by decide +kernel)
private theorem p15569 : P 15569 := luc 3 [F p2 4,F p7 1,F p139 1] (by decide +kernel)
private theorem p15583 : P 15583 := luc 5 [F p2 1,F p3 1,F p7 2,F p53 1] (by decide +kernel)
private theorem p15649 : P 15649 := luc 11 [F p2 5,F p3 1,F p163 1] (by decide +kernel)
private theorem p15661 : P 15661 := luc 2 [F p2 2,F p3 3,F p5 1,F p29 1] (by decide +kernel)
private theorem p15667 : P 15667 := luc 2 [F p2 1,F p3 1,F p7 1,F p373 1] (by decide +kernel)
private theorem p15683 : P 15683 := luc 2 [F p2 1,F p7841 1] (by decide +kernel)
private theorem p15739 : P 15739 := luc 2 [F p2 1,F p3 1,F p43 1,F p61 1] (by decide +kernel)
private theorem p15749 : P 15749 := luc 2 [F p2 2,F p31 1,F p127 1] (by decide +kernel)
private theorem p15761 : P 15761 := luc 3 [F p2 4,F p5 1,F p197 1] (by decide +kernel)
private theorem p15773 : P 15773 := luc 2 [F p2 2,F p3943 1] (by decide +kernel)
private theorem p15791 : P 15791 := luc 29 [F p2 1,F p5 1,F p1579 1] (by decide +kernel)
private theorem p15803 : P 15803 := luc 2 [F p2 1,F p7901 1] (by decide +kernel)
private theorem p15859 : P 15859 := luc 2 [F p2 1,F p3 2,F p881 1] (by decide +kernel)
private theorem p15877 : P 15877 := luc 5 [F p2 2,F p3 4,F p7 2] (by decide +kernel)
private theorem p15881 : P 15881 := luc 3 [F p2 3,F p5 1,F p397 1] (by decide +kernel)
private theorem p15907 : P 15907 := luc 2 [F p2 1,F p3 1,F p11 1,F p241 1] (by decide +kernel)
private theorem p15937 : P 15937 := luc 7 [F p2 6,F p3 1,F p83 1] (by decide +kernel)
private theorem p16007 : P 16007 := luc 5 [F p2 1,F p53 1,F p151 1] (by decide +kernel)
private theorem p16033 : P 16033 := luc 5 [F p2 5,F p3 1,F p167 1] (by decide +kernel)
private theorem p16091 : P 16091 := luc 6 [F p2 1,F p5 1,F p1609 1] (by decide +kernel)
private theorem p16103 : P 16103 := luc 5 [F p2 1,F p83 1,F p97 1] (by decide +kernel)
private theorem p16193 : P 16193 := luc 5 [F p2 6,F p11 1,F p23 1] (by decide +kernel)
private theorem p16229 : P 16229 := luc 2 [F p2 2,F p4057 1] (by decide +kernel)
private theorem p16231 : P 16231 := luc 3 [F p2 1,F p3 1,F p5 1,F p541 1] (by decide +kernel)
private theorem p16301 : P 16301 := luc 2 [F p2 2,F p5 2,F p163 1] (by decide +kernel)
private theorem p16553 : P 16553 := luc 3 [F p2 3,F p2069 1] (by decide +kernel)
private theorem p16673 : P 16673 := luc 3 [F p2 5,F p521 1] (by decide +kernel)
private theorem p16699 : P 16699 := luc 3 [F p2 1,F p3 1,F p11 2,F p23 1] (by decide +kernel)
private theorem p16931 : P 16931 := luc 2 [F p2 1,F p5 1,F p1693 1] (by decide +kernel)
private theorem p16937 : P 16937 := luc 3 [F p2 3,F p29 1,F p73 1] (by decide +kernel)
private theorem p16943 : P 16943 := luc 5 [F p2 1,F p43 1,F p197 1] (by decide +kernel)
private theorem p16963 : P 16963 := luc 2 [F p2 1,F p3 1,F p11 1,F p257 1] (by decide +kernel)
private theorem p16981 : P 16981 := luc 2 [F p2 2,F p3 1,F p5 1,F p283 1] (by decide +kernel)
private theorem p16987 : P 16987 := luc 3 [F p2 1,F p3 1,F p19 1,F p149 1] (by decide +kernel)
private theorem p17021 : P 17021 := luc 2 [F p2 2,F p5 1,F p23 1,F p37 1] (by decide +kernel)
private theorem p17033 : P 17033 := luc 3 [F p2 3,F p2129 1] (by decide +kernel)
private theorem p17107 : P 17107 := luc 3 [F p2 1,F p3 1,F p2851 1] (by decide +kernel)
private theorem p17137 : P 17137 := luc 5 [F p2 4,F p3 2,F p7 1,F p17 1] (by decide +kernel)
private theorem p17159 : P 17159 := luc 7 [F p2 1,F p23 1,F p373 1] (by decide +kernel)
private theorem p17293 : P 17293 := luc 7 [F p2 2,F p3 1,F p11 1,F p131 1] (by decide +kernel)
private theorem p17321 : P 17321 := luc 3 [F p2 3,F p5 1,F p433 1] (by decide +kernel)
private theorem p17377 : P 17377 := luc 7 [F p2 5,F p3 1,F p181 1] (by decide +kernel)
private theorem p17417 : P 17417 := luc 3 [F p2 3,F p7 1,F p311 1] (by decide +kernel)
private theorem p17449 : P 17449 := luc 14 [F p2 3,F p3 1,F p727 1] (by decide +kernel)
private theorem p17539 : P 17539 := luc 3 [F p2 1,F p3 1,F p37 1,F p79 1] (by decide +kernel)
private theorem p17551 : P 17551 := luc 3 [F p2 1,F p3 3,F p5 2,F p13 1] (by decide +kernel)
private theorem p17707 : P 17707 := luc 3 [F p2 1,F p3 1,F p13 1,F p227 1] (by decide +kernel)
private theorem p17737 : P 17737 := luc 7 [F p2 3,F p3 1,F p739 1] (by decide +kernel)
private theorem p17749 : P 17749 := luc 2 [F p2 2,F p3 2,F p17 1,F p29 1] (by decide +kernel)
private theorem p17891 : P 17891 := luc 2 [F p2 1,F p5 1,F p1789 1] (by decide +kernel)
private theorem p17959 : P 17959 := luc 6 [F p2 1,F p3 1,F p41 1,F p73 1] (by decide +kernel)
private theorem p17977 : P 17977 := luc 5 [F p2 3,F p3 1,F p7 1,F p107 1] (by decide +kernel)
private theorem p18013 : P 18013 := luc 2 [F p2 2,F p3 1,F p19 1,F p79 1] (by decide +kernel)
private theorem p18061 : P 18061 := luc 6 [F p2 2,F p3 1,F p5 1,F p7 1,F p43 1] (by decide +kernel)
private theorem p18089 : P 18089 := luc 3 [F p2 3,F p7 1,F p17 1,F p19 1] (by decide +kernel)
private theorem p18199 : P 18199 := luc 11 [F p2 1,F p3 3,F p337 1] (by decide +kernel)
private theorem p18223 : P 18223 := luc 3 [F p2 1,F p3 1,F p3037 1] (by decide +kernel)
private theorem p18233 : P 18233 := luc 3 [F p2 3,F p43 1,F p53 1] (by decide +kernel)
private theorem p18427 : P 18427 := luc 2 [F p2 1,F p3 1,F p37 1,F p83 1] (by decide +kernel)
private theorem p18481 : P 18481 := luc 13 [F p2 4,F p3 1,F p5 1,F p7 1,F p11 1] (by decide +kernel)
private theorem p18503 : P 18503 := luc 5 [F p2 1,F p11 1,F p29 2] (by decide +kernel)
private theorem p18517 : P 18517 := luc 6 [F p2 2,F p3 1,F p1543 1] (by decide +kernel)
private theorem p18541 : P 18541 := luc 6 [F p2 2,F p3 2,F p5 1,F p103 1] (by decide +kernel)
private theorem p18593 : P 18593 := luc 3 [F p2 5,F p7 1,F p83 1] (by decide +kernel)
private theorem p18679 : P 18679 := luc 6 [F p2 1,F p3 1,F p11 1,F p283 1] (by decide +kernel)
private theorem p18749 : P 18749 := luc 2 [F p2 2,F p43 1,F p109 1] (by decide +kernel)
private theorem p18773 : P 18773 := luc 2 [F p2 2,F p13 1,F p19 2] (by decide +kernel)
private theorem p18839 : P 18839 := luc 7 [F p2 1,F p9419 1] (by decide +kernel)
private theorem p18919 : P 18919 := luc 3 [F p2 1,F p3 2,F p1051 1] (by decide +kernel)
private theorem p19069 : P 19069 := luc 2 [F p2 2,F p3 1,F p7 1,F p227 1] (by decide +kernel)
private theorem p19079 : P 19079 := luc 7 [F p2 1,F p9539 1] (by decide +kernel)
private theorem p19139 : P 19139 := luc 2 [F p2 1,F p7 1,F p1367 1] (by decide +kernel)
private theorem p19141 : P 19141 := luc 2 [F p2 2,F p3 1,F p5 1,F p11 1,F p29 1] (by decide +kernel)
private theorem p19157 : P 19157 := luc 2 [F p2 2,F p4789 1] (by decide +kernel)
private theorem p19207 : P 19207 := luc 5 [F p2 1,F p3 2,F p11 1,F p97 1] (by decide +kernel)
private theorem p19231 : P 19231 := luc 6 [F p2 1,F p3 1,F p5 1,F p641 1] (by decide +kernel)
private theorem p19273 : P 19273 := luc 5 [F p2 3,F p3 1,F p11 1,F p73 1] (by decide +kernel)
private theorem p19381 : P 19381 := luc 7 [F p2 2,F p3 1,F p5 1,F p17 1,F p19 1] (by decide +kernel)
private theorem p19559 : P 19559 := luc 13 [F p2 1,F p7 1,F p11 1,F p127 1] (by decide +kernel)
private theorem p19577 : P 19577 := luc 3 [F p2 3,F p2447 1] (by decide +kernel)
private theorem p19661 : P 19661 := luc 2 [F p2 2,F p5 1,F p983 1] (by decide +kernel)
private theorem p19687 : P 19687 := luc 5 [F p2 1,F p3 1,F p17 1,F p193 1] (by decide +kernel)
private theorem p19763 : P 19763 := luc 2 [F p2 1,F p41 1,F p241 1] (by decide +kernel)
private theorem p19813 : P 19813 := luc 2 [F p2 2,F p3 1,F p13 1,F p127 1] (by decide +kernel)
private theorem p19867 : P 19867 := luc 2 [F p2 1,F p3 1,F p7 1,F p11 1,F p43 1] (by decide +kernel)
private theorem p19889 : P 19889 := luc 3 [F p2 4,F p11 1,F p113 1] (by decide +kernel)
private theorem p19927 : P 19927 := luc 6 [F p2 1,F p3 5,F p41 1] (by decide +kernel)
private theorem p19949 : P 19949 := luc 2 [F p2 2,F p4987 1] (by decide +kernel)
private theorem p20063 : P 20063 := luc 5 [F p2 1,F p7 1,F p1433 1] (by decide +kernel)
private theorem p20107 : P 20107 := luc 2 [F p2 1,F p3 2,F p1117 1] (by decide +kernel)
private theorem p20123 : P 20123 := luc 2 [F p2 1,F p10061 1] (by decide +kernel)
private theorem p20143 : P 20143 := luc 5 [F p2 1,F p3 3,F p373 1] (by decide +kernel)
private theorem p20149 : P 20149 := luc 2 [F p2 2,F p3 1,F p23 1,F p73 1] (by decide +kernel)
private theorem p20327 : P 20327 := luc 5 [F p2 1,F p10163 1] (by decide +kernel)
private theorem p20369 : P 20369 := luc 3 [F p2 4,F p19 1,F p67 1] (by decide +kernel)
private theorem p20411 : P 20411 := luc 6 [F p2 1,F p5 1,F p13 1,F p157 1] (by decide +kernel)
private theorem p20521 : P 20521 := luc 11 [F p2 3,F p3 3,F p5 1,F p19 1] (by decide +kernel)
private theorem p20533 : P 20533 := luc 2 [F p2 2,F p3 1,F p29 1,F p59 1] (by decide +kernel)
private theorem p20599 : P 20599 := luc 3 [F p2 1,F p3 1,F p3433 1] (by decide +kernel)
private theorem p20681 : P 20681 := luc 3 [F p2 3,F p5 1,F p11 1,F p47 1] (by decide +kernel)
private theorem p20693 : P 20693 := luc 2 [F p2 2,F p7 1,F p739 1] (by decide +kernel)
private theorem p20731 : P 20731 := luc 2 [F p2 1,F p3 1,F p5 1,F p691 1] (by decide +kernel)
private theorem p20753 : P 20753 := luc 3 [F p2 4,F p1297 1] (by decide +kernel)
private theorem p20809 : P 20809 := luc 7 [F p2 3,F p3 2,F p17 2] (by decide +kernel)
private theorem p20873 : P 20873 := luc 3 [F p2 3,F p2609 1] (by decide +kernel)
private theorem p21001 : P 21001 := luc 11 [F p2 3,F p3 1,F p5 3,F p7 1] (by decide +kernel)
private theorem p21011 : P 21011 := luc 2 [F p2 1,F p5 1,F p11 1,F p191 1] (by decide +kernel)
private theorem p21143 : P 21143 := luc 10 [F p2 1,F p11 1,F p31 2] (by decide +kernel)
private theorem p21319 : P 21319 := luc 14 [F p2 1,F p3 1,F p11 1,F p17 1,F p19 1] (by decide +kernel)
private theorem p21347 : P 21347 := luc 2 [F p2 1,F p13 1,F p821 1] (by decide +kernel)
private theorem p21379 : P 21379 := luc 2 [F p2 1,F p3 1,F p7 1,F p509 1] (by decide +kernel)
private theorem p21383 : P 21383 := luc 5 [F p2 1,F p10691 1] (by decide +kernel)
private theorem p21433 : P 21433 := luc 5 [F p2 3,F p3 1,F p19 1,F p47 1] (by decide +kernel)
private theorem p21481 : P 21481 := luc 13 [F p2 3,F p3 1,F p5 1,F p179 1] (by decide +kernel)
private theorem p21563 : P 21563 := luc 2 [F p2 1,F p10781 1] (by decide +kernel)
private theorem p21649 : P 21649 := luc 14 [F p2 4,F p3 1,F p11 1,F p41 1] (by decide +kernel)
private theorem p21787 : P 21787 := luc 23 [F p2 1,F p3 1,F p3631 1] (by decide +kernel)
private theorem p21803 : P 21803 := luc 2 [F p2 1,F p11 1,F p991 1] (by decide +kernel)
private theorem p21863 : P 21863 := luc 5 [F p2 1,F p17 1,F p643 1] (by decide +kernel)
private theorem p21893 : P 21893 := luc 2 [F p2 2,F p13 1,F p421 1] (by decide +kernel)
private theorem p21977 : P 21977 := luc 3 [F p2 3,F p41 1,F p67 1] (by decide +kernel)
private theorem p22067 : P 22067 := luc 2 [F p2 1,F p11 1,F p17 1,F p59 1] (by decide +kernel)
private theorem p22111 : P 22111 := luc 6 [F p2 1,F p3 1,F p5 1,F p11 1,F p67 1] (by decide +kernel)
private theorem p22123 : P 22123 := luc 2 [F p2 1,F p3 2,F p1229 1] (by decide +kernel)
private theorem p22129 : P 22129 := luc 19 [F p2 4,F p3 1,F p461 1] (by decide +kernel)
private theorem p22153 : P 22153 := luc 5 [F p2 3,F p3 1,F p13 1,F p71 1] (by decide +kernel)
private theorem p22369 : P 22369 := luc 11 [F p2 5,F p3 1,F p233 1] (by decide +kernel)
private theorem p22511 : P 22511 := luc 11 [F p2 1,F p5 1,F p2251 1] (by decide +kernel)
private theorem p22637 : P 22637 := luc 2 [F p2 2,F p5659 1] (by decide +kernel)
private theorem p22679 : P 22679 := luc 13 [F p2 1,F p17 1,F p23 1,F p29 1] (by decide +kernel)
private theorem p22727 : P 22727 := luc 5 [F p2 1,F p11 1,F p1033 1] (by decide +kernel)
private theorem p22739 : P 22739 := luc 2 [F p2 1,F p11369 1] (by decide +kernel)
private theorem p22787 : P 22787 := luc 2 [F p2 1,F p11393 1] (by decide +kernel)
private theorem p23029 : P 23029 := luc 2 [F p2 2,F p3 1,F p19 1,F p101 1] (by decide +kernel)
private theorem p23063 : P 23063 := luc 5 [F p2 1,F p13 1,F p887 1] (by decide +kernel)
private theorem p23173 : P 23173 := luc 5 [F p2 2,F p3 1,F p1931 1] (by decide +kernel)
private theorem p23203 : P 23203 := luc 3 [F p2 1,F p3 2,F p1289 1] (by decide +kernel)
private theorem p23251 : P 23251 := luc 2 [F p2 1,F p3 1,F p5 3,F p31 1] (by decide +kernel)
private theorem p23279 : P 23279 := luc 7 [F p2 1,F p103 1,F p113 1] (by decide +kernel)
private theorem p23297 : P 23297 := luc 3 [F p2 8,F p7 1,F p13 1] (by decide +kernel)
private theorem p23327 : P 23327 := luc 5 [F p2 1,F p107 1,F p109 1] (by decide +kernel)
private theorem p23339 : P 23339 := luc 2 [F p2 1,F p7 1,F p1667 1] (by decide +kernel)
private theorem p23431 : P 23431 := luc 3 [F p2 1,F p3 1,F p5 1,F p11 1,F p71 1] (by decide +kernel)
private theorem p23509 : P 23509 := luc 2 [F p2 2,F p3 2,F p653 1] (by decide +kernel)
private theorem p23563 : P 23563 := luc 2 [F p2 1,F p3 2,F p7 1,F p11 1,F p17 1] (by decide +kernel)
private theorem p23603 : P 23603 := luc 2 [F p2 1,F p11801 1] (by decide +kernel)
private theorem p23663 : P 23663 := luc 5 [F p2 1,F p11831 1] (by decide +kernel)
private theorem p23753 : P 23753 := luc 3 [F p2 3,F p2969 1] (by decide +kernel)
private theorem p23899 : P 23899 := luc 2 [F p2 1,F p3 1,F p7 1,F p569 1] (by decide +kernel)
private theorem p23977 : P 23977 := luc 5 [F p2 3,F p3 4,F p37 1] (by decide +kernel)
private theorem p24061 : P 24061 := luc 10 [F p2 2,F p3 1,F p5 1,F p401 1] (by decide +kernel)
private theorem p24077 : P 24077 := luc 2 [F p2 2,F p13 1,F p463 1] (by decide +kernel)
private theorem p24151 : P 24151 := luc 6 [F p2 1,F p3 1,F p5 2,F p7 1,F p23 1] (by decide +kernel)
private theorem p24329 : P 24329 := luc 3 [F p2 3,F p3041 1] (by decide +kernel)
private theorem p24499 : P 24499 := luc 2 [F p2 1,F p3 2,F p1361 1] (by decide +kernel)
private theorem p24793 : P 24793 := luc 5 [F p2 3,F p3 1,F p1033 1] (by decide +kernel)
private theorem p24917 : P 24917 := luc 2 [F p2 2,F p6229 1] (by decide +kernel)
private theorem p24967 : P 24967 := luc 3 [F p2 1,F p3 2,F p19 1,F p73 1] (by decide +kernel)
private theorem p25117 : P 25117 := luc 5 [F p2 2,F p3 1,F p7 1,F p13 1,F p23 1] (by decide +kernel)
private theorem p25171 : P 25171 := luc 3 [F p2 1,F p3 1,F p5 1,F p839 1] (by decide +kernel)
private theorem p25189 : P 25189 := luc 2 [F p2 2,F p3 1,F p2099 1] (by decide +kernel)
private theorem p25219 : P 25219 := luc 2 [F p2 1,F p3 3,F p467 1] (by decide +kernel)
private theorem p25247 : P 25247 := luc 5 [F p2 1,F p13 1,F p971 1] (by decide +kernel)
private theorem p25261 : P 25261 := luc 7 [F p2 2,F p3 1,F p5 1,F p421 1] (by decide +kernel)
private theorem p25301 : P 25301 := luc 3 [F p2 2,F p5 2,F p11 1,F p23 1] (by decide +kernel)
private theorem p25577 : P 25577 := luc 3 [F p2 3,F p23 1,F p139 1] (by decide +kernel)
private theorem p25771 : P 25771 := luc 2 [F p2 1,F p3 1,F p5 1,F p859 1] (by decide +kernel)
private theorem p25799 : P 25799 := luc 7 [F p2 1,F p12899 1] (by decide +kernel)
private theorem p26107 : P 26107 := luc 2 [F p2 1,F p3 1,F p19 1,F p229 1] (by decide +kernel)
private theorem p26111 : P 26111 := luc 7 [F p2 1,F p5 1,F p7 1,F p373 1] (by decide +kernel)
private theorem p26113 : P 26113 := luc 7 [F p2 9,F p3 1,F p17 1] (by decide +kernel)
private theorem p26251 : P 26251 := luc 2 [F p2 1,F p3 1,F p5 4,F p7 1] (by decide +kernel)
private theorem p26357 : P 26357 := luc 2 [F p2 2,F p11 1,F p599 1] (by decide +kernel)
private theorem p26561 : P 26561 := luc 3 [F p2 6,F p5 1,F p83 1] (by decide +kernel)
private theorem p27059 : P 27059 := luc 2 [F p2 1,F p83 1,F p163 1] (by decide +kernel)
private theorem p27077 : P 27077 := luc 2 [F p2 2,F p7 1,F p967 1] (by decide +kernel)
private theorem p27091 : P 27091 := luc 2 [F p2 1,F p3 2,F p5 1,F p7 1,F p43 1] (by decide +kernel)
private theorem p27397 : P 27397 := luc 2 [F p2 2,F p3 2,F p761 1] (by decide +kernel)
private theorem p27479 : P 27479 := luc 7 [F p2 1,F p11 1,F p1249 1] (by decide +kernel)
private theorem p27541 : P 27541 := luc 19 [F p2 2,F p3 4,F p5 1,F p17 1] (by decide +kernel)
private theorem p27689 : P 27689 := luc 3 [F p2 3,F p3461 1] (by decide +kernel)
private theorem p27697 : P 27697 := luc 5 [F p2 4,F p3 1,F p577 1] (by decide +kernel)
private theorem p27739 : P 27739 := luc 3 [F p2 1,F p3 2,F p23 1,F p67 1] (by decide +kernel)
private theorem p27919 : P 27919 := luc 3 [F p2 1,F p3 3,F p11 1,F p47 1] (by decide +kernel)
private theorem p28297 : P 28297 := luc 5 [F p2 3,F p3 3,F p131 1] (by decide +kernel)
private theorem p28309 : P 28309 := luc 2 [F p2 2,F p3 1,F p7 1,F p337 1] (by decide +kernel)
private theorem p28349 : P 28349 := luc 2 [F p2 2,F p19 1,F p373 1] (by decide +kernel)
private theorem p28409 : P 28409 := luc 3 [F p2 3,F p53 1,F p67 1] (by decide +kernel)
private theorem p28591 : P 28591 := luc 3 [F p2 1,F p3 1,F p5 1,F p953 1] (by decide +kernel)
private theorem p28619 : P 28619 := luc 2 [F p2 1,F p41 1,F p349 1] (by decide +kernel)
private theorem p28807 : P 28807 := luc 11 [F p2 1,F p3 1,F p4801 1] (by decide +kernel)
private theorem p29129 : P 29129 := luc 3 [F p2 3,F p11 1,F p331 1] (by decide +kernel)
private theorem p29201 : P 29201 := luc 3 [F p2 4,F p5 2,F p73 1] (by decide +kernel)
private theorem p29231 : P 29231 := luc 13 [F p2 1,F p5 1,F p37 1,F p79 1] (by decide +kernel)
private theorem p29347 : P 29347 := luc 3 [F p2 1,F p3 1,F p67 1,F p73 1] (by decide +kernel)
private theorem p29599 : P 29599 := luc 13 [F p2 1,F p3 1,F p4933 1] (by decide +kernel)
private theorem p29663 : P 29663 := luc 5 [F p2 1,F p14831 1] (by decide +kernel)
private theorem p29833 : P 29833 := luc 5 [F p2 3,F p3 1,F p11 1,F p113 1] (by decide +kernel)
private theorem p29989 : P 29989 := luc 2 [F p2 2,F p3 2,F p7 2,F p17 1] (by decide +kernel)
private theorem p30139 : P 30139 := luc 2 [F p2 1,F p3 1,F p5023 1] (by decide +kernel)
private theorem p30187 : P 30187 := luc 5 [F p2 1,F p3 3,F p13 1,F p43 1] (by decide +kernel)
private theorem p30223 : P 30223 := luc 3 [F p2 1,F p3 2,F p23 1,F p73 1] (by decide +kernel)
private theorem p30307 : P 30307 := luc 2 [F p2 1,F p3 1,F p5051 1] (by decide +kernel)
private theorem p30509 : P 30509 := luc 2 [F p2 2,F p29 1,F p263 1] (by decide +kernel)
private theorem p30643 : P 30643 := luc 2 [F p2 1,F p3 1,F p5107 1] (by decide +kernel)
private theorem p30671 : P 30671 := luc 11 [F p2 1,F p5 1,F p3067 1] (by decide +kernel)
private theorem p30707 : P 30707 := luc 2 [F p2 1,F p13 1,F p1181 1] (by decide +kernel)
private theorem p30817 : P 30817 := luc 5 [F p2 5,F p3 2,F p107 1] (by decide +kernel)
private theorem p30881 : P 30881 := luc 3 [F p2 5,F p5 1,F p193 1] (by decide +kernel)
private theorem p31121 : P 31121 := luc 3 [F p2 4,F p5 1,F p389 1] (by decide +kernel)
private theorem p31123 : P 31123 := luc 3 [F p2 1,F p3 2,F p7 1,F p13 1,F p19 1] (by decide +kernel)
private theorem p31481 : P 31481 := luc 6 [F p2 3,F p5 1,F p787 1] (by decide +kernel)
private theorem p31547 : P 31547 := luc 2 [F p2 1,F p15773 1] (by decide +kernel)
private theorem p31607 : P 31607 := luc 5 [F p2 1,F p15803 1] (by decide +kernel)
private theorem p31723 : P 31723 := luc 3 [F p2 1,F p3 1,F p17 1,F p311 1] (by decide +kernel)
private theorem p31891 : P 31891 := luc 2 [F p2 1,F p3 1,F p5 1,F p1063 1] (by decide +kernel)
private theorem p32009 : P 32009 := luc 3 [F p2 3,F p4001 1] (by decide +kernel)
private theorem p32027 : P 32027 := luc 2 [F p2 1,F p67 1,F p239 1] (by decide +kernel)
private theorem p32051 : P 32051 := luc 10 [F p2 1,F p5 2,F p641 1] (by decide +kernel)
private theorem p32059 : P 32059 := luc 2 [F p2 1,F p3 2,F p13 1,F p137 1] (by decide +kernel)
private theorem p32063 : P 32063 := luc 5 [F p2 1,F p17 1,F p23 1,F p41 1] (by decide +kernel)
private theorem p32069 : P 32069 := luc 2 [F p2 2,F p8017 1] (by decide +kernel)
private theorem p32189 : P 32189 := luc 2 [F p2 2,F p13 1,F p619 1] (by decide +kernel)
private theorem p32297 : P 32297 := luc 3 [F p2 3,F p11 1,F p367 1] (by decide +kernel)
private theorem p32587 : P 32587 := luc 2 [F p2 1,F p3 1,F p5431 1] (by decide +kernel)
private theorem p32611 : P 32611 := luc 3 [F p2 1,F p3 1,F p5 1,F p1087 1] (by decide +kernel)
private theorem p32833 : P 32833 := luc 5 [F p2 6,F p3 3,F p19 1] (by decide +kernel)
private theorem p32971 : P 32971 := luc 11 [F p2 1,F p3 1,F p5 1,F p7 1,F p157 1] (by decide +kernel)
private theorem p33223 : P 33223 := luc 10 [F p2 1,F p3 1,F p7 2,F p113 1] (by decide +kernel)
private theorem p33403 : P 33403 := luc 3 [F p2 1,F p3 1,F p19 1,F p293 1] (by decide +kernel)
private theorem p33427 : P 33427 := luc 2 [F p2 1,F p3 3,F p619 1] (by decide +kernel)
private theorem p33461 : P 33461 := luc 3 [F p2 2,F p5 1,F p7 1,F p239 1] (by decide +kernel)
private theorem p33529 : P 33529 := luc 7 [F p2 3,F p3 1,F p11 1,F p127 1] (by decide +kernel)
private theorem p33851 : P 33851 := luc 2 [F p2 1,F p5 2,F p677 1] (by decide +kernel)
private theorem p34157 : P 34157 := luc 2 [F p2 2,F p8539 1] (by decide +kernel)
private theorem p34297 : P 34297 := luc 5 [F p2 3,F p3 1,F p1429 1] (by decide +kernel)
private theorem p34319 : P 34319 := luc 19 [F p2 1,F p17159 1] (by decide +kernel)
private theorem p34511 : P 34511 := luc 7 [F p2 1,F p5 1,F p7 1,F p17 1,F p29 1] (by decide +kernel)
private theorem p34589 : P 34589 := luc 2 [F p2 2,F p8647 1] (by decide +kernel)
private theorem p34631 : P 34631 := luc 7 [F p2 1,F p5 1,F p3463 1] (by decide +kernel)
private theorem p34649 : P 34649 := luc 3 [F p2 3,F p61 1,F p71 1] (by decide +kernel)
private theorem p34651 : P 34651 := luc 2 [F p2 1,F p3 2,F p5 2,F p7 1,F p11 1] (by decide +kernel)
private theorem p34877 : P 34877 := luc 2 [F p2 2,F p8719 1] (by decide +kernel)
private theorem p35051 : P 35051 := luc 2 [F p2 1,F p5 2,F p701 1] (by decide +kernel)
private theorem p35317 : P 35317 := luc 5 [F p2 2,F p3 4,F p109 1] (by decide +kernel)
private theorem p35323 : P 35323 := luc 3 [F p2 1,F p3 1,F p7 1,F p29 2] (by decide +kernel)
private theorem p35437 : P 35437 := luc 6 [F p2 2,F p3 1,F p2953 1] (by decide +kernel)
private theorem p35507 : P 35507 := luc 2 [F p2 1,F p41 1,F p433 1] (by decide +kernel)
private theorem p35509 : P 35509 := luc 2 [F p2 2,F p3 1,F p11 1,F p269 1] (by decide +kernel)
private theorem p35527 : P 35527 := luc 3 [F p2 1,F p3 1,F p31 1,F p191 1] (by decide +kernel)
private theorem p35617 : P 35617 := luc 11 [F p2 5,F p3 1,F p7 1,F p53 1] (by decide +kernel)
private theorem p36161 : P 36161 := luc 3 [F p2 6,F p5 1,F p113 1] (by decide +kernel)
private theorem p36497 : P 36497 := luc 3 [F p2 4,F p2281 1] (by decide +kernel)
private theorem p36781 : P 36781 := luc 2 [F p2 2,F p3 1,F p5 1,F p613 1] (by decide +kernel)
private theorem p36931 : P 36931 := luc 2 [F p2 1,F p3 1,F p5 1,F p1231 1] (by decide +kernel)
private theorem p37039 : P 37039 := luc 3 [F p2 1,F p3 1,F p6173 1] (by decide +kernel)
private theorem p37339 : P 37339 := luc 3 [F p2 1,F p3 1,F p7 2,F p127 1] (by decide +kernel)
private theorem p37483 : P 37483 := luc 2 [F p2 1,F p3 1,F p6247 1] (by decide +kernel)
private theorem p37511 : P 37511 := luc 11 [F p2 1,F p5 1,F p11 2,F p31 1] (by decide +kernel)
private theorem p37579 : P 37579 := luc 2 [F p2 1,F p3 1,F p6263 1] (by decide +kernel)
private theorem p37717 : P 37717 := luc 5 [F p2 2,F p3 1,F p7 1,F p449 1] (by decide +kernel)
private theorem p37747 : P 37747 := luc 3 [F p2 1,F p3 4,F p233 1] (by decide +kernel)
private theorem p37871 : P 37871 := luc 7 [F p2 1,F p5 1,F p7 1,F p541 1] (by decide +kernel)
private theorem p38053 : P 38053 := luc 5 [F p2 2,F p3 2,F p7 1,F p151 1] (by decide +kernel)
private theorem p38153 : P 38153 := luc 3 [F p2 3,F p19 1,F p251 1] (by decide +kernel)
private theorem p38167 : P 38167 := luc 3 [F p2 1,F p3 1,F p6361 1] (by decide +kernel)
private theorem p38237 : P 38237 := luc 2 [F p2 2,F p11 2,F p79 1] (by decide +kernel)
private theorem p38273 : P 38273 := luc 3 [F p2 7,F p13 1,F p23 1] (by decide +kernel)
private theorem p38287 : P 38287 := luc 7 [F p2 1,F p3 3,F p709 1] (by decide +kernel)
private theorem p38501 : P 38501 := luc 2 [F p2 2,F p5 3,F p7 1,F p11 1] (by decide +kernel)
private theorem p38791 : P 38791 := luc 6 [F p2 1,F p3 2,F p5 1,F p431 1] (by decide +kernel)
private theorem p38851 : P 38851 := luc 3 [F p2 1,F p3 1,F p5 2,F p7 1,F p37 1] (by decide +kernel)
private theorem p39119 : P 39119 := luc 11 [F p2 1,F p19559 1] (by decide +kernel)
private theorem p39133 : P 39133 := luc 5 [F p2 2,F p3 2,F p1087 1] (by decide +kernel)
private theorem p39551 : P 39551 := luc 7 [F p2 1,F p5 2,F p7 1,F p113 1] (by decide +kernel)
private theorem p39563 : P 39563 := luc 2 [F p2 1,F p131 1,F p151 1] (by decide +kernel)
private theorem p39659 : P 39659 := luc 2 [F p2 1,F p79 1,F p251 1] (by decide +kernel)
private theorem p39709 : P 39709 := luc 6 [F p2 2,F p3 2,F p1103 1] (by decide +kernel)
private theorem p39727 : P 39727 := luc 3 [F p2 1,F p3 2,F p2207 1] (by decide +kernel)
private theorem p40039 : P 40039 := luc 6 [F p2 1,F p3 1,F p6673 1] (by decide +kernel)
private theorem p40253 : P 40253 := luc 2 [F p2 2,F p29 1,F p347 1] (by decide +kernel)
private theorem p40351 : P 40351 := luc 3 [F p2 1,F p3 1,F p5 2,F p269 1] (by decide +kernel)
private theorem p40459 : P 40459 := luc 2 [F p2 1,F p3 1,F p11 1,F p613 1] (by decide +kernel)
private theorem p40823 : P 40823 := luc 5 [F p2 1,F p20411 1] (by decide +kernel)
private theorem p40841 : P 40841 := luc 3 [F p2 3,F p5 1,F p1021 1] (by decide +kernel)
private theorem p40897 : P 40897 := luc 5 [F p2 6,F p3 2,F p71 1] (by decide +kernel)
private theorem p41023 : P 41023 := luc 5 [F p2 1,F p3 2,F p43 1,F p53 1] (by decide +kernel)
private theorem p41113 : P 41113 := luc 5 [F p2 3,F p3 2,F p571 1] (by decide +kernel)
private theorem p41177 : P 41177 := luc 3 [F p2 3,F p5147 1] (by decide +kernel)
private theorem p41201 : P 41201 := luc 3 [F p2 4,F p5 2,F p103 1] (by decide +kernel)
private theorem p41269 : P 41269 := luc 2 [F p2 2,F p3 1,F p19 1,F p181 1] (by decide +kernel)
private theorem p41387 : P 41387 := luc 2 [F p2 1,F p20693 1] (by decide +kernel)
private theorem p41399 : P 41399 := luc 7 [F p2 1,F p7 1,F p2957 1] (by decide +kernel)
private theorem p41507 : P 41507 := luc 2 [F p2 1,F p20753 1] (by decide +kernel)
private theorem p41801 : P 41801 := luc 3 [F p2 3,F p5 2,F p11 1,F p19 1] (by decide +kernel)
private theorem p42089 : P 42089 := luc 3 [F p2 3,F p5261 1] (by decide +kernel)
private theorem p42131 : P 42131 := luc 2 [F p2 1,F p5 1,F p11 1,F p383 1] (by decide +kernel)
private theorem p42221 : P 42221 := luc 2 [F p2 2,F p5 1,F p2111 1] (by decide +kernel)
private theorem p42409 : P 42409 := luc 14 [F p2 3,F p3 2,F p19 1,F p31 1] (by decide +kernel)
private theorem p42451 : P 42451 := luc 3 [F p2 1,F p3 1,F p5 2,F p283 1] (by decide +kernel)
private theorem p42667 : P 42667 := luc 7 [F p2 1,F p3 1,F p13 1,F p547 1] (by decide +kernel)
private theorem p42743 : P 42743 := luc 7 [F p2 1,F p7 1,F p43 1,F p71 1] (by decide +kernel)
private theorem p42751 : P 42751 := luc 6 [F p2 1,F p3 2,F p5 3,F p19 1] (by decide +kernel)
private theorem p42863 : P 42863 := luc 5 [F p2 1,F p29 1,F p739 1] (by decide +kernel)
private theorem p42899 : P 42899 := luc 2 [F p2 1,F p89 1,F p241 1] (by decide +kernel)
private theorem p43451 : P 43451 := luc 2 [F p2 1,F p5 2,F p11 1,F p79 1] (by decide +kernel)
private theorem p43517 : P 43517 := luc 2 [F p2 2,F p11 1,F p23 1,F p43 1] (by decide +kernel)
private theorem p43661 : P 43661 := luc 2 [F p2 2,F p5 1,F p37 1,F p59 1] (by decide +kernel)
private theorem p43721 : P 43721 := luc 3 [F p2 3,F p5 1,F p1093 1] (by decide +kernel)
private theorem p43753 : P 43753 := luc 7 [F p2 3,F p3 1,F p1823 1] (by decide +kernel)
private theorem p43787 : P 43787 := luc 2 [F p2 1,F p21893 1] (by decide +kernel)
private theorem p43889 : P 43889 := luc 3 [F p2 4,F p13 1,F p211 1] (by decide +kernel)
private theorem p44053 : P 44053 := luc 2 [F p2 2,F p3 1,F p3671 1] (by decide +kernel)
private theorem p44171 : P 44171 := luc 2 [F p2 1,F p5 1,F p7 1,F p631 1] (by decide +kernel)
private theorem p44537 : P 44537 := luc 3 [F p2 3,F p19 1,F p293 1] (by decide +kernel)
private theorem p45613 : P 45613 := luc 2 [F p2 2,F p3 2,F p7 1,F p181 1] (by decide +kernel)
private theorem p45757 : P 45757 := luc 2 [F p2 2,F p3 2,F p31 1,F p41 1] (by decide +kernel)
private theorem p45869 : P 45869 := luc 2 [F p2 2,F p11467 1] (by decide +kernel)
private theorem p45943 : P 45943 := luc 6 [F p2 1,F p3 1,F p13 1,F p19 1,F p31 1] (by decide +kernel)
private theorem p45971 : P 45971 := luc 2 [F p2 1,F p5 1,F p4597 1] (by decide +kernel)
private theorem p46153 : P 46153 := luc 5 [F p2 3,F p3 2,F p641 1] (by decide +kernel)
private theorem p46559 : P 46559 := luc 7 [F p2 1,F p23279 1] (by decide +kernel)
private theorem p46679 : P 46679 := luc 17 [F p2 1,F p23339 1] (by decide +kernel)
private theorem p47353 : P 47353 := luc 5 [F p2 3,F p3 1,F p1973 1] (by decide +kernel)
private theorem p47497 : P 47497 := luc 5 [F p2 3,F p3 1,F p1979 1] (by decide +kernel)
private theorem p47507 : P 47507 := luc 2 [F p2 1,F p23753 1] (by decide +kernel)
private theorem p47713 : P 47713 := luc 10 [F p2 5,F p3 1,F p7 1,F p71 1] (by decide +kernel)
private theorem p47807 : P 47807 := luc 5 [F p2 1,F p11 1,F p41 1,F p53 1] (by decide +kernel)
private theorem p47917 : P 47917 := luc 5 [F p2 2,F p3 2,F p11 3] (by decide +kernel)
private theorem p48533 : P 48533 := luc 2 [F p2 2,F p11 1,F p1103 1] (by decide +kernel)
private theorem p49033 : P 49033 := luc 10 [F p2 3,F p3 3,F p227 1] (by decide +kernel)
private theorem p49043 : P 49043 := luc 2 [F p2 1,F p7 1,F p31 1,F p113 1] (by decide +kernel)
private theorem p49459 : P 49459 := luc 3 [F p2 1,F p3 1,F p8243 1] (by decide +kernel)
private theorem p49597 : P 49597 := luc 5 [F p2 2,F p3 1,F p4133 1] (by decide +kernel)
private theorem p49927 : P 49927 := luc 3 [F p2 1,F p3 1,F p53 1,F p157 1] (by decide +kernel)
private theorem p50053 : P 50053 := luc 2 [F p2 2,F p3 1,F p43 1,F p97 1] (by decide +kernel)
private theorem p50111 : P 50111 := luc 17 [F p2 1,F p5 1,F p5011 1] (by decide +kernel)
private theorem p50119 : P 50119 := luc 3 [F p2 1,F p3 1,F p8353 1] (by decide +kernel)
private theorem p50377 : P 50377 := luc 5 [F p2 3,F p3 1,F p2099 1] (by decide +kernel)
private theorem p50647 : P 50647 := luc 3 [F p2 1,F p3 1,F p23 1,F p367 1] (by decide +kernel)
private theorem p50683 : P 50683 := luc 2 [F p2 1,F p3 1,F p8447 1] (by decide +kernel)
private theorem p50789 : P 50789 := luc 2 [F p2 2,F p12697 1] (by decide +kernel)
private theorem p51431 : P 51431 := luc 7 [F p2 1,F p5 1,F p37 1,F p139 1] (by decide +kernel)
private theorem p51599 : P 51599 := luc 7 [F p2 1,F p25799 1] (by decide +kernel)
private theorem p51971 : P 51971 := luc 2 [F p2 1,F p5 1,F p5197 1] (by decide +kernel)
private theorem p52021 : P 52021 := luc 2 [F p2 2,F p3 2,F p5 1,F p17 2] (by decide +kernel)
private theorem p52223 : P 52223 := luc 5 [F p2 1,F p26111 1] (by decide +kernel)
private theorem p52541 : P 52541 := luc 2 [F p2 2,F p5 1,F p37 1,F p71 1] (by decide +kernel)
private theorem p52673 : P 52673 := luc 3 [F p2 6,F p823 1] (by decide +kernel)
private theorem p52747 : P 52747 := luc 3 [F p2 1,F p3 1,F p59 1,F p149 1] (by decide +kernel)
private theorem p52757 : P 52757 := luc 2 [F p2 2,F p11 2,F p109 1] (by decide +kernel)
private theorem p52817 : P 52817 := luc 3 [F p2 4,F p3301 1] (by decide +kernel)
private theorem p52951 : P 52951 := luc 3 [F p2 1,F p3 1,F p5 2,F p353 1] (by decide +kernel)
private theorem p53197 : P 53197 := luc 2 [F p2 2,F p3 1,F p11 1,F p13 1,F p31 1] (by decide +kernel)
private theorem p53377 : P 53377 := luc 5 [F p2 7,F p3 1,F p139 1] (by decide +kernel)
private theorem p53681 : P 53681 := luc 3 [F p2 4,F p5 1,F p11 1,F p61 1] (by decide +kernel)
private theorem p53693 : P 53693 := luc 2 [F p2 2,F p31 1,F p433 1] (by decide +kernel)
private theorem p54091 : P 54091 := luc 3 [F p2 1,F p3 2,F p5 1,F p601 1] (by decide +kernel)
private theorem p54443 : P 54443 := luc 2 [F p2 1,F p163 1,F p167 1] (by decide +kernel)
private theorem p54499 : P 54499 := luc 3 [F p2 1,F p3 1,F p31 1,F p293 1] (by decide +kernel)
private theorem p54521 : P 54521 := luc 3 [F p2 3,F p5 1,F p29 1,F p47 1] (by decide +kernel)
private theorem p54617 : P 54617 := luc 3 [F p2 3,F p6827 1] (by decide +kernel)
private theorem p54959 : P 54959 := luc 7 [F p2 1,F p27479 1] (by decide +kernel)
private theorem p55001 : P 55001 := luc 3 [F p2 3,F p5 4,F p11 1] (by decide +kernel)
private theorem p55337 : P 55337 := luc 3 [F p2 3,F p6917 1] (by decide +kernel)
private theorem p55373 : P 55373 := luc 2 [F p2 2,F p109 1,F p127 1] (by decide +kernel)
private theorem p55897 : P 55897 := luc 5 [F p2 3,F p3 1,F p17 1,F p137 1] (by decide +kernel)
private theorem p55927 : P 55927 := luc 3 [F p2 1,F p3 2,F p13 1,F p239 1] (by decide +kernel)
private theorem p56333 : P 56333 := luc 2 [F p2 2,F p14083 1] (by decide +kernel)
private theorem p56437 : P 56437 := luc 2 [F p2 2,F p3 1,F p4703 1] (by decide +kernel)
private theorem p56813 : P 56813 := luc 3 [F p2 2,F p7 1,F p2029 1] (by decide +kernel)
private theorem p56891 : P 56891 := luc 2 [F p2 1,F p5 1,F p5689 1] (by decide +kernel)
private theorem p57047 : P 57047 := luc 7 [F p2 1,F p11 1,F p2593 1] (by decide +kernel)
private theorem p57329 : P 57329 := luc 3 [F p2 4,F p3583 1] (by decide +kernel)
private theorem p57859 : P 57859 := luc 2 [F p2 1,F p3 1,F p9643 1] (by decide +kernel)
private theorem p58199 : P 58199 := luc 7 [F p2 1,F p7 1,F p4157 1] (by decide +kernel)
private theorem p58393 : P 58393 := luc 5 [F p2 3,F p3 2,F p811 1] (by decide +kernel)
private theorem p58403 : P 58403 := luc 2 [F p2 1,F p29201 1] (by decide +kernel)
private theorem p58441 : P 58441 := luc 13 [F p2 3,F p3 1,F p5 1,F p487 1] (by decide +kernel)
private theorem p58711 : P 58711 := luc 6 [F p2 1,F p3 1,F p5 1,F p19 1,F p103 1] (by decide +kernel)
private theorem p58733 : P 58733 := luc 2 [F p2 2,F p14683 1] (by decide +kernel)
private theorem p59197 : P 59197 := luc 2 [F p2 2,F p3 1,F p4933 1] (by decide +kernel)
private theorem p59651 : P 59651 := luc 2 [F p2 1,F p5 2,F p1193 1] (by decide +kernel)
private theorem p60013 : P 60013 := luc 6 [F p2 2,F p3 2,F p1667 1] (by decide +kernel)
private theorem p60017 : P 60017 := luc 3 [F p2 4,F p11 2,F p31 1] (by decide +kernel)
private theorem p60083 : P 60083 := luc 2 [F p2 1,F p11 1,F p2731 1] (by decide +kernel)
private theorem p60251 : P 60251 := luc 6 [F p2 1,F p5 3,F p241 1] (by decide +kernel)
private theorem p60383 : P 60383 := luc 5 [F p2 1,F p7 1,F p19 1,F p227 1] (by decide +kernel)
private theorem p60733 : P 60733 := luc 2 [F p2 2,F p3 2,F p7 1,F p241 1] (by decide +kernel)
private theorem p61297 : P 61297 := luc 7 [F p2 4,F p3 1,F p1277 1] (by decide +kernel)
private theorem p61343 : P 61343 := luc 5 [F p2 1,F p30671 1] (by decide +kernel)
private theorem p61463 : P 61463 := luc 5 [F p2 1,F p79 1,F p389 1] (by decide +kernel)
private theorem p62099 : P 62099 := luc 2 [F p2 1,F p61 1,F p509 1] (by decide +kernel)
private theorem p62903 : P 62903 := luc 5 [F p2 1,F p7 1,F p4493 1] (by decide +kernel)
private theorem p63799 : P 63799 := luc 6 [F p2 1,F p3 1,F p7 3,F p31 1] (by decide +kernel)
private theorem p63929 : P 63929 := luc 3 [F p2 3,F p61 1,F p131 1] (by decide +kernel)
private theorem p64019 : P 64019 := luc 2 [F p2 1,F p32009 1] (by decide +kernel)
private theorem p64301 : P 64301 := luc 2 [F p2 2,F p5 2,F p643 1] (by decide +kernel)
private theorem p64871 : P 64871 := luc 7 [F p2 1,F p5 1,F p13 1,F p499 1] (by decide +kernel)
private theorem p65011 : P 65011 := luc 2 [F p2 1,F p3 1,F p5 1,F p11 1,F p197 1] (by decide +kernel)
private theorem p65203 : P 65203 := luc 2 [F p2 1,F p3 1,F p10867 1] (by decide +kernel)
private theorem p65657 : P 65657 := luc 3 [F p2 3,F p29 1,F p283 1] (by decide +kernel)
private theorem p66809 : P 66809 := luc 6 [F p2 3,F p7 1,F p1193 1] (by decide +kernel)
private theorem p67819 : P 67819 := luc 10 [F p2 1,F p3 1,F p89 1,F p127 1] (by decide +kernel)
private theorem p67939 : P 67939 := luc 3 [F p2 1,F p3 1,F p13 2,F p67 1] (by decide +kernel)
private theorem p68111 : P 68111 := luc 7 [F p2 1,F p5 1,F p7 2,F p139 1] (by decide +kernel)
private theorem p68639 : P 68639 := luc 7 [F p2 1,F p34319 1] (by decide +kernel)
private theorem p68659 : P 68659 := luc 2 [F p2 1,F p3 1,F p11443 1] (by decide +kernel)
private theorem p69143 : P 69143 := luc 5 [F p2 1,F p181 1,F p191 1] (by decide +kernel)
private theorem p69191 : P 69191 := luc 11 [F p2 1,F p5 1,F p11 1,F p17 1,F p37 1] (by decide +kernel)
private theorem p69341 : P 69341 := luc 3 [F p2 2,F p5 1,F p3467 1] (by decide +kernel)
private theorem p69761 : P 69761 := luc 3 [F p2 7,F p5 1,F p109 1] (by decide +kernel)
private theorem p69821 : P 69821 := luc 7 [F p2 2,F p5 1,F p3491 1] (by decide +kernel)
private theorem p70019 : P 70019 := luc 6 [F p2 1,F p13 1,F p2693 1] (by decide +kernel)
private theorem p70067 : P 70067 := luc 2 [F p2 1,F p53 1,F p661 1] (by decide +kernel)
private theorem p70321 : P 70321 := luc 7 [F p2 4,F p3 1,F p5 1,F p293 1] (by decide +kernel)
private theorem p70379 : P 70379 := luc 6 [F p2 1,F p7 1,F p11 1,F p457 1] (by decide +kernel)
private theorem p70823 : P 70823 := luc 5 [F p2 1,F p17 1,F p2083 1] (by decide +kernel)
private theorem p70949 : P 70949 := luc 2 [F p2 2,F p17737 1] (by decide +kernel)
private theorem p70997 : P 70997 := luc 2 [F p2 2,F p17749 1] (by decide +kernel)
private theorem p71171 : P 71171 := luc 2 [F p2 1,F p5 1,F p11 1,F p647 1] (by decide +kernel)
private theorem p71317 : P 71317 := luc 2 [F p2 2,F p3 2,F p7 1,F p283 1] (by decide +kernel)
private theorem p71329 : P 71329 := luc 7 [F p2 5,F p3 1,F p743 1] (by decide +kernel)
private theorem p71549 : P 71549 := luc 2 [F p2 2,F p31 1,F p577 1] (by decide +kernel)
private theorem p71551 : P 71551 := luc 6 [F p2 1,F p3 3,F p5 2,F p53 1] (by decide +kernel)
private theorem p71633 : P 71633 := luc 3 [F p2 4,F p11 2,F p37 1] (by decide +kernel)
private theorem p71647 : P 71647 := luc 3 [F p2 1,F p3 1,F p11941 1] (by decide +kernel)
private theorem p71789 : P 71789 := luc 2 [F p2 2,F p131 1,F p137 1] (by decide +kernel)
private theorem p73309 : P 73309 := luc 2 [F p2 2,F p3 1,F p41 1,F p149 1] (by decide +kernel)
private theorem p73939 : P 73939 := luc 2 [F p2 1,F p3 1,F p12323 1] (by decide +kernel)
private theorem p74357 : P 74357 := luc 2 [F p2 2,F p29 1,F p641 1] (by decide +kernel)
private theorem p74611 : P 74611 := luc 2 [F p2 1,F p3 2,F p5 1,F p829 1] (by decide +kernel)
private theorem p75133 : P 75133 := luc 2 [F p2 2,F p3 2,F p2087 1] (by decide +kernel)
private theorem p75167 : P 75167 := luc 5 [F p2 1,F p7 2,F p13 1,F p59 1] (by decide +kernel)
private theorem p75407 : P 75407 := luc 5 [F p2 1,F p37 1,F p1019 1] (by decide +kernel)
private theorem p75979 : P 75979 := luc 2 [F p2 1,F p3 4,F p7 1,F p67 1] (by decide +kernel)
private theorem p76147 : P 76147 := luc 2 [F p2 1,F p3 1,F p7 3,F p37 1] (by decide +kernel)
private theorem p76541 : P 76541 := luc 2 [F p2 2,F p5 1,F p43 1,F p89 1] (by decide +kernel)
private theorem p77003 : P 77003 := luc 2 [F p2 1,F p38501 1] (by decide +kernel)
private theorem p77267 : P 77267 := luc 2 [F p2 1,F p7 1,F p5519 1] (by decide +kernel)
private theorem p77713 : P 77713 := luc 7 [F p2 4,F p3 1,F p1619 1] (by decide +kernel)
private theorem p78623 : P 78623 := luc 5 [F p2 1,F p19 1,F p2069 1] (by decide +kernel)
private theorem p78889 : P 78889 := luc 11 [F p2 3,F p3 1,F p19 1,F p173 1] (by decide +kernel)
private theorem p78893 : P 78893 := luc 2 [F p2 2,F p11 2,F p163 1] (by decide +kernel)
private theorem p79181 : P 79181 := luc 2 [F p2 2,F p5 1,F p37 1,F p107 1] (by decide +kernel)
private theorem p79657 : P 79657 := luc 5 [F p2 3,F p3 1,F p3319 1] (by decide +kernel)
private theorem p79691 : P 79691 := luc 10 [F p2 1,F p5 1,F p13 1,F p613 1] (by decide +kernel)
private theorem p80071 : P 80071 := luc 3 [F p2 1,F p3 1,F p5 1,F p17 1,F p157 1] (by decide +kernel)
private theorem p80141 : P 80141 := luc 2 [F p2 2,F p5 1,F p4007 1] (by decide +kernel)
private theorem p80897 : P 80897 := luc 3 [F p2 10,F p79 1] (by decide +kernel)
private theorem p81071 : P 81071 := luc 7 [F p2 1,F p5 1,F p11 2,F p67 1] (by decide +kernel)
private theorem p81233 : P 81233 := luc 3 [F p2 4,F p5077 1] (by decide +kernel)
private theorem p81331 : P 81331 := luc 12 [F p2 1,F p3 1,F p5 1,F p2711 1] (by decide +kernel)
private theorem p81967 : P 81967 := luc 5 [F p2 1,F p3 1,F p19 1,F p719 1] (by decide +kernel)
private theorem p82051 : P 82051 := luc 2 [F p2 1,F p3 1,F p5 2,F p547 1] (by decide +kernel)
private theorem p82207 : P 82207 := luc 3 [F p2 1,F p3 2,F p4567 1] (by decide +kernel)
private theorem p83089 : P 83089 := luc 7 [F p2 4,F p3 2,F p577 1] (by decide +kernel)
private theorem p83857 : P 83857 := luc 5 [F p2 4,F p3 1,F p1747 1] (by decide +kernel)
private theorem p83903 : P 83903 := luc 5 [F p2 1,F p7 1,F p13 1,F p461 1] (by decide +kernel)
private theorem p83921 : P 83921 := luc 3 [F p2 4,F p5 1,F p1049 1] (by decide +kernel)
private theorem p84067 : P 84067 := luc 2 [F p2 1,F p3 1,F p14011 1] (by decide +kernel)
private theorem p84263 : P 84263 := luc 5 [F p2 1,F p42131 1] (by decide +kernel)
private theorem p84713 : P 84713 := luc 3 [F p2 3,F p10589 1] (by decide +kernel)
private theorem p84809 : P 84809 := luc 3 [F p2 3,F p10601 1] (by decide +kernel)
private theorem p84859 : P 84859 := luc 2 [F p2 1,F p3 1,F p14143 1] (by decide +kernel)
private theorem p85049 : P 85049 := luc 3 [F p2 3,F p10631 1] (by decide +kernel)
private theorem p85627 : P 85627 := luc 2 [F p2 1,F p3 2,F p67 1,F p71 1] (by decide +kernel)
private theorem p85733 : P 85733 := luc 2 [F p2 2,F p21433 1] (by decide +kernel)
private theorem p86111 : P 86111 := luc 11 [F p2 1,F p5 1,F p79 1,F p109 1] (by decide +kernel)
private theorem p86291 : P 86291 := luc 2 [F p2 1,F p5 1,F p8629 1] (by decide +kernel)
private theorem p86461 : P 86461 := luc 2 [F p2 2,F p3 1,F p5 1,F p11 1,F p131 1] (by decide +kernel)
private theorem p86959 : P 86959 := luc 3 [F p2 1,F p3 2,F p4831 1] (by decide +kernel)
private theorem p87179 : P 87179 := luc 2 [F p2 1,F p7 1,F p13 1,F p479 1] (by decide +kernel)
private theorem p87517 : P 87517 := luc 2 [F p2 2,F p3 2,F p11 1,F p13 1,F p17 1] (by decide +kernel)
private theorem p87797 : P 87797 := luc 2 [F p2 2,F p47 1,F p467 1] (by decide +kernel)
private theorem p88337 : P 88337 := luc 3 [F p2 4,F p5521 1] (by decide +kernel)
private theorem p88801 : P 88801 := luc 7 [F p2 5,F p3 1,F p5 2,F p37 1] (by decide +kernel)
private theorem p88969 : P 88969 := luc 7 [F p2 3,F p3 1,F p11 1,F p337 1] (by decide +kernel)
private theorem p89381 : P 89381 := luc 2 [F p2 2,F p5 1,F p41 1,F p109 1] (by decide +kernel)
private theorem p89597 : P 89597 := luc 2 [F p2 2,F p13 1,F p1723 1] (by decide +kernel)
private theorem p89767 : P 89767 := luc 3 [F p2 1,F p3 2,F p4987 1] (by decide +kernel)
private theorem p89963 : P 89963 := luc 2 [F p2 1,F p31 1,F p1451 1] (by decide +kernel)
private theorem p91453 : P 91453 := luc 6 [F p2 2,F p3 1,F p7621 1] (by decide +kernel)
private theorem p91943 : P 91943 := luc 5 [F p2 1,F p45971 1] (by decide +kernel)
private theorem p92269 : P 92269 := luc 10 [F p2 2,F p3 2,F p11 1,F p233 1] (by decide +kernel)
private theorem p92489 : P 92489 := luc 3 [F p2 3,F p11 1,F p1051 1] (by decide +kernel)
private theorem p92693 : P 92693 := luc 2 [F p2 2,F p23173 1] (by decide +kernel)
private theorem p93307 : P 93307 := luc 2 [F p2 1,F p3 1,F p15551 1] (by decide +kernel)
private theorem p93463 : P 93463 := luc 3 [F p2 1,F p3 1,F p37 1,F p421 1] (by decide +kernel)
private theorem p94033 : P 94033 := luc 15 [F p2 4,F p3 2,F p653 1] (by decide +kernel)
private theorem p94253 : P 94253 := luc 2 [F p2 2,F p23563 1] (by decide +kernel)
private theorem p94873 : P 94873 := luc 5 [F p2 3,F p3 1,F p59 1,F p67 1] (by decide +kernel)
private theorem p96211 : P 96211 := luc 2 [F p2 1,F p3 2,F p5 1,F p1069 1] (by decide +kernel)
private theorem p96269 : P 96269 := luc 2 [F p2 2,F p41 1,F p587 1] (by decide +kernel)
private theorem p97001 : P 97001 := luc 3 [F p2 3,F p5 3,F p97 1] (by decide +kernel)
private theorem p97103 : P 97103 := luc 5 [F p2 1,F p47 1,F p1033 1] (by decide +kernel)
private theorem p97387 : P 97387 := luc 2 [F p2 1,F p3 1,F p16231 1] (by decide +kernel)
private theorem p97931 : P 97931 := luc 2 [F p2 1,F p5 1,F p7 1,F p1399 1] (by decide +kernel)
private theorem p99103 : P 99103 := luc 3 [F p2 1,F p3 1,F p83 1,F p199 1] (by decide +kernel)
private theorem p99149 : P 99149 := luc 2 [F p2 2,F p7 1,F p3541 1] (by decide +kernel)
private theorem p99257 : P 99257 := luc 3 [F p2 3,F p19 1,F p653 1] (by decide +kernel)
private theorem p99289 : P 99289 := luc 26 [F p2 3,F p3 2,F p7 1,F p197 1] (by decide +kernel)
private theorem p99817 : P 99817 := luc 5 [F p2 3,F p3 1,F p4159 1] (by decide +kernel)
private theorem p100519 : P 100519 := luc 6 [F p2 1,F p3 1,F p11 1,F p1523 1] (by decide +kernel)
private theorem p101723 : P 101723 := luc 2 [F p2 1,F p181 1,F p281 1] (by decide +kernel)
private theorem p102101 : P 102101 := luc 2 [F p2 2,F p5 2,F p1021 1] (by decide +kernel)
private theorem p102451 : P 102451 := luc 3 [F p2 1,F p3 1,F p5 2,F p683 1] (by decide +kernel)
private theorem p102611 : P 102611 := luc 2 [F p2 1,F p5 1,F p31 1,F p331 1] (by decide +kernel)
private theorem p102673 : P 102673 := luc 5 [F p2 4,F p3 2,F p23 1,F p31 1] (by decide +kernel)
private theorem p103349 : P 103349 := luc 3 [F p2 2,F p7 1,F p3691 1] (by decide +kernel)
private theorem p103357 : P 103357 := luc 6 [F p2 2,F p3 4,F p11 1,F p29 1] (by decide +kernel)
private theorem p104399 : P 104399 := luc 7 [F p2 1,F p7 1,F p7457 1] (by decide +kernel)
private theorem p105817 : P 105817 := luc 5 [F p2 3,F p3 1,F p4409 1] (by decide +kernel)
private theorem p106669 : P 106669 := luc 19 [F p2 2,F p3 2,F p2963 1] (by decide +kernel)
private theorem p108233 : P 108233 := luc 3 [F p2 3,F p83 1,F p163 1] (by decide +kernel)
private theorem p108761 : P 108761 := luc 3 [F p2 3,F p5 1,F p2719 1] (by decide +kernel)
private theorem p108887 : P 108887 := luc 5 [F p2 1,F p54443 1] (by decide +kernel)
private theorem p109391 : P 109391 := luc 7 [F p2 1,F p5 1,F p10939 1] (by decide +kernel)
private theorem p109481 : P 109481 := luc 3 [F p2 3,F p5 1,F p7 1,F p17 1,F p23 1] (by decide +kernel)
private theorem p109673 : P 109673 := luc 3 [F p2 3,F p13709 1] (by decide +kernel)
private theorem p109919 : P 109919 := luc 17 [F p2 1,F p54959 1] (by decide +kernel)
private theorem p110083 : P 110083 := luc 2 [F p2 1,F p3 1,F p7 1,F p2621 1] (by decide +kernel)
private theorem p110269 : P 110269 := luc 2 [F p2 2,F p3 3,F p1021 1] (by decide +kernel)
private theorem p110641 : P 110641 := luc 13 [F p2 4,F p3 1,F p5 1,F p461 1] (by decide +kernel)
private theorem p110711 : P 110711 := luc 17 [F p2 1,F p5 1,F p11071 1] (by decide +kernel)
private theorem p112603 : P 112603 := luc 2 [F p2 1,F p3 1,F p7 2,F p383 1] (by decide +kernel)
private theorem p113189 : P 113189 := luc 2 [F p2 2,F p28297 1] (by decide +kernel)
private theorem p113209 : P 113209 := luc 7 [F p2 3,F p3 1,F p53 1,F p89 1] (by decide +kernel)
private theorem p114689 : P 114689 := luc 3 [F p2 14,F p7 1] (by decide +kernel)
private theorem p114883 : P 114883 := luc 2 [F p2 1,F p3 1,F p41 1,F p467 1] (by decide +kernel)
private theorem p115117 : P 115117 := luc 2 [F p2 2,F p3 1,F p53 1,F p181 1] (by decide +kernel)
private theorem p115903 : P 115903 := luc 3 [F p2 1,F p3 2,F p47 1,F p137 1] (by decide +kernel)
private theorem p117977 : P 117977 := luc 3 [F p2 3,F p14747 1] (by decide +kernel)
private theorem p118253 : P 118253 := luc 3 [F p2 2,F p17 1,F p37 1,F p47 1] (by decide +kernel)
private theorem p118423 : P 118423 := luc 3 [F p2 1,F p3 4,F p17 1,F p43 1] (by decide +kernel)
private theorem p118471 : P 118471 := luc 3 [F p2 1,F p3 1,F p5 1,F p11 1,F p359 1] (by decide +kernel)
private theorem p118709 : P 118709 := luc 2 [F p2 2,F p59 1,F p503 1] (by decide +kernel)
private theorem p119297 : P 119297 := luc 3 [F p2 9,F p233 1] (by decide +kernel)
private theorem p119563 : P 119563 := luc 2 [F p2 1,F p3 1,F p19927 1] (by decide +kernel)
private theorem p120167 : P 120167 := luc 5 [F p2 1,F p60083 1] (by decide +kernel)
private theorem p120689 : P 120689 := luc 3 [F p2 4,F p19 1,F p397 1] (by decide +kernel)
private theorem p121333 : P 121333 := luc 5 [F p2 2,F p3 1,F p10111 1] (by decide +kernel)
private theorem p121661 : P 121661 := luc 2 [F p2 2,F p5 1,F p7 1,F p11 1,F p79 1] (by decide +kernel)
private theorem p122209 : P 122209 := luc 7 [F p2 5,F p3 1,F p19 1,F p67 1] (by decide +kernel)
private theorem p123017 : P 123017 := luc 3 [F p2 3,F p15377 1] (by decide +kernel)
private theorem p123269 : P 123269 := luc 2 [F p2 2,F p30817 1] (by decide +kernel)
private theorem p123973 : P 123973 := luc 2 [F p2 2,F p3 1,F p10331 1] (by decide +kernel)
private theorem p123989 : P 123989 := luc 2 [F p2 2,F p139 1,F p223 1] (by decide +kernel)
private theorem p124199 : P 124199 := luc 11 [F p2 1,F p62099 1] (by decide +kernel)
private theorem p124493 : P 124493 := luc 2 [F p2 2,F p31123 1] (by decide +kernel)
private theorem p124721 : P 124721 := luc 3 [F p2 4,F p5 1,F p1559 1] (by decide +kernel)
private theorem p125407 : P 125407 := luc 3 [F p2 1,F p3 2,F p6967 1] (by decide +kernel)
private theorem p126739 : P 126739 := luc 2 [F p2 1,F p3 3,F p2347 1] (by decide +kernel)
private theorem p127709 : P 127709 := luc 2 [F p2 2,F p7 1,F p4561 1] (by decide +kernel)
private theorem p128237 : P 128237 := luc 2 [F p2 2,F p32059 1] (by decide +kernel)
private theorem p128377 : P 128377 := luc 5 [F p2 3,F p3 2,F p1783 1] (by decide +kernel)
private theorem p129097 : P 129097 := luc 5 [F p2 3,F p3 2,F p11 1,F p163 1] (by decide +kernel)
private theorem p130349 : P 130349 := luc 2 [F p2 2,F p32587 1] (by decide +kernel)
private theorem p130987 : P 130987 := luc 5 [F p2 1,F p3 2,F p19 1,F p383 1] (by decide +kernel)
private theorem p131441 : P 131441 := luc 3 [F p2 4,F p5 1,F p31 1,F p53 1] (by decide +kernel)
private theorem p132667 : P 132667 := luc 5 [F p2 1,F p3 1,F p22111 1] (by decide +kernel)
private theorem p133201 : P 133201 := luc 11 [F p2 4,F p3 2,F p5 2,F p37 1] (by decide +kernel)
private theorem p133709 : P 133709 := luc 2 [F p2 2,F p33427 1] (by decide +kernel)
private theorem p134291 : P 134291 := luc 2 [F p2 1,F p5 1,F p13 1,F p1033 1] (by decide +kernel)
private theorem p135781 : P 135781 := luc 6 [F p2 2,F p3 1,F p5 1,F p31 1,F p73 1] (by decide +kernel)
private theorem p136361 : P 136361 := luc 6 [F p2 3,F p5 1,F p7 1,F p487 1] (by decide +kernel)
private theorem p136379 : P 136379 := luc 6 [F p2 1,F p11 1,F p6199 1] (by decide +kernel)
private theorem p137387 : P 137387 := luc 2 [F p2 1,F p73 1,F p941 1] (by decide +kernel)
private theorem p137909 : P 137909 := luc 2 [F p2 2,F p23 1,F p1499 1] (by decide +kernel)
private theorem p139393 : P 139393 := luc 10 [F p2 7,F p3 2,F p11 2] (by decide +kernel)
private theorem p140639 : P 140639 := luc 7 [F p2 1,F p19 1,F p3701 1] (by decide +kernel)
private theorem p140759 : P 140759 := luc 11 [F p2 1,F p70379 1] (by decide +kernel)
private theorem p141601 : P 141601 := luc 7 [F p2 5,F p3 1,F p5 2,F p59 1] (by decide +kernel)
private theorem p142873 : P 142873 := luc 5 [F p2 3,F p3 1,F p5953 1] (by decide +kernel)
private theorem p146381 : P 146381 := luc 2 [F p2 2,F p5 1,F p13 1,F p563 1] (by decide +kernel)
private theorem p146857 : P 146857 := luc 5 [F p2 3,F p3 1,F p29 1,F p211 1] (by decide +kernel)
private theorem p146977 : P 146977 := luc 5 [F p2 5,F p3 1,F p1531 1] (by decide +kernel)
private theorem p147583 : P 147583 := luc 5 [F p2 1,F p3 4,F p911 1] (by decide +kernel)
private theorem p148079 : P 148079 := luc 7 [F p2 1,F p7 2,F p1511 1] (by decide +kernel)
private theorem p149257 : P 149257 := luc 5 [F p2 3,F p3 3,F p691 1] (by decide +kernel)
private theorem p149309 : P 149309 := luc 2 [F p2 2,F p163 1,F p229 1] (by decide +kernel)
private theorem p150989 : P 150989 := luc 2 [F p2 2,F p37747 1] (by decide +kernel)
private theorem p151451 : P 151451 := luc 2 [F p2 1,F p5 2,F p13 1,F p233 1] (by decide +kernel)
private theorem p151483 : P 151483 := luc 3 [F p2 1,F p3 1,F p25247 1] (by decide +kernel)
private theorem p152213 : P 152213 := luc 2 [F p2 2,F p38053 1] (by decide +kernel)
private theorem p152833 : P 152833 := luc 5 [F p2 8,F p3 1,F p199 1] (by decide +kernel)
private theorem p153107 : P 153107 := luc 2 [F p2 1,F p37 1,F p2069 1] (by decide +kernel)
private theorem p153841 : P 153841 := luc 11 [F p2 4,F p3 1,F p5 1,F p641 1] (by decide +kernel)
private theorem p156241 : P 156241 := luc 11 [F p2 4,F p3 2,F p5 1,F p7 1,F p31 1] (by decide +kernel)
private theorem p156679 : P 156679 := luc 3 [F p2 1,F p3 1,F p26113 1] (by decide +kernel)
private theorem p157141 : P 157141 := luc 2 [F p2 2,F p3 4,F p5 1,F p97 1] (by decide +kernel)
private theorem p157181 : P 157181 := luc 2 [F p2 2,F p5 1,F p29 1,F p271 1] (by decide +kernel)
private theorem p157247 : P 157247 := luc 5 [F p2 1,F p78623 1] (by decide +kernel)
private theorem p158981 : P 158981 := luc 2 [F p2 2,F p5 1,F p7949 1] (by decide +kernel)
private theorem p159113 : P 159113 := luc 3 [F p2 3,F p19889 1] (by decide +kernel)
private theorem p159521 : P 159521 := luc 3 [F p2 5,F p5 1,F p997 1] (by decide +kernel)
private theorem p159773 : P 159773 := luc 2 [F p2 2,F p59 1,F p677 1] (by decide +kernel)
private theorem p160091 : P 160091 := luc 7 [F p2 1,F p5 1,F p7 1,F p2287 1] (by decide +kernel)
private theorem p160183 : P 160183 := luc 3 [F p2 1,F p3 2,F p11 1,F p809 1] (by decide +kernel)
private theorem p161159 : P 161159 := luc 11 [F p2 1,F p19 1,F p4241 1] (by decide +kernel)
private theorem p162577 : P 162577 := luc 5 [F p2 4,F p3 2,F p1129 1] (by decide +kernel)
private theorem p162739 : P 162739 := luc 2 [F p2 1,F p3 2,F p9041 1] (by decide +kernel)
private theorem p162751 : P 162751 := luc 3 [F p2 1,F p3 1,F p5 3,F p7 1,F p31 1] (by decide +kernel)
private theorem p165181 : P 165181 := luc 2 [F p2 2,F p3 1,F p5 1,F p2753 1] (by decide +kernel)
private theorem p165397 : P 165397 := luc 2 [F p2 2,F p3 1,F p7 1,F p11 1,F p179 1] (by decide +kernel)
private theorem p166013 : P 166013 := luc 2 [F p2 2,F p7 3,F p11 2] (by decide +kernel)
private theorem p166081 : P 166081 := luc 19 [F p2 6,F p3 1,F p5 1,F p173 1] (by decide +kernel)
private theorem p166301 : P 166301 := luc 2 [F p2 2,F p5 2,F p1663 1] (by decide +kernel)
private theorem p167759 : P 167759 := luc 7 [F p2 1,F p37 1,F p2267 1] (by decide +kernel)
private theorem p168449 : P 168449 := luc 3 [F p2 9,F p7 1,F p47 1] (by decide +kernel)
private theorem p168697 : P 168697 := luc 5 [F p2 3,F p3 3,F p11 1,F p71 1] (by decide +kernel)
private theorem p169409 : P 169409 := luc 3 [F p2 6,F p2647 1] (by decide +kernel)
private theorem p170669 : P 170669 := luc 2 [F p2 2,F p42667 1] (by decide +kernel)
private theorem p170857 : P 170857 := luc 15 [F p2 3,F p3 3,F p7 1,F p113 1] (by decide +kernel)
private theorem p171329 : P 171329 := luc 3 [F p2 6,F p2677 1] (by decide +kernel)
private theorem p172223 : P 172223 := luc 5 [F p2 1,F p86111 1] (by decide +kernel)
private theorem p172721 : P 172721 := luc 3 [F p2 4,F p5 1,F p17 1,F p127 1] (by decide +kernel)
private theorem p173357 : P 173357 := luc 2 [F p2 2,F p19 1,F p2281 1] (by decide +kernel)
private theorem p175453 : P 175453 := luc 5 [F p2 2,F p3 1,F p14621 1] (by decide +kernel)
private theorem p177601 : P 177601 := luc 11 [F p2 6,F p3 1,F p5 2,F p37 1] (by decide +kernel)
private theorem p177763 : P 177763 := luc 2 [F p2 1,F p3 1,F p13 1,F p43 1,F p53 1] (by decide +kernel)
private theorem p177913 : P 177913 := luc 11 [F p2 3,F p3 2,F p7 1,F p353 1] (by decide +kernel)
private theorem p178939 : P 178939 := luc 2 [F p2 1,F p3 2,F p9941 1] (by decide +kernel)
private theorem p180779 : P 180779 := luc 6 [F p2 1,F p13 1,F p17 1,F p409 1] (by decide +kernel)
private theorem p182141 : P 182141 := luc 2 [F p2 2,F p5 1,F p7 1,F p1301 1] (by decide +kernel)
private theorem p182297 : P 182297 := luc 3 [F p2 3,F p22787 1] (by decide +kernel)
private theorem p182453 : P 182453 := luc 2 [F p2 2,F p45613 1] (by decide +kernel)
private theorem p183919 : P 183919 := luc 3 [F p2 1,F p3 1,F p7 1,F p29 1,F p151 1] (by decide +kernel)
private theorem p186157 : P 186157 := luc 5 [F p2 2,F p3 2,F p5171 1] (by decide +kernel)
private theorem p187631 : P 187631 := luc 11 [F p2 1,F p5 1,F p29 1,F p647 1] (by decide +kernel)
private theorem p190573 : P 190573 := luc 6 [F p2 2,F p3 1,F p15881 1] (by decide +kernel)
private theorem p191251 : P 191251 := luc 10 [F p2 1,F p3 2,F p5 4,F p17 1] (by decide +kernel)
private theorem p192347 : P 192347 := luc 2 [F p2 1,F p7 1,F p11 1,F p1249 1] (by decide +kernel)
private theorem p192539 : P 192539 := luc 2 [F p2 1,F p96269 1] (by decide +kernel)
private theorem p192991 : P 192991 := luc 6 [F p2 1,F p3 1,F p5 1,F p7 1,F p919 1] (by decide +kernel)
private theorem p193957 : P 193957 := luc 5 [F p2 2,F p3 1,F p7 1,F p2309 1] (by decide +kernel)
private theorem p194003 : P 194003 := luc 2 [F p2 1,F p97001 1] (by decide +kernel)
private theorem p194309 : P 194309 := luc 2 [F p2 2,F p31 1,F p1567 1] (by decide +kernel)
private theorem p196003 : P 196003 := luc 3 [F p2 1,F p3 2,F p10889 1] (by decide +kernel)
private theorem p196613 : P 196613 := luc 2 [F p2 2,F p13 1,F p19 1,F p199 1] (by decide +kernel)
private theorem p197341 : P 197341 := luc 2 [F p2 2,F p3 1,F p5 1,F p11 1,F p13 1,F p23 1] (by decide +kernel)
private theorem p198929 : P 198929 := luc 3 [F p2 4,F p12433 1] (by decide +kernel)
private theorem p199337 : P 199337 := luc 3 [F p2 3,F p24917 1] (by decide +kernel)
private theorem p200159 : P 200159 := luc 7 [F p2 1,F p7 1,F p17 1,F p29 2] (by decide +kernel)
private theorem p201953 : P 201953 := luc 3 [F p2 5,F p6311 1] (by decide +kernel)
private theorem p202409 : P 202409 := luc 3 [F p2 3,F p25301 1] (by decide +kernel)
private theorem p203921 : P 203921 := luc 3 [F p2 4,F p5 1,F p2549 1] (by decide +kernel)
private theorem p204397 : P 204397 := luc 5 [F p2 2,F p3 1,F p17033 1] (by decide +kernel)
private theorem p205097 : P 205097 := luc 3 [F p2 3,F p31 1,F p827 1] (by decide +kernel)
private theorem p205991 : P 205991 := luc 7 [F p2 1,F p5 1,F p20599 1] (by decide +kernel)
private theorem p206249 : P 206249 := luc 3 [F p2 3,F p7 1,F p29 1,F p127 1] (by decide +kernel)
private theorem p206407 : P 206407 := luc 5 [F p2 1,F p3 2,F p11467 1] (by decide +kernel)
private theorem p206699 : P 206699 := luc 2 [F p2 1,F p103349 1] (by decide +kernel)
private theorem p208493 : P 208493 := luc 2 [F p2 2,F p47 1,F p1109 1] (by decide +kernel)
private theorem p208699 : P 208699 := luc 3 [F p2 1,F p3 1,F p7 1,F p4969 1] (by decide +kernel)
private theorem p208961 : P 208961 := luc 3 [F p2 6,F p5 1,F p653 1] (by decide +kernel)
private theorem p209371 : P 209371 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p997 1] (by decide +kernel)
private theorem p210421 : P 210421 := luc 6 [F p2 2,F p3 2,F p5 1,F p7 1,F p167 1] (by decide +kernel)
private theorem p211241 : P 211241 := luc 3 [F p2 3,F p5 1,F p5281 1] (by decide +kernel)
private theorem p212461 : P 212461 := luc 6 [F p2 2,F p3 1,F p5 1,F p3541 1] (by decide +kernel)
private theorem p212791 : P 212791 := luc 3 [F p2 1,F p3 1,F p5 1,F p41 1,F p173 1] (by decide +kernel)
private theorem p212827 : P 212827 := luc 5 [F p2 1,F p3 1,F p79 1,F p449 1] (by decide +kernel)
private theorem p212837 : P 212837 := luc 2 [F p2 2,F p13 1,F p4093 1] (by decide +kernel)
private theorem p213791 : P 213791 := luc 13 [F p2 1,F p5 1,F p21379 1] (by decide +kernel)
private theorem p215753 : P 215753 := luc 3 [F p2 3,F p149 1,F p181 1] (by decide +kernel)
private theorem p216481 : P 216481 := luc 7 [F p2 5,F p3 1,F p5 1,F p11 1,F p41 1] (by decide +kernel)
private theorem p216553 : P 216553 := luc 5 [F p2 3,F p3 1,F p7 1,F p1289 1] (by decide +kernel)
private theorem p216967 : P 216967 := luc 3 [F p2 1,F p3 1,F p36161 1] (by decide +kernel)
private theorem p216973 : P 216973 := luc 6 [F p2 2,F p3 3,F p7 2,F p41 1] (by decide +kernel)
private theorem p217219 : P 217219 := luc 3 [F p2 1,F p3 1,F p41 1,F p883 1] (by decide +kernel)
private theorem p217823 : P 217823 := luc 5 [F p2 1,F p11 1,F p9901 1] (by decide +kernel)
private theorem p218513 : P 218513 := luc 5 [F p2 4,F p7 1,F p1951 1] (by decide +kernel)
private theorem p219959 : P 219959 := luc 11 [F p2 1,F p71 1,F p1549 1] (by decide +kernel)
private theorem p220687 : P 220687 := luc 3 [F p2 1,F p3 1,F p36781 1] (by decide +kernel)
private theorem p221587 : P 221587 := luc 3 [F p2 1,F p3 1,F p36931 1] (by decide +kernel)
private theorem p222247 : P 222247 := luc 3 [F p2 1,F p3 2,F p12347 1] (by decide +kernel)
private theorem p223061 : P 223061 := luc 2 [F p2 2,F p5 1,F p19 1,F p587 1] (by decide +kernel)
private theorem p223589 : P 223589 := luc 2 [F p2 2,F p55897 1] (by decide +kernel)
private theorem p224129 : P 224129 := luc 3 [F p2 7,F p17 1,F p103 1] (by decide +kernel)
private theorem p225067 : P 225067 := luc 2 [F p2 1,F p3 1,F p37511 1] (by decide +kernel)
private theorem p229003 : P 229003 := luc 2 [F p2 1,F p3 1,F p38167 1] (by decide +kernel)
private theorem p229027 : P 229027 := luc 2 [F p2 1,F p3 1,F p7 2,F p19 1,F p41 1] (by decide +kernel)
private theorem p229601 : P 229601 := luc 3 [F p2 5,F p5 2,F p7 1,F p41 1] (by decide +kernel)
private theorem p230773 : P 230773 := luc 5 [F p2 2,F p3 1,F p19231 1] (by decide +kernel)
private theorem p231529 : P 231529 := luc 17 [F p2 3,F p3 1,F p11 1,F p877 1] (by decide +kernel)
private theorem p235111 : P 235111 := luc 3 [F p2 1,F p3 1,F p5 1,F p17 1,F p461 1] (by decide +kernel)
private theorem p235177 : P 235177 := luc 5 [F p2 3,F p3 1,F p41 1,F p239 1] (by decide +kernel)
private theorem p239779 : P 239779 := luc 2 [F p2 1,F p3 2,F p7 1,F p11 1,F p173 1] (by decide +kernel)
private theorem p240209 : P 240209 := luc 3 [F p2 4,F p15013 1] (by decide +kernel)
private theorem p240551 : P 240551 := luc 19 [F p2 1,F p5 2,F p17 1,F p283 1] (by decide +kernel)
private theorem p241783 : P 241783 := luc 5 [F p2 1,F p3 1,F p59 1,F p683 1] (by decide +kernel)
private theorem p243769 : P 243769 := luc 13 [F p2 3,F p3 1,F p7 1,F p1451 1] (by decide +kernel)
private theorem p244429 : P 244429 := luc 6 [F p2 2,F p3 1,F p20369 1] (by decide +kernel)
private theorem p244939 : P 244939 := luc 2 [F p2 1,F p3 1,F p40823 1] (by decide +kernel)
private theorem p244957 : P 244957 := luc 2 [F p2 2,F p3 1,F p137 1,F p149 1] (by decide +kernel)
private theorem p245279 : P 245279 := luc 11 [F p2 1,F p11 1,F p11149 1] (by decide +kernel)
private theorem p245383 : P 245383 := luc 5 [F p2 1,F p3 1,F p40897 1] (by decide +kernel)
private theorem p246739 : P 246739 := luc 19 [F p2 1,F p3 1,F p17 1,F p41 1,F p59 1] (by decide +kernel)
private theorem p248887 : P 248887 := luc 3 [F p2 1,F p3 3,F p11 1,F p419 1] (by decide +kernel)
private theorem p248987 : P 248987 := luc 2 [F p2 1,F p124493 1] (by decide +kernel)
private theorem p249499 : P 249499 := luc 3 [F p2 1,F p3 2,F p83 1,F p167 1] (by decide +kernel)
private theorem p250673 : P 250673 := luc 3 [F p2 4,F p15667 1] (by decide +kernel)
private theorem p253153 : P 253153 := luc 5 [F p2 5,F p3 3,F p293 1] (by decide +kernel)
private theorem p253553 : P 253553 := luc 3 [F p2 4,F p13 1,F p23 1,F p53 1] (by decide +kernel)
private theorem p253907 : P 253907 := luc 2 [F p2 1,F p79 1,F p1607 1] (by decide +kernel)
private theorem p255097 : P 255097 := luc 5 [F p2 3,F p3 3,F p1181 1] (by decide +kernel)
private theorem p255419 : P 255419 := luc 2 [F p2 1,F p127709 1] (by decide +kernel)
private theorem p258959 : P 258959 := luc 7 [F p2 1,F p7 1,F p53 1,F p349 1] (by decide +kernel)
private theorem p259219 : P 259219 := luc 2 [F p2 1,F p3 2,F p14401 1] (by decide +kernel)
private theorem p260671 : P 260671 := luc 11 [F p2 1,F p3 1,F p5 1,F p8689 1] (by decide +kernel)
private theorem p261127 : P 261127 := luc 3 [F p2 1,F p3 2,F p89 1,F p163 1] (by decide +kernel)
private theorem p262883 : P 262883 := luc 2 [F p2 1,F p131441 1] (by decide +kernel)
private theorem p263647 : P 263647 := luc 3 [F p2 1,F p3 2,F p97 1,F p151 1] (by decide +kernel)
private theorem p264133 : P 264133 := luc 5 [F p2 2,F p3 2,F p11 1,F p23 1,F p29 1] (by decide +kernel)
private theorem p265003 : P 265003 := luc 2 [F p2 1,F p3 1,F p29 1,F p1523 1] (by decide +kernel)
private theorem p266099 : P 266099 := luc 2 [F p2 1,F p7 1,F p83 1,F p229 1] (by decide +kernel)
private theorem p267551 : P 267551 := luc 13 [F p2 1,F p5 2,F p5351 1] (by decide +kernel)
private theorem p273433 : P 273433 := luc 5 [F p2 3,F p3 1,F p11393 1] (by decide +kernel)
private theorem p274093 : P 274093 := luc 2 [F p2 2,F p3 1,F p7 1,F p13 1,F p251 1] (by decide +kernel)
private theorem p274187 : P 274187 := luc 2 [F p2 1,F p11 3,F p103 1] (by decide +kernel)
private theorem p275593 : P 275593 := luc 5 [F p2 3,F p3 1,F p11483 1] (by decide +kernel)
private theorem p276919 : P 276919 := luc 11 [F p2 1,F p3 1,F p46153 1] (by decide +kernel)
private theorem p279847 : P 279847 := luc 6 [F p2 1,F p3 2,F p7 1,F p2221 1] (by decide +kernel)
private theorem p279941 : P 279941 := luc 2 [F p2 2,F p5 1,F p13997 1] (by decide +kernel)
private theorem p282851 : P 282851 := luc 2 [F p2 1,F p5 2,F p5657 1] (by decide +kernel)
private theorem p284057 : P 284057 := luc 3 [F p2 3,F p35507 1] (by decide +kernel)
private theorem p284723 : P 284723 := luc 2 [F p2 1,F p29 1,F p4909 1] (by decide +kernel)
private theorem p285317 : P 285317 := luc 2 [F p2 2,F p71329 1] (by decide +kernel)
private theorem p291271 : P 291271 := luc 15 [F p2 1,F p3 1,F p5 1,F p7 1,F p19 1,F p73 1] (by decide +kernel)
private theorem p294227 : P 294227 := luc 2 [F p2 1,F p131 1,F p1123 1] (by decide +kernel)
private theorem p297967 : P 297967 := luc 3 [F p2 1,F p3 1,F p53 1,F p937 1] (by decide +kernel)
private theorem p298303 : P 298303 := luc 3 [F p2 1,F p3 1,F p83 1,F p599 1] (by decide +kernel)
private theorem p300319 : P 300319 := luc 3 [F p2 1,F p3 1,F p50053 1] (by decide +kernel)
private theorem p302903 : P 302903 := luc 5 [F p2 1,F p151451 1] (by decide +kernel)
private theorem p303013 : P 303013 := luc 2 [F p2 2,F p3 2,F p19 1,F p443 1] (by decide +kernel)
private theorem p305231 : P 305231 := luc 11 [F p2 1,F p5 1,F p131 1,F p233 1] (by decide +kernel)
private theorem p308587 : P 308587 := luc 2 [F p2 1,F p3 1,F p51431 1] (by decide +kernel)
private theorem p311827 : P 311827 := luc 3 [F p2 1,F p3 1,F p51971 1] (by decide +kernel)
private theorem p312517 : P 312517 := luc 5 [F p2 2,F p3 2,F p8681 1] (by decide +kernel)
private theorem p313333 : P 313333 := luc 2 [F p2 2,F p3 1,F p26111 1] (by decide +kernel)
private theorem p315013 : P 315013 := luc 2 [F p2 2,F p3 1,F p26251 1] (by decide +kernel)
private theorem p318179 : P 318179 := luc 6 [F p2 1,F p7 1,F p22727 1] (by decide +kernel)
private theorem p319733 : P 319733 := luc 2 [F p2 2,F p7 1,F p19 1,F p601 1] (by decide +kernel)
private theorem p320611 : P 320611 := luc 2 [F p2 1,F p3 1,F p5 1,F p10687 1] (by decide +kernel)
private theorem p321143 : P 321143 := luc 5 [F p2 1,F p211 1,F p761 1] (by decide +kernel)
private theorem p322319 : P 322319 := luc 7 [F p2 1,F p161159 1] (by decide +kernel)
private theorem p324689 : P 324689 := luc 3 [F p2 4,F p7 1,F p13 1,F p223 1] (by decide +kernel)
private theorem p325231 : P 325231 := luc 11 [F p2 1,F p3 1,F p5 1,F p37 1,F p293 1] (by decide +kernel)
private theorem p327001 : P 327001 := luc 7 [F p2 3,F p3 1,F p5 3,F p109 1] (by decide +kernel)
private theorem p330359 : P 330359 := luc 7 [F p2 1,F p7 2,F p3371 1] (by decide +kernel)
private theorem p331283 : P 331283 := luc 2 [F p2 1,F p7 1,F p23663 1] (by decide +kernel)
private theorem p335519 : P 335519 := luc 7 [F p2 1,F p167759 1] (by decide +kernel)
private theorem p336223 : P 336223 := luc 3 [F p2 1,F p3 2,F p18679 1] (by decide +kernel)
private theorem p336317 : P 336317 := luc 2 [F p2 2,F p83 1,F p1013 1] (by decide +kernel)
private theorem p336533 : P 336533 := luc 2 [F p2 2,F p7 2,F p17 1,F p101 1] (by decide +kernel)
private theorem p342283 : P 342283 := luc 2 [F p2 1,F p3 1,F p57047 1] (by decide +kernel)
private theorem p344543 : P 344543 := luc 5 [F p2 1,F p11 1,F p15661 1] (by decide +kernel)
private theorem p352267 : P 352267 := luc 11 [F p2 1,F p3 1,F p58711 1] (by decide +kernel)
private theorem p353321 : P 353321 := luc 3 [F p2 3,F p5 1,F p11 2,F p73 1] (by decide +kernel)
private theorem p354253 : P 354253 := luc 2 [F p2 2,F p3 1,F p53 1,F p557 1] (by decide +kernel)
private theorem p355513 : P 355513 := luc 10 [F p2 3,F p3 1,F p14813 1] (by decide +kernel)
private theorem p355939 : P 355939 := luc 11 [F p2 1,F p3 1,F p11 1,F p5393 1] (by decide +kernel)
private theorem p356819 : P 356819 := luc 2 [F p2 1,F p7 2,F p11 1,F p331 1] (by decide +kernel)
private theorem p358591 : P 358591 := luc 3 [F p2 1,F p3 1,F p5 1,F p11953 1] (by decide +kernel)
private theorem p363751 : P 363751 := luc 3 [F p2 1,F p3 1,F p5 4,F p97 1] (by decide +kernel)
private theorem p366713 : P 366713 := luc 3 [F p2 3,F p23 1,F p1993 1] (by decide +kernel)
private theorem p369013 : P 369013 := luc 6 [F p2 2,F p3 1,F p7 1,F p23 1,F p191 1] (by decide +kernel)
private theorem p369077 : P 369077 := luc 2 [F p2 2,F p92269 1] (by decide +kernel)
private theorem p369913 : P 369913 := luc 7 [F p2 3,F p3 1,F p15413 1] (by decide +kernel)
private theorem p372311 : P 372311 := luc 7 [F p2 1,F p5 1,F p31 1,F p1201 1] (by decide +kernel)
private theorem p372473 : P 372473 := luc 3 [F p2 3,F p46559 1] (by decide +kernel)
private theorem p372719 : P 372719 := luc 7 [F p2 1,F p157 1,F p1187 1] (by decide +kernel)
private theorem p375923 : P 375923 := luc 2 [F p2 1,F p101 1,F p1861 1] (by decide +kernel)
private theorem p375971 : P 375971 := luc 10 [F p2 1,F p5 1,F p7 1,F p41 1,F p131 1] (by decide +kernel)
private theorem p376501 : P 376501 := luc 2 [F p2 2,F p3 1,F p5 3,F p251 1] (by decide +kernel)
private theorem p377617 : P 377617 := luc 5 [F p2 4,F p3 1,F p7867 1] (by decide +kernel)
private theorem p378793 : P 378793 := luc 5 [F p2 3,F p3 2,F p5261 1] (by decide +kernel)
private theorem p381319 : P 381319 := luc 3 [F p2 1,F p3 1,F p7 2,F p1297 1] (by decide +kernel)
private theorem p382693 : P 382693 := luc 2 [F p2 2,F p3 1,F p31891 1] (by decide +kernel)
private theorem p384029 : P 384029 := luc 2 [F p2 2,F p19 1,F p31 1,F p163 1] (by decide +kernel)
private theorem p390067 : P 390067 := luc 2 [F p2 1,F p3 1,F p65011 1] (by decide +kernel)
private theorem p391889 : P 391889 := luc 3 [F p2 4,F p7 1,F p3499 1] (by decide +kernel)
private theorem p393649 : P 393649 := luc 29 [F p2 4,F p3 1,F p59 1,F p139 1] (by decide +kernel)
private theorem p395491 : P 395491 := luc 13 [F p2 1,F p3 1,F p5 1,F p13183 1] (by decide +kernel)
private theorem p396413 : P 396413 := luc 2 [F p2 2,F p99103 1] (by decide +kernel)
private theorem p400033 : P 400033 := luc 5 [F p2 5,F p3 3,F p463 1] (by decide +kernel)
private theorem p400903 : P 400903 := luc 3 [F p2 1,F p3 1,F p109 1,F p613 1] (by decide +kernel)
private theorem p403831 : P 403831 := luc 3 [F p2 1,F p3 2,F p5 1,F p7 1,F p641 1] (by decide +kernel)
private theorem p407741 : P 407741 := luc 2 [F p2 2,F p5 1,F p19 1,F p29 1,F p37 1] (by decide +kernel)
private theorem p407843 : P 407843 := luc 2 [F p2 1,F p203921 1] (by decide +kernel)
private theorem p411251 : P 411251 := luc 2 [F p2 1,F p5 4,F p7 1,F p47 1] (by decide +kernel)
private theorem p417793 : P 417793 := luc 5 [F p2 13,F p3 1,F p17 1] (by decide +kernel)
private theorem p418219 : P 418219 := luc 2 [F p2 1,F p3 1,F p43 1,F p1621 1] (by decide +kernel)
private theorem p421409 : P 421409 := luc 3 [F p2 5,F p13 1,F p1013 1] (by decide +kernel)
private theorem p423259 : P 423259 := luc 2 [F p2 1,F p3 1,F p11 3,F p53 1] (by decide +kernel)
private theorem p435257 : P 435257 := luc 3 [F p2 3,F p41 1,F p1327 1] (by decide +kernel)
private theorem p435647 : P 435647 := luc 5 [F p2 1,F p217823 1] (by decide +kernel)
private theorem p443941 : P 443941 := luc 6 [F p2 2,F p3 1,F p5 1,F p7 2,F p151 1] (by decide +kernel)
private theorem p447641 : P 447641 := luc 3 [F p2 3,F p5 1,F p19 2,F p31 1] (by decide +kernel)
private theorem p455471 : P 455471 := luc 11 [F p2 1,F p5 1,F p37 1,F p1231 1] (by decide +kernel)
private theorem p459649 : P 459649 := luc 17 [F p2 7,F p3 3,F p7 1,F p19 1] (by decide +kernel)
private theorem p467713 : P 467713 := luc 5 [F p2 8,F p3 2,F p7 1,F p29 1] (by decide +kernel)
private theorem p468079 : P 468079 := luc 3 [F p2 1,F p3 1,F p13 1,F p17 1,F p353 1] (by decide +kernel)
private theorem p472921 : P 472921 := luc 26 [F p2 3,F p3 1,F p5 1,F p7 1,F p563 1] (by decide +kernel)
private theorem p473503 : P 473503 := luc 6 [F p2 1,F p3 1,F p53 1,F p1489 1] (by decide +kernel)
private theorem p475469 : P 475469 := luc 2 [F p2 2,F p7 1,F p16981 1] (by decide +kernel)
private theorem p476029 : P 476029 := luc 18 [F p2 2,F p3 2,F p7 1,F p1889 1] (by decide +kernel)
private theorem p477209 : P 477209 := luc 3 [F p2 3,F p59651 1] (by decide +kernel)
private theorem p480101 : P 480101 := luc 2 [F p2 2,F p5 2,F p4801 1] (by decide +kernel)
private theorem p490559 : P 490559 := luc 11 [F p2 1,F p245279 1] (by decide +kernel)
private theorem p493243 : P 493243 := luc 2 [F p2 1,F p3 1,F p82207 1] (by decide +kernel)
private theorem p493579 : P 493579 := luc 2 [F p2 1,F p3 2,F p17 1,F p1613 1] (by decide +kernel)
private theorem p500839 : P 500839 := luc 3 [F p2 1,F p3 1,F p13 1,F p6421 1] (by decide +kernel)
private theorem p501701 : P 501701 := luc 2 [F p2 2,F p5 2,F p29 1,F p173 1] (by decide +kernel)
private theorem p502171 : P 502171 := luc 2 [F p2 1,F p3 1,F p5 1,F p19 1,F p881 1] (by decide +kernel)
private theorem p505313 : P 505313 := luc 3 [F p2 5,F p15791 1] (by decide +kernel)
private theorem p506327 : P 506327 := luc 5 [F p2 1,F p383 1,F p661 1] (by decide +kernel)
private theorem p506683 : P 506683 := luc 2 [F p2 1,F p3 3,F p11 1,F p853 1] (by decide +kernel)
private theorem p510241 : P 510241 := luc 17 [F p2 5,F p3 1,F p5 1,F p1063 1] (by decide +kernel)
private theorem p511109 : P 511109 := luc 2 [F p2 2,F p13 1,F p9829 1] (by decide +kernel)
private theorem p514399 : P 514399 := luc 3 [F p2 1,F p3 1,F p85733 1] (by decide +kernel)
private theorem p517747 : P 517747 := luc 2 [F p2 1,F p3 1,F p86291 1] (by decide +kernel)
private theorem p522469 : P 522469 := luc 10 [F p2 2,F p3 2,F p23 1,F p631 1] (by decide +kernel)
private theorem p525257 : P 525257 := luc 3 [F p2 3,F p65657 1] (by decide +kernel)
private theorem p529229 : P 529229 := luc 2 [F p2 2,F p7 1,F p41 1,F p461 1] (by decide +kernel)
private theorem p535771 : P 535771 := luc 2 [F p2 1,F p3 2,F p5 1,F p5953 1] (by decide +kernel)
private theorem p536273 : P 536273 := luc 5 [F p2 4,F p11 2,F p277 1] (by decide +kernel)
private theorem p536923 : P 536923 := luc 5 [F p2 1,F p3 3,F p61 1,F p163 1] (by decide +kernel)
private theorem p541181 : P 541181 := luc 2 [F p2 2,F p5 1,F p27059 1] (by decide +kernel)
private theorem p542557 : P 542557 := luc 2 [F p2 2,F p3 2,F p7 1,F p2153 1] (by decide +kernel)
private theorem p544631 : P 544631 := luc 41 [F p2 1,F p5 1,F p107 1,F p509 1] (by decide +kernel)
private theorem p547133 : P 547133 := luc 2 [F p2 2,F p43 1,F p3181 1] (by decide +kernel)
private theorem p547301 : P 547301 := luc 2 [F p2 2,F p5 2,F p13 1,F p421 1] (by decide +kernel)
private theorem p549379 : P 549379 := luc 10 [F p2 1,F p3 2,F p23 1,F p1327 1] (by decide +kernel)
private theorem p552841 : P 552841 := luc 29 [F p2 3,F p3 1,F p5 1,F p17 1,F p271 1] (by decide +kernel)
private theorem p562897 : P 562897 := luc 7 [F p2 4,F p3 3,F p1303 1] (by decide +kernel)
private theorem p563543 : P 563543 := luc 5 [F p2 1,F p7 1,F p40253 1] (by decide +kernel)
private theorem p565849 : P 565849 := luc 19 [F p2 3,F p3 2,F p29 1,F p271 1] (by decide +kernel)
private theorem p569447 : P 569447 := luc 5 [F p2 1,F p284723 1] (by decide +kernel)
private theorem p572581 : P 572581 := luc 6 [F p2 2,F p3 2,F p5 1,F p3181 1] (by decide +kernel)
private theorem p572791 : P 572791 := luc 6 [F p2 1,F p3 1,F p5 1,F p61 1,F p313 1] (by decide +kernel)
private theorem p588131 : P 588131 := luc 2 [F p2 1,F p5 1,F p103 1,F p571 1] (by decide +kernel)
private theorem p589811 : P 589811 := luc 2 [F p2 1,F p5 1,F p13 2,F p349 1] (by decide +kernel)
private theorem p592129 : P 592129 := luc 7 [F p2 8,F p3 2,F p257 1] (by decide +kernel)
private theorem p593003 : P 593003 := luc 2 [F p2 1,F p479 1,F p619 1] (by decide +kernel)
private theorem p593251 : P 593251 := luc 3 [F p2 1,F p3 1,F p5 3,F p7 1,F p113 1] (by decide +kernel)
private theorem p594211 : P 594211 := luc 3 [F p2 1,F p3 1,F p5 1,F p29 1,F p683 1] (by decide +kernel)
private theorem p594857 : P 594857 := luc 3 [F p2 3,F p74357 1] (by decide +kernel)
private theorem p595093 : P 595093 := luc 5 [F p2 2,F p3 1,F p101 1,F p491 1] (by decide +kernel)
private theorem p597757 : P 597757 := luc 2 [F p2 2,F p3 1,F p109 1,F p457 1] (by decide +kernel)
private theorem p599719 : P 599719 := luc 6 [F p2 1,F p3 1,F p7 1,F p109 1,F p131 1] (by decide +kernel)
private theorem p600307 : P 600307 := luc 7 [F p2 1,F p3 1,F p7 1,F p14293 1] (by decide +kernel)
private theorem p602593 : P 602593 := luc 5 [F p2 5,F p3 1,F p6277 1] (by decide +kernel)
private theorem p604801 : P 604801 := luc 11 [F p2 7,F p3 3,F p5 2,F p7 1] (by decide +kernel)
private theorem p605393 : P 605393 := luc 3 [F p2 4,F p157 1,F p241 1] (by decide +kernel)
private theorem p606959 : P 606959 := luc 11 [F p2 1,F p11 1,F p47 1,F p587 1] (by decide +kernel)
private theorem p607181 : P 607181 := luc 2 [F p2 2,F p5 1,F p7 1,F p4337 1] (by decide +kernel)
private theorem p616643 : P 616643 := luc 2 [F p2 1,F p13 1,F p37 1,F p641 1] (by decide +kernel)
private theorem p622603 : P 622603 := luc 2 [F p2 1,F p3 2,F p34589 1] (by decide +kernel)
private theorem p624649 : P 624649 := luc 23 [F p2 3,F p3 1,F p17 1,F p1531 1] (by decide +kernel)
private theorem p627617 : P 627617 := luc 3 [F p2 5,F p11 1,F p1783 1] (by decide +kernel)
private theorem p639689 : P 639689 := luc 3 [F p2 3,F p7 1,F p11423 1] (by decide +kernel)
private theorem p639719 : P 639719 := luc 11 [F p2 1,F p499 1,F p641 1] (by decide +kernel)
private theorem p649093 : P 649093 := luc 2 [F p2 2,F p3 1,F p54091 1] (by decide +kernel)
private theorem p651401 : P 651401 := luc 3 [F p2 3,F p5 2,F p3257 1] (by decide +kernel)
private theorem p656221 : P 656221 := luc 6 [F p2 2,F p3 1,F p5 1,F p10937 1] (by decide +kernel)
private theorem p656347 : P 656347 := luc 2 [F p2 1,F p3 1,F p109391 1] (by decide +kernel)
private theorem p662567 : P 662567 := luc 5 [F p2 1,F p331283 1] (by decide +kernel)
private theorem p664099 : P 664099 := luc 10 [F p2 1,F p3 1,F p151 1,F p733 1] (by decide +kernel)
private theorem p664891 : P 664891 := luc 2 [F p2 1,F p3 1,F p5 1,F p37 1,F p599 1] (by decide +kernel)
private theorem p667921 : P 667921 := luc 26 [F p2 4,F p3 1,F p5 1,F p11 2,F p23 1] (by decide +kernel)
private theorem p669359 : P 669359 := luc 11 [F p2 1,F p17 1,F p19687 1] (by decide +kernel)
private theorem p671303 : P 671303 := luc 5 [F p2 1,F p59 1,F p5689 1] (by decide +kernel)
private theorem p671903 : P 671903 := luc 5 [F p2 1,F p7 1,F p11 1,F p4363 1] (by decide +kernel)
private theorem p677021 : P 677021 := luc 2 [F p2 2,F p5 1,F p33851 1] (by decide +kernel)
private theorem p679463 : P 679463 := luc 5 [F p2 1,F p7 1,F p48533 1] (by decide +kernel)
private theorem p680509 : P 680509 := luc 6 [F p2 2,F p3 3,F p6301 1] (by decide +kernel)
private theorem p688249 : P 688249 := luc 29 [F p2 3,F p3 2,F p11 2,F p79 1] (by decide +kernel)
private theorem p689807 : P 689807 := luc 5 [F p2 1,F p13 1,F p43 1,F p617 1] (by decide +kernel)
private theorem p698239 : P 698239 := luc 3 [F p2 1,F p3 2,F p38791 1] (by decide +kernel)
private theorem p704797 : P 704797 := luc 2 [F p2 2,F p3 1,F p58733 1] (by decide +kernel)
private theorem p712067 : P 712067 := luc 2 [F p2 1,F p29 1,F p12277 1] (by decide +kernel)
private theorem p713287 : P 713287 := luc 3 [F p2 1,F p3 4,F p7 1,F p17 1,F p37 1] (by decide +kernel)
private theorem p716143 : P 716143 := luc 7 [F p2 1,F p3 1,F p7 1,F p17 2,F p59 1] (by decide +kernel)
private theorem p716743 : P 716743 := luc 5 [F p2 1,F p3 3,F p13 1,F p1021 1] (by decide +kernel)
private theorem p720197 : P 720197 := luc 2 [F p2 2,F p401 1,F p449 1] (by decide +kernel)
private theorem p726307 : P 726307 := luc 2 [F p2 1,F p3 1,F p7 1,F p17293 1] (by decide +kernel)
private theorem p726601 : P 726601 := luc 11 [F p2 3,F p3 1,F p5 2,F p7 1,F p173 1] (by decide +kernel)
private theorem p727483 : P 727483 := luc 2 [F p2 1,F p3 1,F p7 1,F p17321 1] (by decide +kernel)
private theorem p728293 : P 728293 := luc 2 [F p2 2,F p3 1,F p137 1,F p443 1] (by decide +kernel)
private theorem p733753 : P 733753 := luc 7 [F p2 3,F p3 3,F p43 1,F p79 1] (by decide +kernel)
private theorem p754967 : P 754967 := luc 5 [F p2 1,F p73 1,F p5171 1] (by decide +kernel)
private theorem p755473 : P 755473 := luc 5 [F p2 4,F p3 1,F p15739 1] (by decide +kernel)
private theorem p758227 : P 758227 := luc 2 [F p2 1,F p3 1,F p7 2,F p2579 1] (by decide +kernel)
private theorem p759263 : P 759263 := luc 5 [F p2 1,F p7 1,F p193 1,F p281 1] (by decide +kernel)
private theorem p768059 : P 768059 := luc 2 [F p2 1,F p384029 1] (by decide +kernel)
private theorem p769423 : P 769423 := luc 3 [F p2 1,F p3 1,F p128237 1] (by decide +kernel)
private theorem p785923 : P 785923 := luc 2 [F p2 1,F p3 1,F p130987 1] (by decide +kernel)
private theorem p795589 : P 795589 := luc 2 [F p2 2,F p3 1,F p167 1,F p397 1] (by decide +kernel)
private theorem p804313 : P 804313 := luc 5 [F p2 3,F p3 2,F p11171 1] (by decide +kernel)
private theorem p811981 : P 811981 := luc 2 [F p2 2,F p3 2,F p5 1,F p13 1,F p347 1] (by decide +kernel)
private theorem p814003 : P 814003 := luc 3 [F p2 1,F p3 1,F p7 1,F p19381 1] (by decide +kernel)
private theorem p823541 : P 823541 := luc 2 [F p2 2,F p5 1,F p41177 1] (by decide +kernel)
private theorem p829319 : P 829319 := luc 7 [F p2 1,F p7 1,F p37 1,F p1601 1] (by decide +kernel)
private theorem p830293 : P 830293 := luc 2 [F p2 2,F p3 1,F p69191 1] (by decide +kernel)
private theorem p830899 : P 830899 := luc 2 [F p2 1,F p3 4,F p23 1,F p223 1] (by decide +kernel)
private theorem p833099 : P 833099 := luc 2 [F p2 1,F p7 2,F p8501 1] (by decide +kernel)
private theorem p833783 : P 833783 := luc 5 [F p2 1,F p17 1,F p137 1,F p179 1] (by decide +kernel)
private theorem p838571 : P 838571 := luc 2 [F p2 1,F p5 1,F p83857 1] (by decide +kernel)
private theorem p839221 : P 839221 := luc 10 [F p2 2,F p3 1,F p5 1,F p71 1,F p197 1] (by decide +kernel)
private theorem p846179 : P 846179 := luc 2 [F p2 1,F p59 1,F p71 1,F p101 1] (by decide +kernel)
private theorem p860117 : P 860117 := luc 2 [F p2 2,F p101 1,F p2129 1] (by decide +kernel)
private theorem p866213 : P 866213 := luc 2 [F p2 2,F p216553 1] (by decide +kernel)
private theorem p867641 : P 867641 := luc 3 [F p2 3,F p5 1,F p109 1,F p199 1] (by decide +kernel)
private theorem p869233 : P 869233 := luc 5 [F p2 4,F p3 1,F p7 1,F p13 1,F p199 1] (by decide +kernel)
private theorem p875929 : P 875929 := luc 11 [F p2 3,F p3 1,F p36497 1] (by decide +kernel)
private theorem p886537 : P 886537 := luc 5 [F p2 3,F p3 2,F p7 1,F p1759 1] (by decide +kernel)
private theorem p888631 : P 888631 := luc 3 [F p2 1,F p3 1,F p5 1,F p19 1,F p1559 1] (by decide +kernel)
private theorem p888917 : P 888917 := luc 3 [F p2 2,F p7 1,F p53 1,F p599 1] (by decide +kernel)
private theorem p888989 : P 888989 := luc 2 [F p2 2,F p222247 1] (by decide +kernel)
private theorem p902507 : P 902507 := luc 5 [F p2 1,F p11 1,F p41023 1] (by decide +kernel)
private theorem p912269 : P 912269 := luc 2 [F p2 2,F p7 1,F p31 1,F p1051 1] (by decide +kernel)
private theorem p916441 : P 916441 := luc 13 [F p2 3,F p3 1,F p5 1,F p7 1,F p1091 1] (by decide +kernel)
private theorem p916999 : P 916999 := luc 3 [F p2 1,F p3 1,F p152833 1] (by decide +kernel)
private theorem p917689 : P 917689 := luc 7 [F p2 3,F p3 1,F p38237 1] (by decide +kernel)
private theorem p918889 : P 918889 := luc 14 [F p2 3,F p3 1,F p38287 1] (by decide +kernel)
private theorem p929419 : P 929419 := luc 2 [F p2 1,F p3 1,F p7 1,F p22129 1] (by decide +kernel)
private theorem p932557 : P 932557 := luc 5 [F p2 2,F p3 1,F p77713 1] (by decide +kernel)
private theorem p938983 : P 938983 := luc 3 [F p2 1,F p3 1,F p11 1,F p41 1,F p347 1] (by decide +kernel)
private theorem p946717 : P 946717 := luc 2 [F p2 2,F p3 1,F p78893 1] (by decide +kernel)
private theorem p957553 : P 957553 := luc 5 [F p2 4,F p3 1,F p19949 1] (by decide +kernel)
private theorem p962627 : P 962627 := luc 2 [F p2 1,F p7 1,F p29 1,F p2371 1] (by decide +kernel)
private theorem p989909 : P 989909 := luc 2 [F p2 2,F p61 1,F p4057 1] (by decide +kernel)
private theorem p1017449 : P 1017449 := luc 3 [F p2 3,F p89 1,F p1429 1] (by decide +kernel)
private theorem p1017781 : P 1017781 := luc 18 [F p2 2,F p3 1,F p5 1,F p16963 1] (by decide +kernel)
private theorem p1033777 : P 1033777 := luc 5 [F p2 4,F p3 3,F p2393 1] (by decide +kernel)
private theorem p1046389 : P 1046389 := luc 10 [F p2 2,F p3 1,F p7 1,F p12457 1] (by decide +kernel)
private theorem p1048633 : P 1048633 := luc 7 [F p2 3,F p3 1,F p13 1,F p3361 1] (by decide +kernel)
private theorem p1059683 : P 1059683 := luc 2 [F p2 1,F p13 1,F p53 1,F p769 1] (by decide +kernel)
private theorem p1060963 : P 1060963 := luc 5 [F p2 1,F p3 1,F p7 1,F p25261 1] (by decide +kernel)
private theorem p1060991 : P 1060991 := luc 7 [F p2 1,F p5 1,F p7 1,F p23 1,F p659 1] (by decide +kernel)
private theorem p1065017 : P 1065017 := luc 3 [F p2 3,F p17 1,F p41 1,F p191 1] (by decide +kernel)
private theorem p1074901 : P 1074901 := luc 2 [F p2 2,F p3 1,F p5 2,F p3583 1] (by decide +kernel)
private theorem p1078001 : P 1078001 := luc 3 [F p2 4,F p5 3,F p7 2,F p11 1] (by decide +kernel)
private theorem p1080307 : P 1080307 := luc 2 [F p2 1,F p3 2,F p60017 1] (by decide +kernel)
private theorem p1088753 : P 1088753 := luc 5 [F p2 4,F p7 1,F p9721 1] (by decide +kernel)
private theorem p1094101 : P 1094101 := luc 14 [F p2 2,F p3 1,F p5 2,F p7 1,F p521 1] (by decide +kernel)
private theorem p1094603 : P 1094603 := luc 2 [F p2 1,F p547301 1] (by decide +kernel)
private theorem p1096373 : P 1096373 := luc 2 [F p2 2,F p274093 1] (by decide +kernel)
private theorem p1098469 : P 1098469 := luc 14 [F p2 2,F p3 3,F p7 1,F p1453 1] (by decide +kernel)
private theorem p1113793 : P 1113793 := luc 5 [F p2 6,F p3 1,F p5801 1] (by decide +kernel)
private theorem p1119389 : P 1119389 := luc 2 [F p2 2,F p279847 1] (by decide +kernel)
private theorem p1124681 : P 1124681 := luc 3 [F p2 3,F p5 1,F p31 1,F p907 1] (by decide +kernel)
private theorem p1135703 : P 1135703 := luc 5 [F p2 1,F p17 1,F p33403 1] (by decide +kernel)
private theorem p1136203 : P 1136203 := luc 2 [F p2 1,F p3 1,F p409 1,F p463 1] (by decide +kernel)
private theorem p1136461 : P 1136461 := luc 2 [F p2 2,F p3 1,F p5 1,F p13 1,F p31 1,F p47 1] (by decide +kernel)
private theorem p1157279 : P 1157279 := luc 7 [F p2 1,F p419 1,F p1381 1] (by decide +kernel)
private theorem p1163159 : P 1163159 := luc 7 [F p2 1,F p563 1,F p1033 1] (by decide +kernel)
private theorem p1165837 : P 1165837 := luc 2 [F p2 2,F p3 1,F p7 1,F p13879 1] (by decide +kernel)
private theorem p1173881 : P 1173881 := luc 3 [F p2 3,F p5 1,F p29347 1] (by decide +kernel)
private theorem p1177801 : P 1177801 := luc 23 [F p2 3,F p3 1,F p5 2,F p13 1,F p151 1] (by decide +kernel)
private theorem p1196191 : P 1196191 := luc 3 [F p2 1,F p3 2,F p5 1,F p13291 1] (by decide +kernel)
private theorem p1207529 : P 1207529 := luc 3 [F p2 3,F p7 1,F p21563 1] (by decide +kernel)
private theorem p1210787 : P 1210787 := luc 2 [F p2 1,F p605393 1] (by decide +kernel)
private theorem p1211719 : P 1211719 := luc 3 [F p2 1,F p3 1,F p201953 1] (by decide +kernel)
private theorem p1229359 : P 1229359 := luc 6 [F p2 1,F p3 1,F p13 1,F p15761 1] (by decide +kernel)
private theorem p1237091 : P 1237091 := luc 2 [F p2 1,F p5 1,F p17 1,F p19 1,F p383 1] (by decide +kernel)
private theorem p1242361 : P 1242361 := luc 22 [F p2 3,F p3 2,F p5 1,F p7 1,F p17 1,F p29 1] (by decide +kernel)
private theorem p1244713 : P 1244713 := luc 5 [F p2 3,F p3 1,F p7 1,F p31 1,F p239 1] (by decide +kernel)
private theorem p1248881 : P 1248881 := luc 11 [F p2 4,F p5 1,F p67 1,F p233 1] (by decide +kernel)
private theorem p1256389 : P 1256389 := luc 2 [F p2 2,F p3 1,F p7 1,F p14957 1] (by decide +kernel)
private theorem p1276511 : P 1276511 := luc 11 [F p2 1,F p5 1,F p107 1,F p1193 1] (by decide +kernel)
private theorem p1289537 : P 1289537 := luc 3 [F p2 6,F p20149 1] (by decide +kernel)
private theorem p1300319 : P 1300319 := luc 11 [F p2 1,F p439 1,F p1481 1] (by decide +kernel)
private theorem p1302803 : P 1302803 := luc 2 [F p2 1,F p651401 1] (by decide +kernel)
private theorem p1315907 : P 1315907 := luc 2 [F p2 1,F p47 1,F p13999 1] (by decide +kernel)
private theorem p1323281 : P 1323281 := luc 6 [F p2 4,F p5 1,F p7 1,F p17 1,F p139 1] (by decide +kernel)
private theorem p1329457 : P 1329457 := luc 7 [F p2 4,F p3 1,F p27697 1] (by decide +kernel)
private theorem p1336271 : P 1336271 := luc 17 [F p2 1,F p5 1,F p13 1,F p19 1,F p541 1] (by decide +kernel)
private theorem p1338331 : P 1338331 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p6373 1] (by decide +kernel)
private theorem p1386857 : P 1386857 := luc 3 [F p2 3,F p173357 1] (by decide +kernel)
private theorem p1398473 : P 1398473 := luc 3 [F p2 3,F p31 1,F p5639 1] (by decide +kernel)
private theorem p1409677 : P 1409677 := luc 6 [F p2 2,F p3 1,F p79 1,F p1487 1] (by decide +kernel)
private theorem p1424911 : P 1424911 := luc 11 [F p2 1,F p3 1,F p5 1,F p47497 1] (by decide +kernel)
private theorem p1426063 : P 1426063 := luc 3 [F p2 1,F p3 1,F p11 1,F p17 1,F p31 1,F p41 1] (by decide +kernel)
private theorem p1443307 : P 1443307 := luc 2 [F p2 1,F p3 1,F p240551 1] (by decide +kernel)
private theorem p1463773 : P 1463773 := luc 6 [F p2 2,F p3 1,F p223 1,F p547 1] (by decide +kernel)
private theorem p1470233 : P 1470233 := luc 3 [F p2 3,F p37 1,F p4967 1] (by decide +kernel)
private theorem p1471573 : P 1471573 := luc 2 [F p2 2,F p3 2,F p41 1,F p997 1] (by decide +kernel)
private theorem p1529537 : P 1529537 := luc 3 [F p2 6,F p23899 1] (by decide +kernel)
private theorem p1530953 : P 1530953 := luc 3 [F p2 3,F p17 1,F p11257 1] (by decide +kernel)
private theorem p1536023 : P 1536023 := luc 5 [F p2 1,F p191 1,F p4021 1] (by decide +kernel)
private theorem p1540849 : P 1540849 := luc 11 [F p2 4,F p3 1,F p47 1,F p683 1] (by decide +kernel)
private theorem p1555199 : P 1555199 := luc 7 [F p2 1,F p101 1,F p7699 1] (by decide +kernel)
private theorem p1569517 : P 1569517 := luc 2 [F p2 2,F p3 1,F p13 1,F p10061 1] (by decide +kernel)
private theorem p1577231 : P 1577231 := luc 13 [F p2 1,F p5 1,F p109 1,F p1447 1] (by decide +kernel)
private theorem p1594331 : P 1594331 := luc 2 [F p2 1,F p5 1,F p31 1,F p37 1,F p139 1] (by decide +kernel)
private theorem p1608569 : P 1608569 := luc 3 [F p2 3,F p13 1,F p15467 1] (by decide +kernel)
private theorem p1610537 : P 1610537 := luc 3 [F p2 3,F p37 1,F p5441 1] (by decide +kernel)
private theorem p1647083 : P 1647083 := luc 2 [F p2 1,F p823541 1] (by decide +kernel)
private theorem p1650031 : P 1650031 := luc 3 [F p2 1,F p3 1,F p5 1,F p55001 1] (by decide +kernel)
private theorem p1654567 : P 1654567 := luc 3 [F p2 1,F p3 1,F p29 1,F p37 1,F p257 1] (by decide +kernel)
private theorem p1659299 : P 1659299 := luc 2 [F p2 1,F p359 1,F p2311 1] (by decide +kernel)
private theorem p1669097 : P 1669097 := luc 3 [F p2 3,F p11 1,F p13 1,F p1459 1] (by decide +kernel)
private theorem p1669433 : P 1669433 := luc 3 [F p2 3,F p23 1,F p43 1,F p211 1] (by decide +kernel)
private theorem p1693093 : P 1693093 := luc 2 [F p2 2,F p3 1,F p199 1,F p709 1] (by decide +kernel)
private theorem p1702697 : P 1702697 := luc 3 [F p2 3,F p212837 1] (by decide +kernel)
private theorem p1714477 : P 1714477 := luc 2 [F p2 2,F p3 1,F p142873 1] (by decide +kernel)
private theorem p1723339 : P 1723339 := luc 2 [F p2 1,F p3 2,F p19 1,F p5039 1] (by decide +kernel)
private theorem p1723723 : P 1723723 := luc 3 [F p2 1,F p3 1,F p7 2,F p11 1,F p13 1,F p41 1] (by decide +kernel)
private theorem p1754531 : P 1754531 := luc 2 [F p2 1,F p5 1,F p175453 1] (by decide +kernel)
private theorem p1759249 : P 1759249 := luc 13 [F p2 4,F p3 2,F p19 1,F p643 1] (by decide +kernel)
private theorem p1764013 : P 1764013 := luc 5 [F p2 2,F p3 1,F p29 1,F p37 1,F p137 1] (by decide +kernel)
private theorem p1765363 : P 1765363 := luc 2 [F p2 1,F p3 1,F p294227 1] (by decide +kernel)
private theorem p1775219 : P 1775219 := luc 2 [F p2 1,F p41 1,F p21649 1] (by decide +kernel)
private theorem p1784929 : P 1784929 := luc 14 [F p2 5,F p3 1,F p18593 1] (by decide +kernel)
private theorem p1797337 : P 1797337 := luc 7 [F p2 3,F p3 3,F p53 1,F p157 1] (by decide +kernel)
private theorem p1824539 : P 1824539 := luc 2 [F p2 1,F p912269 1] (by decide +kernel)
private theorem p1831979 : P 1831979 := luc 2 [F p2 1,F p641 1,F p1429 1] (by decide +kernel)
private theorem p1852699 : P 1852699 := luc 2 [F p2 1,F p3 1,F p43 2,F p167 1] (by decide +kernel)
private theorem p1868701 : P 1868701 := luc 2 [F p2 2,F p3 1,F p5 2,F p6229 1] (by decide +kernel)
private theorem p1883501 : P 1883501 := luc 2 [F p2 2,F p5 3,F p3767 1] (by decide +kernel)
private theorem p1901519 : P 1901519 := luc 7 [F p2 1,F p17 1,F p55927 1] (by decide +kernel)
private theorem p1902293 : P 1902293 := luc 3 [F p2 2,F p7 1,F p67939 1] (by decide +kernel)
private theorem p1906237 : P 1906237 := luc 2 [F p2 2,F p3 2,F p52951 1] (by decide +kernel)
private theorem p1909307 : P 1909307 := luc 2 [F p2 1,F p7 1,F p136379 1] (by decide +kernel)
private theorem p1911073 : P 1911073 := luc 5 [F p2 5,F p3 1,F p17 1,F p1171 1] (by decide +kernel)
private theorem p1923751 : P 1923751 := luc 3 [F p2 1,F p3 4,F p5 4,F p19 1] (by decide +kernel)
private theorem p1929163 : P 1929163 := luc 2 [F p2 1,F p3 1,F p47 1,F p6841 1] (by decide +kernel)
private theorem p1930309 : P 1930309 := luc 2 [F p2 2,F p3 1,F p31 1,F p5189 1] (by decide +kernel)
private theorem p1939409 : P 1939409 := luc 3 [F p2 4,F p47 1,F p2579 1] (by decide +kernel)
private theorem p1954709 : P 1954709 := luc 2 [F p2 2,F p7 2,F p9973 1] (by decide +kernel)
private theorem p1970627 : P 1970627 := luc 2 [F p2 1,F p7 1,F p140759 1] (by decide +kernel)
private theorem p1973369 : P 1973369 := luc 3 [F p2 3,F p97 1,F p2543 1] (by decide +kernel)
private theorem p1993531 : P 1993531 := luc 2 [F p2 1,F p3 1,F p5 1,F p7 1,F p11 1,F p863 1] (by decide +kernel)
private theorem p1995611 : P 1995611 := luc 2 [F p2 1,F p5 1,F p197 1,F p1013 1] (by decide +kernel)
private theorem p2007107 : P 2007107 := luc 2 [F p2 1,F p83 1,F p107 1,F p113 1] (by decide +kernel)
private theorem p2013889 : P 2013889 := luc 13 [F p2 6,F p3 1,F p17 1,F p617 1] (by decide +kernel)
private theorem p2057597 : P 2057597 := luc 2 [F p2 2,F p514399 1] (by decide +kernel)
private theorem p2060447 : P 2060447 := luc 7 [F p2 1,F p31 1,F p167 1,F p199 1] (by decide +kernel)
private theorem p2084107 : P 2084107 := luc 5 [F p2 1,F p3 1,F p419 1,F p829 1] (by decide +kernel)
private theorem p2090327 : P 2090327 := luc 5 [F p2 1,F p7 1,F p149309 1] (by decide +kernel)
private theorem p2116501 : P 2116501 := luc 6 [F p2 2,F p3 1,F p5 3,F p17 1,F p83 1] (by decide +kernel)
private theorem p2184631 : P 2184631 := luc 7 [F p2 1,F p3 1,F p5 1,F p7 1,F p101 1,F p103 1] (by decide +kernel)
private theorem p2192747 : P 2192747 := luc 2 [F p2 1,F p1096373 1] (by decide +kernel)
private theorem p2237671 : P 2237671 := luc 3 [F p2 1,F p3 2,F p5 1,F p23 2,F p47 1] (by decide +kernel)
private theorem p2265271 : P 2265271 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 2,F p23 1,F p67 1] (by decide +kernel)
private theorem p2271407 : P 2271407 := luc 5 [F p2 1,F p1135703 1] (by decide +kernel)
private theorem p2273701 : P 2273701 := luc 7 [F p2 2,F p3 1,F p5 2,F p11 1,F p13 1,F p53 1] (by decide +kernel)
private theorem p2282537 : P 2282537 := luc 3 [F p2 3,F p285317 1] (by decide +kernel)
private theorem p2286877 : P 2286877 := luc 2 [F p2 2,F p3 1,F p190573 1] (by decide +kernel)
private theorem p2288107 : P 2288107 := luc 2 [F p2 1,F p3 2,F p317 1,F p401 1] (by decide +kernel)
private theorem p2326319 : P 2326319 := luc 7 [F p2 1,F p1163159 1] (by decide +kernel)
private theorem p2346719 : P 2346719 := luc 7 [F p2 1,F p11 1,F p106669 1] (by decide +kernel)
private theorem p2379451 : P 2379451 := luc 2 [F p2 1,F p3 1,F p5 2,F p29 1,F p547 1] (by decide +kernel)
private theorem p2423929 : P 2423929 := luc 11 [F p2 3,F p3 1,F p13 1,F p17 1,F p457 1] (by decide +kernel)
private theorem p2436823 : P 2436823 := luc 5 [F p2 1,F p3 2,F p331 1,F p409 1] (by decide +kernel)
private theorem p2437691 : P 2437691 := luc 2 [F p2 1,F p5 1,F p243769 1] (by decide +kernel)
private theorem p2441849 : P 2441849 := luc 3 [F p2 3,F p305231 1] (by decide +kernel)
private theorem p2452759 : P 2452759 := luc 7 [F p2 1,F p3 1,F p7 1,F p11 1,F p5309 1] (by decide +kernel)
private theorem p2461247 : P 2461247 := luc 5 [F p2 1,F p167 1,F p7369 1] (by decide +kernel)
private theorem p2474183 : P 2474183 := luc 5 [F p2 1,F p1237091 1] (by decide +kernel)
private theorem p2505379 : P 2505379 := luc 3 [F p2 1,F p3 1,F p19 1,F p21977 1] (by decide +kernel)
private theorem p2506759 : P 2506759 := luc 3 [F p2 1,F p3 1,F p417793 1] (by decide +kernel)
private theorem p2508769 : P 2508769 := luc 11 [F p2 5,F p3 2,F p31 1,F p281 1] (by decide +kernel)
private theorem p2530543 : P 2530543 := luc 3 [F p2 1,F p3 1,F p7 1,F p60251 1] (by decide +kernel)
private theorem p2653067 : P 2653067 := luc 2 [F p2 1,F p13 1,F p67 1,F p1523 1] (by decide +kernel)
private theorem p2682497 : P 2682497 := luc 3 [F p2 7,F p19 1,F p1103 1] (by decide +kernel)
private theorem p2722309 : P 2722309 := luc 2 [F p2 2,F p3 1,F p61 1,F p3719 1] (by decide +kernel)
private theorem p2755043 : P 2755043 := luc 2 [F p2 1,F p277 1,F p4973 1] (by decide +kernel)
private theorem p2783549 : P 2783549 := luc 2 [F p2 2,F p569 1,F p1223 1] (by decide +kernel)
private theorem p2808571 : P 2808571 := luc 2 [F p2 1,F p3 1,F p5 1,F p17 1,F p5507 1] (by decide +kernel)
private theorem p2817211 : P 2817211 := luc 2 [F p2 1,F p3 1,F p5 1,F p11 1,F p8537 1] (by decide +kernel)
private theorem p2853979 : P 2853979 := luc 7 [F p2 1,F p3 1,F p23 1,F p20681 1] (by decide +kernel)
private theorem p2861377 : P 2861377 := luc 10 [F p2 6,F p3 1,F p7 1,F p2129 1] (by decide +kernel)
private theorem p2861659 : P 2861659 := luc 2 [F p2 1,F p3 2,F p158981 1] (by decide +kernel)
private theorem p2867507 : P 2867507 := luc 2 [F p2 1,F p1087 1,F p1319 1] (by decide +kernel)
private theorem p2895359 : P 2895359 := luc 11 [F p2 1,F p137 1,F p10567 1] (by decide +kernel)
private theorem p2896121 : P 2896121 := luc 3 [F p2 3,F p5 1,F p17 1,F p4259 1] (by decide +kernel)
private theorem p2901397 : P 2901397 := luc 6 [F p2 2,F p3 1,F p241783 1] (by decide +kernel)
private theorem p2933713 : P 2933713 := luc 5 [F p2 4,F p3 3,F p6791 1] (by decide +kernel)
private theorem p2942909 : P 2942909 := luc 2 [F p2 2,F p67 1,F p79 1,F p139 1] (by decide +kernel)
private theorem p2951323 : P 2951323 := luc 5 [F p2 1,F p3 1,F p11 1,F p97 1,F p461 1] (by decide +kernel)
private theorem p2956199 : P 2956199 := luc 7 [F p2 1,F p7 1,F p17 1,F p12421 1] (by decide +kernel)
private theorem p2957753 : P 2957753 := luc 3 [F p2 3,F p7 1,F p52817 1] (by decide +kernel)
private theorem p2975341 : P 2975341 := luc 2 [F p2 2,F p3 1,F p5 1,F p17 1,F p2917 1] (by decide +kernel)
private theorem p3013957 : P 3013957 := luc 2 [F p2 2,F p3 3,F p11 1,F p43 1,F p59 1] (by decide +kernel)
private theorem p3019949 : P 3019949 := luc 2 [F p2 2,F p17 1,F p89 1,F p499 1] (by decide +kernel)
private theorem p3034439 : P 3034439 := luc 7 [F p2 1,F p11 2,F p12539 1] (by decide +kernel)
private theorem p3035371 : P 3035371 := luc 2 [F p2 1,F p3 1,F p5 1,F p13 1,F p43 1,F p181 1] (by decide +kernel)
private theorem p3041771 : P 3041771 := luc 2 [F p2 1,F p5 1,F p37 1,F p8221 1] (by decide +kernel)
private theorem p3043681 : P 3043681 := luc 23 [F p2 5,F p3 1,F p5 1,F p17 1,F p373 1] (by decide +kernel)
private theorem p3053059 : P 3053059 := luc 2 [F p2 1,F p3 1,F p199 1,F p2557 1] (by decide +kernel)
private theorem p3058883 : P 3058883 := luc 2 [F p2 1,F p83 1,F p18427 1] (by decide +kernel)
private theorem p3067403 : P 3067403 := luc 2 [F p2 1,F p13 1,F p117977 1] (by decide +kernel)
private theorem p3074719 : P 3074719 := luc 3 [F p2 1,F p3 1,F p191 1,F p2683 1] (by decide +kernel)
private theorem p3149563 : P 3149563 := luc 2 [F p2 1,F p3 1,F p13 1,F p149 1,F p271 1] (by decide +kernel)
private theorem p3150619 : P 3150619 := luc 2 [F p2 1,F p3 1,F p19 1,F p29 1,F p953 1] (by decide +kernel)
private theorem p3247087 : P 3247087 := luc 3 [F p2 1,F p3 1,F p541181 1] (by decide +kernel)
private theorem p3253241 : P 3253241 := luc 3 [F p2 3,F p5 1,F p81331 1] (by decide +kernel)
private theorem p3267787 : P 3267787 := luc 2 [F p2 1,F p3 1,F p544631 1] (by decide +kernel)
private theorem p3270643 : P 3270643 := luc 3 [F p2 1,F p3 1,F p601 1,F p907 1] (by decide +kernel)
private theorem p3291881 : P 3291881 := luc 7 [F p2 3,F p5 1,F p17 1,F p47 1,F p103 1] (by decide +kernel)
private theorem p3318599 : P 3318599 := luc 7 [F p2 1,F p1659299 1] (by decide +kernel)
private theorem p3322141 : P 3322141 := luc 6 [F p2 2,F p3 1,F p5 1,F p17 1,F p3257 1] (by decide +kernel)
private theorem p3323597 : P 3323597 := luc 2 [F p2 2,F p830899 1] (by decide +kernel)
private theorem p3340301 : P 3340301 := luc 2 [F p2 2,F p5 2,F p33403 1] (by decide +kernel)
private theorem p3400547 : P 3400547 := luc 2 [F p2 1,F p523 1,F p3251 1] (by decide +kernel)
private theorem p3404657 : P 3404657 := luc 3 [F p2 4,F p212791 1] (by decide +kernel)
private theorem p3454421 : P 3454421 := luc 3 [F p2 2,F p5 1,F p172721 1] (by decide +kernel)
private theorem p3490051 : P 3490051 := luc 3 [F p2 1,F p3 1,F p5 2,F p53 1,F p439 1] (by decide +kernel)
private theorem p3491149 : P 3491149 := luc 6 [F p2 2,F p3 1,F p59 1,F p4931 1] (by decide +kernel)
private theorem p3528011 : P 3528011 := luc 7 [F p2 1,F p5 1,F p17 1,F p20753 1] (by decide +kernel)
private theorem p3575471 : P 3575471 := luc 11 [F p2 1,F p5 1,F p167 1,F p2141 1] (by decide +kernel)
private theorem p3577967 : P 3577967 := luc 5 [F p2 1,F p7 1,F p19 1,F p13451 1] (by decide +kernel)
private theorem p3583777 : P 3583777 := luc 5 [F p2 5,F p3 1,F p7 1,F p5333 1] (by decide +kernel)
private theorem p3617407 : P 3617407 := luc 6 [F p2 1,F p3 3,F p13 1,F p5153 1] (by decide +kernel)
private theorem p3649831 : P 3649831 := luc 3 [F p2 1,F p3 1,F p5 1,F p121661 1] (by decide +kernel)
private theorem p3662761 : P 3662761 := luc 13 [F p2 3,F p3 1,F p5 1,F p131 1,F p233 1] (by decide +kernel)
private theorem p3671333 : P 3671333 := luc 2 [F p2 2,F p7 1,F p19 1,F p67 1,F p103 1] (by decide +kernel)
private theorem p3683819 : P 3683819 := luc 2 [F p2 1,F p23 1,F p53 1,F p1511 1] (by decide +kernel)
private theorem p3689993 : P 3689993 := luc 3 [F p2 3,F p31 1,F p14879 1] (by decide +kernel)
private theorem p3836321 : P 3836321 := luc 3 [F p2 5,F p5 1,F p23977 1] (by decide +kernel)
private theorem p3844583 : P 3844583 := luc 7 [F p2 1,F p7 1,F p311 1,F p883 1] (by decide +kernel)
private theorem p3850151 : P 3850151 := luc 7 [F p2 1,F p5 2,F p77003 1] (by decide +kernel)
private theorem p3865157 : P 3865157 := luc 2 [F p2 2,F p983 2] (by decide +kernel)
private theorem p3870259 : P 3870259 := luc 2 [F p2 1,F p3 1,F p7 1,F p43 1,F p2143 1] (by decide +kernel)
private theorem p3898841 : P 3898841 := luc 3 [F p2 3,F p5 1,F p11 1,F p8861 1] (by decide +kernel)
private theorem p3914087 : P 3914087 := luc 5 [F p2 1,F p11 1,F p177913 1] (by decide +kernel)
private theorem p3933073 : P 3933073 := luc 5 [F p2 4,F p3 2,F p11 1,F p13 1,F p191 1] (by decide +kernel)
private theorem p3935821 : P 3935821 := luc 2 [F p2 2,F p3 1,F p5 1,F p7 1,F p9371 1] (by decide +kernel)
private theorem p3975577 : P 3975577 := luc 5 [F p2 3,F p3 1,F p11 2,F p37 2] (by decide +kernel)
private theorem p3991223 : P 3991223 := luc 5 [F p2 1,F p1995611 1] (by decide +kernel)
private theorem p4007527 : P 4007527 := luc 3 [F p2 1,F p3 1,F p667921 1] (by decide +kernel)
private theorem p4013909 : P 4013909 := luc 2 [F p2 2,F p37 2,F p733 1] (by decide +kernel)
private theorem p4025029 : P 4025029 := luc 6 [F p2 2,F p3 1,F p7 1,F p47917 1] (by decide +kernel)
private theorem p4062127 : P 4062127 := luc 3 [F p2 1,F p3 1,F p677021 1] (by decide +kernel)
private theorem p4093223 : P 4093223 := luc 5 [F p2 1,F p7 1,F p61 1,F p4793 1] (by decide +kernel)
private theorem p4110797 : P 4110797 := luc 2 [F p2 2,F p439 1,F p2341 1] (by decide +kernel)
private theorem p4118861 : P 4118861 := luc 2 [F p2 2,F p5 1,F p41 1,F p5023 1] (by decide +kernel)
private theorem p4128233 : P 4128233 := luc 3 [F p2 3,F p331 1,F p1559 1] (by decide +kernel)
private theorem p4149373 : P 4149373 := luc 11 [F p2 2,F p3 1,F p19 1,F p18199 1] (by decide +kernel)
private theorem p4206379 : P 4206379 := luc 3 [F p2 1,F p3 1,F p11 1,F p17 1,F p23 1,F p163 1] (by decide +kernel)
private theorem p4215083 : P 4215083 := luc 2 [F p2 1,F p17 1,F p123973 1] (by decide +kernel)
private theorem p4237531 : P 4237531 := luc 7 [F p2 1,F p3 1,F p5 1,F p11 1,F p12841 1] (by decide +kernel)
private theorem p4261331 : P 4261331 := luc 6 [F p2 1,F p5 1,F p359 1,F p1187 1] (by decide +kernel)
private theorem p4275793 : P 4275793 := luc 5 [F p2 4,F p3 2,F p23 1,F p1291 1] (by decide +kernel)
private theorem p4329379 : P 4329379 := luc 10 [F p2 1,F p3 2,F p19 1,F p12659 1] (by decide +kernel)
private theorem p4365013 : P 4365013 := luc 5 [F p2 2,F p3 1,F p363751 1] (by decide +kernel)
private theorem p4371229 : P 4371229 := luc 10 [F p2 2,F p3 2,F p29 1,F p53 1,F p79 1] (by decide +kernel)
private theorem p4387013 : P 4387013 := luc 2 [F p2 2,F p7 1,F p156679 1] (by decide +kernel)
private theorem p4387073 : P 4387073 := luc 3 [F p2 8,F p17137 1] (by decide +kernel)
private theorem p4389727 : P 4389727 := luc 5 [F p2 1,F p3 1,F p11 1,F p227 1,F p293 1] (by decide +kernel)
private theorem p4404931 : P 4404931 := luc 2 [F p2 1,F p3 1,F p5 1,F p359 1,F p409 1] (by decide +kernel)
private theorem p4452379 : P 4452379 := luc 2 [F p2 1,F p3 1,F p7 1,F p227 1,F p467 1] (by decide +kernel)
private theorem p4526827 : P 4526827 := luc 2 [F p2 1,F p3 1,F p19 1,F p39709 1] (by decide +kernel)
private theorem p4560901 : P 4560901 := luc 6 [F p2 2,F p3 1,F p5 2,F p23 1,F p661 1] (by decide +kernel)
private theorem p4602383 : P 4602383 := luc 5 [F p2 1,F p79 1,F p29129 1] (by decide +kernel)
private theorem p4633457 : P 4633457 := luc 3 [F p2 4,F p73 1,F p3967 1] (by decide +kernel)
private theorem p4646357 : P 4646357 := luc 2 [F p2 2,F p11 1,F p13 1,F p8123 1] (by decide +kernel)
private theorem p4761013 : P 4761013 := luc 2 [F p2 2,F p3 1,F p37 1,F p10723 1] (by decide +kernel)
private theorem p4762253 : P 4762253 := luc 2 [F p2 2,F p11 1,F p108233 1] (by decide +kernel)
private theorem p4780459 : P 4780459 := luc 10 [F p2 1,F p3 4,F p23 1,F p1283 1] (by decide +kernel)
private theorem p4858811 : P 4858811 := luc 2 [F p2 1,F p5 1,F p11 1,F p44171 1] (by decide +kernel)
private theorem p4897831 : P 4897831 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p83 1,F p281 1] (by decide +kernel)
private theorem p4927607 : P 4927607 := luc 5 [F p2 1,F p727 1,F p3389 1] (by decide +kernel)
private theorem p4943707 : P 4943707 := luc 14 [F p2 1,F p3 1,F p73 1,F p11287 1] (by decide +kernel)
private theorem p4955059 : P 4955059 := luc 3 [F p2 1,F p3 2,F p17 1,F p16193 1] (by decide +kernel)
private theorem p4970683 : P 4970683 := luc 11 [F p2 1,F p3 2,F p271 1,F p1019 1] (by decide +kernel)
private theorem p5008063 : P 5008063 := luc 5 [F p2 1,F p3 1,F p179 1,F p4663 1] (by decide +kernel)
private theorem p5026403 : P 5026403 := luc 2 [F p2 1,F p31 1,F p81071 1] (by decide +kernel)
private theorem p5045263 : P 5045263 := luc 3 [F p2 1,F p3 1,F p47 1,F p17891 1] (by decide +kernel)
private theorem p5104129 : P 5104129 := luc 22 [F p2 9,F p3 1,F p3323 1] (by decide +kernel)
private theorem p5136721 : P 5136721 := luc 13 [F p2 4,F p3 1,F p5 1,F p17 1,F p1259 1] (by decide +kernel)
private theorem p5167079 : P 5167079 := luc 7 [F p2 1,F p7 1,F p369077 1] (by decide +kernel)
private theorem p5200667 : P 5200667 := luc 2 [F p2 1,F p73 1,F p179 1,F p199 1] (by decide +kernel)
private theorem p5295383 : P 5295383 := luc 5 [F p2 1,F p23 1,F p115117 1] (by decide +kernel)
private theorem p5304811 : P 5304811 := luc 10 [F p2 1,F p3 1,F p5 1,F p7 1,F p25261 1] (by decide +kernel)
private theorem p5331857 : P 5331857 := luc 3 [F p2 4,F p19 1,F p17539 1] (by decide +kernel)
private theorem p5363923 : P 5363923 := luc 2 [F p2 1,F p3 1,F p23 1,F p47 1,F p827 1] (by decide +kernel)
private theorem p5364241 : P 5364241 := luc 53 [F p2 4,F p3 1,F p5 1,F p7 1,F p31 1,F p103 1] (by decide +kernel)
private theorem p5406083 : P 5406083 := luc 2 [F p2 1,F p11 1,F p71 1,F p3461 1] (by decide +kernel)
private theorem p5483651 : P 5483651 := luc 10 [F p2 1,F p5 2,F p109673 1] (by decide +kernel)
private theorem p5485187 : P 5485187 := luc 5 [F p2 1,F p7 1,F p17 1,F p19 1,F p1213 1] (by decide +kernel)
private theorem p5511137 : P 5511137 := luc 3 [F p2 5,F p172223 1] (by decide +kernel)
private theorem p5531441 : P 5531441 := luc 3 [F p2 4,F p5 1,F p69143 1] (by decide +kernel)
private theorem p5536837 : P 5536837 := luc 2 [F p2 2,F p3 4,F p23 1,F p743 1] (by decide +kernel)
private theorem p5632853 : P 5632853 := luc 2 [F p2 2,F p587 1,F p2399 1] (by decide +kernel)
private theorem p5702819 : P 5702819 := luc 2 [F p2 1,F p11 1,F p259219 1] (by decide +kernel)
private theorem p5705629 : P 5705629 := luc 2 [F p2 2,F p3 1,F p475469 1] (by decide +kernel)
private theorem p5713151 : P 5713151 := luc 11 [F p2 1,F p5 2,F p163 1,F p701 1] (by decide +kernel)
private theorem p5848783 : P 5848783 := luc 3 [F p2 1,F p3 1,F p17 2,F p3373 1] (by decide +kernel)
private theorem p5860079 : P 5860079 := luc 7 [F p2 1,F p7 1,F p23 1,F p18199 1] (by decide +kernel)
private theorem p5869069 : P 5869069 := luc 2 [F p2 2,F p3 1,F p41 1,F p79 1,F p151 1] (by decide +kernel)
private theorem p5878969 : P 5878969 := luc 7 [F p2 3,F p3 1,F p244957 1] (by decide +kernel)
private theorem p5885083 : P 5885083 := luc 2 [F p2 1,F p3 3,F p7 1,F p15569 1] (by decide +kernel)
private theorem p5944291 : P 5944291 := luc 10 [F p2 1,F p3 1,F p5 1,F p11 1,F p18013 1] (by decide +kernel)
private theorem p6088079 : P 6088079 := luc 7 [F p2 1,F p101 1,F p30139 1] (by decide +kernel)
private theorem p6117767 : P 6117767 := luc 5 [F p2 1,F p3058883 1] (by decide +kernel)
private theorem p6176917 : P 6176917 := luc 6 [F p2 2,F p3 2,F p17 1,F p10093 1] (by decide +kernel)
private theorem p6235337 : P 6235337 := luc 3 [F p2 3,F p101 1,F p7717 1] (by decide +kernel)
private theorem p6238123 : P 6238123 := luc 11 [F p2 1,F p3 1,F p11 1,F p47 1,F p2011 1] (by decide +kernel)
private theorem p6365729 : P 6365729 := luc 3 [F p2 5,F p198929 1] (by decide +kernel)
private theorem p6383341 : P 6383341 := luc 2 [F p2 2,F p3 3,F p5 1,F p11821 1] (by decide +kernel)
private theorem p6417179 : P 6417179 := luc 2 [F p2 1,F p29 1,F p110641 1] (by decide +kernel)
private theorem p6421997 : P 6421997 := luc 3 [F p2 2,F p7 1,F p211 1,F p1087 1] (by decide +kernel)
private theorem p6490931 : P 6490931 := luc 2 [F p2 1,F p5 1,F p649093 1] (by decide +kernel)
private theorem p6507701 : P 6507701 := luc 2 [F p2 2,F p5 2,F p59 1,F p1103 1] (by decide +kernel)
private theorem p6516571 : P 6516571 := luc 3 [F p2 1,F p3 1,F p5 1,F p217219 1] (by decide +kernel)
private theorem p6529517 : P 6529517 := luc 2 [F p2 2,F p7 1,F p23 1,F p10139 1] (by decide +kernel)
private theorem p6587923 : P 6587923 := luc 3 [F p2 1,F p3 1,F p11 1,F p99817 1] (by decide +kernel)
private theorem p6638029 : P 6638029 := luc 2 [F p2 2,F p3 1,F p277 1,F p1997 1] (by decide +kernel)
private theorem p6775247 : P 6775247 := luc 5 [F p2 1,F p71 1,F p47713 1] (by decide +kernel)
private theorem p6886091 : P 6886091 := luc 2 [F p2 1,F p5 1,F p73 1,F p9433 1] (by decide +kernel)
private theorem p6990337 : P 6990337 := luc 15 [F p2 9,F p3 2,F p37 1,F p41 1] (by decide +kernel)
private theorem p7010357 : P 7010357 := luc 2 [F p2 2,F p179 1,F p9791 1] (by decide +kernel)
private theorem p7036343 : P 7036343 := luc 5 [F p2 1,F p103 1,F p34157 1] (by decide +kernel)
private theorem p7044629 : P 7044629 := luc 2 [F p2 2,F p1229 1,F p1433 1] (by decide +kernel)
private theorem p7111337 : P 7111337 := luc 3 [F p2 3,F p888917 1] (by decide +kernel)
private theorem p7130533 : P 7130533 := luc 2 [F p2 2,F p3 1,F p594211 1] (by decide +kernel)
private theorem p7194023 : P 7194023 := luc 7 [F p2 1,F p11 1,F p327001 1] (by decide +kernel)
private theorem p7204759 : P 7204759 := luc 3 [F p2 1,F p3 1,F p11 1,F p173 1,F p631 1] (by decide +kernel)
private theorem p7232761 : P 7232761 := luc 11 [F p2 3,F p3 3,F p5 1,F p37 1,F p181 1] (by decide +kernel)
private theorem p7276813 : P 7276813 := luc 2 [F p2 2,F p3 1,F p61 1,F p9941 1] (by decide +kernel)
private theorem p7412879 : P 7412879 := luc 11 [F p2 1,F p11 1,F p59 1,F p5711 1] (by decide +kernel)
private theorem p7460669 : P 7460669 := luc 2 [F p2 2,F p59 1,F p101 1,F p313 1] (by decide +kernel)
private theorem p7474483 : P 7474483 := luc 2 [F p2 1,F p3 2,F p83 1,F p5003 1] (by decide +kernel)
private theorem p7552771 : P 7552771 := luc 2 [F p2 1,F p3 1,F p5 1,F p271 1,F p929 1] (by decide +kernel)
private theorem p7686689 : P 7686689 := luc 3 [F p2 5,F p240209 1] (by decide +kernel)
private theorem p7797683 : P 7797683 := luc 2 [F p2 1,F p3898841 1] (by decide +kernel)
private theorem p7811029 : P 7811029 := luc 11 [F p2 2,F p3 2,F p216973 1] (by decide +kernel)
private theorem p7816057 : P 7816057 := luc 5 [F p2 3,F p3 1,F p17 1,F p19157 1] (by decide +kernel)
private theorem p7987799 : P 7987799 := luc 7 [F p2 1,F p7 1,F p13 1,F p43889 1] (by decide +kernel)
private theorem p8007211 : P 8007211 := luc 2 [F p2 1,F p3 2,F p5 1,F p88969 1] (by decide +kernel)
private theorem p8083139 : P 8083139 := luc 2 [F p2 1,F p7 3,F p11783 1] (by decide +kernel)
private theorem p8091521 : P 8091521 := luc 3 [F p2 7,F p5 1,F p47 1,F p269 1] (by decide +kernel)
private theorem p8180261 : P 8180261 := luc 10 [F p2 2,F p5 1,F p11 1,F p19 2,F p103 1] (by decide +kernel)
private theorem p8186447 : P 8186447 := luc 5 [F p2 1,F p4093223 1] (by decide +kernel)
private theorem p8319863 : P 8319863 := luc 5 [F p2 1,F p149 1,F p27919 1] (by decide +kernel)
private theorem p8431529 : P 8431529 := luc 3 [F p2 3,F p7 2,F p137 1,F p157 1] (by decide +kernel)
private theorem p8509649 : P 8509649 := luc 6 [F p2 4,F p7 1,F p75979 1] (by decide +kernel)
private theorem p8550359 : P 8550359 := luc 11 [F p2 1,F p31 1,F p137909 1] (by decide +kernel)
private theorem p8620571 : P 8620571 := luc 2 [F p2 1,F p5 1,F p7 2,F p73 1,F p241 1] (by decide +kernel)
private theorem p8674769 : P 8674769 := luc 3 [F p2 4,F p463 1,F p1171 1] (by decide +kernel)
private theorem p8694541 : P 8694541 := luc 6 [F p2 2,F p3 5,F p5 1,F p1789 1] (by decide +kernel)
private theorem p8767621 : P 8767621 := luc 2 [F p2 2,F p3 2,F p5 1,F p67 1,F p727 1] (by decide +kernel)
private theorem p8821399 : P 8821399 := luc 11 [F p2 1,F p3 1,F p1470233 1] (by decide +kernel)
private theorem p8882191 : P 8882191 := luc 3 [F p2 1,F p3 3,F p5 1,F p67 1,F p491 1] (by decide +kernel)
private theorem p8896841 : P 8896841 := luc 3 [F p2 3,F p5 1,F p97 1,F p2293 1] (by decide +kernel)
private theorem p8913689 : P 8913689 := luc 3 [F p2 3,F p7 2,F p22739 1] (by decide +kernel)
private theorem p9040249 : P 9040249 := luc 23 [F p2 3,F p3 4,F p7 1,F p1993 1] (by decide +kernel)
private theorem p9050087 : P 9050087 := luc 5 [F p2 1,F p17 1,F p23 1,F p71 1,F p163 1] (by decide +kernel)
private theorem p9139153 : P 9139153 := luc 15 [F p2 4,F p3 1,F p11 1,F p19 1,F p911 1] (by decide +kernel)
private theorem p9238069 : P 9238069 := luc 2 [F p2 2,F p3 2,F p7 2,F p5237 1] (by decide +kernel)
private theorem p9398243 : P 9398243 := luc 2 [F p2 1,F p7 1,F p671303 1] (by decide +kernel)
private theorem p9669571 : P 9669571 := luc 3 [F p2 1,F p3 1,F p5 1,F p322319 1] (by decide +kernel)
private theorem p9930527 : P 9930527 := luc 5 [F p2 1,F p23 1,F p59 1,F p3659 1] (by decide +kernel)
private theorem p9957511 : P 9957511 := luc 3 [F p2 1,F p3 2,F p5 1,F p31 1,F p43 1,F p83 1] (by decide +kernel)
private theorem p10053781 : P 10053781 := luc 7 [F p2 2,F p3 1,F p5 1,F p11 1,F p15233 1] (by decide +kernel)
private theorem p10130297 : P 10130297 := luc 3 [F p2 3,F p11 1,F p115117 1] (by decide +kernel)
private theorem p10282577 : P 10282577 := luc 3 [F p2 4,F p31 1,F p20731 1] (by decide +kernel)
private theorem p10297739 : P 10297739 := luc 2 [F p2 1,F p11 1,F p468079 1] (by decide +kernel)
private theorem p10329941 : P 10329941 := luc 2 [F p2 2,F p5 1,F p397 1,F p1301 1] (by decide +kernel)
private theorem p10435709 : P 10435709 := luc 2 [F p2 2,F p29 1,F p89963 1] (by decide +kernel)
private theorem p10485119 : P 10485119 := luc 7 [F p2 1,F p7 2,F p97 1,F p1103 1] (by decide +kernel)
private theorem p10705183 : P 10705183 := luc 3 [F p2 1,F p3 1,F p41 1,F p43517 1] (by decide +kernel)
private theorem p10710443 : P 10710443 := luc 2 [F p2 1,F p17 1,F p315013 1] (by decide +kernel)
private theorem p10942913 : P 10942913 := luc 3 [F p2 6,F p61 1,F p2803 1] (by decide +kernel)
private theorem p10984691 : P 10984691 := luc 2 [F p2 1,F p5 1,F p1098469 1] (by decide +kernel)
private theorem p11044841 : P 11044841 := luc 3 [F p2 3,F p5 1,F p419 1,F p659 1] (by decide +kernel)
private theorem p11079269 : P 11079269 := luc 2 [F p2 2,F p281 1,F p9857 1] (by decide +kernel)
private theorem p11265707 : P 11265707 := luc 2 [F p2 1,F p5632853 1] (by decide +kernel)
private theorem p11696359 : P 11696359 := luc 3 [F p2 1,F p3 1,F p53 1,F p36781 1] (by decide +kernel)
private theorem p11721667 : P 11721667 := luc 2 [F p2 1,F p3 1,F p11 1,F p177601 1] (by decide +kernel)
private theorem p11854571 : P 11854571 := luc 2 [F p2 1,F p5 1,F p7 2,F p13 1,F p1861 1] (by decide +kernel)
private theorem p12087367 : P 12087367 := luc 5 [F p2 1,F p3 1,F p47 1,F p42863 1] (by decide +kernel)
private theorem p12234979 : P 12234979 := luc 2 [F p2 1,F p3 2,F p7 1,F p97103 1] (by decide +kernel)
private theorem p12270763 : P 12270763 := luc 2 [F p2 1,F p3 2,F p7 1,F p97387 1] (by decide +kernel)
private theorem p12298877 : P 12298877 := luc 2 [F p2 2,F p3074719 1] (by decide +kernel)
private theorem p12448679 : P 12448679 := luc 22 [F p2 1,F p11 1,F p565849 1] (by decide +kernel)
private theorem p12461723 : P 12461723 := luc 2 [F p2 1,F p7 1,F p13 2,F p23 1,F p229 1] (by decide +kernel)
private theorem p12535123 : P 12535123 := luc 2 [F p2 1,F p3 1,F p73 1,F p28619 1] (by decide +kernel)
private theorem p12627973 : P 12627973 := luc 2 [F p2 2,F p3 2,F p7 1,F p50111 1] (by decide +kernel)
private theorem p12680183 : P 12680183 := luc 5 [F p2 1,F p19 1,F p113 1,F p2953 1] (by decide +kernel)
private theorem p12803407 : P 12803407 := luc 3 [F p2 1,F p3 1,F p7 2,F p11 1,F p37 1,F p107 1] (by decide +kernel)
private theorem p12807013 : P 12807013 := luc 5 [F p2 2,F p3 1,F p59 1,F p18089 1] (by decide +kernel)
private theorem p12993121 : P 12993121 := luc 26 [F p2 5,F p3 2,F p5 1,F p7 1,F p1289 1] (by decide +kernel)
private theorem p13025767 : P 13025767 := luc 3 [F p2 1,F p3 1,F p13 1,F p31 1,F p5387 1] (by decide +kernel)
private theorem p13066399 : P 13066399 := luc 3 [F p2 1,F p3 2,F p743 1,F p977 1] (by decide +kernel)
private theorem p13092809 : P 13092809 := luc 3 [F p2 3,F p59 1,F p27739 1] (by decide +kernel)
private theorem p13158883 : P 13158883 := luc 2 [F p2 1,F p3 3,F p11 1,F p22153 1] (by decide +kernel)
private theorem p13185097 : P 13185097 := luc 10 [F p2 3,F p3 1,F p549379 1] (by decide +kernel)
private theorem p13209929 : P 13209929 := luc 3 [F p2 3,F p109 1,F p15149 1] (by decide +kernel)
private theorem p13411157 : P 13411157 := luc 2 [F p2 2,F p11 4,F p229 1] (by decide +kernel)
private theorem p13471967 : P 13471967 := luc 5 [F p2 1,F p71 1,F p94873 1] (by decide +kernel)
private theorem p13555799 : P 13555799 := luc 11 [F p2 1,F p1051 1,F p6449 1] (by decide +kernel)
private theorem p13772183 : P 13772183 := luc 5 [F p2 1,F p6886091 1] (by decide +kernel)
private theorem p13798319 : P 13798319 := luc 13 [F p2 1,F p2543 1,F p2713 1] (by decide +kernel)
private theorem p13960267 : P 13960267 := luc 2 [F p2 1,F p3 1,F p1117 1,F p2083 1] (by decide +kernel)
private theorem p14237411 : P 14237411 := luc 2 [F p2 1,F p5 1,F p11 1,F p347 1,F p373 1] (by decide +kernel)
private theorem p14246189 : P 14246189 := luc 2 [F p2 2,F p11 1,F p41 1,F p53 1,F p149 1] (by decide +kernel)
private theorem p14395793 : P 14395793 := luc 3 [F p2 4,F p23 1,F p39119 1] (by decide +kernel)
private theorem p14457007 : P 14457007 := luc 6 [F p2 1,F p3 2,F p59 1,F p13613 1] (by decide +kernel)
private theorem p14691821 : P 14691821 := luc 2 [F p2 2,F p5 1,F p11 2,F p13 1,F p467 1] (by decide +kernel)
private theorem p14731921 : P 14731921 := luc 11 [F p2 4,F p3 2,F p5 1,F p7 1,F p37 1,F p79 1] (by decide +kernel)
private theorem p14909441 : P 14909441 := luc 3 [F p2 15,F p5 1,F p7 1,F p13 1] (by decide +kernel)
private theorem p15009707 : P 15009707 := luc 2 [F p2 1,F p53 1,F p141601 1] (by decide +kernel)
private theorem p15065263 : P 15065263 := luc 3 [F p2 1,F p3 2,F p131 1,F p6389 1] (by decide +kernel)
private theorem p15080753 : P 15080753 := luc 3 [F p2 4,F p389 1,F p2423 1] (by decide +kernel)
private theorem p15222469 : P 15222469 := luc 7 [F p2 2,F p3 1,F p641 1,F p1979 1] (by decide +kernel)
private theorem p15491753 : P 15491753 := luc 3 [F p2 3,F p37 1,F p199 1,F p263 1] (by decide +kernel)
private theorem p15928889 : P 15928889 := luc 3 [F p2 3,F p29 1,F p68659 1] (by decide +kernel)
private theorem p16061303 : P 16061303 := luc 5 [F p2 1,F p29 1,F p276919 1] (by decide +kernel)
private theorem p16183043 : P 16183043 := luc 2 [F p2 1,F p8091521 1] (by decide +kernel)
private theorem p16388311 : P 16388311 := luc 3 [F p2 1,F p3 1,F p5 1,F p337 1,F p1621 1] (by decide +kernel)
private theorem p16535581 : P 16535581 := luc 7 [F p2 2,F p3 1,F p5 1,F p275593 1] (by decide +kernel)
private theorem p16671773 : P 16671773 := luc 2 [F p2 2,F p13 1,F p320611 1] (by decide +kernel)
private theorem p16742641 : P 16742641 := luc 7 [F p2 4,F p3 1,F p5 1,F p69761 1] (by decide +kernel)
private theorem p16770263 : P 16770263 := luc 5 [F p2 1,F p17 1,F p493243 1] (by decide +kernel)
private theorem p16770967 : P 16770967 := luc 3 [F p2 1,F p3 1,F p107 1,F p151 1,F p173 1] (by decide +kernel)
private theorem p16802111 : P 16802111 := luc 14 [F p2 1,F p5 1,F p13 1,F p307 1,F p421 1] (by decide +kernel)
private theorem p16912013 : P 16912013 := luc 2 [F p2 2,F p13 1,F p325231 1] (by decide +kernel)
private theorem p17089609 : P 17089609 := luc 7 [F p2 3,F p3 1,F p712067 1] (by decide +kernel)
private theorem p17166931 : P 17166931 := luc 10 [F p2 1,F p3 1,F p5 1,F p11 1,F p52021 1] (by decide +kernel)
private theorem p17184941 : P 17184941 := luc 2 [F p2 2,F p5 1,F p109 1,F p7883 1] (by decide +kernel)
private theorem p17205043 : P 17205043 := luc 2 [F p2 1,F p3 1,F p2867507 1] (by decide +kernel)
private theorem p17212253 : P 17212253 := luc 2 [F p2 2,F p19 1,F p37 1,F p6121 1] (by decide +kernel)
private theorem p17465033 : P 17465033 := luc 3 [F p2 3,F p13 1,F p61 1,F p2753 1] (by decide +kernel)
private theorem p17564849 : P 17564849 := luc 3 [F p2 4,F p7 1,F p31 1,F p5059 1] (by decide +kernel)
private theorem p17593913 : P 17593913 := luc 5 [F p2 3,F p7 1,F p17 1,F p18481 1] (by decide +kernel)
private theorem p17860267 : P 17860267 := luc 2 [F p2 1,F p3 2,F p19 1,F p52223 1] (by decide +kernel)
private theorem p17938273 : P 17938273 := luc 5 [F p2 5,F p3 1,F p11 1,F p16987 1] (by decide +kernel)
private theorem p18422629 : P 18422629 := luc 10 [F p2 2,F p3 1,F p7 2,F p17 1,F p19 1,F p97 1] (by decide +kernel)
private theorem p18607987 : P 18607987 := luc 13 [F p2 1,F p3 2,F p1033777 1] (by decide +kernel)
private theorem p18670789 : P 18670789 := luc 6 [F p2 2,F p3 2,F p659 1,F p787 1] (by decide +kernel)
private theorem p18678091 : P 18678091 := luc 3 [F p2 1,F p3 1,F p5 1,F p622603 1] (by decide +kernel)
private theorem p18791837 : P 18791837 := luc 2 [F p2 2,F p7 1,F p19 1,F p35323 1] (by decide +kernel)
private theorem p18881173 : P 18881173 := luc 6 [F p2 2,F p3 2,F p71 1,F p83 1,F p89 1] (by decide +kernel)
private theorem p18944293 : P 18944293 := luc 5 [F p2 2,F p3 1,F p19 1,F p83089 1] (by decide +kernel)
private theorem p19092419 : P 19092419 := luc 2 [F p2 1,F p127 1,F p75167 1] (by decide +kernel)
private theorem p19678103 : P 19678103 := luc 5 [F p2 1,F p2689 1,F p3659 1] (by decide +kernel)
private theorem p19695449 : P 19695449 := luc 3 [F p2 3,F p113 1,F p21787 1] (by decide +kernel)
private theorem p19819519 : P 19819519 := luc 3 [F p2 1,F p3 1,F p17 1,F p194309 1] (by decide +kernel)
private theorem p20053841 : P 20053841 := luc 6 [F p2 4,F p5 1,F p250673 1] (by decide +kernel)
private theorem p20284697 : P 20284697 := luc 3 [F p2 3,F p61 1,F p197 1,F p211 1] (by decide +kernel)
private theorem p20330693 : P 20330693 := luc 2 [F p2 2,F p59 1,F p277 1,F p311 1] (by decide +kernel)
private theorem p20439701 : P 20439701 := luc 2 [F p2 2,F p5 2,F p204397 1] (by decide +kernel)
private theorem p20565533 : P 20565533 := luc 2 [F p2 2,F p13 1,F p395491 1] (by decide +kernel)
private theorem p20846957 : P 20846957 := luc 2 [F p2 2,F p13 1,F p400903 1] (by decide +kernel)
private theorem p21300101 : P 21300101 := luc 2 [F p2 2,F p5 2,F p31 1,F p6871 1] (by decide +kernel)
private theorem p21415619 : P 21415619 := luc 2 [F p2 1,F p7 1,F p131 1,F p11677 1] (by decide +kernel)
private theorem p21605911 : P 21605911 := luc 21 [F p2 1,F p3 1,F p5 1,F p720197 1] (by decide +kernel)
private theorem p21704443 : P 21704443 := luc 2 [F p2 1,F p3 1,F p3617407 1] (by decide +kernel)
private theorem p21710177 : P 21710177 := luc 3 [F p2 5,F p151 1,F p4493 1] (by decide +kernel)
private theorem p21797953 : P 21797953 := luc 5 [F p2 6,F p3 1,F p11 1,F p10321 1] (by decide +kernel)
private theorem p22515881 : P 22515881 := luc 3 [F p2 3,F p5 1,F p562897 1] (by decide +kernel)
private theorem p22613333 : P 22613333 := luc 2 [F p2 2,F p7 1,F p17 1,F p47507 1] (by decide +kernel)
private theorem p22766977 : P 22766977 := luc 11 [F p2 7,F p3 2,F p19763 1] (by decide +kernel)
private theorem p23145581 : P 23145581 := luc 3 [F p2 2,F p5 1,F p1157279 1] (by decide +kernel)
private theorem p23611507 : P 23611507 := luc 2 [F p2 1,F p3 1,F p727 1,F p5413 1] (by decide +kernel)
private theorem p23680429 : P 23680429 := luc 2 [F p2 2,F p3 1,F p1973369 1] (by decide +kernel)
private theorem p23801753 : P 23801753 := luc 5 [F p2 3,F p13 1,F p79 1,F p2897 1] (by decide +kernel)
private theorem p24334159 : P 24334159 := luc 3 [F p2 1,F p3 1,F p479 1,F p8467 1] (by decide +kernel)
private theorem p24430001 : P 24430001 := luc 11 [F p2 4,F p5 4,F p7 1,F p349 1] (by decide +kernel)
private theorem p24494081 : P 24494081 := luc 3 [F p2 14,F p5 1,F p13 1,F p23 1] (by decide +kernel)
private theorem p24766681 : P 24766681 := luc 17 [F p2 3,F p3 1,F p5 1,F p173 1,F p1193 1] (by decide +kernel)
private theorem p24774857 : P 24774857 := luc 3 [F p2 3,F p619 1,F p5003 1] (by decide +kernel)
private theorem p24799903 : P 24799903 := luc 3 [F p2 1,F p3 1,F p19 1,F p83 1,F p2621 1] (by decide +kernel)
private theorem p24863281 : P 24863281 := luc 29 [F p2 4,F p3 1,F p5 1,F p13 2,F p613 1] (by decide +kernel)
private theorem p25000771 : P 25000771 := luc 3 [F p2 1,F p3 1,F p5 1,F p19 1,F p23 1,F p1907 1] (by decide +kernel)
private theorem p25020901 : P 25020901 := luc 7 [F p2 2,F p3 4,F p5 2,F p3089 1] (by decide +kernel)
private theorem p25275203 : P 25275203 := luc 2 [F p2 1,F p181 1,F p69821 1] (by decide +kernel)
private theorem p25325071 : P 25325071 := luc 3 [F p2 1,F p3 1,F p5 1,F p17 2,F p23 1,F p127 1] (by decide +kernel)
private theorem p25409561 : P 25409561 := luc 6 [F p2 3,F p5 1,F p11 1,F p17 1,F p43 1,F p79 1] (by decide +kernel)
private theorem p25790231 : P 25790231 := luc 11 [F p2 1,F p5 1,F p41 1,F p62903 1] (by decide +kernel)
private theorem p25977311 : P 25977311 := luc 37 [F p2 1,F p5 1,F p163 1,F p15937 1] (by decide +kernel)
private theorem p26200609 : P 26200609 := luc 13 [F p2 5,F p3 1,F p7 1,F p127 1,F p307 1] (by decide +kernel)
private theorem p26209957 : P 26209957 := luc 6 [F p2 2,F p3 1,F p131 1,F p16673 1] (by decide +kernel)
private theorem p26271617 : P 26271617 := luc 3 [F p2 7,F p7 1,F p109 1,F p269 1] (by decide +kernel)
private theorem p26341057 : P 26341057 := luc 5 [F p2 6,F p3 2,F p7 1,F p47 1,F p139 1] (by decide +kernel)
private theorem p26448167 : P 26448167 := luc 5 [F p2 1,F p53 1,F p59 1,F p4229 1] (by decide +kernel)
private theorem p26518153 : P 26518153 := luc 5 [F p2 3,F p3 1,F p47 1,F p23509 1] (by decide +kernel)
private theorem p27071269 : P 27071269 := luc 2 [F p2 2,F p3 1,F p7 1,F p29 1,F p11113 1] (by decide +kernel)
private theorem p27111599 : P 27111599 := luc 7 [F p2 1,F p13555799 1] (by decide +kernel)
private theorem p27579569 : P 27579569 := luc 3 [F p2 4,F p1723723 1] (by decide +kernel)
private theorem p28199159 : P 28199159 := luc 7 [F p2 1,F p13 1,F p17 1,F p63799 1] (by decide +kernel)
private theorem p28300637 : P 28300637 := luc 2 [F p2 2,F p7 2,F p13 1,F p29 1,F p383 1] (by decide +kernel)
private theorem p28334197 : P 28334197 := luc 2 [F p2 2,F p3 2,F p11 1,F p71551 1] (by decide +kernel)
private theorem p28698011 : P 28698011 := luc 6 [F p2 1,F p5 1,F p11 1,F p317 1,F p823 1] (by decide +kernel)
private theorem p28742711 : P 28742711 := luc 7 [F p2 1,F p5 1,F p37 1,F p131 1,F p593 1] (by decide +kernel)
private theorem p28993843 : P 28993843 := luc 2 [F p2 1,F p3 3,F p536923 1] (by decide +kernel)
private theorem p29377459 : P 29377459 := luc 2 [F p2 1,F p3 3,F p11 1,F p19 2,F p137 1] (by decide +kernel)
private theorem p30012211 : P 30012211 := luc 2 [F p2 1,F p3 2,F p5 1,F p19 1,F p17551 1] (by decide +kernel)
private theorem p30026651 : P 30026651 := luc 2 [F p2 1,F p5 2,F p19 1,F p31607 1] (by decide +kernel)
private theorem p30158419 : P 30158419 := luc 3 [F p2 1,F p3 1,F p5026403 1] (by decide +kernel)
private theorem p30436811 : P 30436811 := luc 10 [F p2 1,F p5 1,F p3043681 1] (by decide +kernel)
private theorem p30448981 : P 30448981 := luc 2 [F p2 2,F p3 3,F p5 1,F p113 1,F p499 1] (by decide +kernel)
private theorem p31075871 : P 31075871 := luc 7 [F p2 1,F p5 1,F p7 1,F p443941 1] (by decide +kernel)
private theorem p31264229 : P 31264229 := luc 2 [F p2 2,F p7816057 1] (by decide +kernel)
private theorem p31528547 : P 31528547 := luc 2 [F p2 1,F p7 1,F p43 1,F p83 1,F p631 1] (by decide +kernel)
private theorem p32172403 : P 32172403 := luc 2 [F p2 1,F p3 1,F p127 1,F p42221 1] (by decide +kernel)
private theorem p32244533 : P 32244533 := luc 2 [F p2 2,F p41 1,F p196613 1] (by decide +kernel)
private theorem p32524273 : P 32524273 := luc 5 [F p2 4,F p3 2,F p11 1,F p20533 1] (by decide +kernel)
private theorem p32826077 : P 32826077 := luc 2 [F p2 2,F p41 1,F p200159 1] (by decide +kernel)
private theorem p33203381 : P 33203381 := luc 3 [F p2 2,F p5 1,F p7 2,F p17 1,F p1993 1] (by decide +kernel)
private theorem p33343547 : P 33343547 := luc 2 [F p2 1,F p16671773 1] (by decide +kernel)
private theorem p33508261 : P 33508261 := luc 7 [F p2 2,F p3 2,F p5 1,F p186157 1] (by decide +kernel)
private theorem p33819391 : P 33819391 := luc 3 [F p2 1,F p3 3,F p5 1,F p11 1,F p59 1,F p193 1] (by decide +kernel)
private theorem p33862471 : P 33862471 := luc 11 [F p2 1,F p3 1,F p5 1,F p17 1,F p67 1,F p991 1] (by decide +kernel)
private theorem p33885091 : P 33885091 := luc 7 [F p2 1,F p3 2,F p5 1,F p376501 1] (by decide +kernel)
private theorem p34372607 : P 34372607 := luc 5 [F p2 1,F p17 1,F p523 1,F p1933 1] (by decide +kernel)
private theorem p34565689 : P 34565689 := luc 26 [F p2 3,F p3 2,F p23 1,F p20873 1] (by decide +kernel)
private theorem p34650163 : P 34650163 := luc 3 [F p2 1,F p3 2,F p167 1,F p11527 1] (by decide +kernel)
private theorem p35843987 : P 35843987 := luc 2 [F p2 1,F p47 1,F p381319 1] (by decide +kernel)
private theorem p36204929 : P 36204929 := luc 3 [F p2 7,F p282851 1] (by decide +kernel)
private theorem p36411377 : P 36411377 := luc 3 [F p2 4,F p233 1,F p9767 1] (by decide +kernel)
private theorem p36577873 : P 36577873 := luc 5 [F p2 4,F p3 3,F p227 1,F p373 1] (by decide +kernel)
private theorem p37899731 : P 37899731 := luc 2 [F p2 1,F p5 1,F p11 1,F p344543 1] (by decide +kernel)
private theorem p37919543 : P 37919543 := luc 5 [F p2 1,F p433 1,F p43787 1] (by decide +kernel)
private theorem p38272001 : P 38272001 := luc 3 [F p2 10,F p5 3,F p13 1,F p23 1] (by decide +kernel)
private theorem p38616211 : P 38616211 := luc 3 [F p2 1,F p3 3,F p5 1,F p89 1,F p1607 1] (by decide +kernel)
private theorem p39294841 : P 39294841 := luc 7 [F p2 3,F p3 1,F p5 1,F p13 1,F p25189 1] (by decide +kernel)
private theorem p39527539 : P 39527539 := luc 2 [F p2 1,F p3 1,F p6587923 1] (by decide +kernel)
private theorem p39743681 : P 39743681 := luc 3 [F p2 6,F p5 1,F p124199 1] (by decide +kernel)
private theorem p39771139 : P 39771139 := luc 2 [F p2 1,F p3 1,F p11 1,F p602593 1] (by decide +kernel)
private theorem p40651483 : P 40651483 := luc 2 [F p2 1,F p3 1,F p6775247 1] (by decide +kernel)
private theorem p40768219 : P 40768219 := luc 2 [F p2 1,F p3 3,F p754967 1] (by decide +kernel)
private theorem p40954211 : P 40954211 := luc 2 [F p2 1,F p5 1,F p11 1,F p372311 1] (by decide +kernel)
private theorem p41023987 : P 41023987 := luc 2 [F p2 1,F p3 1,F p1381 1,F p4951 1] (by decide +kernel)
private theorem p41266793 : P 41266793 := luc 3 [F p2 3,F p7 1,F p523 1,F p1409 1] (by decide +kernel)
private theorem p41923001 : P 41923001 := luc 3 [F p2 3,F p5 3,F p7 1,F p53 1,F p113 1] (by decide +kernel)
private theorem p42666667 : P 42666667 := luc 3 [F p2 1,F p3 1,F p7 1,F p19 1,F p127 1,F p421 1] (by decide +kernel)
private theorem p42924691 : P 42924691 := luc 10 [F p2 1,F p3 2,F p5 1,F p617 1,F p773 1] (by decide +kernel)
private theorem p42949559 : P 42949559 := luc 7 [F p2 1,F p103 1,F p208493 1] (by decide +kernel)
private theorem p43899413 : P 43899413 := luc 2 [F p2 2,F p743 1,F p14771 1] (by decide +kernel)
private theorem p44049311 : P 44049311 := luc 11 [F p2 1,F p5 1,F p4404931 1] (by decide +kernel)
private theorem p44402473 : P 44402473 := luc 5 [F p2 3,F p3 3,F p199 1,F p1033 1] (by decide +kernel)
private theorem p44611067 : P 44611067 := luc 2 [F p2 1,F p2129 1,F p10477 1] (by decide +kernel)
private theorem p44767757 : P 44767757 := luc 2 [F p2 2,F p11 1,F p1017449 1] (by decide +kernel)
private theorem p44825801 : P 44825801 := luc 3 [F p2 3,F p5 2,F p224129 1] (by decide +kernel)
private theorem p45226667 : P 45226667 := luc 2 [F p2 1,F p22613333 1] (by decide +kernel)
private theorem p45288433 : P 45288433 := luc 5 [F p2 4,F p3 2,F p7 1,F p179 1,F p251 1] (by decide +kernel)
private theorem p45308117 : P 45308117 := luc 2 [F p2 2,F p7 1,F p41 1,F p61 1,F p647 1] (by decide +kernel)
private theorem p45400417 : P 45400417 := luc 5 [F p2 5,F p3 1,F p472921 1] (by decide +kernel)
private theorem p45461503 : P 45461503 := luc 3 [F p2 1,F p3 2,F p17 1,F p29 1,F p47 1,F p109 1] (by decide +kernel)
private theorem p45511177 : P 45511177 := luc 5 [F p2 3,F p3 1,F p17 1,F p331 1,F p337 1] (by decide +kernel)
private theorem p45777313 : P 45777313 := luc 15 [F p2 5,F p3 5,F p7 1,F p29 2] (by decide +kernel)
private theorem p45960667 : P 45960667 := luc 2 [F p2 1,F p3 1,F p439 1,F p17449 1] (by decide +kernel)
private theorem p46785437 : P 46785437 := luc 2 [F p2 2,F p11696359 1] (by decide +kernel)
private theorem p47745017 : P 47745017 := luc 3 [F p2 3,F p11 1,F p542557 1] (by decide +kernel)
private theorem p48051041 : P 48051041 := luc 3 [F p2 5,F p5 1,F p300319 1] (by decide +kernel)
private theorem p48728747 : P 48728747 := luc 2 [F p2 1,F p11 1,F p41 1,F p89 1,F p607 1] (by decide +kernel)
private theorem p49048577 : P 49048577 := luc 3 [F p2 10,F p19 1,F p2521 1] (by decide +kernel)
private theorem p49625179 : P 49625179 := luc 2 [F p2 1,F p3 1,F p1597 1,F p5179 1] (by decide +kernel)
private theorem p50259823 : P 50259823 := luc 5 [F p2 1,F p3 1,F p101 1,F p197 1,F p421 1] (by decide +kernel)
private theorem p50679781 : P 50679781 := luc 6 [F p2 2,F p3 1,F p5 1,F p101 1,F p8363 1] (by decide +kernel)
private theorem p52318369 : P 52318369 := luc 7 [F p2 5,F p3 2,F p59 1,F p3079 1] (by decide +kernel)
private theorem p52780723 : P 52780723 := luc 5 [F p2 1,F p3 1,F p23 1,F p37 1,F p10337 1] (by decide +kernel)
private theorem p54381391 : P 54381391 := luc 7 [F p2 1,F p3 1,F p5 1,F p7 1,F p258959 1] (by decide +kernel)
private theorem p54834613 : P 54834613 := luc 2 [F p2 2,F p3 1,F p7 1,F p439 1,F p1487 1] (by decide +kernel)
private theorem p55841069 : P 55841069 := luc 2 [F p2 2,F p13960267 1] (by decide +kernel)
private theorem p55941211 : P 55941211 := luc 7 [F p2 1,F p3 2,F p5 1,F p13 1,F p137 1,F p349 1] (by decide +kernel)
private theorem p56082857 : P 56082857 := luc 3 [F p2 3,F p7010357 1] (by decide +kernel)
private theorem p57127417 : P 57127417 := luc 5 [F p2 3,F p3 1,F p67 1,F p35527 1] (by decide +kernel)
private theorem p59392813 : P 59392813 := luc 2 [F p2 2,F p3 1,F p29 1,F p170669 1] (by decide +kernel)
private theorem p59620367 : P 59620367 := luc 5 [F p2 1,F p13 1,F p19 1,F p120689 1] (by decide +kernel)
private theorem p60053303 : P 60053303 := luc 5 [F p2 1,F p30026651 1] (by decide +kernel)
private theorem p61112353 : P 61112353 := luc 10 [F p2 5,F p3 1,F p7 1,F p211 1,F p431 1] (by decide +kernel)
private theorem p62464901 : P 62464901 := luc 10 [F p2 2,F p5 2,F p624649 1] (by decide +kernel)
private theorem p62732801 : P 62732801 := luc 3 [F p2 9,F p5 2,F p13 2,F p29 1] (by decide +kernel)
private theorem p62897587 : P 62897587 := luc 2 [F p2 1,F p3 1,F p17 1,F p616643 1] (by decide +kernel)
private theorem p62973137 : P 62973137 := luc 3 [F p2 4,F p3935821 1] (by decide +kernel)
private theorem p63829481 : P 63829481 := luc 3 [F p2 3,F p5 1,F p11 1,F p13 1,F p11159 1] (by decide +kernel)
private theorem p64489067 : P 64489067 := luc 2 [F p2 1,F p32244533 1] (by decide +kernel)
private theorem p64523401 : P 64523401 := luc 7 [F p2 3,F p3 1,F p5 2,F p31 1,F p3469 1] (by decide +kernel)
private theorem p64818421 : P 64818421 := luc 2 [F p2 2,F p3 1,F p5 1,F p1080307 1] (by decide +kernel)
private theorem p65369251 : P 65369251 := luc 3 [F p2 1,F p3 2,F p5 3,F p17 1,F p1709 1] (by decide +kernel)
private theorem p67670429 : P 67670429 := luc 2 [F p2 2,F p7 1,F p163 1,F p14827 1] (by decide +kernel)
private theorem p67926457 : P 67926457 := luc 10 [F p2 3,F p3 2,F p13 1,F p31 1,F p2341 1] (by decide +kernel)
private theorem p70255007 : P 70255007 := luc 5 [F p2 1,F p239 1,F p146977 1] (by decide +kernel)
private theorem p70489999 : P 70489999 := luc 3 [F p2 1,F p3 2,F p1319 1,F p2969 1] (by decide +kernel)
private theorem p72513403 : P 72513403 := luc 2 [F p2 1,F p3 1,F p13 1,F p31 1,F p29989 1] (by decide +kernel)
private theorem p72526507 : P 72526507 := luc 2 [F p2 1,F p3 1,F p13 1,F p29 1,F p32063 1] (by decide +kernel)
private theorem p72904609 : P 72904609 := luc 22 [F p2 5,F p3 2,F p7 1,F p29 2,F p43 1] (by decide +kernel)
private theorem p73377883 : P 73377883 := luc 2 [F p2 1,F p3 2,F p17 1,F p37 1,F p6481 1] (by decide +kernel)
private theorem p75437311 : P 75437311 := luc 11 [F p2 1,F p3 1,F p5 1,F p13 1,F p67 1,F p2887 1] (by decide +kernel)
private theorem p75461051 : P 75461051 := luc 2 [F p2 1,F p5 2,F p7 1,F p149 1,F p1447 1] (by decide +kernel)
private theorem p75462341 : P 75462341 := luc 2 [F p2 2,F p5 1,F p137 1,F p27541 1] (by decide +kernel)
private theorem p76678421 : P 76678421 := luc 2 [F p2 2,F p5 1,F p7 1,F p13 1,F p42131 1] (by decide +kernel)
private theorem p76792619 : P 76792619 := luc 2 [F p2 1,F p7 1,F p5485187 1] (by decide +kernel)
private theorem p79206401 : P 79206401 := luc 3 [F p2 11,F p5 2,F p7 1,F p13 1,F p17 1] (by decide +kernel)
private theorem p79487363 : P 79487363 := luc 2 [F p2 1,F p39743681 1] (by decide +kernel)
private theorem p80072089 : P 80072089 := luc 14 [F p2 3,F p3 1,F p379 1,F p8803 1] (by decide +kernel)
private theorem p80466943 : P 80466943 := luc 3 [F p2 1,F p3 1,F p13411157 1] (by decide +kernel)
private theorem p80909779 : P 80909779 := luc 2 [F p2 1,F p3 1,F p1699 1,F p7937 1] (by decide +kernel)
private theorem p81707903 : P 81707903 := luc 5 [F p2 1,F p47 1,F p869233 1] (by decide +kernel)
private theorem p83417053 : P 83417053 := luc 2 [F p2 2,F p3 1,F p113 1,F p227 1,F p271 1] (by decide +kernel)
private theorem p84503953 : P 84503953 := luc 5 [F p2 4,F p3 3,F p13 1,F p41 1,F p367 1] (by decide +kernel)
private theorem p85149049 : P 85149049 := luc 7 [F p2 3,F p3 1,F p599 1,F p5923 1] (by decide +kernel)
private theorem p85157797 : P 85157797 := luc 2 [F p2 2,F p3 1,F p47 1,F p150989 1] (by decide +kernel)
private theorem p85424467 : P 85424467 := luc 2 [F p2 1,F p3 1,F p14237411 1] (by decide +kernel)
private theorem p85931647 : P 85931647 := luc 3 [F p2 1,F p3 1,F p313 1,F p45757 1] (by decide +kernel)
private theorem p86742947 : P 86742947 := luc 2 [F p2 1,F p619 1,F p70067 1] (by decide +kernel)
private theorem p87773041 : P 87773041 := luc 13 [F p2 4,F p3 2,F p5 1,F p17 1,F p71 1,F p101 1] (by decide +kernel)
private theorem p88476151 : P 88476151 := luc 3 [F p2 1,F p3 1,F p5 2,F p7 1,F p84263 1] (by decide +kernel)
private theorem p89729813 : P 89729813 := luc 2 [F p2 2,F p41 1,F p547133 1] (by decide +kernel)
private theorem p91245227 : P 91245227 := luc 2 [F p2 1,F p43 1,F p1060991 1] (by decide +kernel)
private theorem p92425493 : P 92425493 := luc 2 [F p2 2,F p61 1,F p378793 1] (by decide +kernel)
private theorem p92467261 : P 92467261 := luc 2 [F p2 2,F p3 2,F p5 1,F p107 1,F p4801 1] (by decide +kernel)
private theorem p93903037 : P 93903037 := luc 2 [F p2 2,F p3 1,F p17 2,F p27077 1] (by decide +kernel)
private theorem p95283431 : P 95283431 := luc 11 [F p2 1,F p5 1,F p11 1,F p866213 1] (by decide +kernel)
private theorem p95490113 : P 95490113 := luc 3 [F p2 6,F p23 1,F p64871 1] (by decide +kernel)
private theorem p95635601 : P 95635601 := luc 3 [F p2 4,F p5 2,F p47 1,F p5087 1] (by decide +kernel)
private theorem p96426667 : P 96426667 := luc 5 [F p2 1,F p3 3,F p7 1,F p255097 1] (by decide +kernel)
private theorem p98391017 : P 98391017 := luc 3 [F p2 3,F p12298877 1] (by decide +kernel)
private theorem p99941483 : P 99941483 := luc 2 [F p2 1,F p19 1,F p29 1,F p89 1,F p1019 1] (by decide +kernel)
private theorem p102279257 : P 102279257 := luc 3 [F p2 3,F p41 1,F p311827 1] (by decide +kernel)
private theorem p102889231 : P 102889231 := luc 7 [F p2 1,F p3 1,F p5 1,F p37 1,F p92693 1] (by decide +kernel)
private theorem p104834911 : P 104834911 := luc 6 [F p2 1,F p3 1,F p5 1,F p47 1,F p149 1,F p499 1] (by decide +kernel)
private theorem p106126679 : P 106126679 := luc 7 [F p2 1,F p7 1,F p659 1,F p11503 1] (by decide +kernel)
private theorem p106762133 : P 106762133 := luc 2 [F p2 2,F p71 1,F p375923 1] (by decide +kernel)
private theorem p107096747 : P 107096747 := luc 2 [F p2 1,F p43 1,F p907 1,F p1373 1] (by decide +kernel)
private theorem p109056307 : P 109056307 := luc 3 [F p2 1,F p3 1,F p73 1,F p248987 1] (by decide +kernel)
private theorem p109326859 : P 109326859 := luc 2 [F p2 1,F p3 1,F p2971 1,F p6133 1] (by decide +kernel)
private theorem p109460831 : P 109460831 := luc 14 [F p2 1,F p5 1,F p971 1,F p11273 1] (by decide +kernel)
private theorem p110160403 : P 110160403 := luc 2 [F p2 1,F p3 1,F p11 1,F p1669097 1] (by decide +kernel)
private theorem p111453841 : P 111453841 := luc 19 [F p2 4,F p3 3,F p5 1,F p51599 1] (by decide +kernel)
private theorem p112068547 : P 112068547 := luc 5 [F p2 1,F p3 1,F p18678091 1] (by decide +kernel)
private theorem p112405847 : P 112405847 := luc 5 [F p2 1,F p7 1,F p41 1,F p113 1,F p1733 1] (by decide +kernel)
private theorem p113336789 : P 113336789 := luc 2 [F p2 2,F p28334197 1] (by decide +kernel)
private theorem p115595947 : P 115595947 := luc 2 [F p2 1,F p3 2,F p6421997 1] (by decide +kernel)
private theorem p116134573 : P 116134573 := luc 6 [F p2 2,F p3 1,F p43 1,F p225067 1] (by decide +kernel)
private theorem p116305487 : P 116305487 := luc 5 [F p2 1,F p11 1,F p29 1,F p182297 1] (by decide +kernel)
private theorem p119680381 : P 119680381 := luc 2 [F p2 2,F p3 2,F p5 1,F p664891 1] (by decide +kernel)
private theorem p119746241 : P 119746241 := luc 3 [F p2 6,F p5 1,F p41 1,F p9127 1] (by decide +kernel)
private theorem p120486683 : P 120486683 := luc 2 [F p2 1,F p2591 1,F p23251 1] (by decide +kernel)
private theorem p123507511 : P 123507511 := luc 6 [F p2 1,F p3 1,F p5 1,F p7 1,F p588131 1] (by decide +kernel)
private theorem p124416049 : P 124416049 := luc 19 [F p2 4,F p3 1,F p307 1,F p8443 1] (by decide +kernel)
private theorem p124429619 : P 124429619 := luc 2 [F p2 1,F p2477 1,F p25117 1] (by decide +kernel)
private theorem p124929803 : P 124929803 := luc 2 [F p2 1,F p62464901 1] (by decide +kernel)
private theorem p125666693 : P 125666693 := luc 2 [F p2 2,F p937 1,F p33529 1] (by decide +kernel)
private theorem p126279731 : P 126279731 := luc 2 [F p2 1,F p5 1,F p12627973 1] (by decide +kernel)
private theorem p129925109 : P 129925109 := luc 2 [F p2 2,F p47 1,F p73 1,F p9467 1] (by decide +kernel)
private theorem p131202457 : P 131202457 := luc 15 [F p2 3,F p3 1,F p7 1,F p11 1,F p70997 1] (by decide +kernel)
private theorem p132433001 : P 132433001 := luc 6 [F p2 3,F p5 3,F p7 1,F p18919 1] (by decide +kernel)
private theorem p136526699 : P 136526699 := luc 2 [F p2 1,F p7 1,F p11 1,F p886537 1] (by decide +kernel)
private theorem p136867657 : P 136867657 := luc 7 [F p2 3,F p3 1,F p5702819 1] (by decide +kernel)
private theorem p138716671 : P 138716671 := luc 3 [F p2 1,F p3 1,F p5 1,F p59 1,F p109 1,F p719 1] (by decide +kernel)
private theorem p138873487 : P 138873487 := luc 3 [F p2 1,F p3 1,F p23145581 1] (by decide +kernel)
private theorem p144065641 : P 144065641 := luc 13 [F p2 3,F p3 1,F p5 1,F p269 1,F p4463 1] (by decide +kernel)
private theorem p144133181 : P 144133181 := luc 2 [F p2 2,F p5 1,F p23 1,F p313333 1] (by decide +kernel)
private theorem p146716523 : P 146716523 := luc 2 [F p2 1,F p6763 1,F p10847 1] (by decide +kernel)
private theorem p147640333 : P 147640333 := luc 5 [F p2 2,F p3 1,F p7 2,F p257 1,F p977 1] (by decide +kernel)
private theorem p150430177 : P 150430177 := luc 5 [F p2 5,F p3 3,F p13 1,F p59 1,F p227 1] (by decide +kernel)
private theorem p150922103 : P 150922103 := luc 5 [F p2 1,F p75461051 1] (by decide +kernel)
private theorem p151108609 : P 151108609 := luc 13 [F p2 10,F p3 1,F p7 1,F p7027 1] (by decide +kernel)
private theorem p151489097 : P 151489097 := luc 3 [F p2 3,F p11 3,F p41 1,F p347 1] (by decide +kernel)
private theorem p155934461 : P 155934461 := luc 3 [F p2 2,F p5 1,F p11 1,F p67 1,F p71 1,F p149 1] (by decide +kernel)
private theorem p157166599 : P 157166599 := luc 7 [F p2 1,F p3 1,F p17 1,F p1540849 1] (by decide +kernel)
private theorem p159610853 : P 159610853 := luc 2 [F p2 2,F p2777 1,F p14369 1] (by decide +kernel)
private theorem p163415807 : P 163415807 := luc 5 [F p2 1,F p81707903 1] (by decide +kernel)
private theorem p167540393 : P 167540393 := luc 3 [F p2 3,F p1531 1,F p13679 1] (by decide +kernel)
private theorem p170042797 : P 170042797 := luc 5 [F p2 2,F p3 2,F p7 1,F p11 1,F p61343 1] (by decide +kernel)
private theorem p172091251 : P 172091251 := luc 3 [F p2 1,F p3 3,F p5 4,F p5099 1] (by decide +kernel)
private theorem p172933157 : P 172933157 := luc 2 [F p2 2,F p11 1,F p83 1,F p47353 1] (by decide +kernel)
private theorem p177609893 : P 177609893 := luc 2 [F p2 2,F p44402473 1] (by decide +kernel)
private theorem p179999821 : P 179999821 := luc 6 [F p2 2,F p3 5,F p5 1,F p7 1,F p11 1,F p13 1,F p37 1] (by decide +kernel)
private theorem p182121839 : P 182121839 := luc 7 [F p2 1,F p31 1,F p181 1,F p16229 1] (by decide +kernel)
private theorem p182122261 : P 182122261 := luc 2 [F p2 2,F p3 1,F p5 1,F p3035371 1] (by decide +kernel)
private theorem p183842669 : P 183842669 := luc 2 [F p2 2,F p45960667 1] (by decide +kernel)
private theorem p185502101 : P 185502101 := luc 2 [F p2 2,F p5 2,F p7 1,F p265003 1] (by decide +kernel)
private theorem p188504971 : P 188504971 := luc 12 [F p2 1,F p3 1,F p5 1,F p769 1,F p8171 1] (by decide +kernel)
private theorem p193337059 : P 193337059 := luc 2 [F p2 1,F p3 1,F p41 1,F p785923 1] (by decide +kernel)
private theorem p198198857 : P 198198857 := luc 3 [F p2 3,F p24774857 1] (by decide +kernel)
private theorem p199721911 : P 199721911 := luc 3 [F p2 1,F p3 1,F p5 1,F p701 1,F p9497 1] (by decide +kernel)
private theorem p204439309 : P 204439309 := luc 10 [F p2 2,F p3 1,F p887 1,F p19207 1] (by decide +kernel)
private theorem p212253359 : P 212253359 := luc 13 [F p2 1,F p106126679 1] (by decide +kernel)
private theorem p213517259 : P 213517259 := luc 2 [F p2 1,F p41 3,F p1549 1] (by decide +kernel)
private theorem p222839833 : P 222839833 := luc 5 [F p2 3,F p3 1,F p61 1,F p152213 1] (by decide +kernel)
private theorem p223704191 : P 223704191 := luc 14 [F p2 1,F p5 1,F p17 1,F p1315907 1] (by decide +kernel)
private theorem p223820071 : P 223820071 := luc 3 [F p2 1,F p3 1,F p5 1,F p7460669 1] (by decide +kernel)
private theorem p225674387 : P 225674387 := luc 2 [F p2 1,F p7 1,F p3413 1,F p4723 1] (by decide +kernel)
private theorem p229240243 : P 229240243 := luc 3 [F p2 1,F p3 2,F p7 1,F p11 1,F p165397 1] (by decide +kernel)
private theorem p235421539 : P 235421539 := luc 2 [F p2 1,F p3 1,F p11 1,F p103 1,F p34631 1] (by decide +kernel)
private theorem p236858003 : P 236858003 := luc 2 [F p2 1,F p23 1,F p1109 1,F p4643 1] (by decide +kernel)
private theorem p240115097 : P 240115097 := luc 3 [F p2 3,F p13 1,F p43 1,F p53693 1] (by decide +kernel)
private theorem p249243733 : P 249243733 := luc 5 [F p2 2,F p3 2,F p17 1,F p23 1,F p17707 1] (by decide +kernel)
private theorem p249859607 : P 249859607 := luc 5 [F p2 1,F p124929803 1] (by decide +kernel)
private theorem p255658763 : P 255658763 := luc 2 [F p2 1,F p6679 1,F p19139 1] (by decide +kernel)
private theorem p260615123 : P 260615123 := luc 2 [F p2 1,F p2239 1,F p58199 1] (by decide +kernel)
private theorem p264020609 : P 264020609 := luc 3 [F p2 7,F p17 1,F p121333 1] (by decide +kernel)
private theorem p268059109 : P 268059109 := luc 2 [F p2 2,F p3 1,F p31 1,F p271 1,F p2659 1] (by decide +kernel)
private theorem p277688321 : P 277688321 := luc 12 [F p2 12,F p5 1,F p7 1,F p13 1,F p149 1] (by decide +kernel)
private theorem p278195479 : P 278195479 := luc 3 [F p2 1,F p3 1,F p11 1,F p4215083 1] (by decide +kernel)
private theorem p284053577 : P 284053577 := luc 3 [F p2 3,F p41 1,F p61 1,F p14197 1] (by decide +kernel)
private theorem p288046321 : P 288046321 := luc 11 [F p2 4,F p3 1,F p5 1,F p41 1,F p73 1,F p401 1] (by decide +kernel)
private theorem p290053613 : P 290053613 := luc 2 [F p2 2,F p72513403 1] (by decide +kernel)
private theorem p291291017 : P 291291017 := luc 3 [F p2 3,F p36411377 1] (by decide +kernel)
private theorem p293433047 : P 293433047 := luc 5 [F p2 1,F p146716523 1] (by decide +kernel)
private theorem p295051411 : P 295051411 := luc 3 [F p2 1,F p3 4,F p5 1,F p563 1,F p647 1] (by decide +kernel)
private theorem p297378307 : P 297378307 := luc 3 [F p2 1,F p3 2,F p47 1,F p347 1,F p1013 1] (by decide +kernel)
private theorem p301897361 : P 301897361 := luc 3 [F p2 4,F p5 1,F p131 1,F p28807 1] (by decide +kernel)
private theorem p306875473 : P 306875473 := luc 5 [F p2 4,F p3 1,F p1123 1,F p5693 1] (by decide +kernel)
private theorem p307351423 : P 307351423 := luc 3 [F p2 1,F p3 4,F p7 2,F p31 1,F p1249 1] (by decide +kernel)
private theorem p307673647 : P 307673647 := luc 3 [F p2 1,F p3 1,F p7 2,F p109 1,F p9601 1] (by decide +kernel)
private theorem p313128007 : P 313128007 := luc 3 [F p2 1,F p3 1,F p47 1,F p61 1,F p109 1,F p167 1] (by decide +kernel)
private theorem p317320427 : P 317320427 := luc 2 [F p2 1,F p1229 1,F p129097 1] (by decide +kernel)
private theorem p318121877 : P 318121877 := luc 2 [F p2 2,F p31 1,F p349 1,F p7351 1] (by decide +kernel)
private theorem p319419227 : P 319419227 := luc 2 [F p2 1,F p7 1,F p31 1,F p277 1,F p2657 1] (by decide +kernel)
private theorem p321902167 : P 321902167 := luc 5 [F p2 1,F p3 1,F p467 1,F p114883 1] (by decide +kernel)
private theorem p324492691 : P 324492691 := luc 15 [F p2 1,F p3 1,F p5 1,F p167 1,F p239 1,F p271 1] (by decide +kernel)
private theorem p334996481 : P 334996481 := luc 3 [F p2 10,F p5 1,F p7 1,F p13 1,F p719 1] (by decide +kernel)
private theorem p340631189 : P 340631189 := luc 2 [F p2 2,F p85157797 1] (by decide +kernel)
private theorem p345855311 : P 345855311 := luc 7 [F p2 1,F p5 1,F p17 1,F p101 1,F p20143 1] (by decide +kernel)
private theorem p350993809 : P 350993809 := luc 14 [F p2 4,F p3 2,F p11 1,F p221587 1] (by decide +kernel)
private theorem p351411919 : P 351411919 := luc 3 [F p2 1,F p3 1,F p11 1,F p13 1,F p67 1,F p6113 1] (by decide +kernel)
private theorem p358791113 : P 358791113 := luc 3 [F p2 3,F p1637 1,F p27397 1] (by decide +kernel)
private theorem p361349323 : P 361349323 := luc 2 [F p2 1,F p3 1,F p1409 1,F p42743 1] (by decide +kernel)
private theorem p363286837 : P 363286837 := luc 2 [F p2 2,F p3 3,F p11 1,F p59 1,F p71 1,F p73 1] (by decide +kernel)
private theorem p365241733 : P 365241733 := luc 2 [F p2 2,F p3 1,F p30436811 1] (by decide +kernel)
private theorem p367213537 : P 367213537 := luc 5 [F p2 5,F p3 2,F p139 1,F p9173 1] (by decide +kernel)
private theorem p371238233 : P 371238233 := luc 3 [F p2 3,F p4099 1,F p11321 1] (by decide +kernel)
private theorem p394415107 : P 394415107 := luc 7 [F p2 1,F p3 1,F p1297 1,F p50683 1] (by decide +kernel)
private theorem p398345473 : P 398345473 := luc 5 [F p2 8,F p3 3,F p7 1,F p8233 1] (by decide +kernel)
private theorem p398543051 : P 398543051 := luc 2 [F p2 1,F p5 2,F p19 1,F p103 1,F p4073 1] (by decide +kernel)
private theorem p398879947 : P 398879947 := luc 2 [F p2 1,F p3 2,F p383 1,F p57859 1] (by decide +kernel)
private theorem p398942231 : P 398942231 := luc 21 [F p2 1,F p5 1,F p17 1,F p2346719 1] (by decide +kernel)
private theorem p412507751 : P 412507751 := luc 13 [F p2 1,F p5 3,F p1650031 1] (by decide +kernel)
private theorem p415567619 : P 415567619 := luc 2 [F p2 1,F p17 1,F p1201 1,F p10177 1] (by decide +kernel)
private theorem p453238441 : P 453238441 := luc 7 [F p2 3,F p3 1,F p5 1,F p71 1,F p53197 1] (by decide +kernel)
private theorem p457773131 : P 457773131 := luc 2 [F p2 1,F p5 1,F p45777313 1] (by decide +kernel)
private theorem p481669081 : P 481669081 := luc 7 [F p2 3,F p3 1,F p5 1,F p4013909 1] (by decide +kernel)
private theorem p487594369 : P 487594369 := luc 7 [F p2 7,F p3 2,F p423259 1] (by decide +kernel)
private theorem p487817797 : P 487817797 := luc 2 [F p2 2,F p3 1,F p40651483 1] (by decide +kernel)
private theorem p488332487 : P 488332487 := luc 5 [F p2 1,F p157 1,F p1555199 1] (by decide +kernel)
private theorem p497334433 : P 497334433 := luc 10 [F p2 5,F p3 1,F p7 1,F p199 1,F p3719 1] (by decide +kernel)
private theorem p499205269 : P 499205269 := luc 2 [F p2 2,F p3 4,F p397 1,F p3881 1] (by decide +kernel)
private theorem p500531201 : P 500531201 := luc 3 [F p2 15,F p5 2,F p13 1,F p47 1] (by decide +kernel)
private theorem p537089039 : P 537089039 := luc 7 [F p2 1,F p11527 1,F p23297 1] (by decide +kernel)
private theorem p537541351 : P 537541351 := luc 3 [F p2 1,F p3 1,F p5 2,F p19 1,F p47 1,F p4013 1] (by decide +kernel)
private theorem p537821549 : P 537821549 := luc 3 [F p2 2,F p11 1,F p131 1,F p93307 1] (by decide +kernel)
private theorem p537858619 : P 537858619 := luc 3 [F p2 1,F p3 1,F p11 1,F p31 1,F p262883 1] (by decide +kernel)
private theorem p539970463 : P 539970463 := luc 5 [F p2 1,F p3 4,F p19 1,F p31 1,F p5659 1] (by decide +kernel)
private theorem p542231981 : P 542231981 := luc 2 [F p2 2,F p5 1,F p27111599 1] (by decide +kernel)
private theorem p542349469 : P 542349469 := luc 2 [F p2 2,F p3 2,F p15065263 1] (by decide +kernel)
private theorem p554138687 : P 554138687 := luc 5 [F p2 1,F p19 1,F p643 1,F p22679 1] (by decide +kernel)
private theorem p558438553 : P 558438553 := luc 10 [F p2 3,F p3 2,F p7 1,F p193 1,F p5741 1] (by decide +kernel)
private theorem p561180331 : P 561180331 := luc 3 [F p2 1,F p3 2,F p5 1,F p6235337 1] (by decide +kernel)
private theorem p566135873 : P 566135873 := luc 3 [F p2 6,F p41 1,F p215753 1] (by decide +kernel)
private theorem p576538327 : P 576538327 := luc 6 [F p2 1,F p3 2,F p7 1,F p13 1,F p383 1,F p919 1] (by decide +kernel)
private theorem p578191291 : P 578191291 := luc 2 [F p2 1,F p3 1,F p5 1,F p269 1,F p71647 1] (by decide +kernel)
private theorem p581307889 : P 581307889 := luc 11 [F p2 4,F p3 1,F p7 1,F p19 1,F p23 1,F p37 1,F p107 1] (by decide +kernel)
private theorem p584052169 : P 584052169 := luc 11 [F p2 3,F p3 1,F p7 3,F p70949 1] (by decide +kernel)
private theorem p587614927 : P 587614927 := luc 3 [F p2 1,F p3 1,F p827 1,F p118423 1] (by decide +kernel)
private theorem p590796601 : P 590796601 := luc 7 [F p2 3,F p3 1,F p5 2,F p367 1,F p2683 1] (by decide +kernel)
private theorem p593920001 : P 593920001 := luc 3 [F p2 15,F p5 4,F p29 1] (by decide +kernel)
private theorem p600794993 : P 600794993 := luc 3 [F p2 4,F p7 1,F p5364241 1] (by decide +kernel)
private theorem p600905603 : P 600905603 := luc 2 [F p2 1,F p11 2,F p233 1,F p10657 1] (by decide +kernel)
private theorem p653027759 : P 653027759 := luc 13 [F p2 1,F p19 1,F p17184941 1] (by decide +kernel)
private theorem p666220613 : P 666220613 := luc 2 [F p2 2,F p443 1,F p375971 1] (by decide +kernel)
private theorem p711379129 : P 711379129 := luc 13 [F p2 3,F p3 1,F p463 1,F p64019 1] (by decide +kernel)
private theorem p729046091 : P 729046091 := luc 6 [F p2 1,F p5 1,F p72904609 1] (by decide +kernel)
private theorem p732519383 : P 732519383 := luc 7 [F p2 1,F p7 1,F p5813 1,F p9001 1] (by decide +kernel)
private theorem p739821163 : P 739821163 := luc 2 [F p2 1,F p3 1,F p101 1,F p821 1,F p1487 1] (by decide +kernel)
private theorem p756770837 : P 756770837 := luc 2 [F p2 2,F p19 1,F p9957511 1] (by decide +kernel)
private theorem p771222941 : P 771222941 := luc 2 [F p2 2,F p5 1,F p487 1,F p79181 1] (by decide +kernel)
private theorem p797884463 : P 797884463 := luc 5 [F p2 1,F p398942231 1] (by decide +kernel)
private theorem p826520411 : P 826520411 := luc 2 [F p2 1,F p5 1,F p23 1,F p103 1,F p139 1,F p251 1] (by decide +kernel)
private theorem p830599883 : P 830599883 := luc 2 [F p2 1,F p7 3,F p1210787 1] (by decide +kernel)
private theorem p833240923 : P 833240923 := luc 3 [F p2 1,F p3 1,F p138873487 1] (by decide +kernel)
private theorem p852991283 : P 852991283 := luc 2 [F p2 1,F p11 1,F p13 1,F p19 1,F p79 1,F p1987 1] (by decide +kernel)
private theorem p889034141 : P 889034141 := luc 2 [F p2 2,F p5 1,F p47 2,F p20123 1] (by decide +kernel)
private theorem p899813119 : P 899813119 := luc 3 [F p2 1,F p3 1,F p53 1,F p919 1,F p3079 1] (by decide +kernel)
private theorem p915485213 : P 915485213 := luc 2 [F p2 2,F p157 1,F p491 1,F p2969 1] (by decide +kernel)
private theorem p916574761 : P 916574761 := luc 13 [F p2 3,F p3 2,F p5 1,F p173 1,F p14717 1] (by decide +kernel)
private theorem p927212519 : P 927212519 := luc 7 [F p2 1,F p13127 1,F p35317 1] (by decide +kernel)
private theorem p973665457 : P 973665457 := luc 5 [F p2 4,F p3 1,F p20284697 1] (by decide +kernel)
private theorem p1012097441 : P 1012097441 := luc 6 [F p2 5,F p5 1,F p79 1,F p80071 1] (by decide +kernel)
private theorem p1028217427 : P 1028217427 := luc 5 [F p2 1,F p3 1,F p17 1,F p59 1,F p170857 1] (by decide +kernel)
private theorem p1030926389 : P 1030926389 := luc 2 [F p2 2,F p47 1,F p5483651 1] (by decide +kernel)
private theorem p1031940023 : P 1031940023 := luc 5 [F p2 1,F p7369 1,F p70019 1] (by decide +kernel)
private theorem p1057060267 : P 1057060267 := luc 2 [F p2 1,F p3 1,F p23 1,F p29 1,F p264133 1] (by decide +kernel)
private theorem p1059464009 : P 1059464009 := luc 3 [F p2 3,F p132433001 1] (by decide +kernel)
private theorem p1085433403 : P 1085433403 := luc 2 [F p2 1,F p3 1,F p29 1,F p6238123 1] (by decide +kernel)
private theorem p1132271747 : P 1132271747 := luc 2 [F p2 1,F p566135873 1] (by decide +kernel)
private theorem p1136212499 : P 1136212499 := luc 2 [F p2 1,F p47 1,F p12087367 1] (by decide +kernel)
private theorem p1175234447 : P 1175234447 := luc 5 [F p2 1,F p17 1,F p73 1,F p473503 1] (by decide +kernel)
private theorem p1197428437 : P 1197428437 := luc 2 [F p2 2,F p3 2,F p2549 1,F p13049 1] (by decide +kernel)
private theorem p1206361487 : P 1206361487 := luc 7 [F p2 1,F p11 1,F p54834613 1] (by decide +kernel)
private theorem p1220136833 : P 1220136833 := luc 3 [F p2 7,F p19 1,F p501701 1] (by decide +kernel)
private theorem p1230706643 : P 1230706643 := luc 2 [F p2 1,F p11 1,F p55941211 1] (by decide +kernel)
private theorem p1288196281 : P 1288196281 := luc 17 [F p2 3,F p3 2,F p5 1,F p7 2,F p103 1,F p709 1] (by decide +kernel)
private theorem p1291846811 : P 1291846811 := luc 2 [F p2 1,F p5 1,F p619 1,F p208699 1] (by decide +kernel)
private theorem p1291885349 : P 1291885349 := luc 2 [F p2 2,F p13 2,F p1911073 1] (by decide +kernel)
private theorem p1306055519 : P 1306055519 := luc 13 [F p2 1,F p653027759 1] (by decide +kernel)
private theorem p1326352649 : P 1326352649 := luc 3 [F p2 3,F p17 1,F p2161 1,F p4513 1] (by decide +kernel)
private theorem p1396542607 : P 1396542607 := luc 3 [F p2 1,F p3 1,F p179 1,F p1300319 1] (by decide +kernel)
private theorem p1419151141 : P 1419151141 := luc 6 [F p2 2,F p3 2,F p5 1,F p11 1,F p716743 1] (by decide +kernel)
private theorem p1436777611 : P 1436777611 := luc 3 [F p2 1,F p3 1,F p5 1,F p17 1,F p2817211 1] (by decide +kernel)
private theorem p1537740599 : P 1537740599 := luc 13 [F p2 1,F p139 1,F p5531441 1] (by decide +kernel)
private theorem p1576285411 : P 1576285411 := luc 2 [F p2 1,F p3 1,F p5 1,F p7 2,F p19 1,F p56437 1] (by decide +kernel)
private theorem p1585775197 : P 1585775197 := luc 2 [F p2 2,F p3 2,F p44049311 1] (by decide +kernel)
private theorem p1593074039 : P 1593074039 := luc 7 [F p2 1,F p19 1,F p41923001 1] (by decide +kernel)
private theorem p1593907499 : P 1593907499 := luc 2 [F p2 1,F p23 1,F p34650163 1] (by decide +kernel)
private theorem p1593982721 : P 1593982721 := luc 3 [F p2 8,F p5 1,F p11 1,F p113209 1] (by decide +kernel)
private theorem p1615903259 : P 1615903259 := luc 2 [F p2 1,F p29 1,F p3329 1,F p8369 1] (by decide +kernel)
private theorem p1632896171 : P 1632896171 := luc 2 [F p2 1,F p5 1,F p31 1,F p311 1,F p16937 1] (by decide +kernel)
private theorem p1645100101 : P 1645100101 := luc 11 [F p2 2,F p3 2,F p5 2,F p7 1,F p261127 1] (by decide +kernel)
private theorem p1692834859 : P 1692834859 := luc 2 [F p2 1,F p3 2,F p11 1,F p13 1,F p479 1,F p1373 1] (by decide +kernel)
private theorem p1715760419 : P 1715760419 := luc 2 [F p2 1,F p1621 1,F p529229 1] (by decide +kernel)
private theorem p1720912511 : P 1720912511 := luc 17 [F p2 1,F p5 1,F p172091251 1] (by decide +kernel)
private theorem p1731544117 : P 1731544117 := luc 2 [F p2 2,F p3 1,F p191 1,F p755473 1] (by decide +kernel)
private theorem p1751463071 : P 1751463071 := luc 7 [F p2 1,F p5 1,F p7 1,F p25020901 1] (by decide +kernel)
private theorem p1825529647 : P 1825529647 := luc 3 [F p2 1,F p3 1,F p10067 1,F p30223 1] (by decide +kernel)
private theorem p1831808687 : P 1831808687 := luc 5 [F p2 1,F p43 1,F p21300101 1] (by decide +kernel)
private theorem p1841101051 : P 1841101051 := luc 3 [F p2 1,F p3 1,F p5 2,F p1559 1,F p7873 1] (by decide +kernel)
private theorem p1852207711 : P 1852207711 := luc 3 [F p2 1,F p3 1,F p5 1,F p23 1,F p1097 1,F p2447 1] (by decide +kernel)
private theorem p1885999189 : P 1885999189 := luc 2 [F p2 2,F p3 1,F p157166599 1] (by decide +kernel)
private theorem p1908731263 : P 1908731263 := luc 5 [F p2 1,F p3 1,F p318121877 1] (by decide +kernel)
private theorem p1918251317 : P 1918251317 := luc 2 [F p2 2,F p8513 1,F p56333 1] (by decide +kernel)
private theorem p1968857101 : P 1968857101 := luc 18 [F p2 2,F p3 2,F p5 2,F p7 1,F p312517 1] (by decide +kernel)
private theorem p1976866163 : P 1976866163 := luc 2 [F p2 1,F p61 1,F p673 1,F p24077 1] (by decide +kernel)
private theorem p1989822469 : P 1989822469 := luc 2 [F p2 2,F p3 1,F p109 1,F p787 1,F p1933 1] (by decide +kernel)
private theorem p2007630199 : P 2007630199 := luc 7 [F p2 1,F p3 4,F p7 1,F p17 1,F p223 1,F p467 1] (by decide +kernel)
private theorem p2015277071 : P 2015277071 := luc 11 [F p2 1,F p5 1,F p17 1,F p11854571 1] (by decide +kernel)
private theorem p2024194883 : P 2024194883 := luc 2 [F p2 1,F p1012097441 1] (by decide +kernel)
private theorem p2072284189 : P 2072284189 := luc 10 [F p2 2,F p3 1,F p13 1,F p89 1,F p149257 1] (by decide +kernel)
private theorem p2090733313 : P 2090733313 := luc 10 [F p2 8,F p3 1,F p2722309 1] (by decide +kernel)
private theorem p2093498767 : P 2093498767 := luc 5 [F p2 1,F p3 2,F p116305487 1] (by decide +kernel)
private theorem p2112909443 : P 2112909443 := luc 2 [F p2 1,F p7 1,F p150922103 1] (by decide +kernel)
private theorem p2129197853 : P 2129197853 := luc 2 [F p2 2,F p523 1,F p1017781 1] (by decide +kernel)
private theorem p2148888983 : P 2148888983 := luc 5 [F p2 1,F p71 1,F p773 1,F p19577 1] (by decide +kernel)
private theorem p2239733143 : P 2239733143 := luc 5 [F p2 1,F p3 2,F p124429619 1] (by decide +kernel)
private theorem p2249193031 : P 2249193031 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p10710443 1] (by decide +kernel)
private theorem p2263446329 : P 2263446329 := luc 3 [F p2 3,F p11 2,F p13 1,F p41 2,F p107 1] (by decide +kernel)
private theorem p2265492787 : P 2265492787 := luc 3 [F p2 1,F p3 1,F p61 1,F p719 1,F p8609 1] (by decide +kernel)
private theorem p2474306503 : P 2474306503 := luc 5 [F p2 1,F p3 1,F p19 1,F p21704443 1] (by decide +kernel)
private theorem p2522419313 : P 2522419313 := luc 3 [F p2 4,F p7 1,F p47 1,F p179 1,F p2677 1] (by decide +kernel)
private theorem p2638685941 : P 2638685941 := luc 6 [F p2 2,F p3 1,F p5 1,F p11 1,F p17 1,F p235177 1] (by decide +kernel)
private theorem p2766403763 : P 2766403763 := luc 2 [F p2 1,F p19 1,F p5573 1,F p13063 1] (by decide +kernel)
private theorem p2782227139 : P 2782227139 := luc 2 [F p2 1,F p3 1,F p97 1,F p4780459 1] (by decide +kernel)
private theorem p2788195759 : P 2788195759 := luc 3 [F p2 1,F p3 1,F p47 1,F p359 1,F p27541 1] (by decide +kernel)
private theorem p2946450263 : P 2946450263 := luc 5 [F p2 1,F p7 3,F p503 1,F p8539 1] (by decide +kernel)
private theorem p2975518837 : P 2975518837 := luc 2 [F p2 2,F p3 2,F p37 1,F p71 1,F p73 1,F p431 1] (by decide +kernel)
private theorem p3018540751 : P 3018540751 := luc 7 [F p2 1,F p3 1,F p5 3,F p113 1,F p35617 1] (by decide +kernel)
private theorem p3025965311 : P 3025965311 := luc 13 [F p2 1,F p5 1,F p197 1,F p1536023 1] (by decide +kernel)
private theorem p3043689347 : P 3043689347 := luc 2 [F p2 1,F p103 1,F p271 1,F p54521 1] (by decide +kernel)
private theorem p3045582821 : P 3045582821 := luc 2 [F p2 2,F p5 1,F p7 1,F p67 1,F p324689 1] (by decide +kernel)
private theorem p3106961227 : P 3106961227 := luc 2 [F p2 1,F p3 4,F p29 1,F p47 1,F p14071 1] (by decide +kernel)
private theorem p3172632329 : P 3172632329 := luc 3 [F p2 3,F p23 1,F p2953 1,F p5839 1] (by decide +kernel)
private theorem p3179527453 : P 3179527453 := luc 2 [F p2 2,F p3 3,F p23 1,F p53 1,F p24151 1] (by decide +kernel)
private theorem p3186148079 : P 3186148079 := luc 7 [F p2 1,F p1593074039 1] (by decide +kernel)
private theorem p3256474217 : P 3256474217 := luc 3 [F p2 3,F p853 1,F p477209 1] (by decide +kernel)
private theorem p3310374811 : P 3310374811 := luc 2 [F p2 1,F p3 1,F p5 1,F p17 1,F p6490931 1] (by decide +kernel)
private theorem p3340798327 : P 3340798327 := luc 3 [F p2 1,F p3 2,F p41 1,F p4526827 1] (by decide +kernel)
private theorem p3456933539 : P 3456933539 := luc 2 [F p2 1,F p7547 1,F p229027 1] (by decide +kernel)
private theorem p3493744843 : P 3493744843 := luc 3 [F p2 1,F p3 1,F p7 1,F p53 1,F p1569517 1] (by decide +kernel)
private theorem p3552197861 : P 3552197861 := luc 2 [F p2 2,F p5 1,F p177609893 1] (by decide +kernel)
private theorem p3578173301 : P 3578173301 := luc 2 [F p2 2,F p5 2,F p13 1,F p131 1,F p21011 1] (by decide +kernel)
private theorem p3815212601 : P 3815212601 := luc 3 [F p2 3,F p5 2,F p463 1,F p41201 1] (by decide +kernel)
private theorem p4011250483 : P 4011250483 := luc 5 [F p2 1,F p3 2,F p3169 1,F p70321 1] (by decide +kernel)
private theorem p4051521077 : P 4051521077 := luc 2 [F p2 2,F p4423 1,F p229003 1] (by decide +kernel)
private theorem p4055821739 : P 4055821739 := luc 2 [F p2 1,F p19 1,F p29 2,F p179 1,F p709 1] (by decide +kernel)
private theorem p4093318367 : P 4093318367 := luc 5 [F p2 1,F p53 1,F p38616211 1] (by decide +kernel)
private theorem p4192278127 : P 4192278127 := luc 3 [F p2 1,F p3 1,F p23 1,F p41 1,F p353 1,F p2099 1] (by decide +kernel)
private theorem p4235120147 : P 4235120147 := luc 2 [F p2 1,F p613 1,F p3454421 1] (by decide +kernel)
private theorem p4237330609 : P 4237330609 := luc 22 [F p2 4,F p3 2,F p7 1,F p83 1,F p50647 1] (by decide +kernel)
private theorem p4249305791 : P 4249305791 := luc 11 [F p2 1,F p5 1,F p211 1,F p2013889 1] (by decide +kernel)
private theorem p4306797983 : P 4306797983 := luc 5 [F p2 1,F p19 1,F p113336789 1] (by decide +kernel)
private theorem p4327475609 : P 4327475609 := luc 3 [F p2 3,F p1531 1,F p353321 1] (by decide +kernel)
private theorem p4493227447 : P 4493227447 := luc 5 [F p2 1,F p3 2,F p223 1,F p1119389 1] (by decide +kernel)
private theorem p4503438799 : P 4503438799 := luc 6 [F p2 1,F p3 1,F p151 1,F p4970683 1] (by decide +kernel)
private theorem p4635207581 : P 4635207581 := luc 2 [F p2 2,F p5 1,F p1039 1,F p223061 1] (by decide +kernel)
private theorem p4660714451 : P 4660714451 := luc 2 [F p2 1,F p5 2,F p7 1,F p2029 1,F p6563 1] (by decide +kernel)
private theorem p4706165747 : P 4706165747 := luc 2 [F p2 1,F p19 1,F p23 1,F p157 1,F p34297 1] (by decide +kernel)
private theorem p4720293251 : P 4720293251 := luc 2 [F p2 1,F p5 3,F p18881173 1] (by decide +kernel)
private theorem p4741835533 : P 4741835533 := luc 5 [F p2 2,F p3 1,F p7 1,F p4817 1,F p11719 1] (by decide +kernel)
private theorem p4743514877 : P 4743514877 := luc 2 [F p2 2,F p929 1,F p1276511 1] (by decide +kernel)
private theorem p4756056377 : P 4756056377 := luc 3 [F p2 3,F p29 1,F p929 1,F p22067 1] (by decide +kernel)
private theorem p4782169577 : P 4782169577 := luc 3 [F p2 3,F p1667 1,F p358591 1] (by decide +kernel)
private theorem p4789713749 : P 4789713749 := luc 2 [F p2 2,F p1197428437 1] (by decide +kernel)
private theorem p4962040103 : P 4962040103 := luc 5 [F p2 1,F p23 2,F p1031 1,F p4549 1] (by decide +kernel)
private theorem p4964798621 : P 4964798621 := luc 2 [F p2 2,F p5 1,F p73 1,F p3400547 1] (by decide +kernel)
private theorem p5071661579 : P 5071661579 := luc 2 [F p2 1,F p17 2,F p29 1,F p443 1,F p683 1] (by decide +kernel)
private theorem p5091547061 : P 5091547061 := luc 2 [F p2 2,F p5 1,F p37 1,F p73 1,F p94253 1] (by decide +kernel)
private theorem p5134041791 : P 5134041791 := luc 7 [F p2 1,F p5 1,F p2647 1,F p193957 1] (by decide +kernel)
private theorem p5151988297 : P 5151988297 := luc 5 [F p2 3,F p3 2,F p7 1,F p13 1,F p139 1,F p5657 1] (by decide +kernel)
private theorem p5160571307 : P 5160571307 := luc 2 [F p2 1,F p11 1,F p17 1,F p13798319 1] (by decide +kernel)
private theorem p5229151127 : P 5229151127 := luc 5 [F p2 1,F p149 1,F p2179 1,F p8053 1] (by decide +kernel)
private theorem p5318264051 : P 5318264051 := luc 6 [F p2 1,F p5 2,F p11 1,F p9669571 1] (by decide +kernel)
private theorem p5389678669 : P 5389678669 := luc 2 [F p2 2,F p3 1,F p11 1,F p61 1,F p669359 1] (by decide +kernel)
private theorem p5448843203 : P 5448843203 := luc 5 [F p2 1,F p11 2,F p22515881 1] (by decide +kernel)
private theorem p5497532633 : P 5497532633 := luc 3 [F p2 3,F p23509 1,F p29231 1] (by decide +kernel)
private theorem p5712454981 : P 5712454981 := luc 6 [F p2 2,F p3 2,F p5 1,F p769 1,F p41269 1] (by decide +kernel)
private theorem p5780028973 : P 5780028973 := luc 2 [F p2 2,F p3 1,F p481669081 1] (by decide +kernel)
private theorem p5891979083 : P 5891979083 := luc 2 [F p2 1,F p11 2,F p359 1,F p67819 1] (by decide +kernel)
private theorem p6017207081 : P 6017207081 := luc 3 [F p2 3,F p5 1,F p150430177 1] (by decide +kernel)
private theorem p6161619071 : P 6161619071 := luc 11 [F p2 1,F p5 1,F p281 1,F p2192747 1] (by decide +kernel)
private theorem p6174851567 : P 6174851567 := luc 5 [F p2 1,F p13 1,F p83 1,F p2861377 1] (by decide +kernel)
private theorem p6250463783 : P 6250463783 := luc 5 [F p2 1,F p19 1,F p271 1,F p606959 1] (by decide +kernel)
private theorem p6463220527 : P 6463220527 := luc 3 [F p2 1,F p3 4,F p7 1,F p67 1,F p257 1,F p331 1] (by decide +kernel)
private theorem p6495318341 : P 6495318341 := luc 2 [F p2 2,F p5 1,F p7 1,F p19 1,F p2441849 1] (by decide +kernel)
private theorem p6539228099 : P 6539228099 := luc 2 [F p2 1,F p13 1,F p3109 1,F p80897 1] (by decide +kernel)
private theorem p6593052673 : P 6593052673 := luc 10 [F p2 17,F p3 7,F p23 1] (by decide +kernel)
private theorem p6676938493 : P 6676938493 := luc 2 [F p2 2,F p3 1,F p7 1,F p79487363 1] (by decide +kernel)
private theorem p6875135497 : P 6875135497 := luc 5 [F p2 3,F p3 4,F p43 1,F p246739 1] (by decide +kernel)
private theorem p6898211813 : P 6898211813 := luc 2 [F p2 2,F p1801 1,F p957553 1] (by decide +kernel)
private theorem p7011060647 : P 7011060647 := luc 5 [F p2 1,F p43 1,F p163 1,F p443 1,F p1129 1] (by decide +kernel)
private theorem p7163992421 : P 7163992421 := luc 3 [F p2 2,F p5 1,F p13 1,F p67 1,F p411251 1] (by decide +kernel)
private theorem p7317585661 : P 7317585661 := luc 6 [F p2 2,F p3 1,F p5 1,F p7 1,F p11 1,F p29 1,F p54617 1] (by decide +kernel)
private theorem p7454652607 : P 7454652607 := luc 3 [F p2 1,F p3 2,F p181 1,F p2288107 1] (by decide +kernel)
private theorem p7837894093 : P 7837894093 := luc 5 [F p2 2,F p3 1,F p7 1,F p23 1,F p389 1,F p10429 1] (by decide +kernel)
private theorem p7856557139 : P 7856557139 := luc 2 [F p2 1,F p283 1,F p1609 1,F p8627 1] (by decide +kernel)
private theorem p7939311749 : P 7939311749 := luc 2 [F p2 2,F p113 1,F p17564849 1] (by decide +kernel)
private theorem p8046694301 : P 8046694301 := luc 2 [F p2 2,F p5 2,F p80466943 1] (by decide +kernel)
private theorem p8475712073 : P 8475712073 := luc 3 [F p2 3,F p1059464009 1] (by decide +kernel)
private theorem p8476231657 : P 8476231657 := luc 7 [F p2 3,F p3 1,F p691 1,F p511109 1] (by decide +kernel)
private theorem p8497218563 : P 8497218563 := luc 2 [F p2 1,F p7 1,F p17 1,F p43 1,F p830293 1] (by decide +kernel)
private theorem p8550477127 : P 8550477127 := luc 3 [F p2 1,F p3 4,F p52780723 1] (by decide +kernel)
private theorem p8678509283 : P 8678509283 := luc 2 [F p2 1,F p17 1,F p3203 1,F p79691 1] (by decide +kernel)
private theorem p8687977559 : P 8687977559 := luc 14 [F p2 1,F p13 1,F p677 1,F p493579 1] (by decide +kernel)
private theorem p8718884089 : P 8718884089 := luc 7 [F p2 3,F p3 1,F p363286837 1] (by decide +kernel)
private theorem p8819302399 : P 8819302399 := luc 3 [F p2 1,F p3 1,F p17 1,F p167 1,F p517747 1] (by decide +kernel)
private theorem p8969345551 : P 8969345551 := luc 3 [F p2 1,F p3 2,F p5 2,F p11 1,F p149 1,F p12161 1] (by decide +kernel)
private theorem p9016529083 : P 9016529083 := luc 2 [F p2 1,F p3 1,F p11 1,F p149 1,F p389 1,F p2357 1] (by decide +kernel)
private theorem p9155462621 : P 9155462621 := luc 2 [F p2 2,F p5 1,F p457773131 1] (by decide +kernel)
private theorem p9266785331 : P 9266785331 := luc 2 [F p2 1,F p5 1,F p11 1,F p23 1,F p3662761 1] (by decide +kernel)
private theorem p9550855553 : P 9550855553 := luc 3 [F p2 7,F p7 1,F p19 1,F p109 1,F p5147 1] (by decide +kernel)
private theorem p9804948421 : P 9804948421 := luc 2 [F p2 2,F p3 1,F p5 1,F p163415807 1] (by decide +kernel)
private theorem p9852840827 : P 9852840827 := luc 2 [F p2 1,F p71 1,F p1399 1,F p49597 1] (by decide +kernel)
private theorem p9874588951 : P 9874588951 := luc 3 [F p2 1,F p3 2,F p5 2,F p199 1,F p110269 1] (by decide +kernel)
private theorem p9900740197 : P 9900740197 := luc 2 [F p2 2,F p3 2,F p31 1,F p43 1,F p193 1,F p1069 1] (by decide +kernel)
private theorem p9974520299 : P 9974520299 := luc 2 [F p2 1,F p839 1,F p5944291 1] (by decide +kernel)
private theorem p9980434897 : P 9980434897 := luc 5 [F p2 4,F p3 1,F p23 1,F p9040249 1] (by decide +kernel)
private theorem p10463131121 : P 10463131121 := luc 3 [F p2 4,F p5 1,F p13 1,F p41 1,F p245383 1] (by decide +kernel)
private theorem p10692288493 : P 10692288493 := luc 2 [F p2 2,F p3 1,F p31 1,F p28742711 1] (by decide +kernel)
private theorem p10737801169 : P 10737801169 := luc 11 [F p2 4,F p3 1,F p223704191 1] (by decide +kernel)
private theorem p10754242061 : P 10754242061 := luc 7 [F p2 2,F p5 1,F p19 1,F p28300637 1] (by decide +kernel)
private theorem p10854334031 : P 10854334031 := luc 7 [F p2 1,F p5 1,F p1085433403 1] (by decide +kernel)
private theorem p10993822709 : P 10993822709 := luc 3 [F p2 2,F p11 1,F p249859607 1] (by decide +kernel)
private theorem p11266826269 : P 11266826269 := luc 2 [F p2 2,F p3 1,F p677 1,F p1386857 1] (by decide +kernel)
private theorem p11525524657 : P 11525524657 := luc 7 [F p2 4,F p3 1,F p240115097 1] (by decide +kernel)
private theorem p11541562741 : P 11541562741 := luc 2 [F p2 2,F p3 2,F p5 1,F p181 1,F p354253 1] (by decide +kernel)
private theorem p11555474081 : P 11555474081 := luc 3 [F p2 5,F p5 1,F p211 1,F p342283 1] (by decide +kernel)
private theorem p11783958167 : P 11783958167 := luc 5 [F p2 1,F p5891979083 1] (by decide +kernel)
private theorem p11790767939 : P 11790767939 := luc 2 [F p2 1,F p32611 1,F p180779 1] (by decide +kernel)
private theorem p12346707721 : P 12346707721 := luc 11 [F p2 3,F p3 1,F p5 1,F p102889231 1] (by decide +kernel)
private theorem p12627928513 : P 12627928513 := luc 5 [F p2 6,F p3 5,F p811981 1] (by decide +kernel)
private theorem p12649641509 : P 12649641509 := luc 2 [F p2 2,F p7 1,F p307 1,F p1471573 1] (by decide +kernel)
private theorem p12987074281 : P 12987074281 := luc 14 [F p2 3,F p3 1,F p5 1,F p31 1,F p3491149 1] (by decide +kernel)
private theorem p13104401641 : P 13104401641 := luc 13 [F p2 3,F p3 1,F p5 1,F p11 2,F p902507 1] (by decide +kernel)
private theorem p13131202367 : P 13131202367 := luc 5 [F p2 1,F p19 1,F p23 1,F p131 1,F p114689 1] (by decide +kernel)
private theorem p13350522091 : P 13350522091 := luc 7 [F p2 1,F p3 1,F p5 1,F p41 1,F p541 1,F p20063 1] (by decide +kernel)
private theorem p13438398859 : P 13438398859 := luc 2 [F p2 1,F p3 1,F p2239733143 1] (by decide +kernel)
private theorem p13849182077 : P 13849182077 := luc 2 [F p2 2,F p257 1,F p13471967 1] (by decide +kernel)
private theorem p13912208147 : P 13912208147 := luc 2 [F p2 1,F p61 1,F p103 1,F p593 1,F p1867 1] (by decide +kernel)
private theorem p14175023281 : P 14175023281 := luc 7 [F p2 4,F p3 1,F p5 1,F p11 1,F p23 1,F p47 1,F p4967 1] (by decide +kernel)
private theorem p14206363949 : P 14206363949 := luc 3 [F p2 2,F p7 1,F p4253 1,F p119297 1] (by decide +kernel)
private theorem p14422426181 : P 14422426181 := luc 2 [F p2 2,F p5 1,F p43 1,F p16770263 1] (by decide +kernel)
private theorem p14839573843 : P 14839573843 := luc 5 [F p2 1,F p3 3,F p107 1,F p197 1,F p13037 1] (by decide +kernel)
private theorem p16240575613 : P 16240575613 := luc 2 [F p2 2,F p3 1,F p37 1,F p36577873 1] (by decide +kernel)
private theorem p16483591433 : P 16483591433 := luc 3 [F p2 3,F p7 1,F p11 1,F p1669 1,F p16033 1] (by decide +kernel)
private theorem p16568631089 : P 16568631089 := luc 3 [F p2 4,F p103 1,F p10053781 1] (by decide +kernel)
private theorem p16666002061 : P 16666002061 := luc 2 [F p2 2,F p3 1,F p5 1,F p3697 1,F p75133 1] (by decide +kernel)
private theorem p16879579907 : P 16879579907 := luc 5 [F p2 1,F p7 1,F p47 1,F p73 1,F p127 1,F p2767 1] (by decide +kernel)
private theorem p16889060819 : P 16889060819 := luc 2 [F p2 1,F p7 1,F p1206361487 1] (by decide +kernel)
private theorem p16994437127 : P 16994437127 := luc 5 [F p2 1,F p8497218563 1] (by decide +kernel)
private theorem p17108838293 : P 17108838293 := luc 2 [F p2 2,F p7 1,F p13 1,F p47 1,F p353 1,F p2833 1] (by decide +kernel)
private theorem p17112981839 : P 17112981839 := luc 7 [F p2 1,F p29 1,F p295051411 1] (by decide +kernel)
private theorem p17235515273 : P 17235515273 := luc 3 [F p2 3,F p313 1,F p569 1,F p12097 1] (by decide +kernel)
private theorem p18255296471 : P 18255296471 := luc 11 [F p2 1,F p5 1,F p1825529647 1] (by decide +kernel)
private theorem p18460794151 : P 18460794151 := luc 7 [F p2 1,F p3 2,F p5 2,F p41023987 1] (by decide +kernel)
private theorem p18510866849 : P 18510866849 := luc 3 [F p2 5,F p13249 1,F p43661 1] (by decide +kernel)
private theorem p19224610387 : P 19224610387 := luc 2 [F p2 1,F p3 1,F p59 1,F p1367 1,F p39727 1] (by decide +kernel)
private theorem p19978617551 : P 19978617551 := luc 14 [F p2 1,F p5 2,F p367 1,F p1088753 1] (by decide +kernel)
private theorem p20607953189 : P 20607953189 := luc 2 [F p2 2,F p5151988297 1] (by decide +kernel)
private theorem p21154220047 : P 21154220047 := luc 6 [F p2 1,F p3 2,F p1175234447 1] (by decide +kernel)
private theorem p21226722833 : P 21226722833 := luc 3 [F p2 4,F p7 1,F p331 1,F p572581 1] (by decide +kernel)
private theorem p21294852343 : P 21294852343 := luc 3 [F p2 1,F p3 1,F p809 1,F p4387073 1] (by decide +kernel)
private theorem p22455144629 : P 22455144629 := luc 10 [F p2 2,F p7 1,F p23 1,F p29 1,F p739 1,F p1627 1] (by decide +kernel)
private theorem p23023432441 : P 23023432441 := luc 17 [F p2 3,F p3 3,F p5 1,F p67 1,F p318179 1] (by decide +kernel)
private theorem p23253393971 : P 23253393971 := luc 2 [F p2 1,F p5 1,F p3371 1,F p689807 1] (by decide +kernel)
private theorem p24240877607 : P 24240877607 := luc 5 [F p2 1,F p11 1,F p107 1,F p10297739 1] (by decide +kernel)
private theorem p24253503431 : P 24253503431 := luc 11 [F p2 1,F p5 1,F p13 1,F p433 1,F p521 1,F p827 1] (by decide +kernel)
private theorem p25589738491 : P 25589738491 := luc 3 [F p2 1,F p3 1,F p5 1,F p852991283 1] (by decide +kernel)
private theorem p25675097219 : P 25675097219 := luc 2 [F p2 1,F p1543 1,F p8319863 1] (by decide +kernel)
private theorem p25950117671 : P 25950117671 := luc 11 [F p2 1,F p5 1,F p17 1,F p31 1,F p103 1,F p47807 1] (by decide +kernel)
private theorem p26524291049 : P 26524291049 := luc 3 [F p2 3,F p41 1,F p8219 1,F p9839 1] (by decide +kernel)
private theorem p26745446341 : P 26745446341 := luc 2 [F p2 2,F p3 2,F p5 1,F p61 1,F p379 1,F p6427 1] (by decide +kernel)
private theorem p26922166729 : P 26922166729 := luc 11 [F p2 3,F p3 1,F p67 1,F p16742641 1] (by decide +kernel)
private theorem p27683430433 : P 27683430433 := luc 5 [F p2 5,F p3 1,F p7 2,F p5885083 1] (by decide +kernel)
private theorem p28134755617 : P 28134755617 := luc 5 [F p2 5,F p3 1,F p11 1,F p109 1,F p244429 1] (by decide +kernel)
private theorem p28306843757 : P 28306843757 := luc 2 [F p2 2,F p43 1,F p977 1,F p168449 1] (by decide +kernel)
private theorem p28375938859 : P 28375938859 := luc 2 [F p2 1,F p3 1,F p17 1,F p278195479 1] (by decide +kernel)
private theorem p28386693061 : P 28386693061 := luc 7 [F p2 2,F p3 1,F p5 1,F p11 1,F p269 1,F p281 1,F p569 1] (by decide +kernel)
private theorem p28583767393 : P 28583767393 := luc 7 [F p2 5,F p3 1,F p277 1,F p1074901 1] (by decide +kernel)
private theorem p29554660033 : P 29554660033 := luc 5 [F p2 6,F p3 1,F p29 1,F p107 1,F p113 1,F p439 1] (by decide +kernel)
private theorem p29743577137 : P 29743577137 := luc 10 [F p2 4,F p3 5,F p7 1,F p13 1,F p84067 1] (by decide +kernel)
private theorem p29914160197 : P 29914160197 := luc 5 [F p2 2,F p3 1,F p19 1,F p131202457 1] (by decide +kernel)
private theorem p30340151323 : P 30340151323 := luc 2 [F p2 1,F p3 1,F p13 1,F p23 1,F p16912013 1] (by decide +kernel)
private theorem p32198521603 : P 32198521603 := luc 3 [F p2 1,F p3 1,F p13 1,F p2447 1,F p168697 1] (by decide +kernel)
private theorem p32693059219 : P 32693059219 := luc 2 [F p2 1,F p3 1,F p5448843203 1] (by decide +kernel)
private theorem p32985195799 : P 32985195799 := luc 21 [F p2 1,F p3 1,F p5497532633 1] (by decide +kernel)
private theorem p33495308519 : P 33495308519 := luc 7 [F p2 1,F p7 1,F p101 1,F p131 1,F p211 1,F p857 1] (by decide +kernel)
private theorem p33860984849 : P 33860984849 := luc 3 [F p2 4,F p11827 1,F p178939 1] (by decide +kernel)
private theorem p34738632389 : P 34738632389 := luc 2 [F p2 2,F p17 1,F p179 1,F p2853979 1] (by decide +kernel)
private theorem p34765434037 : P 34765434037 := luc 2 [F p2 2,F p3 3,F p321902167 1] (by decide +kernel)
private theorem p37433798141 : P 37433798141 := luc 2 [F p2 2,F p5 1,F p32027 1,F p58441 1] (by decide +kernel)
private theorem p38058604729 : P 38058604729 := luc 7 [F p2 3,F p3 1,F p1585775197 1] (by decide +kernel)
private theorem p38721894311 : P 38721894311 := luc 7 [F p2 1,F p5 1,F p11 1,F p43 1,F p8186447 1] (by decide +kernel)
private theorem p38942925799 : P 38942925799 := luc 7 [F p2 1,F p3 1,F p7 1,F p927212519 1] (by decide +kernel)
private theorem p42983954527 : P 42983954527 := luc 6 [F p2 1,F p3 1,F p7163992421 1] (by decide +kernel)
private theorem p44542072219 : P 44542072219 := luc 3 [F p2 1,F p3 1,F p7 2,F p149 1,F p569 1,F p1787 1] (by decide +kernel)
private theorem p45110792933 : P 45110792933 := luc 2 [F p2 2,F p641 1,F p17593913 1] (by decide +kernel)
private theorem p46520030503 : P 46520030503 := luc 3 [F p2 1,F p3 2,F p11 2,F p19 1,F p229 1,F p4909 1] (by decide +kernel)
private theorem p47620498847 : P 47620498847 := luc 5 [F p2 1,F p151483 1,F p157181 1] (by decide +kernel)
private theorem p48334264751 : P 48334264751 := luc 11 [F p2 1,F p5 3,F p193337059 1] (by decide +kernel)
private theorem p49141456139 : P 49141456139 := luc 2 [F p2 1,F p163 1,F p4909 1,F p30707 1] (by decide +kernel)
private theorem p49711379633 : P 49711379633 := luc 3 [F p2 4,F p3106961227 1] (by decide +kernel)
private theorem p51929707309 : P 51929707309 := luc 6 [F p2 2,F p3 1,F p4327475609 1] (by decide +kernel)
private theorem p52065020431 : P 52065020431 := luc 6 [F p2 1,F p3 4,F p5 1,F p191 1,F p336533 1] (by decide +kernel)
private theorem p54639683401 : P 54639683401 := luc 11 [F p2 3,F p3 1,F p5 2,F p37 1,F p2461247 1] (by decide +kernel)
private theorem p55082498503 : P 55082498503 := luc 3 [F p2 1,F p3 1,F p73 1,F p149 1,F p547 1,F p1543 1] (by decide +kernel)
private theorem p55413963361 : P 55413963361 := luc 23 [F p2 5,F p3 2,F p5 1,F p7 1,F p67 1,F p82051 1] (by decide +kernel)
private theorem p62584406683 : P 62584406683 := luc 2 [F p2 1,F p3 1,F p7 1,F p12113 1,F p123017 1] (by decide +kernel)
private theorem p62969802059 : P 62969802059 := luc 2 [F p2 1,F p79 1,F p398543051 1] (by decide +kernel)
private theorem p63815492593 : P 63815492593 := luc 7 [F p2 4,F p3 2,F p367 1,F p1207529 1] (by decide +kernel)
private theorem p65011700263 : P 65011700263 := luc 3 [F p2 1,F p3 1,F p53 1,F p204439309 1] (by decide +kernel)
private theorem p68764447457 : P 68764447457 := luc 3 [F p2 5,F p2148888983 1] (by decide +kernel)
private theorem p69332844487 : P 69332844487 := luc 5 [F p2 1,F p3 1,F p11555474081 1] (by decide +kernel)
private theorem p70445287097 : P 70445287097 := luc 3 [F p2 3,F p31 1,F p284053577 1] (by decide +kernel)
private theorem p71043957221 : P 71043957221 := luc 2 [F p2 2,F p5 1,F p3552197861 1] (by decide +kernel)
private theorem p82979954201 : P 82979954201 := luc 3 [F p2 3,F p5 2,F p11 1,F p13 1,F p2901397 1] (by decide +kernel)
private theorem p88024614827 : P 88024614827 := luc 2 [F p2 1,F p811 1,F p5821 1,F p9323 1] (by decide +kernel)
private theorem p89265565111 : P 89265565111 := luc 3 [F p2 1,F p3 1,F p5 1,F p2975518837 1] (by decide +kernel)
private theorem p89542194787 : P 89542194787 := luc 2 [F p2 1,F p3 2,F p11 1,F p19 1,F p23801753 1] (by decide +kernel)
private theorem p91810157503 : P 91810157503 := luc 3 [F p2 1,F p3 1,F p7 1,F p127 1,F p17212253 1] (by decide +kernel)
private theorem p96788472349 : P 96788472349 := luc 2 [F p2 2,F p3 1,F p61 1,F p1489 1,F p88801 1] (by decide +kernel)
private theorem p100137358267 : P 100137358267 := luc 3 [F p2 1,F p3 1,F p11 1,F p29 1,F p52318369 1] (by decide +kernel)
private theorem p101956738529 : P 101956738529 := luc 3 [F p2 5,F p3186148079 1] (by decide +kernel)
private theorem p106922884931 : P 106922884931 := luc 2 [F p2 1,F p5 1,F p10692288493 1] (by decide +kernel)
private theorem p108433906951 : P 108433906951 := luc 19 [F p2 1,F p3 1,F p5 2,F p139 1,F p5200667 1] (by decide +kernel)
private theorem p110843491141 : P 110843491141 := luc 2 [F p2 2,F p3 2,F p5 1,F p14879 1,F p41387 1] (by decide +kernel)
private theorem p114335069573 : P 114335069573 := luc 2 [F p2 2,F p28583767393 1] (by decide +kernel)
private theorem p114462988309 : P 114462988309 := luc 2 [F p2 2,F p3 2,F p3179527453 1] (by decide +kernel)
private theorem p119871705307 : P 119871705307 := luc 3 [F p2 1,F p3 1,F p19978617551 1] (by decide +kernel)
private theorem p121827873887 : P 121827873887 := luc 5 [F p2 1,F p23 1,F p5227 1,F p506683 1] (by decide +kernel)
private theorem p126094890409 : P 126094890409 := luc 7 [F p2 3,F p3 1,F p167 1,F p3319 1,F p9479 1] (by decide +kernel)
private theorem p126562861933 : P 126562861933 := luc 2 [F p2 2,F p3 1,F p13 1,F p193 1,F p619 1,F p6791 1] (by decide +kernel)
private theorem p126627925439 : P 126627925439 := luc 7 [F p2 1,F p7 1,F p181 1,F p487 1,F p102611 1] (by decide +kernel)
private theorem p131885313431 : P 131885313431 := luc 7 [F p2 1,F p5 1,F p13 2,F p2039 1,F p38273 1] (by decide +kernel)
private theorem p132380223587 : P 132380223587 := luc 2 [F p2 1,F p13 1,F p5091547061 1] (by decide +kernel)
private theorem p134951581861 : P 134951581861 := luc 7 [F p2 2,F p3 1,F p5 1,F p2249193031 1] (by decide +kernel)
private theorem p135619706513 : P 135619706513 := luc 3 [F p2 4,F p8476231657 1] (by decide +kernel)
private theorem p136265225647 : P 136265225647 := luc 11 [F p2 1,F p3 1,F p11 1,F p67 1,F p79 1,F p390067 1] (by decide +kernel)
private theorem p136606673447 : P 136606673447 := luc 5 [F p2 1,F p127 1,F p537821549 1] (by decide +kernel)
private theorem p138848694769 : P 138848694769 := luc 13 [F p2 4,F p3 2,F p7 2,F p19678103 1] (by decide +kernel)
private theorem p140503916711 : P 140503916711 := luc 21 [F p2 1,F p5 1,F p31 1,F p453238441 1] (by decide +kernel)
private theorem p140810988167 : P 140810988167 := luc 5 [F p2 1,F p23663 1,F p2975341 1] (by decide +kernel)
private theorem p146021710951 : P 146021710951 := luc 7 [F p2 1,F p3 2,F p5 2,F p324492691 1] (by decide +kernel)
private theorem p155844891373 : P 155844891373 := luc 2 [F p2 2,F p3 1,F p12987074281 1] (by decide +kernel)
private theorem p157095949441 : P 157095949441 := luc 13 [F p2 7,F p3 1,F p5 1,F p101 1,F p547 1,F p1481 1] (by decide +kernel)
private theorem p157131142781 : P 157131142781 := luc 2 [F p2 2,F p5 1,F p7856557139 1] (by decide +kernel)
private theorem p161906560061 : P 161906560061 := luc 10 [F p2 2,F p5 1,F p7 1,F p31 1,F p4051 1,F p9209 1] (by decide +kernel)
private theorem p164989487903 : P 164989487903 := luc 5 [F p2 1,F p19 1,F p127 1,F p4327 1,F p7901 1] (by decide +kernel)
private theorem p166846894411 : P 166846894411 := luc 2 [F p2 1,F p3 1,F p5 1,F p7 1,F p5783 1,F p137387 1] (by decide +kernel)
private theorem p167930244899 : P 167930244899 := luc 2 [F p2 1,F p13 1,F p19 1,F p47 1,F p7232761 1] (by decide +kernel)
private theorem p175194694217 : P 175194694217 := luc 3 [F p2 3,F p17 1,F p1288196281 1] (by decide +kernel)
private theorem p177619825729 : P 177619825729 := luc 7 [F p2 6,F p3 3,F p97 1,F p1059683 1] (by decide +kernel)
private theorem p184253788319 : P 184253788319 := luc 17 [F p2 1,F p353 1,F p461 1,F p491 1,F p1153 1] (by decide +kernel)
private theorem p203913477059 : P 203913477059 := luc 2 [F p2 1,F p101956738529 1] (by decide +kernel)
private theorem p208284222793 : P 208284222793 := luc 7 [F p2 3,F p3 1,F p8678509283 1] (by decide +kernel)
private theorem p210279658931 : P 210279658931 := luc 2 [F p2 1,F p5 1,F p11 1,F p19 2,F p5295383 1] (by decide +kernel)
private theorem p224123950273 : P 224123950273 := luc 5 [F p2 6,F p3 1,F p317 1,F p787 1,F p4679 1] (by decide +kernel)
private theorem p234162131057 : P 234162131057 := luc 5 [F p2 4,F p7 1,F p2090733313 1] (by decide +kernel)
private theorem p234198264787 : P 234198264787 := luc 3 [F p2 1,F p3 1,F p29 1,F p151 1,F p8913689 1] (by decide +kernel)
private theorem p241651623019 : P 241651623019 := luc 2 [F p2 1,F p3 1,F p13 1,F p17 1,F p47 1,F p131 1,F p29599 1] (by decide +kernel)
private theorem p243641579617 : P 243641579617 := luc 5 [F p2 5,F p3 4,F p61 1,F p479 1,F p3217 1] (by decide +kernel)
private theorem p251578716547 : P 251578716547 := luc 2 [F p2 1,F p3 1,F p7817 1,F p5363923 1] (by decide +kernel)
private theorem p257891949089 : P 257891949089 := luc 3 [F p2 5,F p5717 1,F p1409677 1] (by decide +kernel)
private theorem p258121315321 : P 258121315321 := luc 17 [F p2 3,F p3 1,F p5 1,F p11 1,F p131 1,F p139 1,F p10739 1] (by decide +kernel)
private theorem p264084759937 : P 264084759937 := luc 5 [F p2 7,F p3 2,F p229240243 1] (by decide +kernel)
private theorem p264579071971 : P 264579071971 := luc 3 [F p2 1,F p3 1,F p5 1,F p8819302399 1] (by decide +kernel)
private theorem p270559985873 : P 270559985873 := luc 3 [F p2 4,F p11 1,F p647 1,F p823 1,F p2887 1] (by decide +kernel)
private theorem p274648896943 : P 274648896943 := luc 5 [F p2 1,F p3 1,F p7 1,F p809 1,F p8083139 1] (by decide +kernel)
private theorem p274703554031 : P 274703554031 := luc 7 [F p2 1,F p5 1,F p17 1,F p1615903259 1] (by decide +kernel)
private theorem p275005419881 : P 275005419881 := luc 3 [F p2 3,F p5 1,F p6875135497 1] (by decide +kernel)
private theorem p276523366729 : P 276523366729 := luc 34 [F p2 3,F p3 1,F p7 1,F p5651 1,F p291271 1] (by decide +kernel)
private theorem p281007833423 : P 281007833423 := luc 5 [F p2 1,F p140503916711 1] (by decide +kernel)
private theorem p282763193543 : P 282763193543 := luc 5 [F p2 1,F p211 1,F p293 1,F p2286877 1] (by decide +kernel)
private theorem p285363382621 : P 285363382621 := luc 2 [F p2 2,F p3 1,F p5 1,F p4756056377 1] (by decide +kernel)
private theorem p299836147019 : P 299836147019 := luc 2 [F p2 1,F p307 1,F p488332487 1] (by decide +kernel)
private theorem p320536821991 : P 320536821991 := luc 6 [F p2 1,F p3 1,F p5 1,F p7 1,F p11 1,F p719 1,F p192991 1] (by decide +kernel)
private theorem p321444907549 : P 321444907549 := luc 2 [F p2 2,F p3 1,F p37 1,F p59 1,F p12270763 1] (by decide +kernel)
private theorem p324253215023 : P 324253215023 := luc 5 [F p2 1,F p11 1,F p37 1,F p398345473 1] (by decide +kernel)
private theorem p327168734377 : P 327168734377 := luc 5 [F p2 3,F p3 1,F p11 1,F p17377 1,F p71317 1] (by decide +kernel)
private theorem p329596654357 : P 329596654357 := luc 5 [F p2 2,F p3 2,F p9155462621 1] (by decide +kernel)
private theorem p332799062887 : P 332799062887 := luc 3 [F p2 1,F p3 4,F p677 1,F p3034439 1] (by decide +kernel)
private theorem p335860489799 : P 335860489799 := luc 7 [F p2 1,F p167930244899 1] (by decide +kernel)
private theorem p336981410719 : P 336981410719 := luc 3 [F p2 1,F p3 1,F p19 1,F p41 1,F p4787 1,F p15061 1] (by decide +kernel)
private theorem p343594786427 : P 343594786427 := luc 2 [F p2 1,F p79 1,F p83 1,F p26200609 1] (by decide +kernel)
private theorem p347194975973 : P 347194975973 := luc 2 [F p2 2,F p13 1,F p19 1,F p351411919 1] (by decide +kernel)
private theorem p349716889033 : P 349716889033 := luc 10 [F p2 3,F p3 1,F p7 2,F p297378307 1] (by decide +kernel)
private theorem p373814618549 : P 373814618549 := luc 2 [F p2 2,F p7 1,F p13350522091 1] (by decide +kernel)
private theorem p398406983489 : P 398406983489 := luc 3 [F p2 6,F p53 1,F p439 1,F p267551 1] (by decide +kernel)
private theorem p404958250409 : P 404958250409 := luc 3 [F p2 3,F p31 1,F p1632896171 1] (by decide +kernel)
private theorem p414974765581 : P 414974765581 := luc 7 [F p2 2,F p3 1,F p5 1,F p1399 1,F p4943707 1] (by decide +kernel)
private theorem p415997066923 : P 415997066923 := luc 2 [F p2 1,F p3 1,F p69332844487 1] (by decide +kernel)
private theorem p416019884101 : P 416019884101 := luc 2 [F p2 2,F p3 1,F p5 2,F p61 1,F p107 1,F p212461 1] (by decide +kernel)
private theorem p420559317863 : P 420559317863 := luc 5 [F p2 1,F p210279658931 1] (by decide +kernel)
private theorem p425853592963 : P 425853592963 := luc 2 [F p2 1,F p3 1,F p7 1,F p19 2,F p61 1,F p283 1,F p1627 1] (by decide +kernel)
private theorem p428643298079 : P 428643298079 := luc 17 [F p2 1,F p29 1,F p313 1,F p23611507 1] (by decide +kernel)
private theorem p432643001081 : P 432643001081 := luc 6 [F p2 3,F p5 1,F p3433 1,F p3150619 1] (by decide +kernel)
private theorem p452250482609 : P 452250482609 := luc 3 [F p2 4,F p683 1,F p4289 1,F p9649 1] (by decide +kernel)
private theorem p538496335873 : P 538496335873 := luc 13 [F p2 17,F p3 5,F p11 1,F p29 1,F p53 1] (by decide +kernel)
private theorem p548268689393 : P 548268689393 := luc 3 [F p2 4,F p17 1,F p23 1,F p7841 1,F p11177 1] (by decide +kernel)
private theorem p549403880503 : P 549403880503 := luc 3 [F p2 1,F p3 1,F p47 1,F p59 1,F p163 1,F p173 1,F p1171 1] (by decide +kernel)
private theorem p566293153267 : P 566293153267 := luc 3 [F p2 1,F p3 2,F p85049 1,F p369913 1] (by decide +kernel)
private theorem p580188635137 : P 580188635137 := luc 7 [F p2 20,F p3 7,F p11 1,F p23 1] (by decide +kernel)
private theorem p585572907079 : P 585572907079 := luc 3 [F p2 1,F p3 2,F p83 1,F p277 1,F p421 1,F p3361 1] (by decide +kernel)
private theorem p593700700261 : P 593700700261 := luc 2 [F p2 2,F p3 1,F p5 1,F p29 1,F p5233 1,F p65203 1] (by decide +kernel)
private theorem p624333422593 : P 624333422593 := luc 5 [F p2 18,F p3 9,F p11 2] (by decide +kernel)
private theorem p635264969993 : P 635264969993 := luc 3 [F p2 3,F p3079 1,F p25790231 1] (by decide +kernel)
private theorem p647024752369 : P 647024752369 := luc 11 [F p2 4,F p3 2,F p4493227447 1] (by decide +kernel)
private theorem p669411414341 : P 669411414341 := luc 3 [F p2 2,F p5 1,F p17 1,F p1968857101 1] (by decide +kernel)
private theorem p680164565659 : P 680164565659 := luc 2 [F p2 1,F p3 1,F p233 1,F p631 1,F p839 1,F p919 1] (by decide +kernel)
private theorem p689714134853 : P 689714134853 := luc 2 [F p2 2,F p41 1,F p409 1,F p10282577 1] (by decide +kernel)
private theorem p747380342711 : P 747380342711 := luc 7 [F p2 1,F p5 1,F p13099 1,F p5705629 1] (by decide +kernel)
private theorem p757222727213 : P 757222727213 := luc 2 [F p2 2,F p7 1,F p19 1,F p3989 1,F p356819 1] (by decide +kernel)
private theorem p813297287917 : P 813297287917 := luc 2 [F p2 2,F p3 2,F p113 1,F p337 1,F p593251 1] (by decide +kernel)
private theorem p836872211303 : P 836872211303 := luc 5 [F p2 1,F p19 1,F p37339 1,F p589811 1] (by decide +kernel)
private theorem p889202147329 : P 889202147329 := luc 13 [F p2 18,F p3 8,F p11 1,F p47 1] (by decide +kernel)
private theorem p909127782961 : P 909127782961 := luc 14 [F p2 4,F p3 1,F p5 1,F p17 1,F p127 1,F p1754531 1] (by decide +kernel)
private theorem p926623811779 : P 926623811779 := luc 2 [F p2 1,F p3 1,F p7 1,F p751 1,F p29377459 1] (by decide +kernel)
private theorem p958537117607 : P 958537117607 := luc 5 [F p2 1,F p1291 1,F p371238233 1] (by decide +kernel)
private theorem p974127470699 : P 974127470699 := luc 2 [F p2 1,F p209371 1,F p2326319 1] (by decide +kernel)
private theorem p1005296961013 : P 1005296961013 := luc 2 [F p2 2,F p3 1,F p97 1,F p1061 1,F p814003 1] (by decide +kernel)
private theorem p1064262775421 : P 1064262775421 := luc 3 [F p2 2,F p5 1,F p13 1,F p4093318367 1] (by decide +kernel)
private theorem p1096300486753 : P 1096300486753 := luc 5 [F p2 5,F p3 1,F p3863 1,F p2956199 1] (by decide +kernel)
private theorem p1100162058887 : P 1100162058887 := luc 10 [F p2 1,F p11 1,F p71 1,F p5309 1,F p132667 1] (by decide +kernel)
private theorem p1162934789677 : P 1162934789677 := luc 6 [F p2 2,F p3 1,F p11 1,F p29 1,F p1709 1,F p177763 1] (by decide +kernel)
private theorem p1166910777563 : P 1166910777563 := luc 2 [F p2 1,F p167 1,F p3493744843 1] (by decide +kernel)
private theorem p1197119086693 : P 1197119086693 := luc 2 [F p2 2,F p3 1,F p31 1,F p3343 1,F p962627 1] (by decide +kernel)
private theorem p1284473567779 : P 1284473567779 := luc 10 [F p2 1,F p3 1,F p1109 1,F p13649 1,F p14143 1] (by decide +kernel)
private theorem p1288638764269 : P 1288638764269 := luc 6 [F p2 2,F p3 1,F p79 1,F p1621 1,F p838571 1] (by decide +kernel)
private theorem p1362521113997 : P 1362521113997 := luc 2 [F p2 2,F p7 1,F p7583 1,F p6417179 1] (by decide +kernel)
private theorem p1373650532591 : P 1373650532591 := luc 14 [F p2 1,F p5 1,F p7 1,F p37 1,F p61 1,F p8694541 1] (by decide +kernel)
private theorem p1390763209733 : P 1390763209733 := luc 2 [F p2 2,F p13 1,F p26745446341 1] (by decide +kernel)
private theorem p1397625722261 : P 1397625722261 := luc 10 [F p2 2,F p5 1,F p17 1,F p19 1,F p2179 1,F p99289 1] (by decide +kernel)
private theorem p1427838526241 : P 1427838526241 := luc 3 [F p2 5,F p5 1,F p7 2,F p182122261 1] (by decide +kernel)
private theorem p1434857117497 : P 1434857117497 := luc 5 [F p2 3,F p3 1,F p11 1,F p71 1,F p73 1,F p1048633 1] (by decide +kernel)
private theorem p1465524604639 : P 1465524604639 := luc 3 [F p2 1,F p3 2,F p105817 1,F p769423 1] (by decide +kernel)
private theorem p1494760685423 : P 1494760685423 := luc 5 [F p2 1,F p747380342711 1] (by decide +kernel)
private theorem p1688085337021 : P 1688085337021 := luc 6 [F p2 2,F p3 1,F p5 1,F p28134755617 1] (by decide +kernel)
private theorem p1720726953593 : P 1720726953593 := luc 3 [F p2 3,F p73 1,F p2946450263 1] (by decide +kernel)
private theorem p1831302048481 : P 1831302048481 := luc 7 [F p2 5,F p3 1,F p5 1,F p3815212601 1] (by decide +kernel)
private theorem p1844587943893 : P 1844587943893 := luc 6 [F p2 2,F p3 3,F p43 1,F p4733 1,F p83921 1] (by decide +kernel)
private theorem p1870138696477 : P 1870138696477 := luc 2 [F p2 2,F p3 1,F p155844891373 1] (by decide +kernel)
private theorem p1937594259431 : P 1937594259431 := luc 31 [F p2 1,F p5 1,F p199 1,F p973665457 1] (by decide +kernel)
private theorem p2037808701023 : P 2037808701023 := luc 5 [F p2 1,F p53 1,F p19224610387 1] (by decide +kernel)
private theorem p2058775500097 : P 2058775500097 := luc 5 [F p2 6,F p3 3,F p7 1,F p29 1,F p5869069 1] (by decide +kernel)
private theorem p2159551485601 : P 2159551485601 := luc 14 [F p2 5,F p3 1,F p5 2,F p899813119 1] (by decide +kernel)
private theorem p2190523601011 : P 2190523601011 := luc 2 [F p2 1,F p3 1,F p5 1,F p1117 1,F p65369251 1] (by decide +kernel)
private theorem p2241060407441 : P 2241060407441 := luc 3 [F p2 4,F p5 1,F p19 1,F p241 1,F p6117767 1] (by decide +kernel)
private theorem p2287888765763 : P 2287888765763 := luc 2 [F p2 1,F p19 1,F p269 1,F p223820071 1] (by decide +kernel)
private theorem p2333821555127 : P 2333821555127 := luc 5 [F p2 1,F p1166910777563 1] (by decide +kernel)
private theorem p2343640797191 : P 2343640797191 := luc 7 [F p2 1,F p5 1,F p7 1,F p11 1,F p3043689347 1] (by decide +kernel)
private theorem p2376669519529 : P 2376669519529 := luc 11 [F p2 3,F p3 1,F p17 1,F p97 1,F p60053303 1] (by decide +kernel)
private theorem p2382844024567 : P 2382844024567 := luc 3 [F p2 1,F p3 2,F p132380223587 1] (by decide +kernel)
private theorem p2472866477987 : P 2472866477987 := luc 2 [F p2 1,F p157 1,F p10733 1,F p733753 1] (by decide +kernel)
private theorem p2474656173133 : P 2474656173133 := luc 14 [F p2 2,F p3 1,F p11 1,F p13 1,F p223 1,F p2543 2] (by decide +kernel)
private theorem p2477918421911 : P 2477918421911 := luc 7 [F p2 1,F p5 1,F p2591 1,F p95635601 1] (by decide +kernel)
private theorem p2588099009477 : P 2588099009477 := luc 2 [F p2 2,F p647024752369 1] (by decide +kernel)
private theorem p2861910378331 : P 2861910378331 := luc 12 [F p2 1,F p3 1,F p5 1,F p29 1,F p43 1,F p617 1,F p123989 1] (by decide +kernel)
private theorem p2971026377321 : P 2971026377321 := luc 3 [F p2 3,F p5 1,F p27689 1,F p2682497 1] (by decide +kernel)
private theorem p3100586127827 : P 3100586127827 := luc 2 [F p2 1,F p11 1,F p3457 1,F p40768219 1] (by decide +kernel)
private theorem p3225732546229 : P 3225732546229 := luc 2 [F p2 2,F p3 1,F p31 1,F p67 1,F p8443 1,F p15329 1] (by decide +kernel)
private theorem p3279980476673 : P 3279980476673 := luc 3 [F p2 8,F p6427 1,F p1993531 1] (by decide +kernel)
private theorem p3293490402203 : P 3293490402203 := luc 2 [F p2 1,F p7 1,F p11 1,F p13 1,F p1645100101 1] (by decide +kernel)
private theorem p3313908126031 : P 3313908126031 := luc 12 [F p2 1,F p3 1,F p5 1,F p31 1,F p1021 1,F p3490051 1] (by decide +kernel)
private theorem p3393499890337 : P 3393499890337 := luc 5 [F p2 5,F p3 1,F p17 1,F p853 1,F p2437691 1] (by decide +kernel)
private theorem p3394308717269 : P 3394308717269 := luc 3 [F p2 2,F p7 1,F p277 1,F p1231 1,F p355513 1] (by decide +kernel)
private theorem p3555851823649 : P 3555851823649 := luc 7 [F p2 5,F p3 2,F p12346707721 1] (by decide +kernel)
private theorem p3629123762867 : P 3629123762867 := luc 5 [F p2 1,F p7 1,F p134291 1,F p1930309 1] (by decide +kernel)
private theorem p3640452531539 : P 3640452531539 := luc 2 [F p2 1,F p9901 1,F p183842669 1] (by decide +kernel)
private theorem p4028555698793 : P 4028555698793 := luc 3 [F p2 3,F p73 1,F p6898211813 1] (by decide +kernel)
private theorem p4042970366719 : P 4042970366719 := luc 3 [F p2 1,F p3 1,F p83 1,F p30509 1,F p266099 1] (by decide +kernel)
private theorem p4117640036879 : P 4117640036879 := luc 13 [F p2 1,F p8053 1,F p255658763 1] (by decide +kernel)
private theorem p4258003959151 : P 4258003959151 := luc 3 [F p2 1,F p3 1,F p5 2,F p28386693061 1] (by decide +kernel)
private theorem p4315647288137 : P 4315647288137 := luc 3 [F p2 3,F p239 1,F p8837 1,F p255419 1] (by decide +kernel)
private theorem p4572445619177 : P 4572445619177 := luc 3 [F p2 3,F p43 1,F p491 1,F p27071269 1] (by decide +kernel)
private theorem p5350817550347 : P 5350817550347 := luc 5 [F p2 1,F p19 1,F p140810988167 1] (by decide +kernel)
private theorem p5544606115837 : P 5544606115837 := luc 2 [F p2 2,F p3 4,F p17112981839 1] (by decide +kernel)
private theorem p5782055434403 : P 5782055434403 := luc 2 [F p2 1,F p13 1,F p17 1,F p317 1,F p41266793 1] (by decide +kernel)
private theorem p6114516633977 : P 6114516633977 := luc 3 [F p2 3,F p131 1,F p31723 1,F p183919 1] (by decide +kernel)
private theorem p6357227460191 : P 6357227460191 := luc 11 [F p2 1,F p5 1,F p83 1,F p2293 1,F p3340301 1] (by decide +kernel)
private theorem p6485621785919 : P 6485621785919 := luc 11 [F p2 1,F p11 1,F p43 1,F p109 1,F p62897587 1] (by decide +kernel)
private theorem p6607273180091 : P 6607273180091 := luc 2 [F p2 1,F p5 1,F p11 1,F p29 2,F p631 1,F p113189 1] (by decide +kernel)
private theorem p6693877440251 : P 6693877440251 := luc 2 [F p2 1,F p5 3,F p7 1,F p11 1,F p13 2,F p2057597 1] (by decide +kernel)
private theorem p6788617434539 : P 6788617434539 := luc 2 [F p2 1,F p3394308717269 1] (by decide +kernel)
private theorem p6871895728541 : P 6871895728541 := luc 3 [F p2 2,F p5 1,F p343594786427 1] (by decide +kernel)
private theorem p6994670947801 : P 6994670947801 := luc 7 [F p2 3,F p3 1,F p5 2,F p19 2,F p101 1,F p319733 1] (by decide +kernel)
private theorem p7079963634743 : P 7079963634743 := luc 5 [F p2 1,F p67 1,F p139 1,F p8963 1,F p42409 1] (by decide +kernel)
private theorem p7106367969059 : P 7106367969059 := luc 2 [F p2 1,F p877 1,F p4051521077 1] (by decide +kernel)
private theorem p7143479018617 : P 7143479018617 := luc 10 [F p2 3,F p3 1,F p41 1,F p353 1,F p20565533 1] (by decide +kernel)
private theorem p7215642553849 : P 7215642553849 := luc 13 [F p2 3,F p3 1,F p83 1,F p27091 1,F p133709 1] (by decide +kernel)
private theorem p8364490622167 : P 8364490622167 := luc 3 [F p2 1,F p3 1,F p7 1,F p47 1,F p4237330609 1] (by decide +kernel)
private theorem p8849710246891 : P 8849710246891 := luc 13 [F p2 1,F p3 1,F p5 1,F p491 1,F p600794993 1] (by decide +kernel)
private theorem p8991462293377 : P 8991462293377 := luc 10 [F p2 7,F p3 1,F p769 1,F p30448981 1] (by decide +kernel)
private theorem p9307544885567 : P 9307544885567 := luc 5 [F p2 1,F p223 1,F p1021 1,F p20439701 1] (by decide +kernel)
private theorem p9382871195927 : P 9382871195927 := luc 10 [F p2 1,F p23 1,F p43 1,F p30187 1,F p157141 1] (by decide +kernel)
private theorem p9559329650041 : P 9559329650041 := luc 7 [F p2 3,F p3 1,F p5 1,F p19 1,F p233 1,F p3529 1,F p5099 1] (by decide +kernel)
private theorem p9605977458821 : P 9605977458821 := luc 2 [F p2 2,F p5 1,F p211241 1,F p2273701 1] (by decide +kernel)
private theorem p9730013175061 : P 9730013175061 := luc 2 [F p2 2,F p3 1,F p5 1,F p17 1,F p761 1,F p12535123 1] (by decide +kernel)
private theorem p9819918805159 : P 9819918805159 := luc 6 [F p2 1,F p3 2,F p7 1,F p11 1,F p173 1,F p40954211 1] (by decide +kernel)
private theorem p10561610907061 : P 10561610907061 := luc 2 [F p2 2,F p3 1,F p5 1,F p23 1,F p467 1,F p16388311 1] (by decide +kernel)
private theorem p10604601095449 : P 10604601095449 := luc 17 [F p2 3,F p3 1,F p34511 1,F p12803407 1] (by decide +kernel)
private theorem p10834687919249 : P 10834687919249 := luc 3 [F p2 4,F p19 1,F p907 1,F p39294841 1] (by decide +kernel)
private theorem p12154510068941 : P 12154510068941 := luc 2 [F p2 2,F p5 1,F p19 1,F p29 1,F p227 1,F p4858811 1] (by decide +kernel)
private theorem p12673517026483 : P 12673517026483 := luc 2 [F p2 1,F p3 2,F p13 1,F p79 1,F p97 1,F p1823 1,F p3877 1] (by decide +kernel)
private theorem p13387754880503 : P 13387754880503 := luc 5 [F p2 1,F p6693877440251 1] (by decide +kernel)
private theorem p15288198648419 : P 15288198648419 := luc 2 [F p2 1,F p257 1,F p29743577137 1] (by decide +kernel)
private theorem p15767522479531 : P 15767522479531 := luc 2 [F p2 1,F p3 2,F p5 1,F p175194694217 1] (by decide +kernel)
private theorem p16333116286933 : P 16333116286933 := luc 2 [F p2 2,F p3 2,F p229 1,F p337 1,F p5878969 1] (by decide +kernel)
private theorem p16424293274117 : P 16424293274117 := luc 2 [F p2 2,F p7 1,F p13 1,F p21319 1,F p2116501 1] (by decide +kernel)
private theorem p16800358868933 : P 16800358868933 := luc 2 [F p2 2,F p431 1,F p22369 1,F p435647 1] (by decide +kernel)
private theorem p18003018519319 : P 18003018519319 := luc 11 [F p2 1,F p3 1,F p7 1,F p428643298079 1] (by decide +kernel)
private theorem p18054252813161 : P 18054252813161 := luc 13 [F p2 3,F p5 1,F p11903 1,F p37919543 1] (by decide +kernel)
private theorem p18261242597111 : P 18261242597111 := luc 19 [F p2 1,F p5 1,F p29 1,F p62969802059 1] (by decide +kernel)
private theorem p18652939567211 : P 18652939567211 := luc 10 [F p2 1,F p5 1,F p13 1,F p30881 1,F p4646357 1] (by decide +kernel)
private theorem p19229782035913 : P 19229782035913 := luc 10 [F p2 3,F p3 1,F p7 1,F p114462988309 1] (by decide +kernel)
private theorem p19737278492257 : P 19737278492257 := luc 20 [F p2 5,F p3 3,F p13 1,F p31 1,F p61 1,F p163 1,F p5701 1] (by decide +kernel)
private theorem p20290885482853 : P 20290885482853 := luc 5 [F p2 2,F p3 2,F p61 1,F p151 1,F p241 1,F p253907 1] (by decide +kernel)
private theorem p20657286513287 : P 20657286513287 := luc 5 [F p2 1,F p23 1,F p607 1,F p739821163 1] (by decide +kernel)
private theorem p20659480917431 : P 20659480917431 := luc 11 [F p2 1,F p5 1,F p73 1,F p127 1,F p222839833 1] (by decide +kernel)
private theorem p20928673407349 : P 20928673407349 := luc 2 [F p2 2,F p3 3,F p7 1,F p27683430433 1] (by decide +kernel)
private theorem p21555999063773 : P 21555999063773 := luc 2 [F p2 2,F p2531 1,F p2129197853 1] (by decide +kernel)
private theorem p21676054923073 : P 21676054923073 := luc 7 [F p2 6,F p3 2,F p11 1,F p59 1,F p157 1,F p227 1,F p1627 1] (by decide +kernel)
private theorem p23376734548421 : P 23376734548421 := luc 3 [F p2 2,F p5 1,F p11 1,F p17 1,F p6250463783 1] (by decide +kernel)
private theorem p27994057175569 : P 27994057175569 := luc 19 [F p2 4,F p3 1,F p11 1,F p83 1,F p1427 1,F p447641 1] (by decide +kernel)
private theorem p28063109782139 : P 28063109782139 := luc 2 [F p2 1,F p3347 1,F p4192278127 1] (by decide +kernel)
private theorem p30767153259797 : P 30767153259797 := luc 2 [F p2 2,F p61 1,F p126094890409 1] (by decide +kernel)
private theorem p32923891276763 : P 32923891276763 := luc 2 [F p2 1,F p557 1,F p29554660033 1] (by decide +kernel)
private theorem p33662496536587 : P 33662496536587 := luc 2 [F p2 1,F p3 2,F p1870138696477 1] (by decide +kernel)
private theorem p34075376038079 : P 34075376038079 := luc 23 [F p2 1,F p139 1,F p227 1,F p539970463 1] (by decide +kernel)
private theorem p34174502602073 : P 34174502602073 := luc 3 [F p2 3,F p7 1,F p19 1,F p67 1,F p109 2,F p157 1,F p257 1] (by decide +kernel)
private theorem p34444495320793 : P 34444495320793 := luc 5 [F p2 3,F p3 1,F p17 1,F p30643 1,F p2755043 1] (by decide +kernel)
private theorem p34661343188477 : P 34661343188477 := luc 2 [F p2 2,F p37 1,F p234198264787 1] (by decide +kernel)
private theorem p36128177684561 : P 36128177684561 := luc 6 [F p2 4,F p5 1,F p13 1,F p34738632389 1] (by decide +kernel)
private theorem p36409191250871 : P 36409191250871 := luc 17 [F p2 1,F p5 1,F p19 1,F p439 1,F p7229 1,F p60383 1] (by decide +kernel)
private theorem p37697996968547 : P 37697996968547 := luc 2 [F p2 1,F p107 1,F p113 1,F p389 1,F p4007527 1] (by decide +kernel)
private theorem p39053569724131 : P 39053569724131 := luc 3 [F p2 1,F p3 1,F p5 1,F p13 1,F p100137358267 1] (by decide +kernel)
private theorem p40318856755669 : P 40318856755669 := luc 2 [F p2 2,F p3 2,F p313 1,F p3578173301 1] (by decide +kernel)
private theorem p40778371977601 : P 40778371977601 := luc 14 [F p2 7,F p3 1,F p5 2,F p283 1,F p15009707 1] (by decide +kernel)
private theorem p42835155787231 : P 42835155787231 := luc 6 [F p2 1,F p3 1,F p5 1,F p1427838526241 1] (by decide +kernel)
private theorem p42871033987211 : P 42871033987211 := luc 2 [F p2 1,F p5 1,F p11 2,F p13 1,F p3067 1,F p888631 1] (by decide +kernel)
private theorem p43716839991193 : P 43716839991193 := luc 5 [F p2 3,F p3 3,F p241 1,F p2503 1,F p335519 1] (by decide +kernel)
private theorem p44394174855551 : P 44394174855551 := luc 11 [F p2 1,F p5 2,F p13 1,F p79 1,F p599 1,F p1443307 1] (by decide +kernel)
private theorem p44750457632249 : P 44750457632249 := luc 3 [F p2 3,F p119563 1,F p46785437 1] (by decide +kernel)
private theorem p46013008791661 : P 46013008791661 := luc 2 [F p2 2,F p3 1,F p5 1,F p17 1,F p45110792933 1] (by decide +kernel)
private theorem p47587556599769 : P 47587556599769 := luc 3 [F p2 3,F p107 1,F p193 1,F p288046321 1] (by decide +kernel)
private theorem p47913526369589 : P 47913526369589 := luc 2 [F p2 2,F p11 1,F p3607 1,F p301897361 1] (by decide +kernel)
private theorem p50827990952729 : P 50827990952729 := luc 3 [F p2 3,F p11 1,F p41 1,F p157 1,F p89729813 1] (by decide +kernel)
private theorem p55805000224759 : P 55805000224759 := luc 3 [F p2 1,F p3 1,F p47 1,F p30307 1,F p6529517 1] (by decide +kernel)
private theorem p60063071819423 : P 60063071819423 := luc 5 [F p2 1,F p7 1,F p49459 1,F p86742947 1] (by decide +kernel)
private theorem p60342319893059 : P 60342319893059 := luc 2 [F p2 1,F p7 1,F p83 1,F p51929707309 1] (by decide +kernel)
private theorem p66398248458253 : P 66398248458253 := luc 2 [F p2 2,F p3 2,F p443 2,F p9398243 1] (by decide +kernel)
private theorem p77184338262263 : P 77184338262263 := luc 7 [F p2 1,F p7 1,F p11 1,F p97 1,F p4159 1,F p1242361 1] (by decide +kernel)
private theorem p82304021145187 : P 82304021145187 := luc 3 [F p2 1,F p3 2,F p4572445619177 1] (by decide +kernel)
private theorem p82305056078513 : P 82305056078513 := luc 3 [F p2 4,F p8707 1,F p590796601 1] (by decide +kernel)
private theorem p93017583834811 : P 93017583834811 := luc 2 [F p2 1,F p3 1,F p5 1,F p3100586127827 1] (by decide +kernel)
private theorem p93596752021373 : P 93596752021373 := luc 2 [F p2 2,F p73 1,F p320536821991 1] (by decide +kernel)
private theorem p97671008791399 : P 97671008791399 := luc 3 [F p2 1,F p3 1,F p7 2,F p23 1,F p15541 1,F p929419 1] (by decide +kernel)
private theorem p102861611253179 : P 102861611253179 := luc 2 [F p2 1,F p31 1,F p191251 1,F p8674769 1] (by decide +kernel)
private theorem p104122332265759 : P 104122332265759 := luc 3 [F p2 1,F p3 1,F p857 1,F p3181 1,F p6365729 1] (by decide +kernel)
private theorem p104133451111003 : P 104133451111003 := luc 2 [F p2 1,F p3 2,F p53 1,F p131 1,F p833240923 1] (by decide +kernel)
private theorem p108746895720833 : P 108746895720833 := luc 3 [F p2 7,F p79 1,F p10754242061 1] (by decide +kernel)
private theorem p111059810461783 : P 111059810461783 := luc 3 [F p2 1,F p3 2,F p7 3,F p13 1,F p97 1,F p1657 1,F p8609 1] (by decide +kernel)
private theorem p121163411338289 : P 121163411338289 := luc 3 [F p2 4,F p11 2,F p62584406683 1] (by decide +kernel)
private theorem p131472145544297 : P 131472145544297 := luc 3 [F p2 3,F p179 1,F p91810157503 1] (by decide +kernel)
private theorem p137516975749103 : P 137516975749103 := luc 5 [F p2 1,F p37 1,F p49033 1,F p37899731 1] (by decide +kernel)
private theorem p145368048363217 : P 145368048363217 := luc 10 [F p2 4,F p3 1,F p7 1,F p432643001081 1] (by decide +kernel)
private theorem p157481115340733 : P 157481115340733 := luc 2 [F p2 2,F p7529 1,F p5229151127 1] (by decide +kernel)
private theorem p166599755447821 : P 166599755447821 := luc 10 [F p2 2,F p3 1,F p5 1,F p107 1,F p25950117671 1] (by decide +kernel)
private theorem p169213435401217 : P 169213435401217 := luc 5 [F p2 10,F p3 1,F p55082498503 1] (by decide +kernel)
private theorem p171257413643009 : P 171257413643009 := luc 3 [F p2 8,F p7 1,F p11 1,F p8687977559 1] (by decide +kernel)
private theorem p178736514259001 : P 178736514259001 := luc 3 [F p2 3,F p5 3,F p19 1,F p2143 1,F p4389727 1] (by decide +kernel)
private theorem p178779063376283 : P 178779063376283 := luc 2 [F p2 1,F p3575471 1,F p25000771 1] (by decide +kernel)
private theorem p186709888675721 : P 186709888675721 := luc 6 [F p2 3,F p5 1,F p43721 1,F p106762133 1] (by decide +kernel)
private theorem p219694728140717 : P 219694728140717 := luc 2 [F p2 2,F p3683819 1,F p14909441 1] (by decide +kernel)
private theorem p226331565354889 : P 226331565354889 := luc 26 [F p2 3,F p3 1,F p7 1,F p17 1,F p61 1,F p911 1,F p1426063 1] (by decide +kernel)
private theorem p242326822676579 : P 242326822676579 := luc 2 [F p2 1,F p121163411338289 1] (by decide +kernel)
private theorem p245338643313233 : P 245338643313233 := luc 3 [F p2 4,F p7 1,F p2190523601011 1] (by decide +kernel)
private theorem p254948630156503 : P 254948630156503 := luc 3 [F p2 1,F p3 1,F p97 2,F p317 1,F p14246189 1] (by decide +kernel)
private theorem p256584990442367 : P 256584990442367 := luc 5 [F p2 1,F p8179 1,F p76147 1,F p205991 1] (by decide +kernel)
private theorem p260359996644161 : P 260359996644161 := luc 6 [F p2 6,F p5 1,F p7 1,F p159773 1,F p727483 1] (by decide +kernel)
private theorem p296777175594041 : P 296777175594041 := luc 3 [F p2 3,F p5 1,F p293 1,F p311 1,F p2293 1,F p35509 1] (by decide +kernel)
private theorem p298409890707163 : P 298409890707163 := luc 2 [F p2 1,F p3 2,F p13 1,F p1237 1,F p1030926389 1] (by decide +kernel)
private theorem p299098135795391 : P 299098135795391 := luc 7 [F p2 1,F p5 1,F p167 1,F p1069 1,F p167540393 1] (by decide +kernel)
private theorem p301758203853917 : P 301758203853917 := luc 2 [F p2 2,F p23 1,F p3279980476673 1] (by decide +kernel)
private theorem p301863144219163 : P 301863144219163 := luc 2 [F p2 1,F p3 1,F p535771 1,F p93903037 1] (by decide +kernel)
private theorem p311519808518683 : P 311519808518683 := luc 2 [F p2 1,F p3 1,F p17 1,F p3677 1,F p830599883 1] (by decide +kernel)
private theorem p328600034856383 : P 328600034856383 := luc 5 [F p2 1,F p23 1,F p7143479018617 1] (by decide +kernel)
private theorem p375702414059017 : P 375702414059017 := luc 7 [F p2 3,F p3 4,F p11 1,F p19 1,F p59 1,F p1801 1,F p26107 1] (by decide +kernel)
private theorem p399521439725171 : P 399521439725171 := luc 2 [F p2 1,F p5 1,F p7 1,F p83 1,F p68764447457 1] (by decide +kernel)
private theorem p408696810197723 : P 408696810197723 := luc 2 [F p2 1,F p547 1,F p2267 1,F p9043 1,F p18223 1] (by decide +kernel)
private theorem p462357134723189 : P 462357134723189 := luc 2 [F p2 2,F p6990337 1,F p16535581 1] (by decide +kernel)
private theorem p524225685404741 : P 524225685404741 := luc 2 [F p2 2,F p5 1,F p11 1,F p2382844024567 1] (by decide +kernel)
private theorem p530056223287889 : P 530056223287889 := luc 3 [F p2 4,F p11 2,F p17 1,F p61 1,F p264020609 1] (by decide +kernel)
private theorem p584950741526111 : P 584950741526111 := luc 7 [F p2 1,F p5 1,F p907 1,F p2633 1,F p24494081 1] (by decide +kernel)
private theorem p605924937658567 : P 605924937658567 := luc 3 [F p2 1,F p3 2,F p33662496536587 1] (by decide +kernel)
private theorem p621453209491729 : P 621453209491729 := luc 11 [F p2 4,F p3 2,F p4315647288137 1] (by decide +kernel)
private theorem p752847108049481 : P 752847108049481 := luc 3 [F p2 3,F p5 1,F p383 1,F p49141456139 1] (by decide +kernel)
private theorem p756243876529153 : P 756243876529153 := luc 5 [F p2 10,F p3 2,F p11 1,F p19 1,F p41 1,F p59 1,F p101 1,F p1607 1] (by decide +kernel)
private theorem p761580350800463 : P 761580350800463 := luc 5 [F p2 1,F p83 1,F p103 1,F p44542072219 1] (by decide +kernel)
private theorem p820127379387773 : P 820127379387773 := luc 2 [F p2 2,F p43 1,F p71 1,F p166301 1,F p403831 1] (by decide +kernel)
private theorem p855157775778221 : P 855157775778221 := luc 2 [F p2 2,F p5 1,F p313 1,F p136606673447 1] (by decide +kernel)
private theorem p865049317272227 : P 865049317272227 := luc 2 [F p2 1,F p193 1,F p2241060407441 1] (by decide +kernel)
private theorem p870506531006741 : P 870506531006741 := luc 2 [F p2 2,F p5 1,F p277 1,F p157131142781 1] (by decide +kernel)
private theorem p1051777164354377 : P 1051777164354377 := luc 3 [F p2 3,F p131472145544297 1] (by decide +kernel)
private theorem p1104474327019909 : P 1104474327019909 := luc 6 [F p2 2,F p3 1,F p13 1,F p7079963634743 1] (by decide +kernel)
private theorem p1134697070519591 : P 1134697070519591 := luc 29 [F p2 1,F p5 1,F p79 1,F p101 1,F p211 1,F p421 1,F p160091 1] (by decide +kernel)
private theorem p1135560013180753 : P 1135560013180753 := luc 5 [F p2 4,F p3 1,F p151 1,F p13907 1,F p11265707 1] (by decide +kernel)
private theorem p1157060102660797 : P 1157060102660797 := luc 15 [F p2 2,F p3 1,F p23 1,F p37 1,F p12923 1,F p8767621 1] (by decide +kernel)
private theorem p1203346077911959 : P 1203346077911959 := luc 6 [F p2 1,F p3 1,F p20107 1,F p9974520299 1] (by decide +kernel)
private theorem p1315778957384767 : P 1315778957384767 := luc 5 [F p2 1,F p3 1,F p7 1,F p2657 1,F p11790767939 1] (by decide +kernel)
private theorem p1367679913900669 : P 1367679913900669 := luc 6 [F p2 2,F p3 2,F p139 1,F p863 1,F p2467 1,F p128377 1] (by decide +kernel)
private theorem p1417138809163421 : P 1417138809163421 := luc 2 [F p2 2,F p5 1,F p7 1,F p859 1,F p11783958167 1] (by decide +kernel)
private theorem p1447550136996427 : P 1447550136996427 := luc 3 [F p2 1,F p3 2,F p29 1,F p146381 1,F p18944293 1] (by decide +kernel)
private theorem p1456869338290193 : P 1456869338290193 := luc 3 [F p2 4,F p37 1,F p64301 1,F p38272001 1] (by decide +kernel)
private theorem p1721722464267097 : P 1721722464267097 := luc 5 [F p2 3,F p3 1,F p71 1,F p353 1,F p367 1,F p2753 1,F p2833 1] (by decide +kernel)
private theorem p1886549063639717 : P 1886549063639717 := luc 2 [F p2 2,F p7 1,F p17 1,F p804313 1,F p4927607 1] (by decide +kernel)
private theorem p2082879973153289 : P 2082879973153289 := luc 3 [F p2 3,F p260359996644161 1] (by decide +kernel)
private theorem p2134940999422051 : P 2134940999422051 := luc 3 [F p2 1,F p3 2,F p5 2,F p67 1,F p77267 1,F p916441 1] (by decide +kernel)
private theorem p2254530943964141 : P 2254530943964141 := luc 2 [F p2 2,F p5 1,F p23 1,F p382693 1,F p12807013 1] (by decide +kernel)
private theorem p2304512592065237 : P 2304512592065237 := luc 2 [F p2 2,F p7 1,F p82304021145187 1] (by decide +kernel)
private theorem p2412878043996071 : P 2412878043996071 := luc 7 [F p2 1,F p5 1,F p7 1,F p241 1,F p20327 1,F p7036343 1] (by decide +kernel)
private theorem p2470424960603921 : P 2470424960603921 := luc 3 [F p2 4,F p5 1,F p2269 1,F p7993 1,F p1702697 1] (by decide +kernel)
private theorem p2485386021245363 : P 2485386021245363 := luc 2 [F p2 1,F p53 1,F p946717 1,F p24766681 1] (by decide +kernel)
private theorem p2589483737090507 : P 2589483737090507 := luc 2 [F p2 1,F p751 1,F p4157 1,F p6089 1,F p68111 1] (by decide +kernel)
private theorem p2810064369862069 : P 2810064369862069 := luc 2 [F p2 2,F p3 1,F p11 1,F p71 1,F p299836147019 1] (by decide +kernel)
private theorem p2814477097980517 : P 2814477097980517 := luc 2 [F p2 2,F p3 1,F p37 1,F p257 1,F p1381 1,F p17860267 1] (by decide +kernel)
private theorem p2917938497076013 : P 2917938497076013 := luc 2 [F p2 2,F p3 1,F p37 2,F p177619825729 1] (by decide +kernel)
private theorem p3012066044316893 : P 3012066044316893 := luc 2 [F p2 2,F p241 1,F p683 1,F p19079 1,F p239779 1] (by decide +kernel)
private theorem p3032160750395827 : P 3032160750395827 := luc 3 [F p2 1,F p3 1,F p7 1,F p1113793 1,F p64818421 1] (by decide +kernel)
private theorem p3180879470060417 : P 3180879470060417 := luc 3 [F p2 7,F p191 1,F p997 1,F p2297 1,F p56813 1] (by decide +kernel)
private theorem p3190011470686087 : P 3190011470686087 := luc 3 [F p2 1,F p3 1,F p24967 1,F p21294852343 1] (by decide +kernel)
private theorem p3191058482291513 : P 3191058482291513 := luc 3 [F p2 3,F p7 1,F p17 1,F p56437 1,F p59392813 1] (by decide +kernel)
private theorem p3272479568771011 : P 3272479568771011 := luc 3 [F p2 1,F p3 1,F p5 1,F p13 1,F p455471 1,F p18422629 1] (by decide +kernel)
private theorem p3321447535094893 : P 3321447535094893 := luc 5 [F p2 2,F p3 1,F p7 1,F p1951 1,F p16943 1,F p1196191 1] (by decide +kernel)
private theorem p3679307876928679 : P 3679307876928679 := luc 3 [F p2 1,F p3 1,F p67 1,F p157 1,F p1933 1,F p30158419 1] (by decide +kernel)
private theorem p3854191374096841 : P 3854191374096841 := luc 11 [F p2 3,F p3 2,F p5 1,F p7 1,F p97 1,F p1123 1,F p1367 1,F p10271 1] (by decide +kernel)
private theorem p3856630358089051 : P 3856630358089051 := luc 7 [F p2 1,F p3 1,F p5 2,F p1481 1,F p14891 1,F p1165837 1] (by decide +kernel)
private theorem p3875204937839329 : P 3875204937839329 := luc 11 [F p2 5,F p3 3,F p347 1,F p60733 1,F p212827 1] (by decide +kernel)
private theorem p3880085398580173 : P 3880085398580173 := luc 2 [F p2 2,F p3 1,F p4602383 1,F p70255007 1] (by decide +kernel)
private theorem p3888106863258851 : P 3888106863258851 := luc 2 [F p2 1,F p5 2,F p229 1,F p5413 1,F p62732801 1] (by decide +kernel)
private theorem p3970766561612789 : P 3970766561612789 := luc 2 [F p2 2,F p7 2,F p37 1,F p373 1,F p34877 1,F p42089 1] (by decide +kernel)
private theorem p4227679402337047 : P 4227679402337047 := luc 3 [F p2 1,F p3 1,F p20809 1,F p33860984849 1] (by decide +kernel)
private theorem p4500529681039333 : P 4500529681039333 := luc 2 [F p2 2,F p3 1,F p18199 1,F p20607953189 1] (by decide +kernel)
private theorem p4577867739602939 : P 4577867739602939 := luc 2 [F p2 1,F p11 1,F p14957 1,F p13912208147 1] (by decide +kernel)
private theorem p4592966450040403 : P 4592966450040403 := luc 2 [F p2 1,F p3 1,F p7 2,F p181 1,F p125407 1,F p688249 1] (by decide +kernel)
private theorem p5130110546536163 : P 5130110546536163 := luc 2 [F p2 1,F p11 1,F p883 1,F p264084759937 1] (by decide +kernel)
private theorem p5424981452373667 : P 5424981452373667 := luc 2 [F p2 1,F p3 1,F p19 1,F p47587556599769 1] (by decide +kernel)
private theorem p5491605491323631 : P 5491605491323631 := luc 7 [F p2 1,F p5 1,F p7 1,F p859 1,F p70823 1,F p1289537 1] (by decide +kernel)
private theorem p5611694589863093 : P 5611694589863093 := luc 2 [F p2 2,F p14691821 1,F p95490113 1] (by decide +kernel)
private theorem p5693749887567229 : P 5693749887567229 := luc 7 [F p2 2,F p3 1,F p100519 1,F p4720293251 1] (by decide +kernel)
private theorem p5981962715907821 : P 5981962715907821 := luc 2 [F p2 2,F p5 1,F p299098135795391 1] (by decide +kernel)
private theorem p6223894834930181 : P 6223894834930181 := luc 3 [F p2 2,F p5 1,F p31 1,F p126739 1,F p79206401 1] (by decide +kernel)
private theorem p6322997982126713 : P 6322997982126713 := luc 3 [F p2 3,F p37 1,F p197 1,F p108433906951 1] (by decide +kernel)
private theorem p6553059282010391 : P 6553059282010391 := luc 13 [F p2 1,F p5 1,F p39551 1,F p16568631089 1] (by decide +kernel)
private theorem p6618526164861733 : P 6618526164861733 := luc 2 [F p2 2,F p3 2,F p11 1,F p41 1,F p47 1,F p479 1,F p617 1,F p29347 1] (by decide +kernel)
private theorem p6859831777360213 : P 6859831777360213 := luc 2 [F p2 2,F p3 1,F p7 1,F p131 1,F p13759 1,F p45308117 1] (by decide +kernel)
private theorem p7243153249078807 : P 7243153249078807 := luc 3 [F p2 1,F p3 1,F p6507701 1,F p185502101 1] (by decide +kernel)
private theorem p7401686000628011 : P 7401686000628011 := luc 2 [F p2 1,F p5 1,F p7 1,F p13 1,F p59 1,F p163 1,F p1181 1,F p716143 1] (by decide +kernel)
private theorem p7875984144467111 : P 7875984144467111 := luc 14 [F p2 1,F p5 1,F p7 1,F p313 1,F p7481 1,F p48051041 1] (by decide +kernel)
private theorem p8482097212095811 : P 8482097212095811 := luc 2 [F p2 1,F p3 1,F p5 1,F p157 1,F p821 1,F p23327 1,F p94033 1] (by decide +kernel)
private theorem p9003207151747339 : P 9003207151747339 := luc 2 [F p2 1,F p3 1,F p19 1,F p23 1,F p1124681 1,F p3053059 1] (by decide +kernel)
private theorem p11682868941132997 : P 11682868941132997 := luc 6 [F p2 2,F p3 1,F p137 1,F p7106367969059 1] (by decide +kernel)
private theorem p14026942377594001 : P 14026942377594001 := luc 13 [F p2 4,F p3 2,F p5 3,F p47 1,F p173 1,F p1619 1,F p59197 1] (by decide +kernel)
private theorem p15181814709556499 : P 15181814709556499 := luc 2 [F p2 1,F p19 1,F p399521439725171 1] (by decide +kernel)
private theorem p15308944329278449 : P 15308944329278449 := luc 7 [F p2 4,F p3 3,F p617 1,F p192539 1,F p298303 1] (by decide +kernel)
private theorem p16383641471997199 : P 16383641471997199 := luc 3 [F p2 1,F p3 1,F p7 1,F p199 1,F p45943 1,F p42666667 1] (by decide +kernel)
private theorem p17187643809577937 : P 17187643809577937 := luc 3 [F p2 4,F p199 1,F p449 1,F p16553 1,F p726307 1] (by decide +kernel)
private theorem p17413770961942319 : P 17413770961942319 := luc 17 [F p2 1,F p9397 1,F p15541 1,F p59620367 1] (by decide +kernel)
private theorem p18398342730160993 : P 18398342730160993 := luc 5 [F p2 5,F p3 1,F p4237531 1,F p45226667 1] (by decide +kernel)
private theorem p20529838264164787 : P 20529838264164787 := luc 2 [F p2 1,F p3 2,F p19 1,F p97 1,F p38851 1,F p15928889 1] (by decide +kernel)
private theorem p21324283165216579 : P 21324283165216579 := luc 2 [F p2 1,F p3 1,F p67 1,F p251 1,F p4337 1,F p48728747 1] (by decide +kernel)
private theorem p22338148681639057 : P 22338148681639057 := luc 30 [F p2 4,F p3 1,F p7 1,F p17 1,F p53 1,F p67 1,F p25171 1,F p43753 1] (by decide +kernel)
private theorem p25085077460030719 : P 25085077460030719 := luc 3 [F p2 1,F p3 2,F p13 1,F p23 1,F p29 1,F p223 1,F p1187 1,F p607181 1] (by decide +kernel)
private theorem p26073011633646559 : P 26073011633646559 := luc 3 [F p2 1,F p3 1,F p7 1,F p1951 1,F p87179 1,F p3649831 1] (by decide +kernel)
private theorem p27066179250863537 : P 27066179250863537 := luc 6 [F p2 4,F p7 2,F p41 1,F p9857 1,F p85424467 1] (by decide +kernel)
private theorem p27631598340250789 : P 27631598340250789 := luc 6 [F p2 2,F p3 1,F p13 1,F p9923 1,F p20753 1,F p860117 1] (by decide +kernel)
private theorem p27670830137563051 : P 27670830137563051 := luc 3 [F p2 1,F p3 2,F p5 2,F p73 1,F p253553 1,F p3322141 1] (by decide +kernel)
private theorem p27914949717323707 : P 27914949717323707 := luc 2 [F p2 1,F p3 2,F p31 1,F p599719 1,F p83417053 1] (by decide +kernel)
private theorem p28243841078152853 : P 28243841078152853 := luc 2 [F p2 2,F p26341057 1,F p268059109 1] (by decide +kernel)
private theorem p29701075736700889 : P 29701075736700889 := luc 7 [F p2 3,F p3 1,F p13 1,F p79 1,F p728293 1,F p1654567 1] (by decide +kernel)
private theorem p29890648201804261 : P 29890648201804261 := luc 10 [F p2 2,F p3 1,F p5 1,F p13 1,F p163 1,F p613 1,F p7243 1,F p52951 1] (by decide +kernel)
private theorem p31347454380856303 : P 31347454380856303 := luc 7 [F p2 1,F p3 1,F p13 1,F p367 1,F p12377 1,F p88476151 1] (by decide +kernel)
private theorem p31542337960835407 : P 31542337960835407 := luc 5 [F p2 1,F p3 1,F p43 1,F p383 1,F p4259 1,F p5387 1,F p13913 1] (by decide +kernel)
private theorem p33381032190434389 : P 33381032190434389 := luc 2 [F p2 2,F p3 3,F p59 1,F p1229359 1,F p4261331 1] (by decide +kernel)
private theorem p33872044697449393 : P 33872044697449393 := luc 10 [F p2 4,F p3 1,F p7 1,F p71 1,F p18517 1,F p76678421 1] (by decide +kernel)
private theorem p35414119685390639 : P 35414119685390639 := luc 7 [F p2 1,F p139 1,F p173 1,F p249499 1,F p2951323 1] (by decide +kernel)
private theorem p37195755953493037 : P 37195755953493037 := luc 2 [F p2 2,F p3 1,F p71 1,F p79 1,F p83 1,F p397 1,F p16770967 1] (by decide +kernel)
private theorem p40301167776509753 : P 40301167776509753 := luc 3 [F p2 3,F p7 1,F p31 2,F p208961 1,F p3583777 1] (by decide +kernel)
private theorem p44099770003001023 : P 44099770003001023 := luc 6 [F p2 1,F p3 1,F p19 1,F p3689993 1,F p104834911 1] (by decide +kernel)
private theorem p47029389225533443 : P 47029389225533443 := luc 2 [F p2 1,F p3 2,F p7 1,F p13 1,F p37 1,F p709 1,F p2617 1,F p418219 1] (by decide +kernel)
private theorem p47149053569043631 : P 47149053569043631 := luc 3 [F p2 1,F p3 1,F p5 1,F p197 1,F p317 1,F p347 1,F p72526507 1] (by decide +kernel)
private theorem p47866749275949271 : P 47866749275949271 := luc 3 [F p2 1,F p3 1,F p5 1,F p29 1,F p211 1,F p577 1,F p11933 1,F p37871 1] (by decide +kernel)
private theorem p48127864981687093 : P 48127864981687093 := luc 2 [F p2 2,F p3 2,F p7 1,F p23 1,F p223 1,F p15649 1,F p2379451 1] (by decide +kernel)
private theorem p52222128779397593 : P 52222128779397593 := luc 3 [F p2 3,F p20846957 1,F p313128007 1] (by decide +kernel)
private theorem p53956222275176869 : P 53956222275176869 := luc 2 [F p2 2,F p3 1,F p349 1,F p1471 1,F p52757 1,F p166013 1] (by decide +kernel)
private theorem p54190287310300507 : P 54190287310300507 := luc 5 [F p2 1,F p3 3,F p29 1,F p297967 1,F p116134573 1] (by decide +kernel)
private theorem p55454520667359553 : P 55454520667359553 := luc 5 [F p2 6,F p3 1,F p19 1,F p929 1,F p4457 1,F p3671333 1] (by decide +kernel)
private theorem p55668816294712321 : P 55668816294712321 := luc 22 [F p2 10,F p3 1,F p5 1,F p7 1,F p29 1,F p67 1,F p227 1,F p1173881 1] (by decide +kernel)
private theorem p57346992673056091 : P 57346992673056091 := luc 2 [F p2 1,F p3 5,F p5 1,F p17 2,F p19 1,F p137 1,F p739 1,F p42451 1] (by decide +kernel)
private theorem p58977903375896467 : P 58977903375896467 := luc 3 [F p2 1,F p3 1,F p13 1,F p43 1,F p107 1,F p109 1,F p6949 1,F p216967 1] (by decide +kernel)
private theorem p59025936810322301 : P 59025936810322301 := luc 2 [F p2 2,F p5 2,F p7 2,F p13 1,F p926623811779 1] (by decide +kernel)
private theorem p61862509119364207 : P 61862509119364207 := luc 3 [F p2 1,F p3 1,F p11 1,F p1031 1,F p909127782961 1] (by decide +kernel)
private theorem p64642677954644017 : P 64642677954644017 := luc 5 [F p2 4,F p3 3,F p37 2,F p101 1,F p11579 1,F p93463 1] (by decide +kernel)
private theorem p65801566437078581 : P 65801566437078581 := luc 2 [F p2 2,F p5 1,F p1949 1,F p1688085337021 1] (by decide +kernel)
private theorem p66568822581160499 : P 66568822581160499 := luc 2 [F p2 1,F p47 1,F p173 1,F p1901 1,F p15859 1,F p135781 1] (by decide +kernel)
private theorem p68442976633620607 : P 68442976633620607 := luc 3 [F p2 1,F p3 1,F p83 1,F p331 1,F p479 1,F p4751 1,F p182453 1] (by decide +kernel)
private theorem p71708845912466201 : P 71708845912466201 := luc 3 [F p2 3,F p5 2,F p29 1,F p1338331 1,F p9238069 1] (by decide +kernel)
private theorem p72637626662086571 : P 72637626662086571 := luc 2 [F p2 1,F p5 1,F p7 1,F p661 1,F p407741 1,F p3850151 1] (by decide +kernel)
private theorem p74907974407410751 : P 74907974407410751 := luc 3 [F p2 1,F p3 1,F p5 3,F p1094603 1,F p91245227 1] (by decide +kernel)
private theorem p75497309323986731 : P 75497309323986731 := luc 2 [F p2 1,F p5 1,F p47 1,F p277 1,F p99149 1,F p5848783 1] (by decide +kernel)
private theorem p75640651497017741 : P 75640651497017741 := luc 2 [F p2 2,F p5 1,F p7 2,F p77184338262263 1] (by decide +kernel)
private theorem p77039998929398783 : P 77039998929398783 := luc 5 [F p2 1,F p138716671 1,F p277688321 1] (by decide +kernel)
private theorem p78713526501343267 : P 78713526501343267 := luc 3 [F p2 1,F p3 1,F p13 1,F p641 1,F p218513 1,F p7204759 1] (by decide +kernel)
private theorem p80172185410172327 : P 80172185410172327 := luc 5 [F p2 1,F p67 1,F p113 1,F p167 1,F p359 1,F p6983 1,F p12647 1] (by decide +kernel)
private theorem p81761682285533819 : P 81761682285533819 := luc 2 [F p2 1,F p41 1,F p157 1,F p163 1,F p223 1,F p8171 1,F p21383 1] (by decide +kernel)
private theorem p81778655198326543 : P 81778655198326543 := luc 5 [F p2 1,F p3 1,F p17 1,F p439 1,F p997 1,F p1831808687 1] (by decide +kernel)
private theorem p82507743501537967 : P 82507743501537967 := luc 5 [F p2 1,F p3 1,F p23 1,F p61 1,F p937 1,F p102101 1,F p102451 1] (by decide +kernel)
private theorem p82612069174736911 : P 82612069174736911 := luc 15 [F p2 1,F p3 2,F p5 1,F p1489 1,F p21481 1,F p28698011 1] (by decide +kernel)
private theorem p83219165819836873 : P 83219165819836873 := luc 10 [F p2 3,F p3 1,F p7 1,F p19 1,F p167 1,F p1619 1,F p96426667 1] (by decide +kernel)
private theorem p83403725902989523 : P 83403725902989523 := luc 5 [F p2 1,F p3 1,F p17 1,F p67 1,F p84713 1,F p144065641 1] (by decide +kernel)
private theorem p87686546870640667 : P 87686546870640667 := luc 3 [F p2 1,F p3 1,F p13 1,F p1553 1,F p4903 1,F p147640333 1] (by decide +kernel)
private theorem p96232044353215483 : P 96232044353215483 := luc 2 [F p2 1,F p3 2,F p1723 1,F p89767 1,F p34565689 1] (by decide +kernel)
private theorem p101321540584674229 : P 101321540584674229 := luc 2 [F p2 2,F p3 2,F p7 2,F p13 1,F p29 1,F p719 1,F p1699 1,F p124721 1] (by decide +kernel)
private theorem p102929858254167619 : P 102929858254167619 := luc 2 [F p2 1,F p3 1,F p10007 1,F p16007 1,F p107096747 1] (by decide +kernel)
private theorem p104993900674197991 : P 104993900674197991 := luc 3 [F p2 1,F p3 1,F p5 1,F p7 1,F p13 2,F p19 1,F p151 1,F p353 1,F p1613 1,F p1811 1] (by decide +kernel)
private theorem p106155750096364469 : P 106155750096364469 := luc 2 [F p2 2,F p131 1,F p547 1,F p5743 1,F p64489067 1] (by decide +kernel)
private theorem p112103519878715129 : P 112103519878715129 := luc 3 [F p2 3,F p149 1,F p383 1,F p733 1,F p334996481 1] (by decide +kernel)
private theorem p114209328997174109 : P 114209328997174109 := luc 2 [F p2 2,F p71 1,F p479 1,F p24793 1,F p33862471 1] (by decide +kernel)
private theorem p114428945136732563 : P 114428945136732563 := luc 5 [F p2 1,F p7 1,F p113 1,F p17959 1,F p18839 1,F p213791 1] (by decide +kernel)
private theorem p119709701245479497 : P 119709701245479497 := luc 3 [F p2 3,F p73 1,F p6563 1,F p52747 1,F p592129 1] (by decide +kernel)
private theorem p120185709969127129 : P 120185709969127129 := luc 7 [F p2 3,F p3 1,F p41 2,F p25771 1,F p115595947 1] (by decide +kernel)
private theorem p120678026642556083 : P 120678026642556083 := luc 5 [F p2 1,F p7 1,F p6277 1,F p55373 1,F p24799903 1] (by decide +kernel)
private theorem p138774887386714151 : P 138774887386714151 := luc 23 [F p2 1,F p5 2,F p11 1,F p13 1,F p572791 1,F p33885091 1] (by decide +kernel)
private theorem p142594089636029813 : P 142594089636029813 := luc 2 [F p2 2,F p11 1,F p73 1,F p44394174855551 1] (by decide +kernel)
private theorem p173768999074787411 : P 173768999074787411 := luc 2 [F p2 1,F p5 1,F p7 2,F p601 1,F p69341 1,F p8509649 1] (by decide +kernel)
private theorem p247450036477456829 : P 247450036477456829 := luc 2 [F p2 2,F p61862509119364207 1] (by decide +kernel)
private theorem p250350233318652287 : P 250350233318652287 := luc 5 [F p2 1,F p23 1,F p41 1,F p163 1,F p1627 1,F p500531201 1] (by decide +kernel)
private theorem p289746220888297681 : P 289746220888297681 := luc 11 [F p2 4,F p3 1,F p5 1,F p13 1,F p31 1,F p2903 1,F p1031940023 1] (by decide +kernel)
private theorem p327114620793306173 : P 327114620793306173 := luc 2 [F p2 2,F p81778655198326543 1] (by decide +kernel)
private theorem p352440454163974019 : P 352440454163974019 := luc 2 [F p2 1,F p43 1,F p131 1,F p52673 1,F p593920001 1] (by decide +kernel)
private theorem p361040967902871811 : P 361040967902871811 := luc 2 [F p2 1,F p3 2,F p5 1,F p29 1,F p31 1,F p67 1,F p997 1,F p6047 1,F p11047 1] (by decide +kernel)
private theorem p370152012946108103 : P 370152012946108103 := luc 5 [F p2 1,F p29 2,F p293 1,F p71633 1,F p10485119 1] (by decide +kernel)
private theorem p373146152862801917 : P 373146152862801917 := luc 2 [F p2 2,F p13 1,F p19 1,F p997 1,F p153107 1,F p2474183 1] (by decide +kernel)
private theorem p612707498664776897 : P 612707498664776897 := luc 3 [F p2 6,F p17 1,F p23 1,F p31 1,F p61 1,F p113 1,F p8713 1,F p13151 1] (by decide +kernel)
private theorem p789239877145189453 : P 789239877145189453 := luc 2 [F p2 2,F p3 2,F p2621 1,F p8364490622167 1] (by decide +kernel)
private theorem p1049161316732252083 : P 1049161316732252083 := luc 2 [F p2 1,F p3 5,F p271 1,F p130349 1,F p61112353 1] (by decide +kernel)
private theorem p1316031328741571621 : P 1316031328741571621 := luc 3 [F p2 2,F p5 1,F p65801566437078581 1] (by decide +kernel)
private theorem p1469261893771970849 : P 1469261893771970849 := luc 3 [F p2 5,F p11 1,F p7474483 1,F p558438553 1] (by decide +kernel)
private theorem p1542585342540497107 : P 1542585342540497107 := luc 2 [F p2 1,F p3 1,F p3121 1,F p41399 1,F p1989822469 1] (by decide +kernel)
private theorem p2753583792317024873 : P 2753583792317024873 := luc 3 [F p2 3,F p35051 1,F p9819918805159 1] (by decide +kernel)
private theorem p3747972175890519407 : P 3747972175890519407 := luc 5 [F p2 1,F p19 1,F p179 1,F p1597 1,F p2341 1,F p3863 1,F p38153 1] (by decide +kernel)
private theorem p5143749973237771699 : P 5143749973237771699 := luc 3 [F p2 1,F p3 1,F p11 1,F p639719 1,F p121827873887 1] (by decide +kernel)
private theorem p6762082459427420089 : P 6762082459427420089 := luc 7 [F p2 3,F p3 1,F p17 1,F p107 1,F p6053 1,F p25589738491 1] (by decide +kernel)
private theorem p9859045756917865271 : P 9859045756917865271 := luc 14 [F p2 1,F p5 1,F p7 1,F p71 1,F p73 1,F p907 1,F p1399 1,F p21415619 1] (by decide +kernel)
private theorem p20574999892951086797 : P 20574999892951086797 := luc 2 [F p2 2,F p5143749973237771699 1] (by decide +kernel)
private theorem p20874105900587600629 : P 20874105900587600629 := luc 6 [F p2 2,F p3 1,F p11 1,F p1283 1,F p5045263 1,F p24430001 1] (by decide +kernel)
private theorem p22598363829012789371 : P 22598363829012789371 := luc 2 [F p2 1,F p5 1,F p7 1,F p31 1,F p2729 1,F p7673 1,F p497334433 1] (by decide +kernel)
private theorem p25179871601574049993 : P 25179871601574049993 := luc 5 [F p2 3,F p3 1,F p1049161316732252083 1] (by decide +kernel)
private theorem p42125013688558618703 : P 42125013688558618703 := luc 5 [F p2 1,F p29 1,F p110160403 1,F p6593052673 1] (by decide +kernel)
private theorem p55979394752338449131 : P 55979394752338449131 := luc 2 [F p2 1,F p5 1,F p3253241 1,F p1720726953593 1] (by decide +kernel)
private theorem p110792600557811950103 : P 110792600557811950103 := luc 5 [F p2 1,F p13 1,F p17 1,F p37 1,F p61 1,F p111059810461783 1] (by decide +kernel)
private theorem p161475359562772266589 : P 161475359562772266589 := luc 2 [F p2 2,F p3 1,F p43 1,F p61 1,F p5130110546536163 1] (by decide +kernel)
private theorem p365950889340149876431 : P 365950889340149876431 := luc 6 [F p2 1,F p3 1,F p5 1,F p19 1,F p23 1,F p21347 1,F p917689 1,F p1424911 1] (by decide +kernel)
private theorem p582761260601051095427 : P 582761260601051095427 := luc 2 [F p2 1,F p23 1,F p307 1,F p4663 1,F p8849710246891 1] (by decide +kernel)
private theorem p595397275687696273879 : P 595397275687696273879 := luc 6 [F p2 1,F p3 1,F p59 1,F p45869 1,F p4128233 1,F p8882191 1] (by decide +kernel)
private theorem p1310232410856882113483 : P 1310232410856882113483 := luc 2 [F p2 1,F p7 1,F p17 1,F p19 1,F p289746220888297681 1] (by decide +kernel)
private theorem p1500007727323274206031 : P 1500007727323274206031 := luc 7 [F p2 1,F p5 1,F p7 2,F p79 1,F p229 1,F p169213435401217 1] (by decide +kernel)
private theorem p1884215401191414435457 : P 1884215401191414435457 := luc 5 [F p2 7,F p3 3,F p13 1,F p37 1,F p811 1,F p1397625722261 1] (by decide +kernel)
private theorem p4097926686990155936971 : P 4097926686990155936971 := luc 13 [F p2 1,F p3 1,F p5 1,F p71 1,F p181 1,F p1065017 1,F p9980434897 1] (by decide +kernel)
private theorem p4232282829824487461873 : P 4232282829824487461873 := luc 3 [F p2 4,F p31 2,F p1094101 1,F p251578716547 1] (by decide +kernel)
private theorem p12727221049676478766871 : P 12727221049676478766871 := luc 7 [F p2 1,F p5 1,F p233 1,F p394415107 1,F p13849182077 1] (by decide +kernel)
private theorem p99078032195965698873119 : P 99078032195965698873119 := luc 11 [F p2 1,F p11 1,F p83 1,F p271 1,F p797 1,F p133201 1,F p1885999189 1] (by decide +kernel)
private theorem p132251605954629431850661 : P 132251605954629431850661 := luc 6 [F p2 2,F p3 1,F p5 1,F p31 1,F p307 1,F p42751 1,F p704797 1,F p7686689 1] (by decide +kernel)
private theorem p156820086112207781930987 : P 156820086112207781930987 := luc 2 [F p2 1,F p11 2,F p311 1,F p2729 1,F p12613 1,F p101723 1,F p595093 1] (by decide +kernel)
private theorem p197450218082444144327593 : P 197450218082444144327593 := luc 5 [F p2 3,F p3 1,F p2447 1,F p182121839 1,F p18460794151 1] (by decide +kernel)
private theorem p203131046434112059388759 : P 203131046434112059388759 := luc 7 [F p2 1,F p61 1,F p151 1,F p487 1,F p2243 1,F p3041771 1,F p3318599 1] (by decide +kernel)
private theorem p287276635322330329628003 : P 287276635322330329628003 := luc 2 [F p2 1,F p191 1,F p1396542607 1,F p538496335873 1] (by decide +kernel)
private theorem p328921214992911142382489 : P 328921214992911142382489 := luc 3 [F p2 3,F p3251 1,F p21797953 1,F p580188635137 1] (by decide +kernel)
private theorem p382697461788778628560559 : P 382697461788778628560559 := luc 17 [F p2 1,F p7 1,F p506327 1,F p604801 1,F p89265565111 1] (by decide +kernel)
private theorem p385300567845047875887533 : P 385300567845047875887533 := luc 2 [F p2 2,F p235111 1,F p656221 1,F p624333422593 1] (by decide +kernel)
private theorem p507318960380415093065149 : P 507318960380415093065149 := luc 2 [F p2 2,F p3 1,F p7 1,F p19 1,F p37 1,F p1593982721 1,F p5389678669 1] (by decide +kernel)
private theorem p780826061589576150508973 : P 780826061589576150508973 := luc 2 [F p2 2,F p23 1,F p41 1,F p79 1,F p67670429 1,F p38721894311 1] (by decide +kernel)
private theorem p786811005678699157902797 : P 786811005678699157902797 := luc 2 [F p2 2,F p31 1,F p211 1,F p33819391 1,F p889202147329 1] (by decide +kernel)

private inductive PrimeIndex
  | leaf (a : {p : ℕ // p.Prime})
  | branch (cut : ℕ) (left right : PrimeIndex)
private def PrimeIndex.test : PrimeIndex → ℕ → Bool
  | .leaf x, q => x.val == q
  | .branch c l r, q => if q<c then l.test q else r.test q
private theorem PrimeIndex.sound (t : PrimeIndex) (q : ℕ) (h : t.test q = true) : q.Prime := by
  induction t with
  | leaf x =>
    have same : x.val=q := beq_iff_eq.mp h
    exact same ▸ x.property
  | branch c l r ih jh =>
    by_cases lt : q<c
    · exact ih (by simpa [test,lt] using h)
    · exact jh (by simpa [test,lt] using h)
private def grp0 : PrimeIndex := (.branch 103 (.branch 47 (.branch 23 (.branch 13 (.branch 7 (.leaf ⟨5,p5⟩) (.branch 11 (.leaf ⟨7,p7⟩) (.leaf ⟨11,p11⟩))) (.branch 17 (.leaf ⟨13,p13⟩) (.branch 19 (.leaf ⟨17,p17⟩) (.leaf ⟨19,p19⟩)))) (.branch 37 (.branch 29 (.leaf ⟨23,p23⟩) (.branch 31 (.leaf ⟨29,p29⟩) (.leaf ⟨31,p31⟩))) (.branch 41 (.leaf ⟨37,p37⟩) (.branch 43 (.leaf ⟨41,p41⟩) (.leaf ⟨43,p43⟩))))) (.branch 73 (.branch 61 (.branch 53 (.leaf ⟨47,p47⟩) (.branch 59 (.leaf ⟨53,p53⟩) (.leaf ⟨59,p59⟩))) (.branch 67 (.leaf ⟨61,p61⟩) (.branch 71 (.leaf ⟨67,p67⟩) (.leaf ⟨71,p71⟩)))) (.branch 89 (.branch 79 (.leaf ⟨73,p73⟩) (.branch 83 (.leaf ⟨79,p79⟩) (.leaf ⟨83,p83⟩))) (.branch 97 (.leaf ⟨89,p89⟩) (.branch 101 (.leaf ⟨97,p97⟩) (.leaf ⟨101,p101⟩)))))) (.branch 167 (.branch 137 (.branch 113 (.branch 107 (.leaf ⟨103,p103⟩) (.branch 109 (.leaf ⟨107,p107⟩) (.leaf ⟨109,p109⟩))) (.branch 127 (.leaf ⟨113,p113⟩) (.branch 131 (.leaf ⟨127,p127⟩) (.leaf ⟨131,p131⟩)))) (.branch 151 (.branch 139 (.leaf ⟨137,p137⟩) (.branch 149 (.leaf ⟨139,p139⟩) (.leaf ⟨149,p149⟩))) (.branch 157 (.leaf ⟨151,p151⟩) (.branch 163 (.leaf ⟨157,p157⟩) (.leaf ⟨163,p163⟩))))) (.branch 197 (.branch 181 (.branch 173 (.leaf ⟨167,p167⟩) (.branch 179 (.leaf ⟨173,p173⟩) (.leaf ⟨179,p179⟩))) (.branch 191 (.leaf ⟨181,p181⟩) (.branch 193 (.leaf ⟨191,p191⟩) (.leaf ⟨193,p193⟩)))) (.branch 223 (.branch 199 (.leaf ⟨197,p197⟩) (.branch 211 (.leaf ⟨199,p199⟩) (.leaf ⟨211,p211⟩))) (.branch 227 (.leaf ⟨223,p223⟩) (.branch 229 (.leaf ⟨227,p227⟩) (.leaf ⟨229,p229⟩)))))))
private def grp1 : PrimeIndex := (.branch 401 (.branch 313 (.branch 277 (.branch 257 (.branch 241 (.leaf ⟨239,p239⟩) (.branch 251 (.leaf ⟨241,p241⟩) (.leaf ⟨251,p251⟩))) (.branch 269 (.leaf ⟨257,p257⟩) (.branch 271 (.leaf ⟨269,p269⟩) (.leaf ⟨271,p271⟩)))) (.branch 293 (.branch 281 (.leaf ⟨277,p277⟩) (.branch 283 (.leaf ⟨281,p281⟩) (.leaf ⟨283,p283⟩))) (.branch 307 (.leaf ⟨293,p293⟩) (.branch 311 (.leaf ⟨307,p307⟩) (.leaf ⟨311,p311⟩))))) (.branch 353 (.branch 337 (.branch 317 (.leaf ⟨313,p313⟩) (.branch 331 (.leaf ⟨317,p317⟩) (.leaf ⟨331,p331⟩))) (.branch 347 (.leaf ⟨337,p337⟩) (.branch 349 (.leaf ⟨347,p347⟩) (.leaf ⟨349,p349⟩)))) (.branch 379 (.branch 359 (.leaf ⟨353,p353⟩) (.branch 367 (.leaf ⟨359,p359⟩) (.leaf ⟨367,p367⟩))) (.branch 389 (.leaf ⟨379,p379⟩) (.branch 397 (.leaf ⟨389,p389⟩) (.leaf ⟨397,p397⟩)))))) (.branch 509 (.branch 443 (.branch 421 (.branch 409 (.leaf ⟨401,p401⟩) (.branch 419 (.leaf ⟨409,p409⟩) (.leaf ⟨419,p419⟩))) (.branch 431 (.leaf ⟨421,p421⟩) (.branch 433 (.leaf ⟨431,p431⟩) (.leaf ⟨433,p433⟩)))) (.branch 467 (.branch 449 (.leaf ⟨443,p443⟩) (.branch 457 (.leaf ⟨449,p449⟩) (.leaf ⟨457,p457⟩))) (.branch 491 (.leaf ⟨467,p467⟩) (.branch 503 (.leaf ⟨491,p491⟩) (.leaf ⟨503,p503⟩))))) (.branch 571 (.branch 541 (.branch 521 (.leaf ⟨509,p509⟩) (.branch 523 (.leaf ⟨521,p521⟩) (.leaf ⟨523,p523⟩))) (.branch 547 (.leaf ⟨541,p541⟩) (.branch 569 (.leaf ⟨547,p547⟩) (.leaf ⟨569,p569⟩)))) (.branch 607 (.branch 599 (.leaf ⟨571,p571⟩) (.branch 601 (.leaf ⟨599,p599⟩) (.leaf ⟨601,p601⟩))) (.branch 613 (.leaf ⟨607,p607⟩) (.branch 619 (.leaf ⟨613,p613⟩) (.leaf ⟨619,p619⟩)))))))
private def grp2 : PrimeIndex := (.branch 877 (.branch 757 (.branch 691 (.branch 661 (.branch 641 (.leaf ⟨631,p631⟩) (.branch 643 (.leaf ⟨641,p641⟩) (.leaf ⟨643,p643⟩))) (.branch 673 (.leaf ⟨661,p661⟩) (.branch 677 (.leaf ⟨673,p673⟩) (.leaf ⟨677,p677⟩)))) (.branch 727 (.branch 701 (.leaf ⟨691,p691⟩) (.branch 709 (.leaf ⟨701,p701⟩) (.leaf ⟨709,p709⟩))) (.branch 733 (.leaf ⟨727,p727⟩) (.branch 739 (.leaf ⟨733,p733⟩) (.leaf ⟨739,p739⟩))))) (.branch 829 (.branch 773 (.branch 761 (.leaf ⟨757,p757⟩) (.branch 769 (.leaf ⟨761,p761⟩) (.leaf ⟨769,p769⟩))) (.branch 797 (.leaf ⟨773,p773⟩) (.branch 823 (.leaf ⟨797,p797⟩) (.leaf ⟨823,p823⟩)))) (.branch 857 (.branch 839 (.leaf ⟨829,p829⟩) (.branch 853 (.leaf ⟨839,p839⟩) (.leaf ⟨853,p853⟩))) (.branch 859 (.leaf ⟨857,p857⟩) (.branch 863 (.leaf ⟨859,p859⟩) (.leaf ⟨863,p863⟩)))))) (.branch 1021 (.branch 947 (.branch 919 (.branch 881 (.leaf ⟨877,p877⟩) (.branch 883 (.leaf ⟨881,p881⟩) (.leaf ⟨883,p883⟩))) (.branch 937 (.leaf ⟨919,p919⟩) (.branch 941 (.leaf ⟨937,p937⟩) (.leaf ⟨941,p941⟩)))) (.branch 977 (.branch 953 (.leaf ⟨947,p947⟩) (.branch 967 (.leaf ⟨953,p953⟩) (.leaf ⟨967,p967⟩))) (.branch 1013 (.leaf ⟨977,p977⟩) (.branch 1019 (.leaf ⟨1013,p1013⟩) (.leaf ⟨1019,p1019⟩))))) (.branch 1097 (.branch 1049 (.branch 1031 (.leaf ⟨1021,p1021⟩) (.branch 1039 (.leaf ⟨1031,p1031⟩) (.leaf ⟨1039,p1039⟩))) (.branch 1051 (.leaf ⟨1049,p1049⟩) (.branch 1069 (.leaf ⟨1051,p1051⟩) (.leaf ⟨1069,p1069⟩)))) (.branch 1213 (.branch 1103 (.leaf ⟨1097,p1097⟩) (.branch 1187 (.leaf ⟨1103,p1103⟩) (.leaf ⟨1187,p1187⟩))) (.branch 1223 (.leaf ⟨1213,p1213⟩) (.branch 1229 (.leaf ⟨1223,p1223⟩) (.leaf ⟨1229,p1229⟩)))))))
private def grp3 : PrimeIndex := (.branch 1637 (.branch 1459 (.branch 1381 (.branch 1301 (.branch 1237 (.leaf ⟨1231,p1231⟩) (.branch 1277 (.leaf ⟨1237,p1237⟩) (.leaf ⟨1277,p1277⟩))) (.branch 1307 (.leaf ⟨1301,p1301⟩) (.branch 1319 (.leaf ⟨1307,p1307⟩) (.leaf ⟨1319,p1319⟩)))) (.branch 1429 (.branch 1399 (.leaf ⟨1381,p1381⟩) (.branch 1423 (.leaf ⟨1399,p1399⟩) (.leaf ⟨1423,p1423⟩))) (.branch 1439 (.leaf ⟨1429,p1429⟩) (.branch 1447 (.leaf ⟨1439,p1439⟩) (.leaf ⟨1447,p1447⟩))))) (.branch 1553 (.branch 1489 (.branch 1481 (.leaf ⟨1459,p1459⟩) (.branch 1483 (.leaf ⟨1481,p1481⟩) (.leaf ⟨1483,p1483⟩))) (.branch 1493 (.leaf ⟨1489,p1489⟩) (.branch 1549 (.leaf ⟨1493,p1493⟩) (.leaf ⟨1549,p1549⟩)))) (.branch 1607 (.branch 1583 (.leaf ⟨1553,p1553⟩) (.branch 1601 (.leaf ⟨1583,p1583⟩) (.leaf ⟨1601,p1601⟩))) (.branch 1609 (.leaf ⟨1607,p1607⟩) (.branch 1621 (.leaf ⟨1609,p1609⟩) (.leaf ⟨1621,p1621⟩)))))) (.branch 1879 (.branch 1733 (.branch 1669 (.branch 1663 (.leaf ⟨1637,p1637⟩) (.branch 1667 (.leaf ⟨1663,p1663⟩) (.leaf ⟨1667,p1667⟩))) (.branch 1721 (.leaf ⟨1669,p1669⟩) (.branch 1723 (.leaf ⟨1721,p1721⟩) (.leaf ⟨1723,p1723⟩)))) (.branch 1789 (.branch 1741 (.leaf ⟨1733,p1733⟩) (.branch 1759 (.leaf ⟨1741,p1741⟩) (.leaf ⟨1759,p1759⟩))) (.branch 1811 (.leaf ⟨1789,p1789⟩) (.branch 1861 (.leaf ⟨1811,p1811⟩) (.leaf ⟨1861,p1861⟩))))) (.branch 2017 (.branch 1973 (.branch 1907 (.leaf ⟨1879,p1879⟩) (.branch 1913 (.leaf ⟨1907,p1907⟩) (.leaf ⟨1913,p1913⟩))) (.branch 1979 (.leaf ⟨1973,p1973⟩) (.branch 2003 (.leaf ⟨1979,p1979⟩) (.leaf ⟨2003,p2003⟩)))) (.branch 2083 (.branch 2039 (.leaf ⟨2017,p2017⟩) (.branch 2053 (.leaf ⟨2039,p2039⟩) (.leaf ⟨2053,p2053⟩))) (.branch 2113 (.leaf ⟨2083,p2083⟩) (.branch 2131 (.leaf ⟨2113,p2113⟩) (.leaf ⟨2131,p2131⟩)))))))
private def grp4 : PrimeIndex := (.branch 2693 (.branch 2441 (.branch 2251 (.branch 2203 (.branch 2161 (.leaf ⟨2153,p2153⟩) (.branch 2179 (.leaf ⟨2161,p2161⟩) (.leaf ⟨2179,p2179⟩))) (.branch 2207 (.leaf ⟨2203,p2203⟩) (.branch 2221 (.leaf ⟨2207,p2207⟩) (.leaf ⟨2221,p2221⟩)))) (.branch 2357 (.branch 2273 (.leaf ⟨2251,p2251⟩) (.branch 2297 (.leaf ⟨2273,p2273⟩) (.leaf ⟨2297,p2297⟩))) (.branch 2393 (.leaf ⟨2357,p2357⟩) (.branch 2423 (.leaf ⟨2393,p2393⟩) (.leaf ⟨2423,p2423⟩))))) (.branch 2591 (.branch 2539 (.branch 2447 (.leaf ⟨2441,p2441⟩) (.branch 2521 (.leaf ⟨2447,p2447⟩) (.leaf ⟨2521,p2521⟩))) (.branch 2549 (.leaf ⟨2539,p2539⟩) (.branch 2557 (.leaf ⟨2549,p2549⟩) (.leaf ⟨2557,p2557⟩)))) (.branch 2647 (.branch 2593 (.leaf ⟨2591,p2591⟩) (.branch 2609 (.leaf ⟨2593,p2593⟩) (.leaf ⟨2609,p2609⟩))) (.branch 2677 (.leaf ⟨2647,p2647⟩) (.branch 2689 (.leaf ⟨2677,p2677⟩) (.leaf ⟨2689,p2689⟩)))))) (.branch 3049 (.branch 2801 (.branch 2731 (.branch 2711 (.leaf ⟨2693,p2693⟩) (.branch 2719 (.leaf ⟨2711,p2711⟩) (.leaf ⟨2719,p2719⟩))) (.branch 2753 (.leaf ⟨2731,p2731⟩) (.branch 2777 (.leaf ⟨2753,p2753⟩) (.leaf ⟨2777,p2777⟩)))) (.branch 2917 (.branch 2879 (.leaf ⟨2801,p2801⟩) (.branch 2909 (.leaf ⟨2879,p2879⟩) (.leaf ⟨2909,p2909⟩))) (.branch 2971 (.leaf ⟨2917,p2917⟩) (.branch 3001 (.leaf ⟨2971,p2971⟩) (.leaf ⟨3001,p3001⟩))))) (.branch 3209 (.branch 3137 (.branch 3061 (.leaf ⟨3049,p3049⟩) (.branch 3109 (.leaf ⟨3061,p3061⟩) (.leaf ⟨3109,p3109⟩))) (.branch 3169 (.leaf ⟨3137,p3137⟩) (.branch 3203 (.leaf ⟨3169,p3169⟩) (.leaf ⟨3203,p3203⟩)))) (.branch 3257 (.branch 3251 (.leaf ⟨3209,p3209⟩) (.branch 3253 (.leaf ⟨3251,p3251⟩) (.leaf ⟨3253,p3253⟩))) (.branch 3271 (.leaf ⟨3257,p3257⟩) (.branch 3299 (.leaf ⟨3271,p3271⟩) (.leaf ⟨3299,p3299⟩)))))))
private def grp5 : PrimeIndex := (.branch 4481 (.branch 3797 (.branch 3581 (.branch 3449 (.branch 3329 (.leaf ⟨3313,p3313⟩) (.branch 3343 (.leaf ⟨3329,p3329⟩) (.leaf ⟨3343,p3343⟩))) (.branch 3461 (.leaf ⟨3449,p3449⟩) (.branch 3469 (.leaf ⟨3461,p3461⟩) (.leaf ⟨3469,p3469⟩)))) (.branch 3637 (.branch 3583 (.leaf ⟨3581,p3581⟩) (.branch 3631 (.leaf ⟨3583,p3583⟩) (.leaf ⟨3631,p3631⟩))) (.branch 3677 (.leaf ⟨3637,p3637⟩) (.branch 3761 (.leaf ⟨3677,p3677⟩) (.leaf ⟨3761,p3761⟩))))) (.branch 4157 (.branch 3947 (.branch 3821 (.leaf ⟨3797,p3797⟩) (.branch 3877 (.leaf ⟨3821,p3821⟩) (.leaf ⟨3877,p3877⟩))) (.branch 4093 (.leaf ⟨3947,p3947⟩) (.branch 4133 (.leaf ⟨4093,p4093⟩) (.leaf ⟨4133,p4133⟩)))) (.branch 4297 (.branch 4201 (.leaf ⟨4157,p4157⟩) (.branch 4219 (.leaf ⟨4201,p4201⟩) (.leaf ⟨4219,p4219⟩))) (.branch 4441 (.leaf ⟨4297,p4297⟩) (.branch 4451 (.leaf ⟨4441,p4441⟩) (.leaf ⟨4451,p4451⟩)))))) (.branch 4817 (.branch 4637 (.branch 4591 (.branch 4493 (.leaf ⟨4481,p4481⟩) (.branch 4547 (.leaf ⟨4493,p4493⟩) (.leaf ⟨4547,p4547⟩))) (.branch 4597 (.leaf ⟨4591,p4591⟩) (.branch 4603 (.leaf ⟨4597,p4597⟩) (.leaf ⟨4603,p4603⟩)))) (.branch 4733 (.branch 4649 (.leaf ⟨4637,p4637⟩) (.branch 4723 (.leaf ⟨4649,p4649⟩) (.leaf ⟨4723,p4723⟩))) (.branch 4793 (.leaf ⟨4733,p4733⟩) (.branch 4801 (.leaf ⟨4793,p4793⟩) (.leaf ⟨4801,p4801⟩))))) (.branch 5023 (.branch 4969 (.branch 4931 (.leaf ⟨4817,p4817⟩) (.branch 4943 (.leaf ⟨4931,p4931⟩) (.leaf ⟨4943,p4943⟩))) (.branch 5011 (.leaf ⟨4969,p4969⟩) (.branch 5021 (.leaf ⟨5011,p5011⟩) (.leaf ⟨5021,p5021⟩)))) (.branch 5107 (.branch 5081 (.leaf ⟨5023,p5023⟩) (.branch 5087 (.leaf ⟨5081,p5081⟩) (.leaf ⟨5087,p5087⟩))) (.branch 5167 (.leaf ⟨5107,p5107⟩) (.branch 5197 (.leaf ⟨5167,p5167⟩) (.leaf ⟨5197,p5197⟩)))))))
private def grp6 : PrimeIndex := (.branch 7559 (.branch 6091 (.branch 5827 (.branch 5563 (.branch 5351 (.leaf ⟨5237,p5237⟩) (.branch 5449 (.leaf ⟨5351,p5351⟩) (.leaf ⟨5449,p5449⟩))) (.branch 5657 (.leaf ⟨5563,p5563⟩) (.branch 5821 (.leaf ⟨5657,p5657⟩) (.leaf ⟨5821,p5821⟩)))) (.branch 5927 (.branch 5869 (.leaf ⟨5827,p5827⟩) (.branch 5881 (.leaf ⟨5869,p5869⟩) (.leaf ⟨5881,p5881⟩))) (.branch 6007 (.leaf ⟨5927,p5927⟩) (.branch 6089 (.leaf ⟨6007,p6007⟩) (.leaf ⟨6089,p6089⟩))))) (.branch 6779 (.branch 6397 (.branch 6269 (.leaf ⟨6091,p6091⟩) (.branch 6373 (.leaf ⟨6269,p6269⟩) (.leaf ⟨6373,p6373⟩))) (.branch 6521 (.leaf ⟨6397,p6397⟩) (.branch 6619 (.leaf ⟨6521,p6521⟩) (.leaf ⟨6619,p6619⟩)))) (.branch 7127 (.branch 6911 (.leaf ⟨6779,p6779⟩) (.branch 6983 (.leaf ⟨6911,p6911⟩) (.leaf ⟨6983,p6983⟩))) (.branch 7349 (.leaf ⟨7127,p7127⟩) (.branch 7457 (.leaf ⟨7349,p7349⟩) (.leaf ⟨7457,p7457⟩)))))) (.branch 8737 (.branch 7937 (.branch 7879 (.branch 7589 (.leaf ⟨7559,p7559⟩) (.branch 7621 (.leaf ⟨7589,p7589⟩) (.leaf ⟨7621,p7621⟩))) (.branch 7919 (.leaf ⟨7879,p7879⟩) (.branch 7933 (.leaf ⟨7919,p7919⟩) (.leaf ⟨7933,p7933⟩)))) (.branch 8443 (.branch 8093 (.leaf ⟨7937,p7937⟩) (.branch 8147 (.leaf ⟨8093,p8093⟩) (.leaf ⟨8147,p8147⟩))) (.branch 8501 (.leaf ⟨8443,p8443⟩) (.branch 8539 (.leaf ⟨8501,p8501⟩) (.leaf ⟨8539,p8539⟩))))) (.branch 9377 (.branch 9283 (.branch 8893 (.leaf ⟨8737,p8737⟩) (.branch 9241 (.leaf ⟨8893,p8893⟩) (.leaf ⟨9241,p9241⟩))) (.branch 9319 (.leaf ⟨9283,p9283⟩) (.branch 9323 (.leaf ⟨9319,p9319⟩) (.leaf ⟨9323,p9323⟩)))) (.branch 9433 (.branch 9413 (.leaf ⟨9377,p9377⟩) (.branch 9419 (.leaf ⟨9413,p9413⟩) (.leaf ⟨9419,p9419⟩))) (.branch 9743 (.leaf ⟨9433,p9433⟩) (.branch 9817 (.leaf ⟨9743,p9743⟩) (.leaf ⟨9817,p9817⟩)))))))
private def grp7 : PrimeIndex := (.branch 12517 (.branch 11113 (.branch 10271 (.branch 10181 (.branch 10069 (.leaf ⟨9857,p9857⟩) (.branch 10151 (.leaf ⟨10069,p10069⟩) (.leaf ⟨10151,p10151⟩))) (.branch 10243 (.leaf ⟨10181,p10181⟩) (.branch 10253 (.leaf ⟨10243,p10243⟩) (.leaf ⟨10253,p10253⟩)))) (.branch 10663 (.branch 10459 (.leaf ⟨10271,p10271⟩) (.branch 10487 (.leaf ⟨10459,p10459⟩) (.leaf ⟨10487,p10487⟩))) (.branch 10771 (.leaf ⟨10663,p10663⟩) (.branch 10949 (.leaf ⟨10771,p10771⟩) (.leaf ⟨10949,p10949⟩))))) (.branch 11981 (.branch 11273 (.branch 11159 (.leaf ⟨11113,p11113⟩) (.branch 11257 (.leaf ⟨11159,p11159⟩) (.leaf ⟨11257,p11257⟩))) (.branch 11489 (.leaf ⟨11273,p11273⟩) (.branch 11519 (.leaf ⟨11489,p11489⟩) (.leaf ⟨11519,p11519⟩)))) (.branch 12379 (.branch 12109 (.leaf ⟨11981,p11981⟩) (.branch 12289 (.leaf ⟨12109,p12109⟩) (.leaf ⟨12289,p12289⟩))) (.branch 12421 (.leaf ⟨12379,p12379⟩) (.branch 12433 (.leaf ⟨12421,p12421⟩) (.leaf ⟨12433,p12433⟩)))))) (.branch 15173 (.branch 13267 (.branch 12893 (.branch 12601 (.leaf ⟨12517,p12517⟩) (.branch 12809 (.leaf ⟨12601,p12601⟩) (.leaf ⟨12809,p12809⟩))) (.branch 12953 (.leaf ⟨12893,p12893⟩) (.branch 13109 (.leaf ⟨12953,p12953⟩) (.leaf ⟨13109,p13109⟩)))) (.branch 14387 (.branch 14143 (.leaf ⟨13267,p13267⟩) (.branch 14173 (.leaf ⟨14143,p14143⟩) (.leaf ⟨14173,p14173⟩))) (.branch 14897 (.leaf ⟨14387,p14387⟩) (.branch 15121 (.leaf ⟨14897,p14897⟩) (.leaf ⟨15121,p15121⟩))))) (.branch 15907 (.branch 15683 (.branch 15383 (.leaf ⟨15173,p15173⟩) (.branch 15583 (.leaf ⟨15383,p15383⟩) (.leaf ⟨15583,p15583⟩))) (.branch 15749 (.leaf ⟨15683,p15683⟩) (.branch 15877 (.leaf ⟨15749,p15749⟩) (.leaf ⟨15877,p15877⟩)))) (.branch 16301 (.branch 16091 (.leaf ⟨15907,p15907⟩) (.branch 16103 (.leaf ⟨16091,p16091⟩) (.leaf ⟨16103,p16103⟩))) (.branch 16699 (.leaf ⟨16301,p16301⟩) (.branch 16931 (.leaf ⟨16699,p16699⟩) (.leaf ⟨16931,p16931⟩)))))))
private def grp8 : PrimeIndex := (.branch 22369 (.branch 19141 (.branch 18233 (.branch 17417 (.branch 17107 (.leaf ⟨17021,p17021⟩) (.branch 17377 (.leaf ⟨17107,p17107⟩) (.leaf ⟨17377,p17377⟩))) (.branch 17977 (.leaf ⟨17417,p17417⟩) (.branch 18061 (.leaf ⟨17977,p17977⟩) (.leaf ⟨18061,p18061⟩)))) (.branch 18749 (.branch 18503 (.leaf ⟨18233,p18233⟩) (.branch 18541 (.leaf ⟨18503,p18503⟩) (.leaf ⟨18541,p18541⟩))) (.branch 18773 (.leaf ⟨18749,p18749⟩) (.branch 19069 (.leaf ⟨18773,p18773⟩) (.leaf ⟨19069,p19069⟩))))) (.branch 20521 (.branch 19661 (.branch 19157 (.leaf ⟨19141,p19141⟩) (.branch 19273 (.leaf ⟨19157,p19157⟩) (.leaf ⟨19273,p19273⟩))) (.branch 19813 (.leaf ⟨19661,p19661⟩) (.branch 19867 (.leaf ⟨19813,p19813⟩) (.leaf ⟨19867,p19867⟩)))) (.branch 21803 (.branch 21001 (.leaf ⟨20521,p20521⟩) (.branch 21143 (.leaf ⟨21001,p21001⟩) (.leaf ⟨21143,p21143⟩))) (.branch 21863 (.leaf ⟨21803,p21803⟩) (.branch 22123 (.leaf ⟨21863,p21863⟩) (.leaf ⟨22123,p22123⟩)))))) (.branch 25219 (.branch 23431 (.branch 23029 (.branch 22511 (.leaf ⟨22369,p22369⟩) (.branch 22637 (.leaf ⟨22511,p22511⟩) (.leaf ⟨22637,p22637⟩))) (.branch 23063 (.leaf ⟨23029,p23029⟩) (.branch 23203 (.leaf ⟨23063,p23063⟩) (.leaf ⟨23203,p23203⟩)))) (.branch 24061 (.branch 23603 (.leaf ⟨23431,p23431⟩) (.branch 23977 (.leaf ⟨23603,p23603⟩) (.leaf ⟨23977,p23977⟩))) (.branch 24329 (.leaf ⟨24061,p24061⟩) (.branch 24499 (.leaf ⟨24329,p24329⟩) (.leaf ⟨24499,p24499⟩))))) (.branch 28409 (.branch 26561 (.branch 25577 (.leaf ⟨25219,p25219⟩) (.branch 26357 (.leaf ⟨25577,p25577⟩) (.leaf ⟨26357,p26357⟩))) (.branch 28309 (.leaf ⟨26561,p26561⟩) (.branch 28349 (.leaf ⟨28309,p28309⟩) (.leaf ⟨28349,p28349⟩)))) (.branch 29833 (.branch 28591 (.leaf ⟨28409,p28409⟩) (.branch 29663 (.leaf ⟨28591,p28591⟩) (.leaf ⟨29663,p29663⟩))) (.branch 31121 (.leaf ⟨29833,p29833⟩) (.branch 31481 (.leaf ⟨31121,p31121⟩) (.leaf ⟨31481,p31481⟩)))))))
private def grp9 : PrimeIndex := (.branch 41387 (.branch 37039 (.branch 32971 (.branch 32189 (.branch 32051 (.leaf ⟨31547,p31547⟩) (.branch 32069 (.leaf ⟨32051,p32051⟩) (.leaf ⟨32069,p32069⟩))) (.branch 32297 (.leaf ⟨32189,p32189⟩) (.branch 32833 (.leaf ⟨32297,p32297⟩) (.leaf ⟨32833,p32833⟩)))) (.branch 34649 (.branch 33223 (.leaf ⟨32971,p32971⟩) (.branch 33461 (.leaf ⟨33223,p33223⟩) (.leaf ⟨33461,p33461⟩))) (.branch 34651 (.leaf ⟨34649,p34649⟩) (.branch 35437 (.leaf ⟨34651,p34651⟩) (.leaf ⟨35437,p35437⟩))))) (.branch 39659 (.branch 37717 (.branch 37483 (.leaf ⟨37039,p37039⟩) (.branch 37579 (.leaf ⟨37483,p37483⟩) (.leaf ⟨37579,p37579⟩))) (.branch 39133 (.leaf ⟨37717,p37717⟩) (.branch 39563 (.leaf ⟨39133,p39133⟩) (.leaf ⟨39563,p39563⟩)))) (.branch 40459 (.branch 40039 (.leaf ⟨39659,p39659⟩) (.branch 40351 (.leaf ⟨40039,p40039⟩) (.leaf ⟨40351,p40351⟩))) (.branch 40841 (.leaf ⟨40459,p40459⟩) (.branch 41113 (.leaf ⟨40841,p40841⟩) (.leaf ⟨41113,p41113⟩)))))) (.branch 50683 (.branch 44537 (.branch 42899 (.branch 41507 (.leaf ⟨41387,p41387⟩) (.branch 41801 (.leaf ⟨41507,p41507⟩) (.leaf ⟨41801,p41801⟩))) (.branch 43451 (.leaf ⟨42899,p42899⟩) (.branch 44053 (.leaf ⟨43451,p43451⟩) (.leaf ⟨44053,p44053⟩)))) (.branch 49927 (.branch 46679 (.leaf ⟨44537,p44537⟩) (.branch 49043 (.leaf ⟨46679,p46679⟩) (.leaf ⟨49043,p49043⟩))) (.branch 50119 (.leaf ⟨49927,p49927⟩) (.branch 50377 (.leaf ⟨50119,p50119⟩) (.leaf ⟨50377,p50377⟩))))) (.branch 55337 (.branch 53377 (.branch 50789 (.leaf ⟨50683,p50683⟩) (.branch 52541 (.leaf ⟨50789,p50789⟩) (.leaf ⟨52541,p52541⟩))) (.branch 53681 (.leaf ⟨53377,p53377⟩) (.branch 54499 (.leaf ⟨53681,p53681⟩) (.leaf ⟨54499,p54499⟩)))) (.branch 58393 (.branch 56891 (.leaf ⟨55337,p55337⟩) (.branch 57329 (.leaf ⟨56891,p56891⟩) (.leaf ⟨57329,p57329⟩))) (.branch 58403 (.leaf ⟨58393,p58393⟩) (.branch 60013 (.leaf ⟨58403,p58403⟩) (.leaf ⟨60013,p60013⟩)))))))
private def grp10 : PrimeIndex := (.branch 86461 (.branch 75407 (.branch 71171 (.branch 64301 (.branch 61463 (.leaf ⟨61297,p61297⟩) (.branch 63929 (.leaf ⟨61463,p61463⟩) (.leaf ⟨63929,p63929⟩))) (.branch 66809 (.leaf ⟨64301,p64301⟩) (.branch 68639 (.leaf ⟨66809,p66809⟩) (.leaf ⟨68639,p68639⟩)))) (.branch 73309 (.branch 71549 (.leaf ⟨71171,p71171⟩) (.branch 71789 (.leaf ⟨71549,p71549⟩) (.leaf ⟨71789,p71789⟩))) (.branch 73939 (.leaf ⟨73309,p73309⟩) (.branch 74611 (.leaf ⟨73939,p73939⟩) (.leaf ⟨74611,p74611⟩))))) (.branch 81233 (.branch 78893 (.branch 76541 (.leaf ⟨75407,p75407⟩) (.branch 78889 (.leaf ⟨76541,p76541⟩) (.leaf ⟨78889,p78889⟩))) (.branch 79657 (.leaf ⟨78893,p78893⟩) (.branch 80141 (.leaf ⟨79657,p79657⟩) (.leaf ⟨80141,p80141⟩)))) (.branch 84809 (.branch 81967 (.leaf ⟨81233,p81233⟩) (.branch 83903 (.leaf ⟨81967,p81967⟩) (.leaf ⟨83903,p83903⟩))) (.branch 84859 (.leaf ⟨84809,p84809⟩) (.branch 85627 (.leaf ⟨84859,p84859⟩) (.leaf ⟨85627,p85627⟩)))))) (.branch 99257 (.branch 89597 (.branch 87797 (.branch 86959 (.leaf ⟨86461,p86461⟩) (.branch 87517 (.leaf ⟨86959,p86959⟩) (.leaf ⟨87517,p87517⟩))) (.branch 88337 (.leaf ⟨87797,p87797⟩) (.branch 89381 (.leaf ⟨88337,p88337⟩) (.leaf ⟨89381,p89381⟩)))) (.branch 92489 (.branch 91453 (.leaf ⟨89597,p89597⟩) (.branch 91943 (.leaf ⟨91453,p91453⟩) (.leaf ⟨91943,p91943⟩))) (.branch 96211 (.leaf ⟨92489,p92489⟩) (.branch 97931 (.leaf ⟨96211,p96211⟩) (.leaf ⟨97931,p97931⟩))))) (.branch 109481 (.branch 104399 (.branch 102673 (.leaf ⟨99257,p99257⟩) (.branch 103357 (.leaf ⟨102673,p102673⟩) (.leaf ⟨103357,p103357⟩))) (.branch 108761 (.leaf ⟨104399,p104399⟩) (.branch 108887 (.leaf ⟨108761,p108761⟩) (.leaf ⟨108887,p108887⟩)))) (.branch 110711 (.branch 109919 (.leaf ⟨109481,p109481⟩) (.branch 110083 (.leaf ⟨109919,p109919⟩) (.leaf ⟨110083,p110083⟩))) (.branch 112603 (.leaf ⟨110711,p110711⟩) (.branch 115903 (.leaf ⟨112603,p112603⟩) (.leaf ⟨115903,p115903⟩)))))))
private def grp11 : PrimeIndex := (.branch 171329 (.branch 153841 (.branch 136361 (.branch 120167 (.branch 118471 (.leaf ⟨118253,p118253⟩) (.branch 118709 (.leaf ⟨118471,p118471⟩) (.leaf ⟨118709,p118709⟩))) (.branch 122209 (.leaf ⟨120167,p120167⟩) (.branch 123269 (.leaf ⟨122209,p122209⟩) (.leaf ⟨123269,p123269⟩)))) (.branch 146857 (.branch 139393 (.leaf ⟨136361,p136361⟩) (.branch 140639 (.leaf ⟨139393,p139393⟩) (.leaf ⟨140639,p140639⟩))) (.branch 147583 (.leaf ⟨146857,p146857⟩) (.branch 148079 (.leaf ⟨147583,p147583⟩) (.leaf ⟨148079,p148079⟩))))) (.branch 162577 (.branch 159113 (.branch 156241 (.leaf ⟨153841,p153841⟩) (.branch 157247 (.leaf ⟨156241,p156241⟩) (.leaf ⟨157247,p157247⟩))) (.branch 159521 (.leaf ⟨159113,p159113⟩) (.branch 160183 (.leaf ⟨159521,p159521⟩) (.leaf ⟨160183,p160183⟩)))) (.branch 165181 (.branch 162739 (.leaf ⟨162577,p162577⟩) (.branch 162751 (.leaf ⟨162739,p162739⟩) (.leaf ⟨162751,p162751⟩))) (.branch 166081 (.leaf ⟨165181,p165181⟩) (.branch 169409 (.leaf ⟨166081,p166081⟩) (.leaf ⟨169409,p169409⟩)))))) (.branch 206699 (.branch 197341 (.branch 192347 (.branch 182141 (.leaf ⟨171329,p171329⟩) (.branch 187631 (.leaf ⟨182141,p182141⟩) (.leaf ⟨187631,p187631⟩))) (.branch 194003 (.leaf ⟨192347,p192347⟩) (.branch 196003 (.leaf ⟨194003,p194003⟩) (.leaf ⟨196003,p196003⟩)))) (.branch 205097 (.branch 199337 (.leaf ⟨197341,p197341⟩) (.branch 202409 (.leaf ⟨199337,p199337⟩) (.leaf ⟨202409,p202409⟩))) (.branch 206249 (.leaf ⟨205097,p205097⟩) (.branch 206407 (.leaf ⟨206249,p206249⟩) (.leaf ⟨206407,p206407⟩))))) (.branch 229601 (.branch 219959 (.branch 210421 (.leaf ⟨206699,p206699⟩) (.branch 216481 (.leaf ⟨210421,p210421⟩) (.leaf ⟨216481,p216481⟩))) (.branch 220687 (.leaf ⟨219959,p219959⟩) (.branch 223589 (.leaf ⟨220687,p220687⟩) (.leaf ⟨223589,p223589⟩)))) (.branch 244939 (.branch 230773 (.leaf ⟨229601,p229601⟩) (.branch 231529 (.leaf ⟨230773,p230773⟩) (.leaf ⟨231529,p231529⟩))) (.branch 248887 (.leaf ⟨244939,p244939⟩) (.branch 253153 (.leaf ⟨248887,p248887⟩) (.leaf ⟨253153,p253153⟩)))))))
private def grp12 : PrimeIndex := (.branch 407843 (.branch 336317 (.branch 302903 (.branch 274187 (.branch 263647 (.leaf ⟨260671,p260671⟩) (.branch 273433 (.leaf ⟨263647,p263647⟩) (.leaf ⟨273433,p273433⟩))) (.branch 279941 (.leaf ⟨274187,p274187⟩) (.branch 284057 (.leaf ⟨279941,p279941⟩) (.leaf ⟨284057,p284057⟩)))) (.branch 321143 (.branch 303013 (.leaf ⟨302903,p302903⟩) (.branch 308587 (.leaf ⟨303013,p303013⟩) (.leaf ⟨308587,p308587⟩))) (.branch 330359 (.leaf ⟨321143,p321143⟩) (.branch 336223 (.leaf ⟨330359,p330359⟩) (.leaf ⟨336223,p336223⟩))))) (.branch 372719 (.branch 366713 (.branch 352267 (.leaf ⟨336317,p336317⟩) (.branch 355939 (.leaf ⟨352267,p352267⟩) (.leaf ⟨355939,p355939⟩))) (.branch 369013 (.leaf ⟨366713,p366713⟩) (.branch 372473 (.leaf ⟨369013,p369013⟩) (.leaf ⟨372473,p372473⟩)))) (.branch 393649 (.branch 377617 (.leaf ⟨372719,p372719⟩) (.branch 391889 (.leaf ⟨377617,p377617⟩) (.leaf ⟨391889,p391889⟩))) (.branch 396413 (.leaf ⟨393649,p393649⟩) (.branch 400033 (.leaf ⟨396413,p396413⟩) (.leaf ⟨400033,p400033⟩)))))) (.branch 522469 (.branch 480101 (.branch 459649 (.branch 421409 (.leaf ⟨407843,p407843⟩) (.branch 435257 (.leaf ⟨421409,p421409⟩) (.leaf ⟨435257,p435257⟩))) (.branch 467713 (.leaf ⟨459649,p459649⟩) (.branch 476029 (.leaf ⟨467713,p467713⟩) (.leaf ⟨476029,p476029⟩)))) (.branch 502171 (.branch 490559 (.leaf ⟨480101,p480101⟩) (.branch 500839 (.leaf ⟨490559,p490559⟩) (.leaf ⟨500839,p500839⟩))) (.branch 505313 (.leaf ⟨502171,p502171⟩) (.branch 510241 (.leaf ⟨505313,p505313⟩) (.leaf ⟨510241,p510241⟩))))) (.branch 593003 (.branch 552841 (.branch 525257 (.leaf ⟨522469,p522469⟩) (.branch 536273 (.leaf ⟨525257,p525257⟩) (.leaf ⟨536273,p536273⟩))) (.branch 563543 (.leaf ⟨552841,p552841⟩) (.branch 569447 (.leaf ⟨563543,p563543⟩) (.leaf ⟨569447,p569447⟩)))) (.branch 600307 (.branch 594857 (.leaf ⟨593003,p593003⟩) (.branch 597757 (.leaf ⟨594857,p594857⟩) (.leaf ⟨597757,p597757⟩))) (.branch 627617 (.leaf ⟨600307,p600307⟩) (.branch 639689 (.leaf ⟨627617,p627617⟩) (.leaf ⟨639689,p639689⟩)))))))
private def grp13 : PrimeIndex := (.branch 938983 (.branch 795589 (.branch 698239 (.branch 671903 (.branch 662567 (.leaf ⟨656347,p656347⟩) (.branch 664099 (.leaf ⟨662567,p662567⟩) (.leaf ⟨664099,p664099⟩))) (.branch 679463 (.leaf ⟨671903,p671903⟩) (.branch 680509 (.leaf ⟨679463,p679463⟩) (.leaf ⟨680509,p680509⟩)))) (.branch 758227 (.branch 713287 (.leaf ⟨698239,p698239⟩) (.branch 726601 (.leaf ⟨713287,p713287⟩) (.leaf ⟨726601,p726601⟩))) (.branch 759263 (.leaf ⟨758227,p758227⟩) (.branch 768059 (.leaf ⟨759263,p759263⟩) (.leaf ⟨768059,p768059⟩))))) (.branch 867641 (.branch 833783 (.branch 829319 (.leaf ⟨795589,p795589⟩) (.branch 833099 (.leaf ⟨829319,p829319⟩) (.leaf ⟨833099,p833099⟩))) (.branch 839221 (.leaf ⟨833783,p833783⟩) (.branch 846179 (.leaf ⟨839221,p839221⟩) (.leaf ⟨846179,p846179⟩)))) (.branch 916999 (.branch 875929 (.leaf ⟨867641,p867641⟩) (.branch 888989 (.leaf ⟨875929,p875929⟩) (.leaf ⟨888989,p888989⟩))) (.branch 918889 (.leaf ⟨916999,p916999⟩) (.branch 932557 (.leaf ⟨918889,p918889⟩) (.leaf ⟨932557,p932557⟩)))))) (.branch 1302803 (.branch 1136461 (.branch 1060963 (.branch 989909 (.leaf ⟨938983,p938983⟩) (.branch 1046389 (.leaf ⟨989909,p989909⟩) (.leaf ⟨1046389,p1046389⟩))) (.branch 1078001 (.leaf ⟨1060963,p1060963⟩) (.branch 1136203 (.leaf ⟨1078001,p1078001⟩) (.leaf ⟨1136203,p1136203⟩)))) (.branch 1244713 (.branch 1177801 (.leaf ⟨1136461,p1136461⟩) (.branch 1211719 (.leaf ⟨1177801,p1177801⟩) (.leaf ⟨1211719,p1211719⟩))) (.branch 1248881 (.leaf ⟨1244713,p1244713⟩) (.branch 1256389 (.leaf ⟨1248881,p1248881⟩) (.leaf ⟨1256389,p1256389⟩))))) (.branch 1529537 (.branch 1336271 (.branch 1323281 (.leaf ⟨1302803,p1302803⟩) (.branch 1329457 (.leaf ⟨1323281,p1323281⟩) (.leaf ⟨1329457,p1329457⟩))) (.branch 1398473 (.leaf ⟨1336271,p1336271⟩) (.branch 1463773 (.leaf ⟨1398473,p1398473⟩) (.leaf ⟨1463773,p1463773⟩)))) (.branch 1594331 (.branch 1530953 (.leaf ⟨1529537,p1529537⟩) (.branch 1577231 (.leaf ⟨1530953,p1530953⟩) (.leaf ⟨1577231,p1577231⟩))) (.branch 1608569 (.leaf ⟨1594331,p1594331⟩) (.branch 1610537 (.leaf ⟨1608569,p1608569⟩) (.leaf ⟨1610537,p1610537⟩)))))))
private def grp14 : PrimeIndex := (.branch 1970627 (.branch 1831979 (.branch 1764013 (.branch 1714477 (.branch 1669433 (.leaf ⟨1647083,p1647083⟩) (.branch 1693093 (.leaf ⟨1669433,p1669433⟩) (.leaf ⟨1693093,p1693093⟩))) (.branch 1723339 (.leaf ⟨1714477,p1714477⟩) (.branch 1759249 (.leaf ⟨1723339,p1723339⟩) (.leaf ⟨1759249,p1759249⟩)))) (.branch 1784929 (.branch 1765363 (.leaf ⟨1764013,p1764013⟩) (.branch 1775219 (.leaf ⟨1765363,p1765363⟩) (.leaf ⟨1775219,p1775219⟩))) (.branch 1797337 (.leaf ⟨1784929,p1784929⟩) (.branch 1824539 (.leaf ⟨1797337,p1797337⟩) (.leaf ⟨1824539,p1824539⟩))))) (.branch 1906237 (.branch 1883501 (.branch 1852699 (.leaf ⟨1831979,p1831979⟩) (.branch 1868701 (.leaf ⟨1852699,p1852699⟩) (.leaf ⟨1868701,p1868701⟩))) (.branch 1901519 (.leaf ⟨1883501,p1883501⟩) (.branch 1902293 (.leaf ⟨1901519,p1901519⟩) (.leaf ⟨1902293,p1902293⟩)))) (.branch 1929163 (.branch 1909307 (.leaf ⟨1906237,p1906237⟩) (.branch 1923751 (.leaf ⟨1909307,p1909307⟩) (.leaf ⟨1923751,p1923751⟩))) (.branch 1939409 (.leaf ⟨1929163,p1929163⟩) (.branch 1954709 (.leaf ⟨1939409,p1939409⟩) (.leaf ⟨1954709,p1954709⟩)))))) (.branch 2452759 (.branch 2237671 (.branch 2084107 (.branch 2007107 (.leaf ⟨1970627,p1970627⟩) (.branch 2060447 (.leaf ⟨2007107,p2007107⟩) (.leaf ⟨2060447,p2060447⟩))) (.branch 2090327 (.leaf ⟨2084107,p2084107⟩) (.branch 2184631 (.leaf ⟨2090327,p2090327⟩) (.leaf ⟨2184631,p2184631⟩)))) (.branch 2282537 (.branch 2265271 (.leaf ⟨2237671,p2237671⟩) (.branch 2271407 (.leaf ⟨2265271,p2265271⟩) (.leaf ⟨2271407,p2271407⟩))) (.branch 2423929 (.leaf ⟨2282537,p2282537⟩) (.branch 2436823 (.leaf ⟨2423929,p2423929⟩) (.leaf ⟨2436823,p2436823⟩))))) (.branch 2783549 (.branch 2508769 (.branch 2505379 (.leaf ⟨2452759,p2452759⟩) (.branch 2506759 (.leaf ⟨2505379,p2505379⟩) (.leaf ⟨2506759,p2506759⟩))) (.branch 2530543 (.leaf ⟨2508769,p2508769⟩) (.branch 2653067 (.leaf ⟨2530543,p2530543⟩) (.leaf ⟨2653067,p2653067⟩)))) (.branch 2895359 (.branch 2808571 (.leaf ⟨2783549,p2783549⟩) (.branch 2861659 (.leaf ⟨2808571,p2808571⟩) (.leaf ⟨2861659,p2861659⟩))) (.branch 2896121 (.leaf ⟨2895359,p2895359⟩) (.branch 2933713 (.leaf ⟨2896121,p2896121⟩) (.leaf ⟨2933713,p2933713⟩)))))))
private def grp15 : PrimeIndex := (.branch 4110797 (.branch 3528011 (.branch 3247087 (.branch 3019949 (.branch 2957753 (.leaf ⟨2942909,p2942909⟩) (.branch 3013957 (.leaf ⟨2957753,p2957753⟩) (.leaf ⟨3013957,p3013957⟩))) (.branch 3067403 (.leaf ⟨3019949,p3019949⟩) (.branch 3149563 (.leaf ⟨3067403,p3067403⟩) (.leaf ⟨3149563,p3149563⟩)))) (.branch 3291881 (.branch 3267787 (.leaf ⟨3247087,p3247087⟩) (.branch 3270643 (.leaf ⟨3267787,p3267787⟩) (.leaf ⟨3270643,p3270643⟩))) (.branch 3323597 (.leaf ⟨3291881,p3291881⟩) (.branch 3404657 (.leaf ⟨3323597,p3323597⟩) (.leaf ⟨3404657,p3404657⟩))))) (.branch 3914087 (.branch 3844583 (.branch 3577967 (.leaf ⟨3528011,p3528011⟩) (.branch 3836321 (.leaf ⟨3577967,p3577967⟩) (.leaf ⟨3836321,p3836321⟩))) (.branch 3865157 (.leaf ⟨3844583,p3844583⟩) (.branch 3870259 (.leaf ⟨3865157,p3865157⟩) (.leaf ⟨3870259,p3870259⟩)))) (.branch 3991223 (.branch 3933073 (.leaf ⟨3914087,p3914087⟩) (.branch 3975577 (.leaf ⟨3933073,p3933073⟩) (.leaf ⟨3975577,p3975577⟩))) (.branch 4025029 (.leaf ⟨3991223,p3991223⟩) (.branch 4062127 (.leaf ⟨4025029,p4025029⟩) (.leaf ⟨4062127,p4062127⟩)))))) (.branch 4761013 (.branch 4365013 (.branch 4206379 (.branch 4118861 (.leaf ⟨4110797,p4110797⟩) (.branch 4149373 (.leaf ⟨4118861,p4118861⟩) (.leaf ⟨4149373,p4149373⟩))) (.branch 4275793 (.leaf ⟨4206379,p4206379⟩) (.branch 4329379 (.leaf ⟨4275793,p4275793⟩) (.leaf ⟨4329379,p4329379⟩)))) (.branch 4452379 (.branch 4371229 (.leaf ⟨4365013,p4365013⟩) (.branch 4387013 (.leaf ⟨4371229,p4371229⟩) (.leaf ⟨4387013,p4387013⟩))) (.branch 4560901 (.leaf ⟨4452379,p4452379⟩) (.branch 4633457 (.leaf ⟨4560901,p4560901⟩) (.leaf ⟨4633457,p4633457⟩))))) (.branch 5136721 (.branch 4955059 (.branch 4762253 (.leaf ⟨4761013,p4761013⟩) (.branch 4897831 (.leaf ⟨4762253,p4762253⟩) (.leaf ⟨4897831,p4897831⟩))) (.branch 5008063 (.leaf ⟨4955059,p4955059⟩) (.branch 5104129 (.leaf ⟨5008063,p5008063⟩) (.leaf ⟨5104129,p5104129⟩)))) (.branch 5331857 (.branch 5167079 (.leaf ⟨5136721,p5136721⟩) (.branch 5304811 (.leaf ⟨5167079,p5167079⟩) (.leaf ⟨5304811,p5304811⟩))) (.branch 5406083 (.leaf ⟨5331857,p5331857⟩) (.branch 5511137 (.leaf ⟨5406083,p5406083⟩) (.leaf ⟨5511137,p5511137⟩)))))))
private def grp16 : PrimeIndex := (.branch 8896841 (.branch 7276813 (.branch 6516571 (.branch 6088079 (.branch 5713151 (.leaf ⟨5536837,p5536837⟩) (.branch 5860079 (.leaf ⟨5713151,p5713151⟩) (.leaf ⟨5860079,p5860079⟩))) (.branch 6176917 (.leaf ⟨6088079,p6088079⟩) (.branch 6383341 (.leaf ⟨6176917,p6176917⟩) (.leaf ⟨6383341,p6383341⟩)))) (.branch 7111337 (.branch 6638029 (.leaf ⟨6516571,p6516571⟩) (.branch 7044629 (.leaf ⟨6638029,p6638029⟩) (.leaf ⟨7044629,p7044629⟩))) (.branch 7130533 (.leaf ⟨7111337,p7111337⟩) (.branch 7194023 (.leaf ⟨7130533,p7130533⟩) (.leaf ⟨7194023,p7194023⟩))))) (.branch 8007211 (.branch 7797683 (.branch 7412879 (.leaf ⟨7276813,p7276813⟩) (.branch 7552771 (.leaf ⟨7412879,p7412879⟩) (.leaf ⟨7552771,p7552771⟩))) (.branch 7811029 (.leaf ⟨7797683,p7797683⟩) (.branch 7987799 (.leaf ⟨7811029,p7811029⟩) (.leaf ⟨7987799,p7987799⟩)))) (.branch 8550359 (.branch 8180261 (.leaf ⟨8007211,p8007211⟩) (.branch 8431529 (.leaf ⟨8180261,p8180261⟩) (.leaf ⟨8431529,p8431529⟩))) (.branch 8620571 (.leaf ⟨8550359,p8550359⟩) (.branch 8821399 (.leaf ⟨8620571,p8620571⟩) (.leaf ⟨8821399,p8821399⟩)))))) (.branch 11721667 (.branch 10435709 (.branch 9930527 (.branch 9050087 (.leaf ⟨8896841,p8896841⟩) (.branch 9139153 (.leaf ⟨9050087,p9050087⟩) (.leaf ⟨9139153,p9139153⟩))) (.branch 10130297 (.leaf ⟨9930527,p9930527⟩) (.branch 10329941 (.leaf ⟨10130297,p10130297⟩) (.leaf ⟨10329941,p10329941⟩)))) (.branch 10984691 (.branch 10705183 (.leaf ⟨10435709,p10435709⟩) (.branch 10942913 (.leaf ⟨10705183,p10705183⟩) (.leaf ⟨10942913,p10942913⟩))) (.branch 11044841 (.leaf ⟨10984691,p10984691⟩) (.branch 11079269 (.leaf ⟨11044841,p11044841⟩) (.leaf ⟨11079269,p11079269⟩))))) (.branch 13025767 (.branch 12461723 (.branch 12234979 (.leaf ⟨11721667,p11721667⟩) (.branch 12448679 (.leaf ⟨12234979,p12234979⟩) (.leaf ⟨12448679,p12448679⟩))) (.branch 12680183 (.leaf ⟨12461723,p12461723⟩) (.branch 12993121 (.leaf ⟨12680183,p12680183⟩) (.leaf ⟨12993121,p12993121⟩)))) (.branch 13158883 (.branch 13066399 (.leaf ⟨13025767,p13025767⟩) (.branch 13092809 (.leaf ⟨13066399,p13066399⟩) (.leaf ⟨13092809,p13092809⟩))) (.branch 13185097 (.leaf ⟨13158883,p13158883⟩) (.branch 13209929 (.leaf ⟨13185097,p13185097⟩) (.leaf ⟨13209929,p13209929⟩)))))))
private def grp17 : PrimeIndex := (.branch 21710177 (.branch 17205043 (.branch 15491753 (.branch 14731921 (.branch 14395793 (.leaf ⟨13772183,p13772183⟩) (.branch 14457007 (.leaf ⟨14395793,p14395793⟩) (.leaf ⟨14457007,p14457007⟩))) (.branch 15080753 (.leaf ⟨14731921,p14731921⟩) (.branch 15222469 (.leaf ⟨15080753,p15080753⟩) (.leaf ⟨15222469,p15222469⟩)))) (.branch 16802111 (.branch 16061303 (.leaf ⟨15491753,p15491753⟩) (.branch 16183043 (.leaf ⟨16061303,p16061303⟩) (.leaf ⟨16183043,p16183043⟩))) (.branch 17089609 (.leaf ⟨16802111,p16802111⟩) (.branch 17166931 (.leaf ⟨17089609,p17089609⟩) (.leaf ⟨17166931,p17166931⟩))))) (.branch 19092419 (.branch 18607987 (.branch 17465033 (.leaf ⟨17205043,p17205043⟩) (.branch 17938273 (.leaf ⟨17465033,p17465033⟩) (.leaf ⟨17938273,p17938273⟩))) (.branch 18670789 (.leaf ⟨18607987,p18607987⟩) (.branch 18791837 (.leaf ⟨18670789,p18670789⟩) (.leaf ⟨18791837,p18791837⟩)))) (.branch 20053841 (.branch 19695449 (.leaf ⟨19092419,p19092419⟩) (.branch 19819519 (.leaf ⟨19695449,p19695449⟩) (.leaf ⟨19819519,p19819519⟩))) (.branch 20330693 (.leaf ⟨20053841,p20053841⟩) (.branch 21605911 (.leaf ⟨20330693,p20330693⟩) (.leaf ⟨21605911,p21605911⟩)))))) (.branch 26518153 (.branch 25325071 (.branch 24334159 (.branch 22766977 (.leaf ⟨21710177,p21710177⟩) (.branch 23680429 (.leaf ⟨22766977,p22766977⟩) (.leaf ⟨23680429,p23680429⟩))) (.branch 24863281 (.leaf ⟨24334159,p24334159⟩) (.branch 25275203 (.leaf ⟨24863281,p24863281⟩) (.leaf ⟨25275203,p25275203⟩)))) (.branch 26209957 (.branch 25409561 (.leaf ⟨25325071,p25325071⟩) (.branch 25977311 (.leaf ⟨25409561,p25409561⟩) (.leaf ⟨25977311,p25977311⟩))) (.branch 26271617 (.leaf ⟨26209957,p26209957⟩) (.branch 26448167 (.leaf ⟨26271617,p26271617⟩) (.leaf ⟨26448167,p26448167⟩))))) (.branch 31264229 (.branch 28993843 (.branch 27579569 (.leaf ⟨26518153,p26518153⟩) (.branch 28199159 (.leaf ⟨27579569,p27579569⟩) (.leaf ⟨28199159,p28199159⟩))) (.branch 30012211 (.leaf ⟨28993843,p28993843⟩) (.branch 31075871 (.leaf ⟨30012211,p30012211⟩) (.leaf ⟨31075871,p31075871⟩)))) (.branch 32524273 (.branch 31528547 (.leaf ⟨31264229,p31264229⟩) (.branch 32172403 (.leaf ⟨31528547,p31528547⟩) (.leaf ⟨32172403,p32172403⟩))) (.branch 32826077 (.leaf ⟨32524273,p32524273⟩) (.branch 33203381 (.leaf ⟨32826077,p32826077⟩) (.leaf ⟨33203381,p33203381⟩)))))))
private def grp18 : PrimeIndex := (.branch 56082857 (.branch 44825801 (.branch 39771139 (.branch 35843987 (.branch 33508261 (.leaf ⟨33343547,p33343547⟩) (.branch 34372607 (.leaf ⟨33508261,p33508261⟩) (.leaf ⟨34372607,p34372607⟩))) (.branch 36204929 (.leaf ⟨35843987,p35843987⟩) (.branch 39527539 (.leaf ⟨36204929,p36204929⟩) (.leaf ⟨39527539,p39527539⟩)))) (.branch 43899413 (.branch 42924691 (.leaf ⟨39771139,p39771139⟩) (.branch 42949559 (.leaf ⟨42924691,p42924691⟩) (.leaf ⟨42949559,p42949559⟩))) (.branch 44611067 (.leaf ⟨43899413,p43899413⟩) (.branch 44767757 (.leaf ⟨44611067,p44611067⟩) (.leaf ⟨44767757,p44767757⟩))))) (.branch 49048577 (.branch 45461503 (.branch 45288433 (.leaf ⟨44825801,p44825801⟩) (.branch 45400417 (.leaf ⟨45288433,p45288433⟩) (.leaf ⟨45400417,p45400417⟩))) (.branch 45511177 (.leaf ⟨45461503,p45461503⟩) (.branch 47745017 (.leaf ⟨45511177,p45511177⟩) (.leaf ⟨47745017,p47745017⟩)))) (.branch 50679781 (.branch 49625179 (.leaf ⟨49048577,p49048577⟩) (.branch 50259823 (.leaf ⟨49625179,p49625179⟩) (.leaf ⟨50259823,p50259823⟩))) (.branch 54381391 (.leaf ⟨50679781,p50679781⟩) (.branch 55841069 (.leaf ⟨54381391,p54381391⟩) (.leaf ⟨55841069,p55841069⟩)))))) (.branch 80909779 (.branch 70489999 (.branch 63829481 (.branch 57127417 (.leaf ⟨56082857,p56082857⟩) (.branch 62973137 (.leaf ⟨57127417,p57127417⟩) (.leaf ⟨62973137,p62973137⟩))) (.branch 64523401 (.leaf ⟨63829481,p63829481⟩) (.branch 67926457 (.leaf ⟨64523401,p64523401⟩) (.leaf ⟨67926457,p67926457⟩)))) (.branch 75462341 (.branch 73377883 (.leaf ⟨70489999,p70489999⟩) (.branch 75437311 (.leaf ⟨73377883,p73377883⟩) (.leaf ⟨75437311,p75437311⟩))) (.branch 76792619 (.leaf ⟨75462341,p75462341⟩) (.branch 80072089 (.leaf ⟨76792619,p76792619⟩) (.leaf ⟨80072089,p80072089⟩))))) (.branch 92467261 (.branch 85931647 (.branch 84503953 (.leaf ⟨80909779,p80909779⟩) (.branch 85149049 (.leaf ⟨84503953,p84503953⟩) (.leaf ⟨85149049,p85149049⟩))) (.branch 87773041 (.leaf ⟨85931647,p85931647⟩) (.branch 92425493 (.leaf ⟨87773041,p87773041⟩) (.leaf ⟨92425493,p92425493⟩)))) (.branch 99941483 (.branch 95283431 (.leaf ⟨92467261,p92467261⟩) (.branch 98391017 (.leaf ⟨95283431,p95283431⟩) (.leaf ⟨98391017,p98391017⟩))) (.branch 102279257 (.leaf ⟨99941483,p99941483⟩) (.branch 109056307 (.leaf ⟨102279257,p102279257⟩) (.leaf ⟨109056307,p109056307⟩)))))))
private def grp19 : PrimeIndex := (.branch 198198857 (.branch 129925109 (.branch 119746241 (.branch 112068547 (.branch 109460831 (.leaf ⟨109326859,p109326859⟩) (.branch 111453841 (.leaf ⟨109460831,p109460831⟩) (.leaf ⟨111453841,p111453841⟩))) (.branch 112405847 (.leaf ⟨112068547,p112068547⟩) (.branch 119680381 (.leaf ⟨112405847,p112405847⟩) (.leaf ⟨119680381,p119680381⟩)))) (.branch 124416049 (.branch 120486683 (.leaf ⟨119746241,p119746241⟩) (.branch 123507511 (.leaf ⟨120486683,p120486683⟩) (.leaf ⟨123507511,p123507511⟩))) (.branch 125666693 (.leaf ⟨124416049,p124416049⟩) (.branch 126279731 (.leaf ⟨125666693,p125666693⟩) (.leaf ⟨126279731,p126279731⟩))))) (.branch 155934461 (.branch 144133181 (.branch 136526699 (.leaf ⟨129925109,p129925109⟩) (.branch 136867657 (.leaf ⟨136526699,p136526699⟩) (.leaf ⟨136867657,p136867657⟩))) (.branch 151108609 (.leaf ⟨144133181,p144133181⟩) (.branch 151489097 (.leaf ⟨151108609,p151108609⟩) (.leaf ⟨151489097,p151489097⟩)))) (.branch 172933157 (.branch 159610853 (.leaf ⟨155934461,p155934461⟩) (.branch 170042797 (.leaf ⟨159610853,p159610853⟩) (.leaf ⟨170042797,p170042797⟩))) (.branch 179999821 (.leaf ⟨172933157,p172933157⟩) (.branch 188504971 (.leaf ⟨179999821,p179999821⟩) (.leaf ⟨188504971,p188504971⟩)))))) (.branch 306875473 (.branch 236858003 (.branch 213517259 (.branch 199721911 (.leaf ⟨198198857,p198198857⟩) (.branch 212253359 (.leaf ⟨199721911,p199721911⟩) (.leaf ⟨212253359,p212253359⟩))) (.branch 225674387 (.leaf ⟨213517259,p213517259⟩) (.branch 235421539 (.leaf ⟨225674387,p225674387⟩) (.leaf ⟨235421539,p235421539⟩)))) (.branch 290053613 (.branch 249243733 (.leaf ⟨236858003,p236858003⟩) (.branch 260615123 (.leaf ⟨249243733,p249243733⟩) (.leaf ⟨260615123,p260615123⟩))) (.branch 291291017 (.leaf ⟨290053613,p290053613⟩) (.branch 293433047 (.leaf ⟨291291017,p291291017⟩) (.leaf ⟨293433047,p293433047⟩))))) (.branch 345855311 (.branch 317320427 (.branch 307351423 (.leaf ⟨306875473,p306875473⟩) (.branch 307673647 (.leaf ⟨307351423,p307351423⟩) (.leaf ⟨307673647,p307673647⟩))) (.branch 319419227 (.leaf ⟨317320427,p317320427⟩) (.branch 340631189 (.leaf ⟨319419227,p319419227⟩) (.leaf ⟨340631189,p340631189⟩)))) (.branch 361349323 (.branch 350993809 (.leaf ⟨345855311,p345855311⟩) (.branch 358791113 (.leaf ⟨350993809,p350993809⟩) (.leaf ⟨358791113,p358791113⟩))) (.branch 365241733 (.leaf ⟨361349323,p361349323⟩) (.branch 367213537 (.leaf ⟨365241733,p365241733⟩) (.leaf ⟨367213537,p367213537⟩)))))))
private def grp20 : PrimeIndex := (.branch 771222941 (.branch 561180331 (.branch 537089039 (.branch 487594369 (.branch 412507751 (.leaf ⟨398879947,p398879947⟩) (.branch 415567619 (.leaf ⟨412507751,p412507751⟩) (.leaf ⟨415567619,p415567619⟩))) (.branch 487817797 (.leaf ⟨487594369,p487594369⟩) (.branch 499205269 (.leaf ⟨487817797,p487817797⟩) (.leaf ⟨499205269,p499205269⟩)))) (.branch 542231981 (.branch 537541351 (.leaf ⟨537089039,p537089039⟩) (.branch 537858619 (.leaf ⟨537541351,p537541351⟩) (.leaf ⟨537858619,p537858619⟩))) (.branch 542349469 (.leaf ⟨542231981,p542231981⟩) (.branch 554138687 (.leaf ⟨542349469,p542349469⟩) (.leaf ⟨554138687,p554138687⟩))))) (.branch 600905603 (.branch 581307889 (.branch 576538327 (.leaf ⟨561180331,p561180331⟩) (.branch 578191291 (.leaf ⟨576538327,p576538327⟩) (.leaf ⟨578191291,p578191291⟩))) (.branch 584052169 (.leaf ⟨581307889,p581307889⟩) (.branch 587614927 (.leaf ⟨584052169,p584052169⟩) (.leaf ⟨587614927,p587614927⟩)))) (.branch 729046091 (.branch 666220613 (.leaf ⟨600905603,p600905603⟩) (.branch 711379129 (.leaf ⟨666220613,p666220613⟩) (.leaf ⟨711379129,p711379129⟩))) (.branch 732519383 (.leaf ⟨729046091,p729046091⟩) (.branch 756770837 (.leaf ⟨732519383,p732519383⟩) (.leaf ⟨756770837,p756770837⟩)))))) (.branch 1291846811 (.branch 1028217427 (.branch 889034141 (.branch 797884463 (.leaf ⟨771222941,p771222941⟩) (.branch 826520411 (.leaf ⟨797884463,p797884463⟩) (.leaf ⟨826520411,p826520411⟩))) (.branch 915485213 (.leaf ⟨889034141,p889034141⟩) (.branch 916574761 (.leaf ⟨915485213,p915485213⟩) (.leaf ⟨916574761,p916574761⟩)))) (.branch 1136212499 (.branch 1057060267 (.leaf ⟨1028217427,p1028217427⟩) (.branch 1132271747 (.leaf ⟨1057060267,p1057060267⟩) (.leaf ⟨1132271747,p1132271747⟩))) (.branch 1220136833 (.leaf ⟨1136212499,p1136212499⟩) (.branch 1230706643 (.leaf ⟨1220136833,p1220136833⟩) (.leaf ⟨1230706643,p1230706643⟩))))) (.branch 1537740599 (.branch 1326352649 (.branch 1291885349 (.leaf ⟨1291846811,p1291846811⟩) (.branch 1306055519 (.leaf ⟨1291885349,p1291885349⟩) (.leaf ⟨1306055519,p1306055519⟩))) (.branch 1419151141 (.leaf ⟨1326352649,p1326352649⟩) (.branch 1436777611 (.leaf ⟨1419151141,p1419151141⟩) (.leaf ⟨1436777611,p1436777611⟩)))) (.branch 1692834859 (.branch 1576285411 (.leaf ⟨1537740599,p1537740599⟩) (.branch 1593907499 (.leaf ⟨1576285411,p1576285411⟩) (.leaf ⟨1593907499,p1593907499⟩))) (.branch 1715760419 (.leaf ⟨1692834859,p1692834859⟩) (.branch 1720912511 (.leaf ⟨1715760419,p1715760419⟩) (.leaf ⟨1720912511,p1720912511⟩)))))))
private def grp21 : PrimeIndex := (.branch 3172632329 (.branch 2112909443 (.branch 1976866163 (.branch 1852207711 (.branch 1751463071 (.leaf ⟨1731544117,p1731544117⟩) (.branch 1841101051 (.leaf ⟨1751463071,p1751463071⟩) (.leaf ⟨1841101051,p1841101051⟩))) (.branch 1908731263 (.leaf ⟨1852207711,p1852207711⟩) (.branch 1918251317 (.leaf ⟨1908731263,p1908731263⟩) (.leaf ⟨1918251317,p1918251317⟩)))) (.branch 2024194883 (.branch 2007630199 (.leaf ⟨1976866163,p1976866163⟩) (.branch 2015277071 (.leaf ⟨2007630199,p2007630199⟩) (.leaf ⟨2015277071,p2015277071⟩))) (.branch 2072284189 (.leaf ⟨2024194883,p2024194883⟩) (.branch 2093498767 (.leaf ⟨2072284189,p2072284189⟩) (.leaf ⟨2093498767,p2093498767⟩))))) (.branch 2766403763 (.branch 2474306503 (.branch 2263446329 (.leaf ⟨2112909443,p2112909443⟩) (.branch 2265492787 (.leaf ⟨2263446329,p2263446329⟩) (.leaf ⟨2265492787,p2265492787⟩))) (.branch 2522419313 (.leaf ⟨2474306503,p2474306503⟩) (.branch 2638685941 (.leaf ⟨2522419313,p2522419313⟩) (.leaf ⟨2638685941,p2638685941⟩)))) (.branch 3018540751 (.branch 2782227139 (.leaf ⟨2766403763,p2766403763⟩) (.branch 2788195759 (.leaf ⟨2782227139,p2782227139⟩) (.leaf ⟨2788195759,p2788195759⟩))) (.branch 3025965311 (.leaf ⟨3018540751,p3018540751⟩) (.branch 3045582821 (.leaf ⟨3025965311,p3025965311⟩) (.leaf ⟨3045582821,p3045582821⟩)))))) (.branch 4660714451 (.branch 4055821739 (.branch 3340798327 (.branch 3256474217 (.leaf ⟨3172632329,p3172632329⟩) (.branch 3310374811 (.leaf ⟨3256474217,p3256474217⟩) (.leaf ⟨3310374811,p3310374811⟩))) (.branch 3456933539 (.leaf ⟨3340798327,p3340798327⟩) (.branch 4011250483 (.leaf ⟨3456933539,p3456933539⟩) (.leaf ⟨4011250483,p4011250483⟩)))) (.branch 4306797983 (.branch 4235120147 (.leaf ⟨4055821739,p4055821739⟩) (.branch 4249305791 (.leaf ⟨4235120147,p4235120147⟩) (.leaf ⟨4249305791,p4249305791⟩))) (.branch 4503438799 (.leaf ⟨4306797983,p4306797983⟩) (.branch 4635207581 (.leaf ⟨4503438799,p4503438799⟩) (.leaf ⟨4635207581,p4635207581⟩))))) (.branch 4962040103 (.branch 4743514877 (.branch 4706165747 (.leaf ⟨4660714451,p4660714451⟩) (.branch 4741835533 (.leaf ⟨4706165747,p4706165747⟩) (.leaf ⟨4741835533,p4741835533⟩))) (.branch 4782169577 (.leaf ⟨4743514877,p4743514877⟩) (.branch 4789713749 (.leaf ⟨4782169577,p4782169577⟩) (.leaf ⟨4789713749,p4789713749⟩)))) (.branch 5134041791 (.branch 4964798621 (.leaf ⟨4962040103,p4962040103⟩) (.branch 5071661579 (.leaf ⟨4964798621,p4964798621⟩) (.leaf ⟨5071661579,p5071661579⟩))) (.branch 5160571307 (.leaf ⟨5134041791,p5134041791⟩) (.branch 5318264051 (.leaf ⟨5160571307,p5160571307⟩) (.leaf ⟨5318264051,p5318264051⟩)))))))
private def grp22 : PrimeIndex := (.branch 9874588951 (.branch 7837894093 (.branch 6495318341 (.branch 6161619071 (.branch 5780028973 (.leaf ⟨5712454981,p5712454981⟩) (.branch 6017207081 (.leaf ⟨5780028973,p5780028973⟩) (.leaf ⟨6017207081,p6017207081⟩))) (.branch 6174851567 (.leaf ⟨6161619071,p6161619071⟩) (.branch 6463220527 (.leaf ⟨6174851567,p6174851567⟩) (.leaf ⟨6463220527,p6463220527⟩)))) (.branch 7011060647 (.branch 6539228099 (.leaf ⟨6495318341,p6495318341⟩) (.branch 6676938493 (.leaf ⟨6539228099,p6539228099⟩) (.leaf ⟨6676938493,p6676938493⟩))) (.branch 7317585661 (.leaf ⟨7011060647,p7011060647⟩) (.branch 7454652607 (.leaf ⟨7317585661,p7317585661⟩) (.leaf ⟨7454652607,p7454652607⟩))))) (.branch 8969345551 (.branch 8475712073 (.branch 7939311749 (.leaf ⟨7837894093,p7837894093⟩) (.branch 8046694301 (.leaf ⟨7939311749,p7939311749⟩) (.leaf ⟨8046694301,p8046694301⟩))) (.branch 8550477127 (.leaf ⟨8475712073,p8475712073⟩) (.branch 8718884089 (.leaf ⟨8550477127,p8550477127⟩) (.leaf ⟨8718884089,p8718884089⟩)))) (.branch 9550855553 (.branch 9016529083 (.leaf ⟨8969345551,p8969345551⟩) (.branch 9266785331 (.leaf ⟨9016529083,p9016529083⟩) (.leaf ⟨9266785331,p9266785331⟩))) (.branch 9804948421 (.leaf ⟨9550855553,p9550855553⟩) (.branch 9852840827 (.leaf ⟨9804948421,p9804948421⟩) (.leaf ⟨9852840827,p9852840827⟩)))))) (.branch 13131202367 (.branch 11266826269 (.branch 10737801169 (.branch 9900740197 (.leaf ⟨9874588951,p9874588951⟩) (.branch 10463131121 (.leaf ⟨9900740197,p9900740197⟩) (.leaf ⟨10463131121,p10463131121⟩))) (.branch 10854334031 (.leaf ⟨10737801169,p10737801169⟩) (.branch 10993822709 (.leaf ⟨10854334031,p10854334031⟩) (.leaf ⟨10993822709,p10993822709⟩)))) (.branch 12627928513 (.branch 11525524657 (.leaf ⟨11266826269,p11266826269⟩) (.branch 11541562741 (.leaf ⟨11525524657,p11525524657⟩) (.leaf ⟨11541562741,p11541562741⟩))) (.branch 12649641509 (.leaf ⟨12627928513,p12627928513⟩) (.branch 13104401641 (.leaf ⟨12649641509,p12649641509⟩) (.leaf ⟨13104401641,p13104401641⟩))))) (.branch 16240575613 (.branch 14206363949 (.branch 13438398859 (.leaf ⟨13131202367,p13131202367⟩) (.branch 14175023281 (.leaf ⟨13438398859,p13438398859⟩) (.leaf ⟨14175023281,p14175023281⟩))) (.branch 14422426181 (.leaf ⟨14206363949,p14206363949⟩) (.branch 14839573843 (.leaf ⟨14422426181,p14422426181⟩) (.leaf ⟨14839573843,p14839573843⟩)))) (.branch 16879579907 (.branch 16483591433 (.leaf ⟨16240575613,p16240575613⟩) (.branch 16666002061 (.leaf ⟨16483591433,p16483591433⟩) (.leaf ⟨16666002061,p16666002061⟩))) (.branch 16889060819 (.leaf ⟨16879579907,p16879579907⟩) (.branch 16994437127 (.leaf ⟨16889060819,p16889060819⟩) (.leaf ⟨16994437127,p16994437127⟩)))))))
private def grp23 : PrimeIndex := (.branch 38058604729 (.branch 26524291049 (.branch 22455144629 (.branch 18510866849 (.branch 17235515273 (.leaf ⟨17108838293,p17108838293⟩) (.branch 18255296471 (.leaf ⟨17235515273,p17235515273⟩) (.leaf ⟨18255296471,p18255296471⟩))) (.branch 21154220047 (.leaf ⟨18510866849,p18510866849⟩) (.branch 21226722833 (.leaf ⟨21154220047,p21154220047⟩) (.leaf ⟨21226722833,p21226722833⟩)))) (.branch 24240877607 (.branch 23023432441 (.leaf ⟨22455144629,p22455144629⟩) (.branch 23253393971 (.leaf ⟨23023432441,p23023432441⟩) (.leaf ⟨23253393971,p23253393971⟩))) (.branch 24253503431 (.leaf ⟨24240877607,p24240877607⟩) (.branch 25675097219 (.leaf ⟨24253503431,p24253503431⟩) (.leaf ⟨25675097219,p25675097219⟩))))) (.branch 32198521603 (.branch 28375938859 (.branch 26922166729 (.leaf ⟨26524291049,p26524291049⟩) (.branch 28306843757 (.leaf ⟨26922166729,p26922166729⟩) (.leaf ⟨28306843757,p28306843757⟩))) (.branch 29914160197 (.leaf ⟨28375938859,p28375938859⟩) (.branch 30340151323 (.leaf ⟨29914160197,p29914160197⟩) (.leaf ⟨30340151323,p30340151323⟩)))) (.branch 33495308519 (.branch 32693059219 (.leaf ⟨32198521603,p32198521603⟩) (.branch 32985195799 (.leaf ⟨32693059219,p32693059219⟩) (.leaf ⟨32985195799,p32985195799⟩))) (.branch 34765434037 (.leaf ⟨33495308519,p33495308519⟩) (.branch 37433798141 (.leaf ⟨34765434037,p34765434037⟩) (.leaf ⟨37433798141,p37433798141⟩)))))) (.branch 70445287097 (.branch 49711379633 (.branch 46520030503 (.branch 38942925799 (.leaf ⟨38058604729,p38058604729⟩) (.branch 42983954527 (.leaf ⟨38942925799,p38942925799⟩) (.leaf ⟨42983954527,p42983954527⟩))) (.branch 47620498847 (.leaf ⟨46520030503,p46520030503⟩) (.branch 48334264751 (.leaf ⟨47620498847,p47620498847⟩) (.leaf ⟨48334264751,p48334264751⟩)))) (.branch 55413963361 (.branch 52065020431 (.leaf ⟨49711379633,p49711379633⟩) (.branch 54639683401 (.leaf ⟨52065020431,p52065020431⟩) (.leaf ⟨54639683401,p54639683401⟩))) (.branch 63815492593 (.leaf ⟨55413963361,p55413963361⟩) (.branch 65011700263 (.leaf ⟨63815492593,p63815492593⟩) (.leaf ⟨65011700263,p65011700263⟩))))) (.branch 106922884931 (.branch 88024614827 (.branch 71043957221 (.leaf ⟨70445287097,p70445287097⟩) (.branch 82979954201 (.leaf ⟨71043957221,p71043957221⟩) (.leaf ⟨82979954201,p82979954201⟩))) (.branch 89542194787 (.leaf ⟨88024614827,p88024614827⟩) (.branch 96788472349 (.leaf ⟨89542194787,p89542194787⟩) (.leaf ⟨96788472349,p96788472349⟩)))) (.branch 119871705307 (.branch 110843491141 (.leaf ⟨106922884931,p106922884931⟩) (.branch 114335069573 (.leaf ⟨110843491141,p110843491141⟩) (.leaf ⟨114335069573,p114335069573⟩))) (.branch 126562861933 (.leaf ⟨119871705307,p119871705307⟩) (.branch 126627925439 (.leaf ⟨126562861933,p126562861933⟩) (.leaf ⟨126627925439,p126627925439⟩)))))))
private def grp24 : PrimeIndex := (.branch 276523366729 (.branch 208284222793 (.branch 157095949441 (.branch 136265225647 (.branch 134951581861 (.leaf ⟨131885313431,p131885313431⟩) (.branch 135619706513 (.leaf ⟨134951581861,p134951581861⟩) (.leaf ⟨135619706513,p135619706513⟩))) (.branch 138848694769 (.leaf ⟨136265225647,p136265225647⟩) (.branch 146021710951 (.leaf ⟨138848694769,p138848694769⟩) (.leaf ⟨146021710951,p146021710951⟩)))) (.branch 166846894411 (.branch 161906560061 (.leaf ⟨157095949441,p157095949441⟩) (.branch 164989487903 (.leaf ⟨161906560061,p161906560061⟩) (.leaf ⟨164989487903,p164989487903⟩))) (.branch 184253788319 (.leaf ⟨166846894411,p166846894411⟩) (.branch 203913477059 (.leaf ⟨184253788319,p184253788319⟩) (.leaf ⟨203913477059,p203913477059⟩))))) (.branch 258121315321 (.branch 241651623019 (.branch 224123950273 (.leaf ⟨208284222793,p208284222793⟩) (.branch 234162131057 (.leaf ⟨224123950273,p224123950273⟩) (.leaf ⟨234162131057,p234162131057⟩))) (.branch 243641579617 (.leaf ⟨241651623019,p241651623019⟩) (.branch 257891949089 (.leaf ⟨243641579617,p243641579617⟩) (.leaf ⟨257891949089,p257891949089⟩)))) (.branch 274648896943 (.branch 264579071971 (.leaf ⟨258121315321,p258121315321⟩) (.branch 270559985873 (.leaf ⟨264579071971,p264579071971⟩) (.leaf ⟨270559985873,p270559985873⟩))) (.branch 274703554031 (.leaf ⟨274648896943,p274648896943⟩) (.branch 275005419881 (.leaf ⟨274703554031,p274703554031⟩) (.leaf ⟨275005419881,p275005419881⟩)))))) (.branch 349716889033 (.branch 327168734377 (.branch 285363382621 (.branch 281007833423 (.leaf ⟨276523366729,p276523366729⟩) (.branch 282763193543 (.leaf ⟨281007833423,p281007833423⟩) (.leaf ⟨282763193543,p282763193543⟩))) (.branch 321444907549 (.leaf ⟨285363382621,p285363382621⟩) (.branch 324253215023 (.leaf ⟨321444907549,p321444907549⟩) (.leaf ⟨324253215023,p324253215023⟩)))) (.branch 335860489799 (.branch 329596654357 (.leaf ⟨327168734377,p327168734377⟩) (.branch 332799062887 (.leaf ⟨329596654357,p329596654357⟩) (.leaf ⟨332799062887,p332799062887⟩))) (.branch 336981410719 (.leaf ⟨335860489799,p335860489799⟩) (.branch 347194975973 (.leaf ⟨336981410719,p336981410719⟩) (.leaf ⟨347194975973,p347194975973⟩))))) (.branch 416019884101 (.branch 404958250409 (.branch 373814618549 (.leaf ⟨349716889033,p349716889033⟩) (.branch 398406983489 (.leaf ⟨373814618549,p373814618549⟩) (.leaf ⟨398406983489,p398406983489⟩))) (.branch 414974765581 (.leaf ⟨404958250409,p404958250409⟩) (.branch 415997066923 (.leaf ⟨414974765581,p414974765581⟩) (.leaf ⟨415997066923,p415997066923⟩)))) (.branch 452250482609 (.branch 420559317863 (.leaf ⟨416019884101,p416019884101⟩) (.branch 425853592963 (.leaf ⟨420559317863,p420559317863⟩) (.leaf ⟨425853592963,p425853592963⟩))) (.branch 548268689393 (.leaf ⟨452250482609,p452250482609⟩) (.branch 549403880503 (.leaf ⟨548268689393,p548268689393⟩) (.leaf ⟨549403880503,p549403880503⟩)))))))
private def grp25 : PrimeIndex := (.branch 1465524604639 (.branch 1005296961013 (.branch 689714134853 (.branch 635264969993 (.branch 585572907079 (.leaf ⟨566293153267,p566293153267⟩) (.branch 593700700261 (.leaf ⟨585572907079,p585572907079⟩) (.leaf ⟨593700700261,p593700700261⟩))) (.branch 669411414341 (.leaf ⟨635264969993,p635264969993⟩) (.branch 680164565659 (.leaf ⟨669411414341,p669411414341⟩) (.leaf ⟨680164565659,p680164565659⟩)))) (.branch 836872211303 (.branch 757222727213 (.leaf ⟨689714134853,p689714134853⟩) (.branch 813297287917 (.leaf ⟨757222727213,p757222727213⟩) (.leaf ⟨813297287917,p813297287917⟩))) (.branch 958537117607 (.leaf ⟨836872211303,p836872211303⟩) (.branch 974127470699 (.leaf ⟨958537117607,p958537117607⟩) (.leaf ⟨974127470699,p974127470699⟩))))) (.branch 1284473567779 (.branch 1100162058887 (.branch 1064262775421 (.leaf ⟨1005296961013,p1005296961013⟩) (.branch 1096300486753 (.leaf ⟨1064262775421,p1064262775421⟩) (.leaf ⟨1096300486753,p1096300486753⟩))) (.branch 1162934789677 (.leaf ⟨1100162058887,p1100162058887⟩) (.branch 1197119086693 (.leaf ⟨1162934789677,p1162934789677⟩) (.leaf ⟨1197119086693,p1197119086693⟩)))) (.branch 1373650532591 (.branch 1288638764269 (.leaf ⟨1284473567779,p1284473567779⟩) (.branch 1362521113997 (.leaf ⟨1288638764269,p1288638764269⟩) (.leaf ⟨1362521113997,p1362521113997⟩))) (.branch 1390763209733 (.leaf ⟨1373650532591,p1373650532591⟩) (.branch 1434857117497 (.leaf ⟨1390763209733,p1390763209733⟩) (.leaf ⟨1434857117497,p1434857117497⟩)))))) (.branch 2472866477987 (.branch 2058775500097 (.branch 1844587943893 (.branch 1494760685423 (.leaf ⟨1465524604639,p1465524604639⟩) (.branch 1831302048481 (.leaf ⟨1494760685423,p1494760685423⟩) (.leaf ⟨1831302048481,p1831302048481⟩))) (.branch 1937594259431 (.leaf ⟨1844587943893,p1844587943893⟩) (.branch 2037808701023 (.leaf ⟨1937594259431,p1937594259431⟩) (.leaf ⟨2037808701023,p2037808701023⟩)))) (.branch 2333821555127 (.branch 2159551485601 (.leaf ⟨2058775500097,p2058775500097⟩) (.branch 2287888765763 (.leaf ⟨2159551485601,p2159551485601⟩) (.leaf ⟨2287888765763,p2287888765763⟩))) (.branch 2343640797191 (.leaf ⟨2333821555127,p2333821555127⟩) (.branch 2376669519529 (.leaf ⟨2343640797191,p2343640797191⟩) (.leaf ⟨2376669519529,p2376669519529⟩))))) (.branch 3225732546229 (.branch 2588099009477 (.branch 2474656173133 (.leaf ⟨2472866477987,p2472866477987⟩) (.branch 2477918421911 (.leaf ⟨2474656173133,p2474656173133⟩) (.leaf ⟨2477918421911,p2477918421911⟩))) (.branch 2861910378331 (.leaf ⟨2588099009477,p2588099009477⟩) (.branch 2971026377321 (.leaf ⟨2861910378331,p2861910378331⟩) (.leaf ⟨2971026377321,p2971026377321⟩)))) (.branch 3393499890337 (.branch 3293490402203 (.leaf ⟨3225732546229,p3225732546229⟩) (.branch 3313908126031 (.leaf ⟨3293490402203,p3293490402203⟩) (.leaf ⟨3313908126031,p3313908126031⟩))) (.branch 3555851823649 (.leaf ⟨3393499890337,p3393499890337⟩) (.branch 3629123762867 (.leaf ⟨3555851823649,p3555851823649⟩) (.leaf ⟨3629123762867,p3629123762867⟩)))))))
private def grp26 : PrimeIndex := (.branch 10834687919249 (.branch 6788617434539 (.branch 5544606115837 (.branch 4117640036879 (.branch 4028555698793 (.leaf ⟨3640452531539,p3640452531539⟩) (.branch 4042970366719 (.leaf ⟨4028555698793,p4028555698793⟩) (.leaf ⟨4042970366719,p4042970366719⟩))) (.branch 4258003959151 (.leaf ⟨4117640036879,p4117640036879⟩) (.branch 5350817550347 (.leaf ⟨4258003959151,p4258003959151⟩) (.leaf ⟨5350817550347,p5350817550347⟩)))) (.branch 6357227460191 (.branch 5782055434403 (.leaf ⟨5544606115837,p5544606115837⟩) (.branch 6114516633977 (.leaf ⟨5782055434403,p5782055434403⟩) (.leaf ⟨6114516633977,p6114516633977⟩))) (.branch 6485621785919 (.leaf ⟨6357227460191,p6357227460191⟩) (.branch 6607273180091 (.leaf ⟨6485621785919,p6485621785919⟩) (.leaf ⟨6607273180091,p6607273180091⟩))))) (.branch 9382871195927 (.branch 7215642553849 (.branch 6871895728541 (.leaf ⟨6788617434539,p6788617434539⟩) (.branch 6994670947801 (.leaf ⟨6871895728541,p6871895728541⟩) (.leaf ⟨6994670947801,p6994670947801⟩))) (.branch 8991462293377 (.leaf ⟨7215642553849,p7215642553849⟩) (.branch 9307544885567 (.leaf ⟨8991462293377,p8991462293377⟩) (.leaf ⟨9307544885567,p9307544885567⟩)))) (.branch 9730013175061 (.branch 9559329650041 (.leaf ⟨9382871195927,p9382871195927⟩) (.branch 9605977458821 (.leaf ⟨9559329650041,p9559329650041⟩) (.leaf ⟨9605977458821,p9605977458821⟩))) (.branch 10561610907061 (.leaf ⟨9730013175061,p9730013175061⟩) (.branch 10604601095449 (.leaf ⟨10561610907061,p10561610907061⟩) (.leaf ⟨10604601095449,p10604601095449⟩)))))) (.branch 18652939567211 (.branch 16333116286933 (.branch 13387754880503 (.branch 12154510068941 (.leaf ⟨10834687919249,p10834687919249⟩) (.branch 12673517026483 (.leaf ⟨12154510068941,p12154510068941⟩) (.leaf ⟨12673517026483,p12673517026483⟩))) (.branch 15288198648419 (.leaf ⟨13387754880503,p13387754880503⟩) (.branch 15767522479531 (.leaf ⟨15288198648419,p15288198648419⟩) (.leaf ⟨15767522479531,p15767522479531⟩)))) (.branch 18003018519319 (.branch 16424293274117 (.leaf ⟨16333116286933,p16333116286933⟩) (.branch 16800358868933 (.leaf ⟨16424293274117,p16424293274117⟩) (.leaf ⟨16800358868933,p16800358868933⟩))) (.branch 18054252813161 (.leaf ⟨18003018519319,p18003018519319⟩) (.branch 18261242597111 (.leaf ⟨18054252813161,p18054252813161⟩) (.leaf ⟨18261242597111,p18261242597111⟩))))) (.branch 20928673407349 (.branch 20290885482853 (.branch 19229782035913 (.leaf ⟨18652939567211,p18652939567211⟩) (.branch 19737278492257 (.leaf ⟨19229782035913,p19229782035913⟩) (.leaf ⟨19737278492257,p19737278492257⟩))) (.branch 20657286513287 (.leaf ⟨20290885482853,p20290885482853⟩) (.branch 20659480917431 (.leaf ⟨20657286513287,p20657286513287⟩) (.leaf ⟨20659480917431,p20659480917431⟩)))) (.branch 23376734548421 (.branch 21555999063773 (.leaf ⟨20928673407349,p20928673407349⟩) (.branch 21676054923073 (.leaf ⟨21555999063773,p21555999063773⟩) (.leaf ⟨21676054923073,p21676054923073⟩))) (.branch 27994057175569 (.leaf ⟨23376734548421,p23376734548421⟩) (.branch 28063109782139 (.leaf ⟨27994057175569,p27994057175569⟩) (.leaf ⟨28063109782139,p28063109782139⟩)))))))
private def grp27 : PrimeIndex := (.branch 93017583834811 (.branch 42835155787231 (.branch 36128177684561 (.branch 34174502602073 (.branch 32923891276763 (.leaf ⟨30767153259797,p30767153259797⟩) (.branch 34075376038079 (.leaf ⟨32923891276763,p32923891276763⟩) (.leaf ⟨34075376038079,p34075376038079⟩))) (.branch 34444495320793 (.leaf ⟨34174502602073,p34174502602073⟩) (.branch 34661343188477 (.leaf ⟨34444495320793,p34444495320793⟩) (.leaf ⟨34661343188477,p34661343188477⟩)))) (.branch 39053569724131 (.branch 36409191250871 (.leaf ⟨36128177684561,p36128177684561⟩) (.branch 37697996968547 (.leaf ⟨36409191250871,p36409191250871⟩) (.leaf ⟨37697996968547,p37697996968547⟩))) (.branch 40318856755669 (.leaf ⟨39053569724131,p39053569724131⟩) (.branch 40778371977601 (.leaf ⟨40318856755669,p40318856755669⟩) (.leaf ⟨40778371977601,p40778371977601⟩))))) (.branch 50827990952729 (.branch 44750457632249 (.branch 42871033987211 (.leaf ⟨42835155787231,p42835155787231⟩) (.branch 43716839991193 (.leaf ⟨42871033987211,p42871033987211⟩) (.leaf ⟨43716839991193,p43716839991193⟩))) (.branch 46013008791661 (.leaf ⟨44750457632249,p44750457632249⟩) (.branch 47913526369589 (.leaf ⟨46013008791661,p46013008791661⟩) (.leaf ⟨47913526369589,p47913526369589⟩)))) (.branch 60342319893059 (.branch 55805000224759 (.leaf ⟨50827990952729,p50827990952729⟩) (.branch 60063071819423 (.leaf ⟨55805000224759,p55805000224759⟩) (.leaf ⟨60063071819423,p60063071819423⟩))) (.branch 66398248458253 (.leaf ⟨60342319893059,p60342319893059⟩) (.branch 82305056078513 (.leaf ⟨66398248458253,p66398248458253⟩) (.leaf ⟨82305056078513,p82305056078513⟩)))))) (.branch 178736514259001 (.branch 108746895720833 (.branch 102861611253179 (.branch 93596752021373 (.leaf ⟨93017583834811,p93017583834811⟩) (.branch 97671008791399 (.leaf ⟨93596752021373,p93596752021373⟩) (.leaf ⟨97671008791399,p97671008791399⟩))) (.branch 104122332265759 (.leaf ⟨102861611253179,p102861611253179⟩) (.branch 104133451111003 (.leaf ⟨104122332265759,p104122332265759⟩) (.leaf ⟨104133451111003,p104133451111003⟩)))) (.branch 157481115340733 (.branch 137516975749103 (.leaf ⟨108746895720833,p108746895720833⟩) (.branch 145368048363217 (.leaf ⟨137516975749103,p137516975749103⟩) (.leaf ⟨145368048363217,p145368048363217⟩))) (.branch 166599755447821 (.leaf ⟨157481115340733,p157481115340733⟩) (.branch 171257413643009 (.leaf ⟨166599755447821,p166599755447821⟩) (.leaf ⟨171257413643009,p171257413643009⟩))))) (.branch 245338643313233 (.branch 219694728140717 (.branch 178779063376283 (.leaf ⟨178736514259001,p178736514259001⟩) (.branch 186709888675721 (.leaf ⟨178779063376283,p178779063376283⟩) (.leaf ⟨186709888675721,p186709888675721⟩))) (.branch 226331565354889 (.leaf ⟨219694728140717,p219694728140717⟩) (.branch 242326822676579 (.leaf ⟨226331565354889,p226331565354889⟩) (.leaf ⟨242326822676579,p242326822676579⟩)))) (.branch 296777175594041 (.branch 254948630156503 (.leaf ⟨245338643313233,p245338643313233⟩) (.branch 256584990442367 (.leaf ⟨254948630156503,p254948630156503⟩) (.leaf ⟨256584990442367,p256584990442367⟩))) (.branch 298409890707163 (.leaf ⟨296777175594041,p296777175594041⟩) (.branch 301758203853917 (.leaf ⟨298409890707163,p298409890707163⟩) (.leaf ⟨301758203853917,p301758203853917⟩)))))))
private def grp28 : PrimeIndex := (.branch 1315778957384767 (.branch 756243876529153 (.branch 524225685404741 (.branch 375702414059017 (.branch 311519808518683 (.leaf ⟨301863144219163,p301863144219163⟩) (.branch 328600034856383 (.leaf ⟨311519808518683,p311519808518683⟩) (.leaf ⟨328600034856383,p328600034856383⟩))) (.branch 408696810197723 (.leaf ⟨375702414059017,p375702414059017⟩) (.branch 462357134723189 (.leaf ⟨408696810197723,p408696810197723⟩) (.leaf ⟨462357134723189,p462357134723189⟩)))) (.branch 605924937658567 (.branch 530056223287889 (.leaf ⟨524225685404741,p524225685404741⟩) (.branch 584950741526111 (.leaf ⟨530056223287889,p530056223287889⟩) (.leaf ⟨584950741526111,p584950741526111⟩))) (.branch 621453209491729 (.leaf ⟨605924937658567,p605924937658567⟩) (.branch 752847108049481 (.leaf ⟨621453209491729,p621453209491729⟩) (.leaf ⟨752847108049481,p752847108049481⟩))))) (.branch 1051777164354377 (.branch 855157775778221 (.branch 761580350800463 (.leaf ⟨756243876529153,p756243876529153⟩) (.branch 820127379387773 (.leaf ⟨761580350800463,p761580350800463⟩) (.leaf ⟨820127379387773,p820127379387773⟩))) (.branch 865049317272227 (.leaf ⟨855157775778221,p855157775778221⟩) (.branch 870506531006741 (.leaf ⟨865049317272227,p865049317272227⟩) (.leaf ⟨870506531006741,p870506531006741⟩)))) (.branch 1135560013180753 (.branch 1104474327019909 (.leaf ⟨1051777164354377,p1051777164354377⟩) (.branch 1134697070519591 (.leaf ⟨1104474327019909,p1104474327019909⟩) (.leaf ⟨1134697070519591,p1134697070519591⟩))) (.branch 1157060102660797 (.leaf ⟨1135560013180753,p1135560013180753⟩) (.branch 1203346077911959 (.leaf ⟨1157060102660797,p1157060102660797⟩) (.leaf ⟨1203346077911959,p1203346077911959⟩)))))) (.branch 2470424960603921 (.branch 1886549063639717 (.branch 1447550136996427 (.branch 1367679913900669 (.leaf ⟨1315778957384767,p1315778957384767⟩) (.branch 1417138809163421 (.leaf ⟨1367679913900669,p1367679913900669⟩) (.leaf ⟨1417138809163421,p1417138809163421⟩))) (.branch 1456869338290193 (.leaf ⟨1447550136996427,p1447550136996427⟩) (.branch 1721722464267097 (.leaf ⟨1456869338290193,p1456869338290193⟩) (.leaf ⟨1721722464267097,p1721722464267097⟩)))) (.branch 2254530943964141 (.branch 2082879973153289 (.leaf ⟨1886549063639717,p1886549063639717⟩) (.branch 2134940999422051 (.leaf ⟨2082879973153289,p2082879973153289⟩) (.leaf ⟨2134940999422051,p2134940999422051⟩))) (.branch 2304512592065237 (.leaf ⟨2254530943964141,p2254530943964141⟩) (.branch 2412878043996071 (.leaf ⟨2304512592065237,p2304512592065237⟩) (.leaf ⟨2412878043996071,p2412878043996071⟩))))) (.branch 3012066044316893 (.branch 2810064369862069 (.branch 2485386021245363 (.leaf ⟨2470424960603921,p2470424960603921⟩) (.branch 2589483737090507 (.leaf ⟨2485386021245363,p2485386021245363⟩) (.leaf ⟨2589483737090507,p2589483737090507⟩))) (.branch 2814477097980517 (.leaf ⟨2810064369862069,p2810064369862069⟩) (.branch 2917938497076013 (.leaf ⟨2814477097980517,p2814477097980517⟩) (.leaf ⟨2917938497076013,p2917938497076013⟩)))) (.branch 3190011470686087 (.branch 3032160750395827 (.leaf ⟨3012066044316893,p3012066044316893⟩) (.branch 3180879470060417 (.leaf ⟨3032160750395827,p3032160750395827⟩) (.leaf ⟨3180879470060417,p3180879470060417⟩))) (.branch 3191058482291513 (.leaf ⟨3190011470686087,p3190011470686087⟩) (.branch 3272479568771011 (.leaf ⟨3191058482291513,p3191058482291513⟩) (.leaf ⟨3272479568771011,p3272479568771011⟩)))))))
private def grp29 : PrimeIndex := (.branch 7875984144467111 (.branch 5424981452373667 (.branch 3888106863258851 (.branch 3856630358089051 (.branch 3679307876928679 (.leaf ⟨3321447535094893,p3321447535094893⟩) (.branch 3854191374096841 (.leaf ⟨3679307876928679,p3679307876928679⟩) (.leaf ⟨3854191374096841,p3854191374096841⟩))) (.branch 3875204937839329 (.leaf ⟨3856630358089051,p3856630358089051⟩) (.branch 3880085398580173 (.leaf ⟨3875204937839329,p3875204937839329⟩) (.leaf ⟨3880085398580173,p3880085398580173⟩)))) (.branch 4500529681039333 (.branch 3970766561612789 (.leaf ⟨3888106863258851,p3888106863258851⟩) (.branch 4227679402337047 (.leaf ⟨3970766561612789,p3970766561612789⟩) (.leaf ⟨4227679402337047,p4227679402337047⟩))) (.branch 4577867739602939 (.leaf ⟨4500529681039333,p4500529681039333⟩) (.branch 4592966450040403 (.leaf ⟨4577867739602939,p4577867739602939⟩) (.leaf ⟨4592966450040403,p4592966450040403⟩))))) (.branch 6322997982126713 (.branch 5693749887567229 (.branch 5491605491323631 (.leaf ⟨5424981452373667,p5424981452373667⟩) (.branch 5611694589863093 (.leaf ⟨5491605491323631,p5491605491323631⟩) (.leaf ⟨5611694589863093,p5611694589863093⟩))) (.branch 5981962715907821 (.leaf ⟨5693749887567229,p5693749887567229⟩) (.branch 6223894834930181 (.leaf ⟨5981962715907821,p5981962715907821⟩) (.leaf ⟨6223894834930181,p6223894834930181⟩)))) (.branch 6859831777360213 (.branch 6553059282010391 (.leaf ⟨6322997982126713,p6322997982126713⟩) (.branch 6618526164861733 (.leaf ⟨6553059282010391,p6553059282010391⟩) (.leaf ⟨6618526164861733,p6618526164861733⟩))) (.branch 7243153249078807 (.leaf ⟨6859831777360213,p6859831777360213⟩) (.branch 7401686000628011 (.leaf ⟨7243153249078807,p7243153249078807⟩) (.leaf ⟨7401686000628011,p7401686000628011⟩)))))) (.branch 21324283165216579 (.branch 15308944329278449 (.branch 11682868941132997 (.branch 8482097212095811 (.leaf ⟨7875984144467111,p7875984144467111⟩) (.branch 9003207151747339 (.leaf ⟨8482097212095811,p8482097212095811⟩) (.leaf ⟨9003207151747339,p9003207151747339⟩))) (.branch 14026942377594001 (.leaf ⟨11682868941132997,p11682868941132997⟩) (.branch 15181814709556499 (.leaf ⟨14026942377594001,p14026942377594001⟩) (.leaf ⟨15181814709556499,p15181814709556499⟩)))) (.branch 17413770961942319 (.branch 16383641471997199 (.leaf ⟨15308944329278449,p15308944329278449⟩) (.branch 17187643809577937 (.leaf ⟨16383641471997199,p16383641471997199⟩) (.leaf ⟨17187643809577937,p17187643809577937⟩))) (.branch 18398342730160993 (.leaf ⟨17413770961942319,p17413770961942319⟩) (.branch 20529838264164787 (.leaf ⟨18398342730160993,p18398342730160993⟩) (.leaf ⟨20529838264164787,p20529838264164787⟩))))) (.branch 27670830137563051 (.branch 26073011633646559 (.branch 22338148681639057 (.leaf ⟨21324283165216579,p21324283165216579⟩) (.branch 25085077460030719 (.leaf ⟨22338148681639057,p22338148681639057⟩) (.leaf ⟨25085077460030719,p25085077460030719⟩))) (.branch 27066179250863537 (.leaf ⟨26073011633646559,p26073011633646559⟩) (.branch 27631598340250789 (.leaf ⟨27066179250863537,p27066179250863537⟩) (.leaf ⟨27631598340250789,p27631598340250789⟩)))) (.branch 29701075736700889 (.branch 27914949717323707 (.leaf ⟨27670830137563051,p27670830137563051⟩) (.branch 28243841078152853 (.leaf ⟨27914949717323707,p27914949717323707⟩) (.leaf ⟨28243841078152853,p28243841078152853⟩))) (.branch 29890648201804261 (.leaf ⟨29701075736700889,p29701075736700889⟩) (.branch 31347454380856303 (.leaf ⟨29890648201804261,p29890648201804261⟩) (.leaf ⟨31347454380856303,p31347454380856303⟩)))))))
private def grp30 : PrimeIndex := (.branch 74907974407410751 (.branch 53956222275176869 (.branch 44099770003001023 (.branch 35414119685390639 (.branch 33381032190434389 (.leaf ⟨31542337960835407,p31542337960835407⟩) (.branch 33872044697449393 (.leaf ⟨33381032190434389,p33381032190434389⟩) (.leaf ⟨33872044697449393,p33872044697449393⟩))) (.branch 37195755953493037 (.leaf ⟨35414119685390639,p35414119685390639⟩) (.branch 40301167776509753 (.leaf ⟨37195755953493037,p37195755953493037⟩) (.leaf ⟨40301167776509753,p40301167776509753⟩)))) (.branch 47866749275949271 (.branch 47029389225533443 (.leaf ⟨44099770003001023,p44099770003001023⟩) (.branch 47149053569043631 (.leaf ⟨47029389225533443,p47029389225533443⟩) (.leaf ⟨47149053569043631,p47149053569043631⟩))) (.branch 48127864981687093 (.leaf ⟨47866749275949271,p47866749275949271⟩) (.branch 52222128779397593 (.leaf ⟨48127864981687093,p48127864981687093⟩) (.leaf ⟨52222128779397593,p52222128779397593⟩))))) (.branch 59025936810322301 (.branch 55668816294712321 (.branch 54190287310300507 (.leaf ⟨53956222275176869,p53956222275176869⟩) (.branch 55454520667359553 (.leaf ⟨54190287310300507,p54190287310300507⟩) (.leaf ⟨55454520667359553,p55454520667359553⟩))) (.branch 57346992673056091 (.leaf ⟨55668816294712321,p55668816294712321⟩) (.branch 58977903375896467 (.leaf ⟨57346992673056091,p57346992673056091⟩) (.leaf ⟨58977903375896467,p58977903375896467⟩)))) (.branch 68442976633620607 (.branch 64642677954644017 (.leaf ⟨59025936810322301,p59025936810322301⟩) (.branch 66568822581160499 (.leaf ⟨64642677954644017,p64642677954644017⟩) (.leaf ⟨66568822581160499,p66568822581160499⟩))) (.branch 71708845912466201 (.leaf ⟨68442976633620607,p68442976633620607⟩) (.branch 72637626662086571 (.leaf ⟨71708845912466201,p71708845912466201⟩) (.leaf ⟨72637626662086571,p72637626662086571⟩)))))) (.branch 96232044353215483 (.branch 81761682285533819 (.branch 77039998929398783 (.branch 75497309323986731 (.leaf ⟨74907974407410751,p74907974407410751⟩) (.branch 75640651497017741 (.leaf ⟨75497309323986731,p75497309323986731⟩) (.leaf ⟨75640651497017741,p75640651497017741⟩))) (.branch 78713526501343267 (.leaf ⟨77039998929398783,p77039998929398783⟩) (.branch 80172185410172327 (.leaf ⟨78713526501343267,p78713526501343267⟩) (.leaf ⟨80172185410172327,p80172185410172327⟩)))) (.branch 83219165819836873 (.branch 82507743501537967 (.leaf ⟨81761682285533819,p81761682285533819⟩) (.branch 82612069174736911 (.leaf ⟨82507743501537967,p82507743501537967⟩) (.leaf ⟨82612069174736911,p82612069174736911⟩))) (.branch 83403725902989523 (.leaf ⟨83219165819836873,p83219165819836873⟩) (.branch 87686546870640667 (.leaf ⟨83403725902989523,p83403725902989523⟩) (.leaf ⟨87686546870640667,p87686546870640667⟩))))) (.branch 114209328997174109 (.branch 104993900674197991 (.branch 101321540584674229 (.leaf ⟨96232044353215483,p96232044353215483⟩) (.branch 102929858254167619 (.leaf ⟨101321540584674229,p101321540584674229⟩) (.leaf ⟨102929858254167619,p102929858254167619⟩))) (.branch 106155750096364469 (.leaf ⟨104993900674197991,p104993900674197991⟩) (.branch 112103519878715129 (.leaf ⟨106155750096364469,p106155750096364469⟩) (.leaf ⟨112103519878715129,p112103519878715129⟩)))) (.branch 120185709969127129 (.branch 114428945136732563 (.leaf ⟨114209328997174109,p114209328997174109⟩) (.branch 119709701245479497 (.leaf ⟨114428945136732563,p114428945136732563⟩) (.leaf ⟨119709701245479497,p119709701245479497⟩))) (.branch 120678026642556083 (.leaf ⟨120185709969127129,p120185709969127129⟩) (.branch 138774887386714151 (.leaf ⟨120678026642556083,p120678026642556083⟩) (.leaf ⟨138774887386714151,p138774887386714151⟩)))))))
private def grp31 : PrimeIndex := (.branch 55979394752338449131 (.branch 1316031328741571621 (.branch 352440454163974019 (.branch 247450036477456829 (.branch 173768999074787411 (.leaf ⟨142594089636029813,p142594089636029813⟩) (.leaf ⟨173768999074787411,p173768999074787411⟩)) (.branch 250350233318652287 (.leaf ⟨247450036477456829,p247450036477456829⟩) (.branch 327114620793306173 (.leaf ⟨250350233318652287,p250350233318652287⟩) (.leaf ⟨327114620793306173,p327114620793306173⟩)))) (.branch 373146152862801917 (.branch 361040967902871811 (.leaf ⟨352440454163974019,p352440454163974019⟩) (.branch 370152012946108103 (.leaf ⟨361040967902871811,p361040967902871811⟩) (.leaf ⟨370152012946108103,p370152012946108103⟩))) (.branch 612707498664776897 (.leaf ⟨373146152862801917,p373146152862801917⟩) (.branch 789239877145189453 (.leaf ⟨612707498664776897,p612707498664776897⟩) (.leaf ⟨789239877145189453,p789239877145189453⟩))))) (.branch 9859045756917865271 (.branch 2753583792317024873 (.branch 1469261893771970849 (.leaf ⟨1316031328741571621,p1316031328741571621⟩) (.branch 1542585342540497107 (.leaf ⟨1469261893771970849,p1469261893771970849⟩) (.leaf ⟨1542585342540497107,p1542585342540497107⟩))) (.branch 3747972175890519407 (.leaf ⟨2753583792317024873,p2753583792317024873⟩) (.branch 6762082459427420089 (.leaf ⟨3747972175890519407,p3747972175890519407⟩) (.leaf ⟨6762082459427420089,p6762082459427420089⟩)))) (.branch 22598363829012789371 (.branch 20574999892951086797 (.leaf ⟨9859045756917865271,p9859045756917865271⟩) (.branch 20874105900587600629 (.leaf ⟨20574999892951086797,p20574999892951086797⟩) (.leaf ⟨20874105900587600629,p20874105900587600629⟩))) (.branch 25179871601574049993 (.leaf ⟨22598363829012789371,p22598363829012789371⟩) (.branch 42125013688558618703 (.leaf ⟨25179871601574049993,p25179871601574049993⟩) (.leaf ⟨42125013688558618703,p42125013688558618703⟩)))))) (.branch 99078032195965698873119 (.branch 1310232410856882113483 (.branch 365950889340149876431 (.branch 110792600557811950103 (.leaf ⟨55979394752338449131,p55979394752338449131⟩) (.branch 161475359562772266589 (.leaf ⟨110792600557811950103,p110792600557811950103⟩) (.leaf ⟨161475359562772266589,p161475359562772266589⟩))) (.branch 582761260601051095427 (.leaf ⟨365950889340149876431,p365950889340149876431⟩) (.branch 595397275687696273879 (.leaf ⟨582761260601051095427,p582761260601051095427⟩) (.leaf ⟨595397275687696273879,p595397275687696273879⟩)))) (.branch 4097926686990155936971 (.branch 1500007727323274206031 (.leaf ⟨1310232410856882113483,p1310232410856882113483⟩) (.branch 1884215401191414435457 (.leaf ⟨1500007727323274206031,p1500007727323274206031⟩) (.leaf ⟨1884215401191414435457,p1884215401191414435457⟩))) (.branch 4232282829824487461873 (.leaf ⟨4097926686990155936971,p4097926686990155936971⟩) (.branch 12727221049676478766871 (.leaf ⟨4232282829824487461873,p4232282829824487461873⟩) (.leaf ⟨12727221049676478766871,p12727221049676478766871⟩))))) (.branch 328921214992911142382489 (.branch 197450218082444144327593 (.branch 132251605954629431850661 (.leaf ⟨99078032195965698873119,p99078032195965698873119⟩) (.branch 156820086112207781930987 (.leaf ⟨132251605954629431850661,p132251605954629431850661⟩) (.leaf ⟨156820086112207781930987,p156820086112207781930987⟩))) (.branch 203131046434112059388759 (.leaf ⟨197450218082444144327593,p197450218082444144327593⟩) (.branch 287276635322330329628003 (.leaf ⟨203131046434112059388759,p203131046434112059388759⟩) (.leaf ⟨287276635322330329628003,p287276635322330329628003⟩)))) (.branch 507318960380415093065149 (.branch 382697461788778628560559 (.leaf ⟨328921214992911142382489,p328921214992911142382489⟩) (.branch 385300567845047875887533 (.leaf ⟨382697461788778628560559,p382697461788778628560559⟩) (.leaf ⟨385300567845047875887533,p385300567845047875887533⟩))) (.branch 780826061589576150508973 (.leaf ⟨507318960380415093065149,p507318960380415093065149⟩) (.branch 786811005678699157902797 (.leaf ⟨780826061589576150508973,p780826061589576150508973⟩) (.leaf ⟨786811005678699157902797,p786811005678699157902797⟩)))))))
private def index : PrimeIndex := (.branch 5536837 (.branch 17021 (.branch 2153 (.branch 631 (.branch 239 grp0 grp1) (.branch 1231 grp2 grp3)) (.branch 5237 (.branch 3313 grp4 grp5) (.branch 9857 grp6 grp7))) (.branch 260671 (.branch 61297 (.branch 31547 grp8 grp9) (.branch 118253 grp10 grp11)) (.branch 1647083 (.branch 656347 grp12 grp13) (.branch 2942909 grp14 grp15)))) (.branch 131885313431 (.branch 398879947 (.branch 33343547 (.branch 13772183 grp16 grp17) (.branch 109326859 grp18 grp19)) (.branch 5712454981 (.branch 1731544117 grp20 grp21) (.branch 17108838293 grp22 grp23))) (.branch 301863144219163 (.branch 3640452531539 (.branch 566293153267 grp24 grp25) (.branch 30767153259797 grp26 grp27)) (.branch 31542337960835407 (.branch 3321447535094893 grp28 grp29) (.branch 142594089636029813 grp30 grp31)))))
private def knownPrime := index.test
private theorem knownPrime_sound {q : ℕ} (h : knownPrime q = true) : q.Prime :=
  PrimeIndex.sound index q h
end InfinitarySieve

namespace A340088
open OMA.S_oeis_a340088

private def componentIndices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  n.primeFactors.sigma (fun p => (n.factorization p).bitIndices.toFinset)

private def value (x : Σ _ : ℕ, ℕ) : ℕ := x.1 ^ (2 ^ x.2)

/-- The distinct prime powers indexed by set bits of the prime-factorization exponents. -/
def components (n : ℕ) : Finset ℕ := (componentIndices n).image value

private theorem value_injective (n : ℕ) : Set.InjOn value (componentIndices n) := by
  intro x hx y hy he
  obtain ⟨p,i⟩ := x
  obtain ⟨q,j⟩ := y
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hx).1
  have hq := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hy).1
  obtain ⟨hpq, hij⟩ := hp.pow_inj' hq (pow_ne_zero _ (by decide : 2 ≠ 0))
    (pow_ne_zero _ (by decide : 2 ≠ 0)) he
  have ij : i = j := Nat.pow_right_injective (by decide : 2 ≤ 2) hij
  cases hpq
  cases ij
  rfl

private theorem prod_components_map {n : ℕ} (f : ℕ → ℕ) :
    ∏ x ∈ components n, f x = ∏ p ∈ n.primeFactors, ∏ i ∈ (n.factorization p).bitIndices.toFinset,
      f (p ^ (2 ^ i)) := by
  rw [components, Finset.prod_image (value_injective n)]
  exact Finset.prod_sigma _ _ _

theorem prod_components {n : ℕ} (hn : n ≠ 0) : ∏ x ∈ components n, x = n := by
  rw [prod_components_map (fun x => x)]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply Finset.prod_congr rfl
  intro p _
  rw [Finset.prod_pow_eq_pow_sum]
  simp

theorem iphi_components (n : ℕ) : ∏ x ∈ components n, (x-1) = iphi n := by
  rw [prod_components_map (fun x => x-1), iphi]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨by have := Nat.ge_two_pow_of_testBit h; have : i < 2^i := Nat.lt_two_pow_self; omega, h⟩
  · exact And.right

theorem component_isFermi {n x : ℕ} (hx : x ∈ components n) : IsFermiDiracPrime x := by
  obtain ⟨⟨p,i⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨p,i,Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hp).1,rfl⟩

theorem component_gt_one {n x : ℕ} (hx : x ∈ components n) : 1 < x := by
  obtain ⟨p,i,hp,rfl⟩ := component_isFermi hx
  exact one_lt_pow₀ hp.one_lt (by positivity)

theorem component_odd {n x : ℕ} (hn : Odd n) (hx : x ∈ components n) : Odd x := by
  have dvd : x ∣ n := by
    rw [← prod_components (by grind : n ≠ 0)]
    exact Finset.dvd_prod_of_mem _ hx
  exact Odd.of_dvd_nat hn dvd

theorem iphi_pos (n : ℕ) : 0 < iphi n := by
  rw [← iphi_components]
  exact Finset.prod_pos (fun x hx => Nat.sub_pos_of_lt (component_gt_one hx))

theorem a_eq_one_iff_dvd (n : ℕ) : a n = 1 ↔ iphi n ∣ n-1 := by
  rw [a, Nat.div_eq_iff_eq_mul_left (Nat.gcd_pos_of_pos_right _ (iphi_pos n))
    (Nat.gcd_dvd_right _ _), one_mul]
  constructor
  · intro h
    simpa only [← h] using Nat.gcd_dvd_left (n-1) (iphi n)
  · intro h
    exact (Nat.gcd_eq_right h).symm

/-- The conjectural condition expressed in the same component set for both products. -/
theorem a_eq_one_iff_component_dvd {n : ℕ} (hn : n ≠ 0) :
    a n = 1 ↔ (∏ x ∈ components n, (x-1)) ∣ (∏ x ∈ components n, x) - 1 := by
  rw [iphi_components, prod_components hn, a_eq_one_iff_dvd]

theorem components_of_fermi {n : ℕ} (h : IsFermiDiracPrime n) : components n = {n} := by
  obtain ⟨p, k, hp, rfl⟩ := h
  ext y
  simp only [components, componentIndices,
    Nat.primeFactors_prime_pow (pow_ne_zero _ (by decide : 2 ≠ 0)) hp,
    Finset.mem_image, Finset.mem_sigma, Finset.mem_singleton, List.mem_toFinset]
  constructor
  · rintro ⟨⟨q,i⟩,⟨rfl,hi⟩,rfl⟩
    simp only [Nat.factorization_pow_self hp, Nat.bitIndices_two_pow, List.mem_singleton] at hi
    simp [value, hi]
  · rintro rfl
    exact ⟨⟨p,k⟩,⟨rfl, by simp only [Nat.factorization_pow_self hp, Nat.bitIndices_two_pow, List.mem_singleton]⟩, rfl⟩

theorem card_components_one_iff {n : ℕ} (hn : n ≠ 0) :
    (components n).card = 1 ↔ IsFermiDiracPrime n := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have eq := prod_components hn
    rw [hx, Finset.prod_singleton] at eq
    exact component_isFermi (by rw [hx, eq]; simp : n ∈ components n)
  · intro h
    simp [components_of_fermi h]

/-- On squarefree inputs the infinitary totient is exactly Euler's totient. -/
theorem iphi_eq_totient_of_squarefree {n : ℕ} (hn : Squarefree n) : iphi n = Nat.totient n := by
  rw [iphi, Nat.totient_eq_prod_factorization hn.ne_zero, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.prod_range_succ, show (1 : ℕ).testBit 1 = false by decide]

/-- One component for each set bit of a prime exponent. -/
theorem card_components_bits (n : ℕ) : (components n).card =
    ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
  rw [components, Finset.card_image_of_injOn (value_injective n), componentIndices, Finset.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => List.toFinset_card_of_nodup Nat.bitIndices_sorted.nodup)

theorem card_components_squarefree {n : ℕ} (hn : Squarefree n) :
    (components n).card = n.primeFactors.card := by
  rw [card_components_bits]
  refine Eq.trans (b := ∑ _ ∈ n.primeFactors, 1) ?_ (by simp)
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  decide

end A340088

namespace InfinitarySieve

inductive Factors : ℕ → List ℕ → Prop
  | nil (lo) : Factors lo []
  | cons {lo t l} : lo ≤ t → Odd t → IsPrimePow t → Factors (t+2) l → Factors lo (t::l)

def weight (l : List ℕ) : ℕ := (l.map (·-1)).prod

theorem Factors.lower {lo l} (h : Factors lo l) : ∀ t ∈ l, lo ≤ t := by
  induction h with
  | nil => simp
  | cons h _ _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h
    · have := ih _ hi
      omega

theorem ratio_bound (l : List ℕ) (x : ℕ) (hx : 0 < x) (hl : ∀ t ∈ l, x ≤ t) :
    l.prod * (x-1)^l.length ≤ weight l * x^l.length := by
  induction l with
  | nil => simp [weight]
  | cons t l ih =>
    have ht := hl t (by simp)
    have H : t * (x-1) ≤ (t-1)*x := by
      have h1 : x-1+1=x := by omega
      have h2 : t-1+1=t := by omega
      nlinarith only [congrArg (t * ·) h1, congrArg (· * x) h2, ht]
    have H' := Nat.mul_le_mul H (ih (fun i hi => hl i (by simp [hi])))
    simpa [weight,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H'

theorem cutoff {l : List ℕ} {A C x : ℕ} (hx : 1 < x)
    (hl : ∀ t ∈ l, x ≤ t) (hc : A*x^l.length ≤ C*(x-1)^l.length)
    (he : A*l.prod = C*weight l+1) : False := by
  have h := Nat.mul_le_mul (ratio_bound l x (by omega) hl) hc
  have h' : A*l.prod * (x^l.length * (x-1)^l.length) ≤
      C*weight l * (x^l.length * (x-1)^l.length) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hp : 0 < x^l.length * (x-1)^l.length := by
    have : 0 < x-1 := by omega
    positivity
  exact (not_lt_of_ge h') (Nat.mul_lt_mul_of_pos_right (by omega) hp)

theorem weight_le (l : List ℕ) : weight l ≤ l.prod := by
  induction l with
  | nil => simp [weight]
  | cons t l ih => exact Nat.mul_le_mul (Nat.sub_le t 1) ih

theorem prefix_excess {A C t : ℕ} {l : List ℕ} (hA : 1 < A) (hC : C ≤ A)
    (ht : 1 < t) (hl : ∀ u ∈ l, 0 < u) :
    A*(t::l).prod ≠ C*weight (t::l)+1 := by
  have hpos := List.prod_pos hl
  have hle := Nat.mul_le_mul (Nat.le_refl (t-1)) (weight_le l)
  have H : weight (t::l) < (t::l).prod := by
    change (t-1)*weight l < t*l.prod
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right (by omega) hpos)
  have hB := Nat.mul_le_mul_left A (show weight (t::l)+1 ≤ (t::l).prod by omega)
  have hD := Nat.mul_le_mul_right (weight (t::l)) hC
  rw [Nat.mul_add,Nat.mul_one] at hB
  omega

/-- A bounded search certificate. A false result leaves the branch undecided. -/
def step (next : ℕ → ℕ → ℕ → ℕ → Bool) (r A C lo : ℕ) : Bool :=
    if A*lo^r ≤ C*(lo-1)^r then true else
    match r with
    | 0 => decide (A ≠ C+1)
    | 1 =>
      if A < C then
        let t := (C-1)/(C-A)
        decide (t < lo ∨ ¬Odd t ∨ ¬IsPrimePow t ∨ A*t ≠ C*(t-1)+1)
      else decide (2 ≤ A)
    | s+2 =>
      if C ≤ A ∧ 1 < A then true else
      (decide (¬(A*lo).Coprime (C*(lo-1))) || !decide (IsPrimePow lo) || next (s+1) (A*lo) (C*(lo-1)) (lo+2)) &&
        next (s+2) A C (lo+2)



def divList : List ℕ → List ℕ
  | [] => [1]
  | p::ps => divList ps ++ (divList ps).map (p*·)

theorem divList_complete (ps : List ℕ) (good : ∀ p ∈ ps, p.Prime) {v : ℕ} (dv : v ∣ ps.prod) :
    v ∈ divList ps := by
  induction ps generalizing v with
  | nil => simpa [divList] using Nat.eq_one_of_dvd_one (by simpa using dv)
  | cons p ps ih =>
    have pp := good p (by simp)
    have rest {z : ℕ} (hz : z ∣ ps.prod) : z ∈ divList ps := ih (fun q hq => good q (by simp [hq])) hz
    simp only [List.prod_cons] at dv
    simp only [divList,List.mem_append,List.mem_map]
    by_cases hp : p ∣ v
    · obtain ⟨v,rfl⟩ := hp
      exact Or.inr ⟨v,rest (Nat.dvd_of_mul_dvd_mul_left pp.pos dv),rfl⟩
    · exact Or.inl (rest ((pp.coprime_iff_not_dvd.mpr hp).symm.dvd_of_dvd_mul_left dv))

-- A product of two distinct small primes cannot divide a prime power.
private def passes (t : ℕ) : Bool :=
  decide (([3,5,7,11,13,17,19,23,29,31].filter (fun p : ℕ => t%p == 0)).length ≤ 1)

private theorem passes_of_primepow {t : ℕ} (ht : IsPrimePow t) : passes t = true := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).1 ht
  have only (q : ℕ) (hq : q ∈ [3,5,7,11,13,17,19,23,29,31]) (hd : p^k%q = 0) : q=p := by
    have h : q.Prime := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with h|h|h|h|h|h|h|h|h|h <;> subst q <;> decide
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hd))
  let qs : List ℕ := [3,5,7,11,13,17,19,23,29,31]
  let good := qs.filter (fun q => p^k%q == 0)
  have sub : good.toFinset ⊆ {p} := by
    intro q h
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,good] at h
    exact Finset.mem_singleton.mpr (only _ h.1 h.2)
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup ((by decide : qs.Nodup).filter _),Finset.card_singleton] at bound
  simpa [passes,good,qs] using bound

def okDiv (A C lo K u : ℕ) : Bool :=
  let D := C-A
  let x := (u+C)/D
  let y := (K/u+C)/D
  decide (x<lo ∨ y<x+2 ∨ ¬Odd x ∨ ¬Odd y ∨ A*x*y ≠ C*(x-1)*(y-1)+1) ||
    !passes x || !passes y

theorem pair_sound_aux {A C lo x y : ℕ} (hA : A<C) (hC : 2≤C) (hx : 3≤x) (hy : x+2≤y)
    (lower : lo≤x) (ox : Odd x) (oy : Odd y) (px : IsPrimePow x) (py : IsPrimePow y)
    (eq : A*x*y=C*(x-1)*(y-1)+1) (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime)
    (fac : ps.prod=C*C-(C-A)*(C+1)) (cert : (divList ps).all (okDiv A C lo ps.prod) = true) : False := by
  let D := C-A
  have hD : D+A=C := Nat.sub_add_cancel hA.le
  have id1 : D*x*y+C+1=C*x+C*y := by
    zify [show 1≤x by omega,show 1≤y by omega] at eq
    zify at hD ⊢
    linear_combination (x:ℤ)*y*hD - eq
  have posU : C<D*x := by
    by_contra! h
    have := Nat.mul_le_mul_right y h
    have hc := Nat.mul_le_mul_left C hx
    omega
  have posV : C<D*y := posU.trans_le (Nat.mul_le_mul_left _ (by omega))
  let u := D*x-C
  let v := D*y-C
  have eu : u+C=D*x := Nat.sub_add_cancel posU.le
  have ev : v+C=D*y := Nat.sub_add_cancel posV.le
  have prod : u*v+(C-A)*(C+1)=C*C := by
    change u*v+D*(C+1)=C*C
    zify at eu ev id1 ⊢
    linear_combination (v:ℤ)*eu + ((D:ℤ)*x-C)*ev + (D:ℤ)*id1
  have fu : u*v=ps.prod := by omega
  have m := divList_complete ps primes (show u ∣ ps.prod from ⟨v,fu.symm⟩)
  have out := List.all_eq_true.mp cert u m
  have u0 : 0<u := by omega
  have d0 : 0<D := by omega
  have xv : (u+C)/D=x := by rw [eu,Nat.mul_div_cancel_left _ d0]
  have yv : (ps.prod/u+C)/D=y := by rw [←fu,Nat.mul_div_cancel_left _ u0,ev,Nat.mul_div_cancel_left _ d0]
  simp [okDiv,show C-A=D from rfl,xv,yv,not_lt.mpr lower,not_lt.mpr hy,ox,oy,eq,
    passes_of_primepow px,passes_of_primepow py] at out


private inductive Residual
  | none
  | entry (a c : ℕ) (fs : List ℕ) (l r : Residual)
private def Residual.get : Residual → ℕ → ℕ → List ℕ
  | .none, _, _ => []
  | .entry a c fs l r, x, y => if x=a ∧ y=c then fs else
      if x<a ∨ (x=a ∧ y<c) then l.get x y else r.get x y
private def nodes0 : Residual := (.entry 20355 20416 [415567619] (.entry 10557 11264 [3821,31121] (.entry 8019 8320 [23,389,7457] (.entry 5049 5120 [3257,7937] (.none) (.none)) (.entry 8613 8960 [97,795589] (.none) (.none))) (.entry 19035 19136 [7,11,29,157,1039] (.entry 18285 18304 [10151,32971] (.none) (.none)) (.none))) (.entry 23055 23296 [537089039] (.entry 21465 21632 [7,7,11,379,2273] (.entry 20445 20608 [17,619,40039] (.none) (.none)) (.none)) (.entry 28635 28864 [826520411] (.entry 23895 24128 [576538327] (.none) (.none)) (.none))))
private def nodes1 : Residual := (.entry 38985 39424 [13,6911,17107] (.entry 36915 37312 [47,2273,12893] (.entry 36045 36608 [7,188504971] (.entry 33615 34112 [103,227,49043] (.none) (.none)) (.entry 36105 36736 [1326352649] (.none) (.none))) (.entry 38715 39424 [397,3844583] (.entry 37365 38272 [7,11,1973,9413] (.none) (.none)) (.none))) (.entry 43335 44096 [17,112405847] (.entry 43125 43648 [457,4118861] (.entry 41595 42688 [43,2297,17977] (.none) (.none)) (.none)) (.entry 47265 47872 [19,37,167,19273] (.entry 46905 48256 [2263446329] (.none) (.none)) (.none))))
private def nodes2 : Residual := (.entry 91545 91648 [23,4219,86461] (.entry 80835 80896 [6539228099] (.entry 68595 68608 [4706165747] (.entry 67065 67072 [2731,1647083] (.none) (.none)) (.entry 74715 74752 [37717,148079] (.none) (.none))) (.entry 90015 90112 [1637,4955059] (.entry 88485 88576 [19,412507751] (.none) (.none)) (.none))) (.entry 106845 107008 [149,3251,23603] (.entry 99195 99328 [9852840827] (.entry 97665 97792 [9550855553] (.none) (.none)) (.none)) (.entry 119085 119296 [14206363949] (.entry 114495 114688 [13131202367] (.none) (.none)) (.none))))
private def nodes3 : Residual := (.entry 149685 150016 [22455144629] (.entry 142035 142336 [181,4591,24329] (.entry 129795 130048 [16879579907] (.entry 128265 128512 [16483591433] (.none) (.none)) (.none)) (.entry 145095 145408 [1399,15080753] (.entry 143565 143872 [110083,187631] (.none) (.none)) (.none))) (.entry 157335 157696 [41507,597757] (.entry 152745 153088 [19,1230706643] (.entry 151215 151552 [47,487594369] (.none) (.none)) (.none)) (.entry 168045 168448 [28306843757] (.entry 166515 166912 [8443,3291881] (.none) (.none)) (.none))))
private def nodes4 : Residual := (.entry 306153 315392 [541,11981,14897] (.entry 189465 189952 [277,129925109] (.entry 183345 183808 [43,3797,206407] (.entry 174165 174592 [149,4931,41387] (.none) (.none)) (.entry 185895 186368 [139,249243733] (.none) (.none))) (.entry 285039 292864 [18749,4452379] (.entry 232551 232960 [19,50119,56891] (.none) (.none)) (.none))) (.entry 359397 372736 [5657,23680429] (.entry 353133 358400 [126562861933] (.entry 328779 332800 [17,127,50679781] (.none) (.none)) (.none)) (.entry 404811 412160 [166846894411] (.entry 376893 382720 [31,523,8896841] (.none) (.none)) (.none))))
private def nodes5 : Residual := (.entry 473121 482560 [19,1621,7412879] (.entry 432837 450560 [83,32051,73309] (.entry 425007 432640 [7,2593,10130297] (.entry 419067 419840 [89,1976866163] (.none) (.none)) (.none)) (.entry 456489 465920 [379,561180331] (.entry 439263 465920 [71,3137,918889] (.none) (.none)) (.none))) (.entry 509949 512000 [13,19,1057060267] (.entry 508113 532480 [270559985873] (.entry 486243 512512 [2003,124416049] (.none) (.none)) (.none)) (.entry 569349 582400 [157,509,4149373] (.entry 540243 542720 [19,1979,7797683] (.none) (.none)) (.none))))
private def nodes6 : Residual := (.entry 752301 757760 [13,97,347,1302803] (.entry 661419 665600 [153841,2861659] (.entry 611523 627200 [3203,119746241] (.entry 572319 588800 [336981410719] (.none) (.none)) (.entry 645381 665600 [7,4723,12993121] (.none) (.none))) (.entry 739827 765440 [566293153267] (.entry 718443 742400 [151,491,7194023] (.none) (.none)) (.none))) (.entry 903771 911360 [13,1399,45288433] (.entry 873477 880640 [401,1918251317] (.entry 843183 849920 [43,16666002061] (.none) (.none)) (.none)) (.entry 994653 1003520 [31,32198521603] (.entry 964359 972800 [4157,225674387] (.none) (.none)) (.none))))
private def nodes7 : Residual := (.entry 16817301 16986112 [19,19867,756770837] (.entry 14735277 14909440 [219694728140717] (.entry 12552273 12615680 [60013,2638685941] (.entry 11686599 11714560 [47,127,173,4637,28591] (.none) (.none)) (.none)) (.entry 16226109 16400384 [947,281007833423] (.entry 15107067 15228928 [5,137,335860489799] (.none) (.none)) (.none))) (.entry 19048041 19382272 [379,974127470699] (.entry 18009783 18636800 [1493,330359,680509] (.entry 16891659 17145856 [31,5927,1576285411] (.none) (.none)) (.none)) (.entry 20237769 20500480 [47,284057,31075871] (.entry 19935963 20500480 [408696810197723] (.none) (.none)) (.none))))
private def nodes8 : Residual := (.entry 25072443 25088000 [31,20290885482853] (.entry 23658237 24014848 [5,3449,43451,758227] (.entry 22940361 23429120 [169409,3172632329] (.entry 21736863 22077440 [211,443,5134041791] (.none) (.none)) (.entry 23088159 23429120 [29,18652939567211] (.none) (.none))) (.entry 24798393 25231360 [2879,18541,11721667] (.entry 23881311 24494080 [584950741526111] (.none) (.none)) (.none))) (.entry 25410699 25862144 [1211719,542349469] (.entry 25368471 25772032 [509,1284473567779] (.entry 25075413 25093120 [7,308587,291291017] (.none) (.none)) (.none)) (.entry 25537383 26132480 [15383,22369,1939409] (.entry 25517187 26091520 [11,31,41,47620498847] (.none) (.none)) (.none))))
private def nodes9 : Residual := (.entry 28788939 29286400 [31,281,96788472349] (.entry 27247617 27754496 [756243876529153] (.entry 26759403 26790400 [211,733,4635207581] (.entry 25770879 26650624 [22637,30340151323] (.none) (.none)) (.entry 26929989 27688960 [7,1483,15749,4560901] (.none) (.none))) (.entry 28741581 28851200 [41,4365013,4633457] (.entry 28603773 28672000 [820127379387773] (.none) (.none)) (.none))) (.entry 29978667 30883840 [101,11489,797884463] (.entry 29111157 29818880 [11,53,223,6676938493] (.entry 28924803 29818880 [1051,1553,2441,216481] (.none) (.none)) (.none)) (.entry 30332907 30617600 [231529,4011250483] (.entry 30175497 30284800 [23,349,757,6521,23063] (.none) (.none)) (.none))))
private def nodes10 : Residual := (.entry 33011739 33972224 [4603,243641579617] (.entry 31282119 31383040 [397,2472866477987] (.entry 30731427 31539200 [47,1667,40841,302903] (.entry 30528333 30617600 [227,4117640036879] (.none) (.none)) (.entry 30870963 31842304 [29,547,4733,13092809] (.none) (.none))) (.entry 32789691 32972800 [839,1288638764269] (.entry 32410719 32614400 [883,1197119086693] (.none) (.none)) (.none))) (.entry 33591591 33779200 [1134697070519591] (.entry 33206679 33280000 [7,61,2588099009477] (.entry 33157701 34291712 [173,25219,260615123] (.none) (.none)) (.none)) (.entry 33766821 34150400 [83,91943,151108609] (.entry 33599313 33797120 [1135560013180753] (.none) (.none)) (.none))))
private def nodes11 : Residual := (.entry 37152027 37273600 [79,50683,345855311] (.entry 35275581 35476480 [7,178779063376283] (.entry 35179353 35276800 [23,619,2689,2917,11113] (.entry 34425567 34611200 [89,13387754880503] (.none) (.none)) (.none)) (.entry 36975609 37273600 [17,977,82979954201] (.entry 35666433 35840000 [271,2251,26561,78893] (.none) (.none)) (.none))) (.entry 38066193 38272000 [1456869338290193] (.entry 37888587 38205440 [1447550136996427] (.entry 37785231 37990400 [127,4481,2522419313] (.none) (.none)) (.none)) (.entry 38322801 38604800 [7,157,726601,1852699] (.entry 38077479 38604800 [7,631,332799062887] (.none) (.none)) (.none))))
private def nodes12 : Residual := (.entry 43070049 43264000 [17,677,161906560061] (.entry 40885911 41216000 [97,2060447,8431529] (.entry 40327551 40568320 [157,313,10253,3247087] (.entry 39904029 40140800 [229,6994670947801] (.none) (.none)) (.entry 40634649 41216000 [5869,285363382621] (.none) (.none))) (.entry 42925707 43264000 [7,127,421,4962040103] (.entry 42588909 42864640 [53,34444495320793] (.none) (.none)) (.none))) (.entry 45042723 45260800 [7,7,3149563,13209929] (.entry 43649793 44395520 [19695449,98391017] (.entry 43314777 43688960 [197,9605977458821] (.none) (.none)) (.none)) (.entry 45822051 46592000 [2134940999422051] (.entry 45743643 46161920 [17,79,7933,198198857] (.none) (.none)) (.none))))
private def nodes13 : Residual := (.entry 48025791 48455680 [607,147583,25977311] (.entry 46357839 47104000 [9743,224123950273] (.entry 46260423 46592000 [107,1323281,15222469] (.entry 46117269 46592000 [19,83,1362521113997] (.none) (.none)) (.none)) (.entry 47785221 48256000 [1784929,1291885349] (.entry 47255967 47756800 [1078001,2093498767] (.none) (.none)) (.none))) (.entry 49372983 49753600 [53,3677,9433,1336271] (.entry 48988071 49254400 [2412878043996071] (.entry 48379221 48742400 [1669,480101,2942909] (.none) (.none)) (.none)) (.entry 50623947 51151360 [2589483737090507] (.entry 49533363 50176000 [2485386021245363] (.none) (.none)) (.none))))
private def nodes14 : Residual := (.entry 53030241 53580800 [173,16424293274117] (.entry 52275861 53248000 [11519,241651623019] (.entry 51583257 52183040 [17,1069,83903,1765363] (.entry 51009453 51968000 [14387,184253788319] (.none) (.none)) (.entry 51634341 52049920 [281,2017,4741835533] (.none) (.none))) (.entry 52616817 53043200 [23,83,163,8969345551] (.entry 52527717 53580800 [2814477097980517] (.none) (.none)) (.none))) (.entry 54906093 55244800 [3933073,771222941] (.entry 53911737 54579200 [7,1031,253153,1610537] (.entry 53462673 54046720 [97,888989,33508261] (.none) (.none)) (.none)) (.entry 55675917 56243200 [83,257,8737,16802111] (.entry 55459107 56053760 [1256389,2474306503] (.none) (.none)) (.none))))
private def nodes15 : Residual := (.entry 58225959 58839040 [421,1594331,5104129] (.entry 57804219 58880000 [17,167,727,8147,202409] (.entry 57504249 58240000 [367,12517,729046091] (.entry 56878767 57241600 [23,1929163,73377883] (.none) (.none)) (.none)) (.entry 58193883 59392000 [7,37,937,1741,8180261] (.entry 57905199 58777600 [43,79,107,6397,1463773] (.none) (.none)) (.none))) (.entry 58973211 59494400 [5087,689714134853] (.entry 58851441 59238400 [7,66809,7454652607] (.entry 58474251 59763200 [13,137,421,4660714451] (.none) (.none)) (.none)) (.entry 59925987 61235200 [7,524225685404741] (.entry 59800059 60569600 [23,157481115340733] (.none) (.none)) (.none))))
private def nodes16 : Residual := (.entry 62796789 63232000 [3970766561612789] (.entry 61763823 62720000 [4817,58393,13772183] (.entry 61092009 61644800 [47,136361,587614927] (.entry 60920343 61734400 [1489,29663,85149049] (.none) (.none)) (.entry 61405641 62766080 [3854191374096841] (.none) (.none))) (.entry 62538993 63365120 [11044841,358791113] (.entry 61978851 62732800 [3888106863258851] (.none) (.none)) (.none))) (.entry 63326043 64030720 [43,24061,32069,122209] (.entry 63210807 63795200 [317,331,421,769,118709] (.entry 62941131 63531520 [2508769,1593907499] (.none) (.none)) (.none)) (.entry 64769463 65228800 [61,10663,6495318341] (.entry 64336437 65228800 [372473,11266826269] (.none) (.none)) (.none))))
private def nodes17 : Residual := (.entry 67448403 68096000 [4592966450040403] (.entry 65939049 67558400 [1381,3225732546229] (.entry 65432961 66483200 [2113,2058775500097] (.entry 65202489 65827840 [449,9559329650041] (.none) (.none)) (.entry 65603439 66560000 [7,11257,55413963361] (.none) (.none))) (.entry 67223277 68224000 [7,7,93596752021373] (.entry 66710061 68300800 [4133,68639,16061303] (.none) (.none)) (.none))) (.entry 69500673 70553600 [23,7919,26922166729] (.entry 69102099 70246400 [5827,118253,7044629] (.entry 67463847 68124160 [239,19229782035913] (.none) (.none)) (.none)) (.entry 70029927 71680000 [19,32833,8046694301] (.entry 69567201 70246400 [17,23,396413,31528547] (.none) (.none)) (.none))))
private def nodes18 : Residual := (.entry 74584719 75712000 [4371229,1291846811] (.entry 71986563 72716800 [59,4793,18510866849] (.entry 70976169 71818240 [7,17,42835155787231] (.entry 70495029 71418880 [89,4329379,13066399] (.none) (.none)) (.entry 71216739 72317440 [407843,12627928513] (.none) (.none))) (.entry 73397907 74547200 [22123,108887,2271407] (.entry 72202779 73472000 [43,857,16699,8620571] (.none) (.none)) (.none))) (.entry 75210201 76410880 [17,277,156241,7811029] (.entry 74648871 75980800 [19,263647,1132271747] (.entry 74632833 75212800 [7,43,163,211,542231981] (.none) (.none)) (.none)) (.entry 76605507 77209600 [17,19,43,425853592963] (.entry 76492053 77880320 [3253,1831302048481] (.none) (.none)) (.none))))
private def nodes19 : Residual := (.entry 122635161 122654720 [13,1157060102660797] (.entry 110456973 110489600 [1244713,9804948421] (.entry 86661333 88192000 [55841069,136867657] (.entry 84504875 87588864 [7401686000628011] (.none) (.none)) (.none)) (.entry 118394001 118476800 [14026942377594001] (.entry 114425487 114483200 [277,4762253,9930527] (.none) (.none)) (.none))) (.entry 125876619 125911040 [13,31,61,5351,120486683] (.entry 125634267 125788160 [419,8501,31547,140639] (.entry 125067215 131383296 [31,530056223287889] (.none) (.none)) (.none)) (.entry 127997199 128000000 [16383641471997199] (.entry 126331029 126464000 [6983,2287888765763] (.none) (.none)) (.none))))
private def nodes20 : Residual := (.entry 136507437 136514560 [379,123269,398879947] (.entry 134116587 134144000 [523,2549,44537,303013] (.entry 131056893 131072000 [167,102861611253179] (.entry 130299543 130457600 [37,6088079,75462341] (.none) (.none)) (.entry 132935121 133038080 [3581,76541,64523401] (.none) (.none))) (.entry 135600993 135680000 [18398342730160993] (.entry 134661879 134881280 [19,12448679,76792619] (.none) (.none)) (.none))) (.entry 138842451 138936320 [5821,3313908126031] (.entry 137902743 137912320 [271,6089,11525524657] (.entry 137176281 137216000 [521,36128177684561] (.none) (.none)) (.none)) (.entry 142083909 142192640 [61297,329596654357] (.entry 139298049 139310080 [372719,52065020431] (.none) (.none)) (.none))))
private def nodes21 : Residual := (.entry 148203297 148520960 [34649,635264969993] (.entry 145325367 145448960 [31,307,9377,236858003] (.entry 143689491 143974400 [739,27994057175569] (.entry 143295669 143360000 [953,21555999063773] (.none) (.none)) (.none)) (.entry 146628009 146800640 [1481,3577967,4062127] (.entry 145870659 146186240 [21324283165216579] (.none) (.none)) (.none))) (.entry 150051231 150241280 [83,9050087,30012211] (.entry 149415057 149504000 [22338148681639057] (.entry 149065191 149094400 [1231,18054252813161] (.none) (.none)) (.none)) (.entry 150460497 150492160 [23,149,6607273180091] (.entry 150142113 150425600 [23,173,9817,578191291] (.none) (.none)) (.none))))
private def nodes22 : Residual := (.entry 157437027 157480960 [103,4441,35437,1529537] (.entry 153474453 153681920 [41,151,2917,1306055519] (.entry 151855803 151889920 [17,17,31,3469,4493,165181] (.entry 151808283 151961600 [677,34075376038079] (.none) (.none)) (.entry 153251109 153287680 [709,833099,39771139] (.none) (.none))) (.entry 156352383 156753920 [41,92489,6463220527] (.entry 154110627 154419200 [2273,1577231,6638029] (.none) (.none)) (.none))) (.entry 160320897 160563200 [83,223,1390763209733] (.entry 158594139 158720000 [67,375702414059017] (.entry 158291199 158474240 [25085077460030719] (.none) (.none)) (.none)) (.entry 161653833 161792000 [44053,593700700261] (.entry 161047953 161484800 [761,34174502602073] (.none) (.none)) (.none))))
private def nodes23 : Residual := (.entry 168015573 168243200 [13,73,1136461,26209957] (.entry 166834107 167321600 [27914949717323707] (.entry 166107051 166584320 [27670830137563051] (.entry 166016169 166400000 [797,34661343188477] (.none) (.none)) (.none)) (.entry 167204169 167265280 [15583,16103,111453841] (.entry 167167341 167444480 [1647083,16994437127] (.none) (.none)) (.none))) (.entry 170772327 171253760 [89,328600034856383] (.entry 169984683 170393600 [523,867641,63829481] (.entry 169529679 169594880 [768059,37433798141] (.none) (.none)) (.none)) (.entry 172074969 172605440 [29701075736700889] (.entry 171257031 171499520 [8093,3629123762867] (.none) (.none)) (.none))))
private def nodes24 : Residual := (.entry 178042887 178626560 [5237,552841,10984691] (.entry 176971311 177049600 [103,26357,11541562741] (.entry 175286133 175800320 [13,443,5350817550347] (.entry 172785393 172856320 [7589,87797,44825801] (.none) (.none)) (.entry 176952303 177152000 [31347454380856303] (.none) (.none))) (.entry 177921711 178380800 [1060963,29914160197] (.entry 177437007 177766400 [31542337960835407] (.none) (.none)) (.none))) (.entry 183071691 183296000 [53,369013,1715760419] (.entry 180860229 181207040 [1021,9857,3256474217] (.entry 179761923 179845120 [3461,2184631,4275793] (.none) (.none)) (.none)) (.entry 185858739 186368000 [84859,102673,3975577] (.entry 185343147 185436160 [139,257,829,5881,197341] (.none) (.none)) (.none))))
private def nodes25 : Residual := (.entry 193341357 193986560 [73,467,1100162058887] (.entry 190924371 191027200 [3313,6397,1720912511] (.entry 188827551 189440000 [31,271,4258003959151] (.entry 188133759 188231680 [79,9139153,49048577] (.none) (.none)) (.entry 189978723 190668800 [101,389,505313,1824539] (.none) (.none))) (.entry 192319677 192424960 [10705183,3456933539] (.entry 191402541 192081920 [59,59,10561610907061] (.none) (.none)) (.none))) (.entry 195110289 195220480 [31,173,223,2203,14457007] (.entry 193947237 194293760 [6619,157247,36204929] (.entry 193795767 194355200 [109,1459,3761,62973137] (.none) (.none)) (.none)) (.entry 196461639 197181440 [223,673,258121315321] (.entry 195310467 195584000 [23,3404657,487817797] (.none) (.none)) (.none))))
private def nodes26 : Residual := (.entry 203520141 204308480 [1103,37697996968547] (.entry 199296207 199413760 [17,17,137516975749103] (.entry 198279279 199024640 [19,97,443,48334264751] (.entry 197976339 198410240 [467,2591,10771,3013957] (.none) (.none)) (.entry 198370161 198656000 [109056307,361349323] (.none) (.none))) (.entry 202368969 203079680 [29,1417138809163421] (.entry 200691513 200811520 [40301167776509753] (.none) (.none)) (.none))) (.entry 205156017 205967360 [7621,5544606115837] (.entry 204822783 205291520 [9419,1831979,2436823] (.entry 204489549 204800000 [109,1923751,199721911] (.none) (.none)) (.none)) (.entry 206272737 206402560 [336223,126627925439] (.entry 205701309 206336000 [173,245338643313233] (.none) (.none)) (.none))))
private def nodes27 : Residual := (.entry 211853961 211993600 [39527539,1136212499] (.entry 210578643 211435520 [37,1203346077911959] (.entry 210154527 210575360 [13,61,55805000224759] (.entry 209669823 210329600 [44099770003001023] (.none) (.none)) (.none)) (.entry 211638933 212480000 [7,18503,347194975973] (.entry 211396581 212172800 [219959,203913477059] (.none) (.none)) (.none))) (.entry 218515671 219054080 [47866749275949271] (.entry 216698031 217579520 [47149053569043631] (.entry 216637443 217088000 [47029389225533443] (.none) (.none)) (.none)) (.entry 218909493 219852800 [48127864981687093] (.entry 218830491 218982400 [136526699,350993809] (.none) (.none)) (.none))))
private def nodes28 : Residual := (.entry 224695647 225689600 [2777,18261242597111] (.entry 221757129 222679040 [7,80141,88024614827] (.entry 220424193 221265920 [19,9283,276523366729] (.entry 219788019 220160000 [151489097,319419227] (.none) (.none)) (.entry 221621103 221777920 [967,50827990952729] (.none) (.none))) (.entry 224483589 225443840 [139,71789,5071661579] (.entry 221938893 222494720 [619,2452759,32524273] (.none) (.none)) (.none))) (.entry 226816227 227778560 [41,61,20657286513287] (.entry 225807021 225971200 [67,761580350800463] (.entry 225786231 226795520 [25409561,2015277071] (.none) (.none)) (.none)) (.entry 227202327 227368960 [131,3449,114335069573] (.entry 226846521 227840000 [7,197,9241,4055821739] (.none) (.none)) (.none))))
private def nodes29 : Residual := (.entry 232269147 233308160 [54190287310300507] (.entry 229512393 230297600 [34372607,1537740599] (.entry 228967101 229376000 [1439,2161,16889060819] (.entry 228785337 229376000 [19,19,145368048363217] (.none) (.none)) (.none)) (.entry 231754149 232816640 [53956222275176869] (.entry 229724451 230727680 [23,2304512592065237] (.none) (.none)) (.none))) (.entry 233965611 234905600 [13,4227679402337047] (.entry 233420319 233431040 [7,13,239,293,8550477127] (.entry 232844733 233369600 [71,58403,13104401641] (.none) (.none)) (.none)) (.entry 235086489 235520000 [97,107,53377,99941483] (.entry 234965313 236011520 [55454520667359553] (.none) (.none)) (.none))))
private def nodes30 : Residual := (.entry 238479417 239452160 [47,109,1229,18061,502171] (.entry 237691773 238776320 [19,307,9730013175061] (.entry 236969469 237153280 [1439,39053569724131] (.entry 236934423 237977600 [181,311519808518683] (.none) (.none)) (.entry 237449421 238284800 [37,89381,17108838293] (.none) (.none))) (.entry 238449123 238469120 [23,16931,146021710951] (.entry 238146183 238592000 [23,2470424960603921] (.none) (.none)) (.none))) (.entry 242569107 243138560 [58977903375896467] (.entry 242054109 243200000 [53,1237,52541,17089609] (.entry 239760081 239948800 [23,107,23376734548421] (.none) (.none)) (.none)) (.entry 243945999 244142080 [2801,467713,45461503] (.entry 243114399 244244480 [7349,1136203,7111337] (.none) (.none)) (.none))))
private def nodes31 : Residual := (.entry 247840263 249036800 [31,37,199,5449,49625179] (.entry 245992329 246026240 [7,29,3528011,84503953] (.entry 245901447 246579200 [53,101,248887,45511177] (.entry 245447037 246579200 [23,37039,71043957221] (.none) (.none)) (.none)) (.entry 247052619 248176640 [7,13,23,67,74611,5860079] (.entry 246736611 246937600 [17,17,23,31,199,613,2423929] (.none) (.none)) (.none))) (.entry 249657903 250880000 [459649,136265225647] (.entry 249052023 249651200 [13,149,503,63815492593] (.entry 248506731 248545280 [509,1608569,75437311] (.none) (.none)) (.none)) (.entry 251021133 251064320 [7,9003207151747339] (.entry 250384959 250880000 [89,337,19157,109326859] (.none) (.none)) (.none))))
private def nodes32 : Residual := (.entry 255928761 257146880 [641,2207,46520030503] (.entry 253959651 255180800 [643,3836321,26271617] (.entry 253626417 254873600 [64642677954644017] (.entry 253323477 254259200 [53,3001,404958250409] (.none) (.none)) (.entry 253713141 253926400 [22511,2861910378331] (.none) (.none))) (.entry 255625821 256901120 [89,223,162751,20330693] (.entry 255108447 255324160 [212253359,306875473] (.none) (.none)) (.none))) (.entry 257291991 258252800 [32826077,2024194883] (.entry 256504347 257024000 [28409,698239,3323597] (.entry 256171113 256901120 [9319,490559,14395793] (.none) (.none)) (.none)) (.entry 258776397 259420160 [2039,32923891276763] (.entry 257899059 258119680 [66568822581160499] (.none) (.none)) (.none))))
private def nodes33 : Residual := (.entry 265229019 266240000 [7559,25577,365241733] (.entry 262229913 263475200 [271,254948630156503] (.entry 261048447 262184960 [68442976633620607] (.entry 259564041 260096000 [2131,54499,581307889] (.none) (.none)) (.entry 261593739 262922240 [433,4297,160183,230773] (.none) (.none))) (.entry 264804903 266117120 [7,281,39133,915485213] (.entry 263017557 263782400 [569,4597,26524291049] (.none) (.none)) (.none))) (.entry 266440779 267223040 [47,269,1723339,3267787] (.entry 265683429 266240000 [23,71549,42983954527] (.entry 265259313 265932800 [257,31481,8718884089] (.none) (.none)) (.none)) (.entry 267056757 267059200 [239,298409890707163] (.entry 267046659 268451840 [13,13,13185097,32172403] (.none) (.none)) (.none))))
private def nodes34 : Residual := (.entry 270984879 272384000 [431,171257413643009] (.entry 269510571 269516800 [72637626662086571] (.entry 267666201 267904000 [71708845912466201] (.entry 267561657 268943360 [159113,452250482609] (.none) (.none)) (.entry 268621947 268697600 [7,1429,7215642553849] (.none) (.none))) (.entry 270456813 270699520 [17,17,191,73939,17938273] (.entry 270076059 271278080 [127,1663,5107,67926457] (.none) (.none)) (.none))) (.entry 273287223 274104320 [109,3947,400033,435257] (.entry 271742229 272445440 [1609,46013008791661] (.entry 271651347 272998400 [107,1019,680164565659] (.none) (.none)) (.none)) (.entry 274642731 274892800 [75497309323986731] (.entry 273650751 273735680 [74907974407410751] (.none) (.none)) (.none))))
private def nodes35 : Residual := (.entry 279497493 280985600 [2357,2693,55337,223589] (.entry 276872013 276889600 [23,23,101,1434857117497] (.entry 276165153 276254720 [113,79657,8475712073] (.entry 276038037 276290560 [713287,106922884931] (.none) (.none)) (.none)) (.entry 277433343 277688320 [77039998929398783] (.entry 276892209 278282240 [39563,42899,45400417] (.none) (.none)) (.none))) (.entry 281466603 282214400 [127,206699,3025965311] (.entry 281072781 282521600 [23203,1046389,3270643] (.entry 280133667 280985600 [78713526501343267] (.none) (.none)) (.none)) (.entry 283014567 283279360 [80172185410172327] (.entry 282557187 284057600 [61,1315778957384767] (.none) (.none)) (.none))))
private def nodes36 : Residual := (.entry 286980111 287866880 [82612069174736911] (.entry 285805179 286074880 [81761682285533819] (.entry 284409873 284677120 [10329941,7837894093] (.entry 284041593 284672000 [19092419,4235120147] (.none) (.none)) (.entry 285071589 286208000 [194003,420559317863] (.none) (.none))) (.entry 286687269 286720000 [13,6322997982126713] (.entry 286495407 287989760 [82507743501537967] (.none) (.none)) (.none))) (.entry 288131283 289464320 [83403725902989523] (.entry 287676873 289280000 [83219165819836873] (.entry 287101287 287744000 [53,21001,220687,336317] (.none) (.none)) (.none)) (.entry 290403333 291307520 [1423,1901519,31264229] (.entry 290160981 290816000 [29,5011,37483,15491753] (.none) (.none)) (.none))))
private def nodes37 : Residual := (.entry 294553611 296222720 [79,1104474327019909] (.entry 292781709 293063680 [206249,416019884101] (.entry 292645089 294010880 [13,6618526164861733] (.entry 292584501 294072320 [7,31,37,3061,32189,108761] (.none) (.none)) (.none)) (.entry 294048711 294092800 [14143,6114516633977] (.entry 293765967 293888000 [367,641,1097,2971,112603] (.none) (.none)) (.none))) (.entry 297249777 298188800 [3677,139393,172933157] (.entry 296977131 298188800 [29,59,79,661,29833,33223] (.entry 295280667 296960000 [87686546870640667] (.none) (.none)) (.none)) (.entry 298362933 298654720 [79,89,12673517026483] (.entry 298138401 298188800 [12680183,7011060647] (.none) (.none)) (.none))))
private def nodes38 : Residual := (.entry 302339169 304087040 [91453,1005296961013] (.entry 301309173 301445120 [23,25325071,155934461] (.entry 299915649 301568000 [46679,1937594259431] (.entry 299758239 300052480 [2539,2895359,12234979] (.none) (.none)) (.entry 300915351 301752320 [601,643,2677,87773041] (.none) (.none))) (.entry 301672701 303104000 [197,274187,1692834859] (.entry 301430349 303165440 [13,53,401,4093,6091,13267] (.none) (.none)) (.none))) (.entry 302702697 304271360 [23,41,97671008791399] (.entry 302548851 302848000 [199,4206379,109460831] (.entry 302399757 303104000 [1913,47913526369589] (.none) (.none)) (.none)) (.entry 303944157 304245760 [23,1973,2037808701023] (.entry 303863967 303923200 [10271,8991462293377] (.none) (.none)) (.none))))
private def nodes39 : Residual := (.entry 307398267 308264960 [10181,9307544885567] (.entry 305499843 305643520 [31,3012066044316893] (.entry 305459451 306176000 [1907,3877,12649641509] (.entry 304914159 306176000 [421,947,234162131057] (.none) (.none)) (.none)) (.entry 306734769 307041280 [12809,1902293,3865157] (.entry 305701803 307404800 [1549,109481,554138687] (.none) (.none)) (.none))) (.entry 309337083 311091200 [96232044353215483] (.entry 308882673 310169600 [881,108746895720833] (.entry 308307087 310108160 [23,43,733,131885313431] (.none) (.none)) (.none)) (.entry 309525381 309836800 [6373,759263,19819519] (.entry 309397671 311214080 [13,2083,3555851823649] (.none) (.none)) (.none))))
private def nodes40 : Residual := (.entry 316501911 316825600 [239,3109,134951581861] (.entry 315305001 317112320 [53,1886549063639717] (.entry 313578243 315269120 [1733,85627,666220613] (.entry 311366781 311521280 [103,859,1096300486753] (.none) (.none)) (.entry 313608537 315330560 [31,3190011470686087] (.none) (.none))) (.entry 316456173 318341120 [31,103,829,38058604729] (.entry 316133037 316211200 [13,97,1723,15683,2933713] (.none) (.none)) (.none))) (.entry 317897217 318223360 [17,17,4969,70445287097] (.entry 317789109 318832640 [101321540584674229] (.entry 317122641 318033920 [401,1601,157095949441] (.none) (.none)) (.none)) (.entry 319292523 319621120 [67,1277,671903,1775219] (.entry 318909987 319078400 [13,29,67,4028555698793] (.none) (.none)) (.none))))
private def nodes41 : Residual := (.entry 325948293 326041600 [7,15181814709556499] (.entry 323938791 324116480 [104993900674197991] (.entry 322060563 323993600 [3583,20521,1419151141] (.entry 321212331 322273280 [2423,2879,14839573843] (.none) (.none)) (.entry 323605557 324546560 [61,1721722464267097] (.none) (.none))) (.entry 325695843 327680000 [2647,40318856755669] (.entry 324635553 325713920 [2593,40778371977601] (.none) (.none)) (.none))) (.entry 330855921 330956800 [47,47,67,71,607,17166931] (.entry 330573177 332595200 [5021,71171,307673647] (.entry 326877309 327680000 [79,107,599,21154220047] (.none) (.none)) (.none)) (.entry 332996697 333824000 [29,1909307,2007630199] (.entry 331850277 332200960 [15907,664099,10435709] (.none) (.none)) (.none))))
private def nodes42 : Residual := (.entry 336056391 336896000 [23,5536837,889034141] (.entry 334905219 336035840 [107,1051777164354377] (.entry 333996399 334192640 [7,7,149,15288198648419] (.entry 333299637 335360000 [7,569,28063109782139] (.none) (.none)) (.entry 334640889 334996480 [112103519878715129] (.none) (.none))) (.entry 335814039 337879040 [29,5167,757222727213] (.entry 335763549 335872000 [2179,4649,18773,593003] (.none) (.none)) (.none))) (.entry 340903431 343040000 [193,605924937658567] (.entry 339025203 339230720 [7,7,239,757,88337,146857] (.entry 338217363 338329600 [114428945136732563] (.none) (.none)) (.none)) (.entry 343124991 343244800 [7,631,691,1459,26448167] (.entry 341266959 343408640 [27579569,4249305791] (.none) (.none)) (.none))))
private def nodes43 : Residual := (.entry 346568409 346787840 [120185709969127129] (.entry 345235473 346112000 [53,2254530943964141] (.entry 344690181 346849280 [31,3856630358089051] (.entry 344408031 344780800 [269,17465033,25275203] (.none) (.none)) (.none)) (.entry 346295763 347340800 [31,3880085398580173] (.entry 345803337 346178560 [119709701245479497] (.none) (.none)) (.none))) (.entry 349052517 351272960 [283,1621,33461,7987799] (.entry 348593949 348974080 [61,11079269,179999821] (.entry 347198643 347576320 [120678026642556083] (.none) (.none)) (.none)) (.entry 351384561 351769600 [1187,104133451111003] (.entry 350486433 350617600 [13,13,2647,274703554031] (.none) (.none)) (.none))))
private def nodes44 : Residual := (.entry 357474249 358400000 [337,457,594857,1398473] (.entry 356111019 358400000 [10663,23977,499205269] (.entry 352940247 353075200 [2506759,49711379633] (.entry 352778679 353853440 [23,3631,1494760685423] (.none) (.none)) (.entry 354175173 354565120 [24334159,5160571307] (.none) (.none))) (.entry 357201603 359505920 [71,377617,4789713749] (.entry 356444253 358707200 [13,137,173,414974765581] (.none) (.none)) (.none))) (.entry 361654821 361902080 [701,186709888675721] (.entry 361151703 361553920 [32297,4042970366719] (.entry 359140419 359383040 [23,5611694589863093] (.none) (.none)) (.none)) (.entry 362755503 362905600 [1607,14173,5780028973] (.entry 362547009 362951680 [510241,257891949089] (.none) (.none)) (.none))))
private def nodes45 : Residual := (.entry 371752821 372736000 [359,16091,97931,244939] (.entry 368128233 368542720 [23,31,677,1013,16301,17021] (.entry 366653331 367616000 [115903,1162934789677] (.entry 365337621 365747200 [17,17,462357134723189] (.none) (.none)) (.none)) (.entry 371712429 371978240 [47,149,11273,1751463071] (.entry 371318607 373760000 [7,120167,164989487903] (.none) (.none)) (.none))) (.entry 373136247 375603200 [23,37,83,875929,2265271] (.entry 372570759 372736000 [773,196003,916574761] (.entry 372314151 372736000 [138774887386714151] (.none) (.none)) (.none)) (.entry 376500069 376929280 [31,4577867739602939] (.entry 375104763 375531520 [23,10459,585572907079] (.none) (.none)) (.none))))
private def nodes46 : Residual := (.entry 387662517 388111360 [661,75407,3018540751] (.entry 381648861 384204800 [5197,846179,33343547] (.entry 380194749 382730240 [53,81967,33495308519] (.entry 379932201 380108800 [13,37,347,10069,85931647] (.none) (.none)) (.entry 380685987 381122560 [139,563543,1852207711] (.none) (.none))) (.entry 384839829 385024000 [829,178736514259001] (.entry 381770037 382054400 [14731921,9900740197] (.none) (.none)) (.none))) (.entry 394342047 394649600 [73,5351,398406983489] (.entry 389313243 389611520 [73,210421,9874588951] (.entry 389070891 391700480 [7,19,1307,10949,80072089] (.none) (.none)) (.none)) (.entry 397108899 397312000 [23,6859831777360213] (.entry 394639047 395100160 [3637,42871033987211] (.none) (.none)) (.none))))
private def nodes47 : Residual := (.entry 421647039 421888000 [41,241,18003018519319] (.entry 409428459 409763840 [7,31,127,251,24253503431] (.entry 406914057 407244800 [15877,2084107,5008063] (.entry 402016527 402227200 [1553,104122332265759] (.none) (.none)) (.none)) (.entry 416739411 416972800 [173768999074787411] (.entry 411942861 412282880 [23,229,269,119871705307] (.none) (.none)) (.none))) (.entry 432058077 432435200 [127,619,2376669519529] (.entry 429008481 429260800 [7,353,6779,10993822709] (.entry 427029273 427397120 [7,26073011633646559] (.none) (.none)) (.none)) (.entry 439601283 439992320 [7,27631598340250789] (.entry 433916109 434176000 [541,37579,9266785331] (.none) (.none)) (.none))))
private def nodes48 : Residual := (.entry 462230901 462663680 [7,7,13,113,2971026377321] (.entry 453546621 453836800 [23,149,60063071819423] (.entry 448638993 448921600 [883,16091,14175023281] (.entry 446185179 446464000 [7,13,23,47,173,1913,2393,2557] (.none) (.none)) (.entry 451092807 451379200 [42924691,4743514877] (.none) (.none))) (.entry 459716499 460144640 [2711,7130533,10942913] (.entry 457202097 457625600 [7,7,419,2131,4782169577] (.none) (.none)) (.none))) (.entry 475630947 475955200 [13,17413770961942319] (.entry 470723319 471040000 [37,2557,2343640797191] (.entry 464745303 465182720 [29,938983,7939311749] (.none) (.none)) (.none)) (.entry 482992389 483328000 [41,5693749887567229] (.entry 482346117 482816000 [13,1789,2282537,4387013] (.none) (.none)) (.none))))
private def nodes49 : Residual := (.entry 502622901 502988800 [23,59,101,1844587943893] (.entry 497715273 498073600 [7,35414119685390639] (.entry 494918127 495411200 [13,1759,662567,16183043] (.entry 487900017 488243200 [22766977,10463131121] (.none) (.none)) (.entry 497432529 497930240 [7,47,752847108049481] (.none) (.none))) (.entry 500169087 500531200 [250350233318652287] (.entry 499946931 500449280 [182141,1373650532591] (.none) (.none)) (.none))) (.entry 515033343 515563520 [7,13,2917938497076013] (.entry 512518941 513044480 [31,8482097212095811] (.entry 510004539 510525440 [7,37195755953493037] (.none) (.none)) (.none)) (.entry 527161041 527564800 [59,163,1721,3049,5511137] (.entry 524707227 525107200 [101,49927,54639683401] (.none) (.none)) (.none))))
private def nodes50 : Residual := (.entry 547720569 548311040 [13,9323,2477918421911] (.entry 540177363 540753920 [421,64301,103357,104399] (.entry 537662961 538234880 [29,941,10604601095449] (.entry 534522483 534937600 [823,7276813,47745017] (.none) (.none)) (.entry 539430111 539852800 [13,53,503,19141,43899413] (.none) (.none))) (.entry 545206167 545792000 [7,859,391889,126279731] (.entry 544337739 544768000 [17205043,17235515273] (.none) (.none)) (.none))) (.entry 559060623 559513600 [23,67,639689,317320427] (.entry 557778177 558387200 [19069,16333116286933] (.entry 552749373 553349120 [281,525257,2072284189] (.none) (.none)) (.none)) (.entry 572864589 573501440 [73,4500529681039333] (.entry 561514437 561971200 [37,47,269,15121,44611067] (.none) (.none)) (.none))))
private def nodes51 : Residual := (.entry 600523011 601210880 [361040967902871811] (.entry 588506391 589004800 [5331857,65011700263] (.entry 586052577 586547200 [57127417,6017207081] (.entry 583598763 584089600 [7,41,192347,6174851567] (.none) (.none)) (.none)) (.entry 598008609 598691840 [7,307,166599755447821] (.entry 593414019 593920000 [352440454163974019] (.none) (.none)) (.none))) (.entry 608066217 608768000 [47,7875984144467111] (.entry 605683089 606208000 [13,28243841078152853] (.entry 603037413 603729920 [7,87517,96211,6176917] (.none) (.none)) (.none)) (.entry 610590717 611123200 [373146152862801917] (.entry 608136903 608665600 [370152012946108103] (.none) (.none)) (.none))))
private def nodes52 : Residual := (.entry 633210237 633958400 [7,57346992673056091] (.entry 623152629 623882240 [8893,43716839991193] (.entry 620638227 621363200 [7,331,863,21863,8821399] (.entry 617952159 618496000 [7,3137,600307,28993843] (.none) (.none)) (.entry 622859787 623411200 [23,41,18233,39659,569447] (.none) (.none))) (.entry 628181433 628920320 [103,1693093,2265492787] (.entry 625667031 626401280 [13,2090327,14422426181] (.none) (.none)) (.none))) (.entry 638239041 638996480 [7,2530543,23023432441] (.entry 637582671 638156800 [13,1714477,18255296471] (.entry 635128857 635699200 [7,13,13,2007107,170042797] (.none) (.none)) (.none)) (.entry 647397927 647987200 [59,1223,19813,293433047] (.entry 642490299 643072000 [97,1530953,2782227139] (.none) (.none)) (.none))))
private def nodes53 : Residual := (.entry 663383061 664186880 [709,621453209491729] (.entry 658354257 659148800 [13,33381032190434389] (.entry 654759369 655360000 [95283431,4503438799] (.entry 653325453 654110720 [1329457,321444907549] (.none) (.none)) (.none)) (.entry 662120811 662732800 [1811,8539,28375938859] (.entry 659666997 660275200 [37,67,71,2474656173133] (.none) (.none)) (.none))) (.entry 675955071 676782080 [13158883,34765434037] (.entry 670926267 671744000 [521,865049317272227] (.entry 669482253 670105600 [7,13,53,93017583834811] (.none) (.none)) (.none)) (.entry 694020393 694681600 [1879,256584990442367] (.entry 678469473 679301120 [13,211,251,669411414341] (.none) (.none)) (.none))))
private def nodes54 : Residual := (.entry 767634813 768409600 [251,110711,21226722833] (.entry 740642859 741376000 [47,11682868941132997] (.entry 708743277 709427200 [86959,5782055434403] (.entry 703835649 704512000 [7,41801,355939,4761013] (.none) (.none)) (.entry 730827603 731545600 [13,919,44750457632249] (.none) (.none))) (.entry 755365743 756121600 [7,53,35843987,42949559] (.entry 745550487 746291200 [112068547,4964798621] (.none) (.none)) (.none))) (.entry 779903883 780697600 [419,839221,1731544117] (.entry 777450069 778240000 [311,5563,349716889033] (.entry 772542441 773324800 [7,101,1039,813297287917] (.none) (.none)) (.none)) (.entry 789719139 790528000 [7,353,1213,208284222793] (.entry 782357697 783155200 [612707498664776897] (.none) (.none)) (.none))))
private def nodes55 : Residual := (.entry 6389303375 6593052672 [42125013688558618703] (.entry 5661826625 5780865024 [31,166081,6357227460191] (.entry 4985787625 5080154112 [239,1381,10487,7317585661] (.entry 4140738875 4204265472 [3209,5424981452373667] (.none) (.none)) (.none)) (.entry 6168855875 6306398208 [31,3870259,324253215023] (.entry 6128293535 6306398208 [70489999,548268689393] (.none) (.none)) (.none))) (.entry 8461509875 8790736896 [11,6762082459427420089] (.entry 7378965685 7620231168 [41113,1367679913900669] (.entry 6661188625 6879707136 [881,3299,15767522479531] (.none) (.none)) (.none)) (.entry 302273937875 302707113984 [61,1500007727323274206031] (.entry 277429504625 277481521152 [32985195799,2333821555127] (.none) (.none)) (.none))))
private def nodes56 : Residual := (.entry 390835046875 390996688896 [54381391,2810064369862069] (.entry 363962496625 365771096064 [43,137,22598363829012789371] (.entry 343681326625 344749768704 [199,595397275687696273879] (.entry 334047770875 335290171392 [10243,522469,20928673407349] (.none) (.none)) (.entry 361569318565 365771096064 [132251605954629431850661] (.none) (.none))) (.entry 376968899125 382397054976 [967,7552771,19737278492257] (.entry 368525759875 369975361536 [97,307,15173,301758203853917] (.none) (.none)) (.none))) (.entry 410595666845 416222281728 [467,365950889340149876431] (.entry 401651670875 403609485312 [7879,20574999892951086797] (.entry 393010128875 399023013888 [156820086112207781930987] (.none) (.none)) (.none)) (.entry 413820372875 416572637184 [711379129,242326822676579] (.entry 413313343625 416222281728 [1319,21803,5981962715907821] (.none) (.none)) (.none))))
private def nodes57 : Residual := (.entry 469931609875 474030931968 [127,397,53681,82305056078513] (.entry 447365428055 454060670976 [203131046434112059388759] (.entry 443735098625 447053561856 [1868701,106155750096364469] (.entry 443059059625 445652140032 [197450218082444144327593] (.none) (.none)) (.entry 446299637875 454060670976 [11257,5304811,3393499890337] (.none) (.none))) (.entry 466419146375 474699792384 [829319,24863281,10737801169] (.entry 451340537375 454060670976 [235421539,870506531006741] (.none) (.none)) (.none))) (.entry 486266769625 495338913792 [41,251,691,33872044697449393] (.entry 483621399625 487694794752 [5081,205097,226331565354889] (.entry 475749103375 487694794752 [3067403,75640651497017741] (.none) (.none)) (.none)) (.entry 499229082625 509862739968 [4547,55979394752338449131] (.entry 494390700895 502935257088 [89,1583,1789,2896121,340631189] (.none) (.none)) (.none))))
private def nodes58 : Residual := (.entry 531719586125 548656644096 [167,523,3991223,836872211303] (.entry 517592359375 521328918528 [5167079,52222128779397593] (.entry 509648901125 510818254848 [107,701,3343,63929,16240575613] (.entry 508648363405 517124653056 [12601,20874105900587600629] (.none) (.none)) (.entry 512015037625 517124653056 [80909779,3272479568771011] (.none) (.none))) (.entry 530312180125 540630319104 [61463,109919,1954709,21710177] (.entry 522155622625 523431051264 [99257,2753583792317024873] (.none) (.none)) (.none))) (.entry 538664495005 548656644096 [2153,367213537,373814618549] (.entry 537381196625 548656644096 [877,12421,27066179250863537] (.entry 533479275875 538496335872 [287276635322330329628003] (.none) (.none)) (.none)) (.entry 540915704875 542350245888 [44767757,6553059282010391] (.entry 540257456375 554963042304 [19,41,179,92467261,23253393971] (.none) (.none)) (.none))))
private def nodes59 : Residual := (.entry 566921161625 580188635136 [328921214992911142382489] (.entry 549197182625 554963042304 [523,582761260601051095427] (.entry 549028172875 554963042304 [163,13109,142594089636029813] (.entry 545418124615 554963042304 [47,59,67,627617,932557,2783549] (.none) (.none)) (.none)) (.entry 559675787125 561269440512 [41,73,2521,12461723,3340798327] (.entry 552878655875 564135985152 [73,109,269,491,296777175594041] (.none) (.none)) (.none))) (.entry 592845787625 605414227968 [393649,159610853,5712454981] (.entry 585504885875 598534520832 [67,1436777611,3640452531539] (.entry 568648000375 580188635136 [107,1049,26518153,110843491141] (.none) (.none)) (.none)) (.entry 598379019875 605414227968 [1301,2053,11159,12154510068941] (.entry 594444472895 605414227968 [191,1884215401191414435457] (.none) (.none)) (.none))))
private def nodes60 : Residual := (.entry 622209394625 624333422592 [67,23431,247450036477456829] (.entry 616970092375 622231289856 [293,1310232410856882113483] (.entry 611703748565 624333422592 [119680381,3191058482291513] (.entry 605815448875 612771692544 [989909,307351423,1220136833] (.none) (.none)) (.entry 612454151855 624858955776 [382697461788778628560559] (.none) (.none))) (.entry 617690220875 632933056512 [11,67,34651,15308944329278449] (.entry 617139102125 624333422592 [385300567845047875887533] (.none) (.none)) (.none))) (.entry 654733630915 670580342784 [2719,161475359562772266589] (.entry 624237511625 632041242624 [31,12727221049676478766871] (.entry 623223453125 629939109888 [37,163,199,327114620793306173] (.none) (.none)) (.none)) (.entry 660067578625 668478210048 [71,89,23029,3032160750395827] (.entry 656727945965 670580342784 [113,600905603,6485621785919] (.none) (.none)) (.none))))
private def nodes61 : Residual := (.entry 695498782615 711046397952 [433,941,50377,260671,92425493] (.entry 680348748625 689499537408 [1637,39563,7243153249078807] (.entry 674940436625 681091006464 [4025029,114209328997174109] (.entry 672405290375 681091006464 [2753,2505379,66398248458253] (.none) (.none)) (.none)) (.entry 691503392125 697908068352 [366713,1316031328741571621] (.entry 682619357875 701061267456 [89,163,6007,5491605491323631] (.none) (.none)) (.none))) (.entry 711666990125 731542192128 [37,127,110792600557811950103] (.entry 709756445125 712622997504 [2909,5318264051,32693059219] (.entry 707728328125 716827262976 [507318960380415093065149] (.none) (.none)) (.none)) (.entry 716347825375 723133661184 [656347,789239877145189453] (.entry 713366493385 731542192128 [321143,2957753,549403880503] (.none) (.none)) (.none))))
private def nodes62 : Residual := (.entry 771106984375 781993377792 [6516571,50259823,1841101051] (.entry 750487794875 761322405888 [12109,2808571,16800358868933] (.entry 741192258625 748359254016 [149,229601,4897831,3310374811] (.entry 729530585875 739950723072 [73,1973,3747972175890519407] (.none) (.none)) (.entry 742882356125 751862808576 [144133181,3875204937839329] (.none) (.none))) (.entry 764515604125 775686979584 [571,536273,1883501,1028217427] (.entry 757782255685 775686979584 [421,81233,17187643809577937] (.none) (.none)) (.none))) (.entry 804739924625 817028923392 [352267,421409,1669433,2653067] (.entry 803556856375 807218970624 [59,7127,1542585342540497107] (.entry 799162602875 807218970624 [3329,28199159,6871895728541] (.none) (.none)) (.none)) (.entry 822316938625 826138165248 [29,6269,12379,301863144219163] (.entry 819781792375 832444563456 [1861,12953,21143,679463,1970627] (.none) (.none)) (.none))))
private def nodes63 : Residual := (.entry 916117349875 920734138368 [139,241,25179871601574049993] (.entry 884850546125 889202147328 [786811005678699157902797] (.entry 877076097625 891304280064 [916999,33203381,25675097219] (.entry 876738078125 890603569152 [780826061589576150508973] (.none) (.none)) (.none)) (.entry 903610628375 908121341952 [197,599,739,9817,958537117607] (.entry 893470043375 908121341952 [103,40351,102279257,1908731263] (.none) (.none)) (.none))) (.entry 1084958090125 1091006889984 [20053841,59025936810322301] (.entry 991157678875 996410916864 [241,4097926686990155936971] (.entry 985580357125 1002717315072 [59,118471,13025767,10854334031] (.none) (.none)) (.none)) (.entry 1103718172375 1109926084608 [833783,1469261893771970849] (.entry 1091211450875 1097313288192 [476029,584052169,4306797983] (.none) (.none)) (.none))))
private def residuals : Residual := (.entry 252293481 252907520 [13,13,23,457,4201,8550359] (.entry 60316839 60999680 [3679307876928679] (.entry 20645361 21432320 [307,521,2766403763] (.entry 172635 173056 [103,290053613] (.entry 65535 65536 [19,181,1248881] (.entry 30705 30976 [149,6383341] nodes0 nodes1) (.entry 122145 122368 [43,2179,159521] nodes2 nodes3)) (.entry 570537 573440 [327168734377] (.entry 408969 409600 [31,43,125666693] nodes4 nodes5) (.entry 3380195 3649536 [37,59,28349,199337] nodes6 nodes7))) (.entry 39269043 39569920 [7,839,264579071971] (.entry 30499173 31043584 [181,24499,213517259] (.entry 25650297 26378240 [11,443,138848694769] nodes8 nodes9) (.entry 34365789 35516416 [43,317,89542194787] nodes10 nodes11)) (.entry 50756409 51430400 [47,4133,13438398859] (.entry 46105389 46592000 [59,36409191250871] nodes12 nodes13) (.entry 56157057 56642560 [3180879470060417] nodes14 nodes15)))) (.entry 172620261 173158400 [29890648201804261] (.entry 130148073 130334720 [1039,3019949,5406083] (.entry 70462953 71680000 [23,41,43,2221,56082857] (.entry 64817577 65628160 [7,571,1064262775421] nodes16 nodes17) (.entry 78578181 79206400 [6223894834930181] nodes18 nodes19)) (.entry 150929757 151285760 [7,31,1447,40459,1797337] (.entry 143204787 143360000 [20529838264164787] nodes20 nodes21) (.entry 163018251 163072000 [223,162739,732519383] nodes22 nodes23))) (.entry 219242727 220160000 [78889,273433,2237671] (.entry 197855163 198533120 [13,19,4801,17377,1906237] (.entry 187464321 187781120 [5713151,6161619071] nodes24 nodes25) (.entry 206913069 207319040 [13,37,37,277,50789,171329] nodes26 nodes27)) (.entry 235934721 235950080 [55668816294712321] (.entry 228597633 228766720 [67,279941,2788195759] nodes28 nodes29) (.entry 244265571 244736000 [29,67,30767153259797] nodes30 nodes31))))) (.entry 444630087 445030400 [7,2609,10834687919249] (.entry 311225409 311296000 [71,151,1759249,5136721] (.entry 283708359 283811840 [29,409,6788617434539] (.entry 267289011 268574720 [13,59,331,282763193543] (.entry 259412571 260710400 [162577,415997066923] nodes32 nodes33) (.entry 274983687 275701760 [37,1229,89597,18607987] nodes34 nodes35)) (.entry 299340063 300032000 [4451,12433,28309,57329] (.entry 291433329 293027840 [41,2082879973153289] nodes36 nodes37) (.entry 304156809 305008640 [1097,3914087,21605911] nodes38 nodes39))) (.entry 351597213 351825920 [7,13,4943,275005419881] (.entry 333245583 333598720 [31,2447,1465524604639] (.entry 320364099 321290240 [102929858254167619] nodes40 nodes41) (.entry 344054007 344268800 [661,84809,2112909443] nodes42 nodes43)) (.entry 378892107 379904000 [23,23,29,9382871195927] (.entry 364623633 367001600 [97,5023,274648896943] nodes44 nodes45) (.entry 399562713 399769600 [1177801,135619706513] nodes46 nodes47)))) (.entry 313075865375 316466528256 [99078032195965698873119] (.entry 613044531 613580800 [123507511,3045582821] (.entry 532068669 532480000 [7,12289,3293490402203] (.entry 485446203 485785600 [71,3321447535094893] nodes48 nodes49) (.entry 575378991 576020480 [29,347,1764013,18670789] nodes50 nodes51)) (.entry 698928021 699596800 [13,17417,2159551485601] (.entry 650811051 651591680 [7,311,3169,3271,18791837] nodes52 nodes53) (.entry 3126680375 3153199104 [9859045756917865271] nodes54 nodes55))) (.entry 603449312375 605414227968 [853,500839,855157775778221] (.entry 503902569625 508716122112 [19661,537858619,24240877607] (.entry 428083326125 435141476352 [9016529083,20659480917431] nodes56 nodes57) (.entry 543450851125 548656644096 [37,71,709,4110797,38942925799] nodes58 nodes59)) (.entry 728516527375 731542192128 [1103,8007211,60342319893059] (.entry 664895378875 681091006464 [107,4232282829824487461873] nodes60 nodes61) (.entry 841077020875 845057359872 [61,537541351,21676054923073] nodes62 nodes63))))))
private def pairFactors := residuals.get
private def checkPair (A C lo : ℕ) : Bool :=
  let ps := pairFactors A C
  decide (A<C ∧ 2≤C) && ps.all knownPrime && (ps.prod == C*C-(C-A)*(C+1)) &&
    (divList ps).all (okDiv A C lo ps.prod)

def clear : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ => false
  | n+1 => fun r A C lo => if r=2 ∧ checkPair A C lo = true then true else step (clear n) r A C lo

theorem clear_sound (fuel r A C lo : ℕ) (hc : clear fuel r A C lo = true)
    (hlo : 1 < lo) (ho : Odd lo) (l : List ℕ) (hf : Factors lo l) (hl : l.length = r)
    (he : A*l.prod = C*weight l+1) : False := by
  induction fuel generalizing r A C lo l with
  | zero => simp [clear] at hc
  | succ fuel ih =>
    simp only [clear] at hc
    split at hc
    · rename_i done
      obtain ⟨rfl,check⟩ := done
      have lhs : 3≤lo := by obtain ⟨t,h⟩ := ho; omega
      cases hf with
      | nil => simp at hl
      | @cons lo x l hxl ox px F =>
        cases F with
        | nil => simp at hl
        | @cons _ y tail hyl oy py rest =>
          have hnil : tail=[] := by apply List.length_eq_zero_iff.mp; simpa using hl
          subst tail
          simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
          obtain ⟨⟨⟨⟨ac,c2⟩,primes⟩,fac⟩,checked⟩ := check
          exact pair_sound_aux ac c2 (lhs.trans hxl) hyl hxl ox oy px py
            (by simpa [weight,Nat.mul_assoc] using he) _ (fun p hp => knownPrime_sound (List.all_eq_true.mp primes p hp)) fac checked
    rename_i fallback
    change step (clear fuel) r A C lo = true at hc
    unfold step at hc
    split at hc
    · exact cutoff hlo hf.lower (by simpa [hl] using ‹A*lo^r ≤ C*(lo-1)^r›) he
    · cases hf with
      | nil =>
        simp at hl
        subst r
        simp [weight] at he
        simp [he] at hc
      | @cons lo t l ht hot hpt htail =>
        cases l with
        | nil =>
          simp at hl
          subst r
          simp [weight] at he
          change (if A < C then decide (((C-1)/(C-A)) < lo ∨ ¬Odd ((C-1)/(C-A)) ∨
            ¬IsPrimePow ((C-1)/(C-A)) ∨ A*((C-1)/(C-A)) ≠ C*(((C-1)/(C-A))-1)+1)
            else decide (2 ≤ A)) = true at hc
          split at hc
          · rename_i hlt
            have h₁ : t-1+1=t := by omega
            have h₂ : C-A+A=C := by omega
            have H : t*(C-A)=C-1 := by
              nlinarith only [congrArg (C * ·) h₁, congrArg (· * t) h₂, he, show C-1+1=C by omega]
            have H' : (C-1)/(C-A)=t := by rw [← H, Nat.mul_div_cancel _ (by omega)]
            simp [H',not_lt.mpr ht,hot,hpt,he] at hc
          · have ha : 2 ≤ A := of_decide_eq_true hc
            have h₁ : t-1+1=t := by omega
            have hca : C ≤ A := by omega
            have := Nat.mul_le_mul_right (t-1) hca
            nlinarith only [this,congrArg (A * ·) h₁,he,ha]
        | cons u us =>
          simp at hl
          subst r
          change (if C ≤ A ∧ 1 < A then true else _) = true at hc
          split at hc
          · rename_i cond
            exact prefix_excess cond.2 cond.1 (by omega)
              (fun i hi => by have := htail.lower i hi; omega) he
          · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hc
            by_cases eq : t = lo
            · subst t
              have common : (A*lo).Coprime (C*(lo-1)) := by
                apply Nat.Coprime.of_dvd (b₂ := C*weight (lo::u::us)) (a₂ := A*(lo::u::us).prod)
                · exact ⟨(u::us).prod, by simp [Nat.mul_assoc]⟩
                · exact ⟨weight (u::us), by simp [weight,Nat.mul_assoc]⟩
                · rw [he]
                  simp
              have yes := hc.1.resolve_left (by simp [common,hpt])
              exact ih _ _ _ _ yes (by omega) (ho.add_even (by decide)) _ htail rfl
                (by simpa [weight,Nat.mul_assoc] using he)
            · have advance : lo+2 ≤ t := by obtain ⟨a,ha⟩ := ho; obtain ⟨b,hb⟩ := hot; omega
              exact ih _ _ _ _ hc.2 (by omega) (ho.add_even (by decide)) _
                (.cons advance hot hpt htail) rfl he

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small_table : ∀ r : Fin 5, ∀ q : Fin 11, clear 1024 (r.val+2) 1 (q.val+2) 3 = true := by
  decide +kernel

theorem exclude_small {l : List ℕ} (hf : Factors 3 l) (hk : 2 ≤ l.length)
    (hk' : l.length ≤ 6) {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 12) :
    l.prod ≠ q * weight l + 1 := by
  intro h
  have v := small_table ⟨l.length-2, by omega⟩ ⟨q-2, by omega⟩
  simp only [Nat.sub_add_cancel hk,Nat.sub_add_cancel hq] at v
  exact clear_sound 1024 l.length 1 q 3 v (by decide) (by decide) l hf rfl (by simpa using h)

end InfinitarySieve

namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

private theorem factors_of_sorted {l : List ℕ} (hs : l.Pairwise (· < ·))
    (hp : ∀ t ∈ l, Odd t ∧ IsPrimePow t) {lo : ℕ} (hl : ∀ t ∈ l, lo ≤ t) : Factors lo l := by
  induction l generalizing lo with
  | nil => exact .nil _
  | cons t l ih =>
    obtain ⟨hot,hpt⟩ := hp t (by simp)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    apply Factors.cons (hl t (by simp)) hot hpt
    apply ih tail (fun j hj => hp j (List.mem_cons_of_mem t hj))
    intro j hj
    have hlt := head j hj
    obtain ⟨a, ha⟩ := hot
    obtain ⟨b, hb⟩ := (hp j (List.mem_cons_of_mem t hj)).1
    omega

theorem component_factors {n : ℕ} (hn : Odd n) : Factors 3 (components n).sort := by
  apply factors_of_sorted (components n).sortedLT_sort.pairwise
  · intro x hx
    have hmem : x ∈ components n := by simpa using hx
    obtain ⟨p,k,hp,he⟩ := component_isFermi hmem
    exact ⟨component_odd hn hmem, (isPrimePow_nat_iff x).2 ⟨p,2^k,hp,by positivity,he.symm⟩⟩
  · intro x hx
    have hmem : x ∈ components n := by simpa using hx
    have := component_gt_one hmem
    obtain ⟨b, hb⟩ := component_odd hn hmem
    omega

private theorem prod_minus_weight {l : List ℕ} (hl : ∀ t ∈ l, 2 ≤ t) :
    l.length + weight l ≤ l.prod := by
  induction l with
  | nil => simp [weight]
  | cons t l ih =>
    have ht := hl t (by simp)
    have htail := fun j (hj : j ∈ l) => hl j (List.mem_cons_of_mem t hj)
    have h := ih htail
    have hpos : 0 < l.prod := List.prod_pos (fun j hj => by have := htail j hj; omega)
    have hs : t-1+1=t := by omega
    change l.length+1 + (t-1)*weight l ≤ t*l.prod
    nlinarith only [h, hpos, Nat.mul_le_mul_left (t-1) h, congrArg (· * l.prod) hs,
      Nat.mul_le_mul_right l.length (show 1 ≤ t-1 by omega)]

theorem small_quotient_bounds {l : List ℕ} (hf : Factors 3 l) (hlo : 2 ≤ l.length)
    (hhi : l.length ≤ 6) {q : ℕ} (he : l.prod = q * weight l + 1) : 2 ≤ q ∧ q ≤ 12 := by
  constructor
  · have h := prod_minus_weight (fun t ht => (show 2 ≤ 3 by decide).trans (hf.lower t ht))
    by_contra! hq
    interval_cases q <;> simp_all <;> omega
  · by_contra! hq
    apply cutoff (x := 3) (A := 1) (C := q) (by decide) hf.lower _ (by simpa using he)
    generalize hk : l.length = k at hlo hhi ⊢
    have h : 3^k ≤ 12*2^k := by interval_cases k <;> decide
    simpa using (h.trans (Nat.mul_le_mul_right _ (by omega : 12 ≤ q)))

private theorem sorted_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    (s.sort.map f).prod = ∏ x ∈ s, f x := by
  simpa using (List.prod_toFinset f (s.sort_nodup (· ≤ ·))).symm

theorem small_components {n : ℕ} (hn : Odd n) (hc : (components n).card ≤ 6) :
    a n = 1 ↔ n = 1 ∨ IsFermiDiracPrime n := by
  have hn0 : n ≠ 0 := by obtain ⟨b,hb⟩ := hn; omega
  let l := (components n).sort
  have hp : l.prod = n := by
    simpa [l] using (sorted_prod (components n) id).trans (prod_components hn0)
  have hw : weight l = iphi n := (sorted_prod (components n) (·-1)).trans (iphi_components n)
  have hcard : l.length = (components n).card := by simp [l]
  constructor
  · intro ha
    by_cases hz : (components n).card = 0
    · have he := Finset.card_eq_zero.mp hz
      exact Or.inl (by simpa [he] using (prod_components hn0).symm)
    by_cases ho : (components n).card = 1
    · exact Or.inr ((card_components_one_iff hn0).1 ho)
    have hlo : 2 ≤ l.length := by omega
    have hhi : l.length ≤ 6 := by omega
    obtain ⟨q,hq⟩ := (a_eq_one_iff_dvd n).1 ha
    have he : l.prod = q * weight l + 1 := by rw [hp, hw, mul_comm q, ← hq]; omega
    have hf := component_factors hn
    obtain ⟨h1,h2⟩ := small_quotient_bounds hf hlo hhi he
    exact False.elim (exclude_small hf hlo hhi h1 h2 he)
  · rintro (rfl | hF)
    · exact (a_eq_one_iff_dvd _).2 (by simp)
    · apply (a_eq_one_iff_component_dvd hn0).2
      simp [components_of_fermi hF]


theorem seven_components {n : ℕ} (hn : Odd n) (hp : 2 ≤ n.primeFactors.card)
    (ha : a n = 1) :
    7 ≤ (components n).card := by
  by_contra! hc
  rcases (small_components hn (by omega)).1 ha with he | ⟨p,i,he,rfl⟩
  · simp [he] at hp
  · rw [Nat.primeFactors_prime_pow (pow_ne_zero _ (by decide : 2 ≠ 0)) he] at hp
    simp at hp

end A340088
 
namespace A340088
open OMA.S_oeis_a340088

theorem no_common {n t q : ℕ} (hn : n≠0) (h : a n=1) (hq : 1<q) (hd : q∣n)
    (ht : t ∈ components n) (hr : q∣t-1) : False := by
  have d : t-1 ∣ iphi n := iphi_components n ▸ Finset.dvd_prod_of_mem (fun x : ℕ => x-1) ht
  have d1 := hr.trans (d.trans ((a_eq_one_iff_dvd n).mp h))
  have diff := Nat.dvd_sub hd d1
  rw [show n-(n-1)=1 by omega] at diff
  have := Nat.eq_one_of_dvd_one diff
  omega

private theorem squares_mod_three (p k : ℕ) (h : ¬3∣p) :
    p^(2^(k+1))%3=1 := by
  induction k with
  | zero =>
    have h1 : p%3=1 ∨ p%3=2 := by omega
    change p^2%3=1
    rw [Nat.pow_mod]
    rcases h1 with h|h <;> rw [h]
  | succ k ih =>
    rw [pow_succ 2 (k+1),pow_mul,Nat.pow_mod,ih]

private theorem fourth_mod_five (k : ℕ) : 3^(2^(k+2))%5=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 3^(2^((k+2)+1))%5=1
    rw [pow_succ 2 (k+2),pow_mul,Nat.pow_mod,ih]

theorem prime_or_nine {n : ℕ} (hn : n≠0) (h : a n=1) (h3 : 3∣n) (h5 : 5∣n)
    {t : ℕ} (ht : t ∈ components n) : t.Prime ∨ t=9 := by
  obtain ⟨p,k,hp,e⟩ := component_isFermi ht
  subst t
  cases k with
  | zero => simpa using Or.inl hp
  | succ k =>
    by_cases eq : p=3
    · subst p
      cases k with
      | zero => exact Or.inr rfl
      | succ k =>
        have mod := fourth_mod_five k
        exact False.elim (no_common hn h (by decide : 1<5) h5 ht (show 5∣3^(2^(k+2))-1 from by omega))
    · have d : ¬3∣p := fun hd => eq ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
      have mod := squares_mod_three p k d
      exact False.elim (no_common hn h (by decide : 1<3) h3 ht (by omega))

theorem nine_of_not_squarefree {n : ℕ} (hn : n≠0) (h : a n=1) (h3 : 3∣n) (h5 : 5∣n)
    (hs : ¬Squarefree n) : 9 ∈ components n := by
  by_contra missing
  have pr : ∀ p ∈ components n, p.Prime := by
    intro p hp
    rcases prime_or_nine hn h h3 h5 hp with pp | rfl
    · exact pp
    · contradiction
  apply hs
  rw [← prod_components hn]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) (fun p hp => (pr p hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (pr p hp) (pr q hq)).mpr hpq

end A340088
namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem shape_table (q : Fin 17) :
    clear 1024 7 1 (q.val+2) 5 = true ∧
    clear 1024 6 3 (2*(q.val+2)) 7 = true ∧
    clear 1024 4 135 (64*(q.val+2)) 7 = true := by
  revert q
  decide +kernel

private theorem strip {n q : ℕ} (hn : Odd n) (eq : n=q*iphi n+1)
    (pre : Finset ℕ) (sub : pre ⊆ components n) (lo : ℕ)
    (low : ∀ x ∈ components n \ pre, lo ≤ x) :
    let s := components n \ pre
    Factors lo s.sort ∧ (∏ x ∈ pre, x)*s.sort.prod =
      ((∏ x ∈ pre, (x-1))*q) * weight s.sort + 1 := by
  classical
  let s := components n \ pre
  change Factors lo s.sort ∧ _
  constructor
  · apply factors_of_sorted s.sortedLT_sort.pairwise
    · intro x hx
      have h : x ∈ s := by simpa using hx
      have hm := (Finset.mem_sdiff.mp h).1
      obtain ⟨p,k,hp,he⟩ := component_isFermi hm
      exact ⟨component_odd hn hm,(isPrimePow_nat_iff x).2 ⟨p,2^k,hp,by positivity,he.symm⟩⟩
    · intro x hx; exact low x (show x ∈ s by simpa using hx)
  · have hn0 : n ≠ 0 := by obtain ⟨a,e⟩ := hn; omega
    have eq₁ := Finset.prod_sdiff (f:= (fun x : ℕ => x)) sub
    have eq₂ := Finset.prod_sdiff (f:= (fun x : ℕ => x-1)) sub
    rw [prod_components hn0] at eq₁
    rw [iphi_components] at eq₂
    have v₁ : s.sort.prod = ∏ x ∈ s, x := by simpa using (sorted_prod s id)
    have v₂ := sorted_prod s (·-1)
    change (∏ x ∈ pre, x)*s.sort.prod = ((∏ x ∈ pre, (x-1))*q) * weight s.sort + 1
    change (∏ x ∈ pre,x)*s.sort.prod = _ * (s.sort.map (·-1)).prod + 1
    rw [v₁,v₂]
    dsimp [s] at *
    nlinarith only [eq,eq₁,congrArg (q*·) eq₂]

private theorem unit_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x∈s, f x%3=1) :
    (∏ x∈s,f x)%3=1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s nx ih =>
    rw [Finset.prod_insert nx,Nat.mul_mod,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem mod_three_small {n q : ℕ} (hn : n≠0) (ha : a n=1) (eq : n=q*iphi n+1)
    (h3 : 3∈components n) (h5 : 5∈components n) (small : 2≤q ∧ q≤3) :
    9∈components n := by
  by_contra missing
  have rootdvd {x} (hx : x ∈ components n) : x∣n := by
    rw [←prod_components hn]
    exact Finset.dvd_prod_of_mem _ hx
  have h3d := rootdvd h3
  have h5d := rootdvd h5
  have units : ∀ x ∈ (components n).erase 3, (x-1)%3=1 := by
    intro x hx
    obtain ⟨h3x,hm⟩ := Finset.mem_erase.mp hx
    have pp : x.Prime := (prime_or_nine hn ha h3d h5d hm).resolve_right (by rintro rfl; contradiction)
    have nonzero : ¬3∣x := fun hd => h3x ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp hd).symm
    have nr : ¬3∣(x-1) := no_common hn ha (by decide : 1<3) h3d hm
    have pos := pp.one_lt
    omega
  have mod : iphi n %3 = 2 := by
    rw [←iphi_components,←Finset.mul_prod_erase _ (fun x : ℕ => x-1) h3,Nat.mul_mod,unit_prod _ _ units]
  have m := congrArg (·%3) eq
  change n%3=(q*iphi n+1)%3 at m
  rw [Nat.add_mod,Nat.mul_mod,mod,Nat.mod_eq_zero_of_dvd h3d] at m
  obtain ⟨q1,q2⟩ := small
  interval_cases q <;> contradiction

theorem impossible_seven {n : ℕ} (hn : Odd n) (ha : a n=1)
    (seven : (components n).card=7) : False := by
  have hn0 : n ≠ 0 := by obtain ⟨b,h⟩ := hn; omega
  obtain ⟨q,hq⟩ := (a_eq_one_iff_dvd n).1 ha
  have eq : n=q*iphi n+1 := by rw [mul_comm q,←hq]; omega
  have hf := component_factors hn
  have hl : (components n).sort.length=7 := by simpa using seven
  have e : (components n).sort.prod = q*weight (components n).sort+1 := by
    have v₁ := (sorted_prod (components n) id).trans (prod_components hn0)
    have v₂ := (sorted_prod (components n) (·-1)).trans (iphi_components n)
    simpa [weight] using (show ((components n).sort.map id).prod = q*((components n).sort.map (·-1)).prod+1 by rw [v₁,v₂]; exact eq)
  have qlo : 2≤q := by
    have h := prod_minus_weight (l:=(components n).sort) (fun t ht => (show 2≤3 by decide).trans (hf.lower t ht))
    by_contra! neg
    interval_cases q <;> simp only [zero_mul,one_mul,zero_add] at e <;> omega
  have qhi : q≤18 := by
    by_contra! bad
    apply cutoff (x:=3) (A:=1) (C:=q) (by decide) hf.lower _ (by simpa using e)
    rw [hl]
    omega
  have table := shape_table ⟨q-2,by omega⟩
  simp only [Nat.sub_add_cancel qlo] at table
  have bounds {x} (hx : x ∈ components n) : 1<x ∧ Odd x := ⟨component_gt_one hx,component_odd hn hx⟩
  have rootdvd {x} (hx : x ∈ components n) : x∣n := by
    rw [←prod_components hn0]
    exact Finset.dvd_prod_of_mem _ hx
  by_cases h3 : 3∈components n
  · by_cases h5 : 5∈components n
    · have q3 : q≤3 := by
        by_contra! big
        have t : ∀ j : Fin 15, clear 1024 7 1 (j.val+4) 3 = true := by decide +kernel
        have v := t ⟨q-4,by omega⟩
        simp only [Nat.sub_add_cancel big] at v
        exact clear_sound 1024 7 1 q 3 v (by decide) (by decide) _ hf hl (by simpa using e)
      have h9 := mod_three_small hn0 ha eq h3 h5 ⟨qlo,q3⟩
      let pre : Finset ℕ := {3,5,9}
      have sub : pre ⊆ components n := by
        intro x hx
        simp [pre] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      obtain ⟨F,E⟩ := strip hn eq pre sub 7 (by
        intro x hx
        obtain ⟨m,off⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,⟨t,h⟩⟩ := bounds m
        simp [pre] at off; omega)
      have len : ((components n \ pre).sort).length=4 := by simp [Finset.card_sdiff_of_subset sub,seven,pre]
      apply clear_sound 1024 4 135 (64*q) 7 table.2.2 (by decide) (by decide) _ F len
      simpa [pre] using E
    · let pre : Finset ℕ := {3}
      have sub : pre ⊆ components n := by simpa [pre]
      obtain ⟨F,E⟩ := strip hn eq pre sub 7 (by
        intro x hx
        obtain ⟨m,off⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,⟨t,h⟩⟩ := bounds m
        have xs : x≠5 := by rintro rfl; contradiction
        simp [pre] at off; omega)
      have len : ((components n \ pre).sort).length=6 := by simp [Finset.card_sdiff_of_subset sub,seven,pre]
      apply clear_sound 1024 6 3 (2*q) 7 table.2.1 (by decide) (by decide) _ F len
      simpa [pre] using E
  · have ⟨F,E⟩ := strip hn eq ∅ (Finset.empty_subset _) 5 (by
      intro x hx
      have m : x∈components n := by simpa using hx
      obtain ⟨b,⟨t,h⟩⟩ := bounds m
      have xs : x≠3 := by rintro rfl; contradiction
      omega)
    simp only [Finset.sdiff_empty,Finset.prod_empty,one_mul] at F E
    exact clear_sound 1024 7 1 q 5 table.1 (by decide) (by decide) _ F hl (by simpa using E)

end A340088
namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

/-- The extremal product of k admissible components is attained at the k smallest. -/
private def segment (f : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => f k :: segment f (k+1) n

private theorem dominate (f : ℕ → ℕ) (inc : StrictMono f) (pos : ∀ i, 1<f i)
    (b k : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·))
    (cover : ∀ x∈l, ∃ j, k≤j ∧ x=f j) (len : l.length≤b) :
    l.prod*weight (segment f k b) ≤ weight l*(segment f k b).prod := by
  induction b generalizing k l with
  | zero =>
    have z : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [segment,weight]
  | succ b ih =>
    cases l with
    | nil => simpa [weight] using weight_le (segment f k (b+1))
    | cons t l =>
      obtain ⟨j,hj,rfl⟩ := cover t (by simp)
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hl
      have recurBound := ih (k+1) l tail (by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := cover y (by simp [hy])
        have lt := inc.lt_iff_lt.mp (head _ hy)
        exact ⟨v,by omega,rfl⟩) (by simpa using len)
      have p := pos k
      have le := inc.monotone hj
      have cmp : f j*(f k-1) ≤ (f j-1)*f k := by
        have ha : f j-1+1=f j := by omega
        have hb : f k-1+1=f k := by omega
        nlinarith only [congrArg (·*f k) ha,congrArg (f j*·) hb,le]
      simpa only [segment,weight,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Nat.mul_le_mul cmp recurBound

private def residueBand (i : ℕ) := 30*(i/3)+17+6*(i%3)
private theorem band_strict : StrictMono residueBand := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold residueBand
  omega

private def candidates (both : Bool) (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i+2 => if both then (if i=0 then 9 else residueBand (i-1)) else residueBand i

private theorem candidates_strict {both : Bool} {a b : ℕ} (hab : a<b) (hb : b<17)
    (h9 : both=true → b<9) : StrictMono (candidates both a b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases i with _|_|i
  · exact hab
  · cases both <;> simp [candidates,residueBand] <;> first | omega | exact h9 rfl
  rcases i with _|i
  · cases both <;> simp [candidates,residueBand]
  · cases both
    · exact band_strict (by omega : i+1 < i+2)
    · simpa [candidates] using (band_strict (by omega : i < i+1))

private theorem band_of_component {n x : ℕ} (hn : n≠0) (ha : a n=1) (h3 : 3∣n) (h5 : 5∣n)
    (hm : x∈components n) (exc : x≠3 ∧ x≠5 ∧ x≠9) (odd : Odd x) : ∃ j, x=residueBand j := by
  have pp := (prime_or_nine hn ha h3 h5 hm).resolve_right exc.2.2
  have d3 : ¬3∣x := fun hd => exc.1 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp hd).symm
  have d5 : ¬5∣x := fun hd => exc.2.1 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp hd).symm
  have n3 : ¬3∣x-1 := no_common hn ha (by decide) h3 hm
  have n5 : ¬5∣x-1 := no_common hn ha (by decide) h5 hm
  have gt := pp.one_lt
  obtain ⟨t,ht⟩ := odd
  have res : x%30=17 ∨ x%30=23 ∨ x%30=29 := by
    generalize h : x%30=r
    have rlt : r<30 := h ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> omega
  rcases res with h|h|h
  · exact ⟨3*(x/30), by unfold residueBand; omega⟩
  · exact ⟨3*(x/30)+1, by unfold residueBand; omega⟩
  · exact ⟨3*(x/30)+2, by unfold residueBand; omega⟩

private theorem any_small (n : ℕ) (hn : Odd n) (ha : a n=1) (h3 : 3∣n) (h5 : 5∣n)
    (both : Bool) (a b B q : ℕ) (eq : n=q*iphi n+1)
    (hab : 1<a ∧ a<b ∧ b<17 ∧ (both=true → b<9))
    (allowed : ∀ x∈components n, x=3 ∨ x=5 ∨ x=9 → ∃ j, x=candidates both a b j)
    (bound : (components n).card≤B)
    (num : (segment (candidates both a b) 0 B).prod ≤ q*weight (segment (candidates both a b) 0 B)) : False := by
  have hn0 : n≠0 := by obtain ⟨t,h⟩ := hn; omega
  let f := candidates both a b
  let l := (components n).sort
  let block := segment f 0 B
  have hi : StrictMono f := candidates_strict hab.2.1 hab.2.2.1 hab.2.2.2
  have hp : ∀ i,1<f i := fun i => lt_of_lt_of_le hab.1 (hi.monotone (Nat.zero_le i))
  have fit : ∀ x∈l, ∃ j, 0≤j ∧ x=f j := by
    intro x hx
    have hm : x∈components n := by simpa [l] using hx
    by_cases special : x=3 ∨ x=5 ∨ x=9
    · obtain ⟨j,hj⟩ := allowed x hm special; exact ⟨j,Nat.zero_le _,hj⟩
    · obtain ⟨j,hj⟩ := band_of_component hn0 ha h3 h5 hm (by tauto) (component_odd hn hm)
      cases both <;> simp only [f,candidates] at * 
      · exact ⟨j+2,Nat.zero_le _,hj⟩
      · exact ⟨j+3,Nat.zero_le _,by simpa [candidates] using hj⟩
  have dom := dominate f hi hp B 0 l (components n).sortedLT_sort.pairwise fit (by simpa [l] using bound)
  have v₁ : l.prod=n := by simpa [l] using (sorted_prod (components n) id).trans (prod_components hn0)
  have v₂ : weight l=iphi n := (sorted_prod (components n) (·-1)).trans (iphi_components n)
  change l.prod * weight block ≤ weight l * block.prod at dom
  rw [v₁,v₂] at dom
  have cmp := Nat.mul_le_mul_left (iphi n) num
  change iphi n*block.prod ≤ iphi n*(q*weight block) at cmp
  have bpos : 0<weight block := by
    suffices ∀ k m, 0<weight (segment f k m) from this 0 B
    intro k m
    induction m generalizing k with
    | zero => simp [segment,weight]
    | succ m ih => exact Nat.mul_pos (by have := hp k; omega : 0<f k-1) (ih (k+1))
  nlinarith only [dom,cmp,congrArg (·*weight block) eq,bpos]

end A340088
namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem first1834 :
    (segment (candidates false 3 5) 0 1834).prod ≤ 4*weight (segment (candidates false 3 5) 0 1834) ∧
    (segment (candidates false 5 9) 0 1834).prod ≤ 4*weight (segment (candidates false 5 9) 0 1834) := by
  decide +kernel

set_option maxRecDepth 44000 in
set_option maxHeartbeats 30000000 in
private theorem first5259 :
    (segment (candidates true 3 5) 0 5259).prod ≤ 5*weight (segment (candidates true 3 5) 0 5259) := by
  decide +kernel

/-- Every odd solution divisible by fifteen has at least 1835 infinitary components.
If both 3 and 9 occur as components, the bound improves to 5260. -/
theorem multiples_fifteen {n : ℕ} (hn : Odd n) (ha : a n=1) (hd : 15∣n) :
    1835 ≤ (components n).card ∧
    (3∈components n → 9∈components n → 5260 ≤ (components n).card) := by
  have hn0 : n≠0 := by obtain ⟨t,h⟩ := hn; omega
  have h3 : 3∣n := dvd_trans (by decide : 3∣15) hd
  have h5 : 5∣n := dvd_trans (by decide : 5∣15) hd
  have hm (p : ℕ) (pp : p.Prime) (div : p∣n) : ∃ x∈components n, p∣x := by
    rw [←prod_components hn0] at div
    exact (pp.prime.dvd_finsetProd_iff _).mp div
  obtain ⟨c,hc,dc⟩ := hm 5 (by decide) h5
  have five : 5∈components n := by
    rcases prime_or_nine hn0 ha h3 h5 hc with pc|rfl
    · rwa [(Nat.prime_dvd_prime_iff_eq (by decide) pc).mp dc]
    · norm_num at dc
  obtain ⟨v,hv,dv⟩ := hm 3 (by decide) h3
  have spec : 3∈components n ∨ 9∈components n := by
    rcases prime_or_nine hn0 ha h3 h5 hv with pv|rfl
    · exact Or.inl (by rwa [(Nat.prime_dvd_prime_iff_eq (by decide) pv).mp dv])
    · exact Or.inr hv
  have others (x : ℕ) (m : x∈components n) (x3 : x≠3) (x9 : x≠9) : (x-1)%3=1 := by
    have pp := (prime_or_nine hn0 ha h3 h5 m).resolve_right x9
    have h := pp.one_lt
    have d : ¬3∣x := fun hx => x3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp hx).symm
    have e : ¬3∣x-1 := no_common hn0 ha (by decide) h3 m
    omega
  obtain ⟨q,hq⟩ := (a_eq_one_iff_dvd n).mp ha
  have eq : n=q*iphi n+1 := by rw [mul_comm q,←hq]; omega
  have count : 2≤(components n).card := by
    rcases spec with h|h
    · have e : ({3,5} : Finset ℕ) ⊆ components n := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
      exact le_trans (by decide : 2≤({3,5}:Finset ℕ).card) (Finset.card_le_card e)
    · have e : ({5,9} : Finset ℕ) ⊆ components n := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
      exact le_trans (by decide : 2≤({5,9}:Finset ℕ).card) (Finset.card_le_card e)
  have q2 : 2≤q := by
    have f := component_factors hn
    have h := prod_minus_weight (l:=(components n).sort) (fun t ht => (show 2≤3 by decide).trans (f.lower t ht))
    have eq₁ : (components n).sort.prod=n := by simpa using (sorted_prod (components n) id).trans (prod_components hn0)
    have eq₂ : weight (components n).sort=iphi n := (sorted_prod (components n) (·-1)).trans (iphi_components n)
    rw [eq₁,eq₂,Finset.length_sort] at h
    by_contra! bad
    interval_cases q <;> simp only [zero_mul,one_mul,zero_add] at eq <;> omega
  have residue := congrArg (·%3) eq
  change n%3=(q*iphi n+1)%3 at residue
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd h3] at residue
  by_cases both : 3∈components n ∧ 9∈components n
  · obtain ⟨three,nine⟩ := both
    have hnine : 9∈(components n).erase 3 := Finset.mem_erase.mpr ⟨by decide,nine⟩
    have mod : iphi n%3=1 := by
      rw [←iphi_components,←Finset.mul_prod_erase _ (fun x : ℕ => x-1) three,
        ←Finset.mul_prod_erase _ (fun x : ℕ => x-1) hnine]
      have unit := unit_prod (((components n).erase 3).erase 9) (fun x : ℕ => x-1) (by
        intro x h
        obtain ⟨x9,h'⟩ := Finset.mem_erase.mp h
        obtain ⟨x3,m⟩ := Finset.mem_erase.mp h'
        exact others x m x3 x9)
      rw [←Nat.mul_assoc,Nat.mul_mod,unit]
    rw [mod] at residue
    have q5 : 5≤q := by
      by_contra! small
      have qeq : q=2 := by interval_cases q <;> first | rfl | contradiction
      subst q
      let pre : Finset ℕ := {3,5,9}
      have sub : pre ⊆ components n := by intro x hx; simp [pre] at hx; rcases hx with rfl|rfl|rfl <;> assumption
      obtain ⟨_,eq'⟩ := strip hn eq pre sub 0 (by intros; omega)
      have eq'' : 135*((components n \ pre).sort).prod=128*weight ((components n \ pre).sort)+1 := by simpa [pre] using eq'
      have := weight_le ((components n \ pre).sort)
      omega
    have hbig : 5260≤(components n).card := by
      by_contra! small
      apply any_small n hn ha h3 h5 true 3 5 5259 q eq (by decide) _ (by omega) (first5259.trans (Nat.mul_le_mul_right _ q5))
      intro x _ h; rcases h with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    exact ⟨by omega,fun _ _ => hbig⟩
  · have hbig : 1835≤(components n).card := by
      by_contra! small
      rcases spec with three|nine
      · have missing : 9∉components n := fun hx => both ⟨three,hx⟩
        have mod : iphi n %3 = 2 := by
          rw [←iphi_components,←Finset.mul_prod_erase _ (fun x : ℕ => x-1) three,Nat.mul_mod,
            unit_prod _ _ (fun x hx => others x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
              (by rintro rfl; exact missing (Finset.mem_erase.mp hx).2))]
        rw [mod] at residue
        have q4 : 4≤q := by by_contra! h; interval_cases q <;> contradiction
        apply any_small n hn ha h3 h5 false 3 5 1834 q eq (by decide) _ (by omega) (first1834.1.trans (Nat.mul_le_mul_right _ q4))
        intro x m h; rcases h with rfl|rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · contradiction
      · have missing : 3∉components n := fun hx => both ⟨hx,nine⟩
        have mod : iphi n %3 = 2 := by
          rw [←iphi_components,←Finset.mul_prod_erase _ (fun x : ℕ => x-1) nine,Nat.mul_mod,
            unit_prod _ _ (fun x hx => others x (Finset.mem_erase.mp hx).2
              (by rintro rfl; exact missing (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1)]
        rw [mod] at residue
        have q4 : 4≤q := by by_contra! h; interval_cases q <;> contradiction
        apply any_small n hn ha h3 h5 false 5 9 1834 q eq (by decide) _ (by omega) (first1834.2.trans (Nat.mul_le_mul_right _ q4))
        intro x m h; rcases h with rfl|rfl|rfl
        · contradiction
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    exact ⟨hbig,fun h h' => False.elim (both ⟨h,h'⟩)⟩
end A340088
namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

private theorem quotient_to_eleven {n q : ℕ} (hn : Odd n) (eq : n=q*iphi n+1)
    (h2 : 2 ≤ (components n).card) (h11 : (components n).card ≤ 11) : 2≤q ∧ q≤3 := by
  have hn0 : n≠0 := by obtain ⟨b,h⟩ := hn; omega
  let l := (components n).sort
  have eq₁ : l.prod=n := by simpa [l] using (sorted_prod (components n) id).trans (prod_components hn0)
  have eq₂ : weight l=iphi n := (sorted_prod (components n) (·-1)).trans (iphi_components n)
  have el : l.prod=q*weight l+1 := by rw [eq₁,eq₂]; exact eq
  have f := component_factors hn
  have sz : l.length=(components n).card := by simp [l]
  constructor
  · have h := prod_minus_weight (l:=l) (fun t ht => (show 2≤3 by decide).trans (f.lower t ht))
    by_contra! bad
    interval_cases q <;> simp only [zero_mul,one_mul,zero_add] at el <;> omega
  · by_contra! high
    let odds (i : ℕ) := 3+2*i
    have inc : StrictMono odds := by intro i j h; dsimp [odds]; omega
    have dom := dominate odds inc (fun i => by dsimp [odds]; omega) 11 0 l
      (components n).sortedLT_sort.pairwise (by
        intro x hx
        have h : x∈components n := by simpa [l] using hx
        have hx3 := f.lower x hx
        obtain ⟨a,ha⟩ := component_odd hn h
        exact ⟨a-1,by omega,by dsimp [odds]; omega⟩) (by omega)
    have small : (segment odds 0 11).prod ≤ 4*weight (segment odds 0 11) := by decide
    have positive : 0<weight (segment odds 0 11) := by decide
    have le := Nat.mul_le_mul_left (weight l) (small.trans (Nat.mul_le_mul_right _ high))
    nlinarith only [dom,le,congrArg (·*weight (segment odds 0 11)) el,positive]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem eight_cases : ∀ q : Fin 2,
    clear 2048 8 1 (q.val+2) 5 = true ∧ clear 2048 7 3 (2*(q.val+2)) 7 = true := by
  decide +kernel

theorem impossible_eight {n : ℕ} (hn : Odd n) (ha : a n=1) (hc : (components n).card=8) : False := by
  have hn0 : n≠0 := by obtain ⟨b,h⟩ := hn; omega
  obtain ⟨q,hq⟩ := (a_eq_one_iff_dvd n).mp ha
  have eq : n=q*iphi n+1 := by rw [mul_comm q,←hq]; omega
  obtain ⟨q2,q3⟩ := quotient_to_eleven hn eq (by omega) (by omega)
  have table := eight_cases ⟨q-2,by omega⟩
  simp only [Nat.sub_add_cancel q2] at table
  have bounds {x} (hx : x∈components n) : 1<x ∧ Odd x := ⟨component_gt_one hx,component_odd hn hx⟩
  have dv {x} (hx : x∈components n) : x∣n := by rw [←prod_components hn0]; exact Finset.dvd_prod_of_mem _ hx
  by_cases h3 : 3∈components n
  · by_cases h5 : 5∈components n
    · have h15 : 15∣n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (dv h3) (dv h5)
      have := (multiples_fifteen hn ha h15).1
      omega
    · let pre : Finset ℕ := {3}
      have sub : pre ⊆ components n := by simpa [pre]
      obtain ⟨F,E⟩ := strip hn eq pre sub 7 (by
        intro x hx
        obtain ⟨m,off⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,⟨t,h⟩⟩ := bounds m
        have xs : x≠5 := by rintro rfl; contradiction
        simp [pre] at off; omega)
      have len : ((components n \ pre).sort).length=7 := by simp [Finset.card_sdiff_of_subset sub,hc,pre]
      exact clear_sound 2048 7 3 (2*q) 7 table.2 (by decide) (by decide) _ F len (by simpa [pre] using E)
  · obtain ⟨F,E⟩ := strip hn eq ∅ (Finset.empty_subset _) 5 (by
      intro x hx
      have m : x∈components n := by simpa using hx
      obtain ⟨b,⟨t,h⟩⟩ := bounds m
      have xs : x≠3 := by rintro rfl; contradiction
      omega)
    simp only [Finset.sdiff_empty,Finset.prod_empty,one_mul] at F E
    exact clear_sound 2048 8 1 q 5 table.1 (by decide) (by decide) _ F (by simpa using hc) (by simpa using E)
end A340088
namespace A340088
open OMA.S_oeis_a340088 InfinitarySieve

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem no_three_table : ∀ i : Fin 3, ∀ q : Fin 2,
    clear 2048 (i.val+9) 1 (q.val+2) 5 = true := by decide +kernel

/-- Every potential counterexample with at most eleven components is a multiple of 27,
is coprime to 5, and has infinitary totient exactly half its predecessor. -/
theorem narrow_small {n : ℕ} (hn : Odd n) (hp : 2 ≤ n.primeFactors.card) (ha : a n=1)
    (cap : (components n).card ≤ 11) : 27∣n ∧ ¬5∣n ∧ n=2*iphi n+1 := by
  have hn0 : n≠0 := by obtain ⟨b,h⟩ := hn; omega
  have lower : 9≤(components n).card := by
    have g := seven_components hn hp ha
    by_contra! small
    by_cases sv : (components n).card=7
    · exact impossible_seven hn ha sv
    · exact impossible_eight hn ha (by omega)
  obtain ⟨q,hq⟩ := (a_eq_one_iff_dvd n).mp ha
  have eq : n=q*iphi n+1 := by rw [mul_comm q,←hq]; omega
  obtain ⟨q2,q3⟩ := quotient_to_eleven hn eq (by omega) cap
  have three : 3∈components n := by
    by_contra missing
    obtain ⟨F,E⟩ := strip hn eq ∅ (Finset.empty_subset _) 5 (by
      intro x hx
      have m : x∈components n := by simpa using hx
      have gt := component_gt_one m
      obtain ⟨b,h⟩ := component_odd hn m
      have xs : x≠3 := by rintro rfl; contradiction
      omega)
    simp only [Finset.sdiff_empty,Finset.prod_empty,one_mul] at F E
    have tab := no_three_table ⟨(components n).card-9,by omega⟩ ⟨q-2,by omega⟩
    simp only [Nat.sub_add_cancel lower,Nat.sub_add_cancel q2] at tab
    exact clear_sound 2048 _ 1 q 5 tab (by decide) (by decide) _ F (by simp) (by simpa using E)
  have d3 : 3∣n := by rw [←prod_components hn0]; exact Finset.dvd_prod_of_mem _ three
  have qeq : q=2 := by
    by_contra ne
    have q' : q=3 := by omega
    rw [q'] at eq
    omega
  subst q
  have no5 : ¬5∣n := by
    intro d5
    have d15 : 15∣n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5
    have := (multiples_fifteen hn ha d15).1
    omega
  refine ⟨?_,no5,eq⟩
  have second3 : ∃ t∈(components n).erase 3, 3∣t := by
    by_contra! unique
    have mod : iphi n%3=2 := by
      rw [←iphi_components,←Finset.mul_prod_erase _ (fun x : ℕ => x-1) three,Nat.mul_mod]
      have ones := unit_prod ((components n).erase 3) (fun x : ℕ => x-1) (by
        intro x hx
        have gt := component_gt_one (Finset.mem_erase.mp hx).2
        have non := unique x hx
        have o : ¬3∣x-1 := no_common hn0 ha (by decide) d3 (Finset.mem_erase.mp hx).2
        omega)
      rw [ones]
    omega
  obtain ⟨t,tm,td⟩ := second3
  obtain ⟨p,k,pp,h⟩ := component_isFermi (Finset.mem_erase.mp tm).2
  subst t
  have pe := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
    (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) td)
  subst p
  have nz : k≠0 := by rintro rfl; exact (Finset.mem_erase.mp tm).1 (by decide)
  have e : 2≤2^k := by
    cases k with
    | zero => contradiction
    | succ k => rw [pow_succ]; have := Nat.two_pow_pos k; omega
  have d9 : 9∣3^(2^k) := pow_dvd_pow 3 e
  rw [←prod_components hn0,←Finset.mul_prod_erase _ (fun x : ℕ => x) three]
  exact Nat.mul_dvd_mul_left 3 (d9.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x) tm))
end A340088
namespace A340088
open OMA.S_oeis_a340088

private theorem component_mem {t n : ℕ} : t∈components n ↔
    ∃ p∈n.primeFactors, ∃ i∈(n.factorization p).bitIndices, p^(2^i)=t := by
  constructor
  · rintro ht
    obtain ⟨⟨p,i⟩,hm,e⟩ := Finset.mem_image.mp ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp hm
    exact ⟨p,h₁,i,List.mem_toFinset.mp h₂,e⟩
  · rintro ⟨p,hp,i,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨p,i⟩,Finset.mem_sigma.mpr ⟨hp,List.mem_toFinset.mpr hi⟩,rfl⟩

theorem components_nine_mul {m : ℕ} (hs : Squarefree m) :
    components (9*m) = insert 9 m.primeFactors := by
  have pf : (9*m).primeFactors = insert 3 m.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hs.ne_zero,show (9:ℕ).primeFactors={3} from Nat.primeFactors_prime_pow (p:=3) (k:=2) (by decide) (by decide)]
    simp
  have val (p : ℕ) : (9*m).factorization p = (if p=3 then 2 else 0)+m.factorization p := by
    rw [Nat.factorization_mul (by decide) hs.ne_zero,Finsupp.add_apply,
      show (9:ℕ)=3^2 by decide,Nat.factorization_pow,(by decide : Nat.Prime 3).factorization]
    by_cases eq : p=3 <;> simp [eq,Finsupp.single_apply,eq_comm]
  have one (p : ℕ) (hp : p∈m.primeFactors) : m.factorization p=1 :=
    Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have bit3 : 1∈((9*m).factorization 3).bitIndices := by
    rw [val]; simp only [if_pos rfl]
    have := hs.natFactorization_le_one 3
    generalize h : m.factorization 3=e at this ⊢
    interval_cases e <;> decide
  ext t
  rw [component_mem,pf,Finset.mem_insert]
  constructor
  · rintro ⟨p,hp,i,hi,rfl⟩
    rcases Finset.mem_insert.mp hp with rfl|hm
    · rw [val] at hi
      simp only [if_pos rfl] at hi
      by_cases h : 3∈m.primeFactors
      · rw [one 3 h] at hi
        have k : i=0 ∨ i=1 := by simpa [show (2+1:ℕ).bitIndices=[0,1] by decide] using hi
        rcases k with rfl|rfl
        · exact Or.inr (by simpa only [pow_zero,pow_one] using h)
        · exact Or.inl rfl
      · have nd : ¬3∣m := fun d => h (Nat.mem_primeFactors.mpr ⟨by decide,d,hs.ne_zero⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd nd] at hi
        have k : i=1 := by simpa [show (2+0:ℕ).bitIndices=[1] by decide] using hi
        subst i; exact Or.inl rfl
    · by_cases h : p=3
      · subst p
        rw [val,one _ hm] at hi
        have k : i=0 ∨ i=1 := by simpa [show (3:ℕ).bitIndices=[0,1] by decide] using hi
        rcases k with rfl|rfl
        · exact Or.inr (by simpa only [pow_zero,pow_one] using hm)
        · exact Or.inl rfl
      · rw [val,if_neg h,one _ hm] at hi
        have k : i=0 := by simpa [show (0+1:ℕ).bitIndices=[0] by decide] using hi
        subst i
        exact Or.inr (by simpa only [pow_zero,pow_one] using hm)
  · rintro (rfl|hm)
    · exact ⟨3,by simp,1,bit3,rfl⟩
    · refine ⟨t,Finset.mem_insert_of_mem hm,0,?_,by simp⟩
      rw [val,one _ hm]
      by_cases h : t=3 <;> simp only [h,if_pos,if_false] <;> decide

theorem iphi_nine_mul {m : ℕ} (hs : Squarefree m) : iphi (9*m)=8*m.totient := by
  have no : 9∉m.primeFactors := fun e => (by decide : ¬Nat.Prime 9) (Nat.prime_of_mem_primeFactors e)
  rw [←iphi_components,components_nine_mul hs,Finset.prod_insert no]
  congr 1
  rw [Nat.totient_eq_prod_factorization hs.ne_zero,Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  simp

theorem multiples_fifteen_iff {n : ℕ} (hn : n≠0) (hd : 15∣n) : a n=1 ↔
    (Squarefree n ∧ n.totient∣n-1) ∨ (∃ m, Squarefree m ∧ n=9*m ∧ 8*m.totient∣9*m-1) := by
  constructor
  · intro ha
    by_cases sf : Squarefree n
    · exact Or.inl ⟨sf,(iphi_eq_totient_of_squarefree sf) ▸ (a_eq_one_iff_dvd n).mp ha⟩
    · have d3 : 3∣n := dvd_trans (by decide : 3∣15) hd
      have d5 : 5∣n := dvd_trans (by decide : 5∣15) hd
      have nine := nine_of_not_squarefree hn ha d3 d5 sf
      let s := (components n).erase 9
      let m := ∏ p∈s,p
      have pr (p : ℕ) (h : p∈s) : p.Prime :=
        (prime_or_nine hn ha d3 d5 (Finset.mem_erase.mp h).2).resolve_right (Finset.mem_erase.mp h).1
      have msq : Squarefree m := by
        refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq pq => ?_) (fun p hp => (pr p hp).squarefree)
        exact (Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr pq))
      have eq : n=9*m := by rw [←prod_components hn,←Finset.mul_prod_erase _ (fun x : ℕ => x) nine]
      exact Or.inr ⟨m,msq,eq,by simpa only [eq,iphi_nine_mul msq] using (a_eq_one_iff_dvd n).mp ha⟩
  · rintro (⟨hs,h⟩|⟨m,hs,rfl,h⟩)
    · exact (a_eq_one_iff_dvd _).mpr (by rwa [iphi_eq_totient_of_squarefree hs])
    · exact (a_eq_one_iff_dvd _).mpr (by rwa [iphi_nine_mul hs])
end A340088
namespace A340088
open OMA.S_oeis_a340088
/-- An odd counterexample with multiple prime factors needs at least eight components. -/
theorem eight_components {n : ℕ} (hn : Odd n) (hp : 2 ≤ n.primeFactors.card) (ha : a n = 1) :
    8 ≤ (components n).card := by
  have h := seven_components hn hp ha
  by_contra! h'
  exact impossible_seven hn ha (by omega)
/-- Eight components are also impossible, using the residue restriction at fifteen. -/
theorem nine_components {n : ℕ} (hn : Odd n) (hp : 2 ≤ n.primeFactors.card) (ha : a n = 1) :
    9 ≤ (components n).card := by
  have h := eight_components hn hp ha
  by_contra! h'
  exact impossible_eight hn ha (by omega)
end A340088

theorem OMA.solution : OMA.R_oeis_a340088_R1_H2_R1.H1 := by
  intro n ho hp hc ha
  have h := A340088.nine_components ho hp ha
  rw [A340088.card_components_bits] at h
  omega
