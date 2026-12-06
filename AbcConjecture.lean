import Mathlib

namespace AbcValuationExclusivity

lemma factor_eq_zero_of_not_dvd {n p : ℕ} (hnot : ¬ p ∣ n) :
    n.factorization p = 0 := by
  by_contra hne
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero hne
  have hp_dvd : p ∣ p ^ n.factorization p := dvd_pow_self p hpos.ne'
  exact hnot (hp_dvd.trans (Nat.ordProj_dvd n p))

lemma coprime_ac_of_add_coprime {a b c : ℕ}
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    Nat.Coprime a c := by
  subst hsum
  have haba : Nat.Coprime a (b + a) := (Nat.coprime_add_self_right).mpr hcop
  rw [Nat.add_comm b a] at haba
  exact haba

lemma coprime_bc_of_add_coprime {a b c : ℕ}
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    Nat.Coprime b c := by
  subst hsum
  exact (Nat.coprime_add_self_right).mpr hcop.symm

lemma factorization_ab_exclusive {a b p : ℕ}
    (hcop : Nat.Coprime a b) (hp : p.Prime) :
    a.factorization p = 0 ∨ b.factorization p = 0 := by
  by_cases hpa : p ∣ a
  · right
    refine factor_eq_zero_of_not_dvd fun hpb => ?_
    have hg : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  · left
    exact factor_eq_zero_of_not_dvd hpa

lemma factorization_ac_exclusive {a b c p : ℕ}
    (hsum : a + b = c) (hcop : Nat.Coprime a b) (hp : p.Prime) :
    a.factorization p = 0 ∨ c.factorization p = 0 := by
  have hac : Nat.Coprime a c := coprime_ac_of_add_coprime hsum hcop
  exact factorization_ab_exclusive hac hp

lemma factorization_bc_exclusive {a b c p : ℕ}
    (hsum : a + b = c) (hcop : Nat.Coprime a b) (hp : p.Prime) :
    b.factorization p = 0 ∨ c.factorization p = 0 := by
  have hbc : Nat.Coprime b c := coprime_bc_of_add_coprime hsum hcop
  exact factorization_ab_exclusive hbc hp

/-- Quantitative size bound: if `p ^ k ∣ n` and `0 < n`, then `p ^ k ≤ n`. -/
lemma pow_le_of_dvd_pos {n p k : ℕ}
    (hn : 0 < n) (hdvd : p ^ k ∣ n) :
    p ^ k ≤ n :=
  Nat.le_of_dvd hn hdvd

/-- Quantitative exponent bound on any surviving prime power `p ^ k` dividing `n` (`0 < n`):
    if `1 < p`, `k ≤ Nat.log p n`. -/
lemma exp_le_log_of_pow_dvd {n p k : ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hdvd : p ^ k ∣ n) :
    k ≤ Nat.log p n :=
  (Nat.le_log_iff_pow_le hp1 hn.ne').mpr (Nat.le_of_dvd hn hdvd)

#print axioms factorization_ab_exclusive
#print axioms factorization_ac_exclusive
#print axioms factorization_bc_exclusive
#print axioms exp_le_log_of_pow_dvd

end AbcValuationExclusivity
