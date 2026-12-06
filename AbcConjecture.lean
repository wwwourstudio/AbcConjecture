import Mathlib

namespace AbcExponentFromSum

lemma not_dvd_both_of_coprime {a b p : ℕ}
    (hcop : Nat.Coprime a b) (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) : False := by
  have hg : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb
  rw [hcop.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

lemma dvd_of_dvd_add_left {a b d : ℕ}
    (hda : d ∣ a) (hdc : d ∣ a + b) : d ∣ b := by
  exact (Nat.dvd_add_right hda).mp hdc

lemma dvd_of_dvd_add_right {a b d : ℕ}
    (hdb : d ∣ b) (hdc : d ∣ a + b) : d ∣ a := by
  exact (Nat.dvd_add_left hdb).mp hdc

lemma pow_dvd_b_of_pow_dvd_a_and_c {a b c p k : ℕ}
    (hsum : a + b = c)
    (hpa : p ^ k ∣ a) (hpc : p ^ k ∣ c) : p ^ k ∣ b := by
  subst hsum
  exact dvd_of_dvd_add_left hpa hpc

lemma pow_dvd_a_of_pow_dvd_b_and_c {a b c p k : ℕ}
    (hsum : a + b = c)
    (hpb : p ^ k ∣ b) (hpc : p ^ k ∣ c) : p ^ k ∣ a := by
  subst hsum
  exact dvd_of_dvd_add_right hpb hpc

lemma factor_le_of_pow_not_dvd {n p k : ℕ}
    (_hn : n ≠ 0) (_hp : p.Prime) (_hk : 1 ≤ k) (hnot : ¬ p ^ k ∣ n) :
    n.factorization p < k := by
  by_contra hge
  have hlt : k ≤ n.factorization p := Nat.not_lt.mp hge
  have hp_dvd_pow : p ^ k ∣ p ^ n.factorization p :=
    Nat.pow_dvd_pow p hlt
  have hpow_dvd_n : p ^ n.factorization p ∣ n :=
    Nat.ordProj_dvd n p
  exact hnot (hp_dvd_pow.trans hpow_dvd_n)

#print axioms not_dvd_both_of_coprime
#print axioms pow_dvd_b_of_pow_dvd_a_and_c
#print axioms factor_le_of_pow_not_dvd

end AbcExponentFromSum
