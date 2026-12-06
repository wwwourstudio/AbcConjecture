import Mathlib

noncomputable section

namespace AbcLogRadicalSplit

def radNat (n : ℕ) : ℝ :=
  ((Nat.primeFactors n).prod fun p => (p : ℝ))

lemma radNat_one : radNat 1 = 1 := by
  simp [radNat]

lemma radNat_pos_of_pos {n : ℕ} (_hn : 0 < n) : 0 < radNat n := by
  unfold radNat
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp_prime.pos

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

lemma primeFactors_mul_disjoint {m n : ℕ} (hcop : Nat.Coprime m n) :
    Disjoint m.primeFactors n.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hdm : p ∣ m := (Nat.mem_primeFactors.mp hpm).2.1
  have hdn : p ∣ n := (Nat.mem_primeFactors.mp hpn).2.1
  have hg : p ∣ m.gcd n := Nat.dvd_gcd hdm hdn
  rw [hcop.gcd_eq_one] at hg
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpm).1
  exact hp_prime.not_dvd_one hg

lemma radNat_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    radNat (m * n) = radNat m * radNat n := by
  by_cases hm0 : m = 0
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [radNat]
  · by_cases hn0 : n = 0
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [radNat]
    · unfold radNat
      rw [Nat.primeFactors_mul hm0 hn0,
        Finset.prod_union (primeFactors_mul_disjoint hcop)]

lemma radNat_triple_of_add_coprime {a b c : ℕ}
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    radNat (a * b * c) = radNat a * radNat b * radNat c := by
  have h_ab_c : Nat.Coprime (a * b) c := by
    have hac : Nat.Coprime a c := coprime_ac_of_add_coprime hsum hcop
    have hbc : Nat.Coprime b c := coprime_bc_of_add_coprime hsum hcop
    exact hac.mul_left hbc
  rw [radNat_mul_of_coprime h_ab_c, radNat_mul_of_coprime hcop]

theorem log_radNat_triple_of_add_coprime {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    Real.log (radNat (a * b * c)) =
      Real.log (radNat a) + Real.log (radNat b) + Real.log (radNat c) := by
  have hra : radNat a ≠ 0 := (radNat_pos_of_pos ha).ne'
  have hrb : radNat b ≠ 0 := (radNat_pos_of_pos hb).ne'
  have hrc : radNat c ≠ 0 := (radNat_pos_of_pos hc).ne'
  have hrab : radNat a * radNat b ≠ 0 := mul_ne_zero hra hrb
  rw [radNat_triple_of_add_coprime hsum hcop,
    Real.log_mul hrab hrc,
    Real.log_mul hra hrb,
    add_assoc]

#print axioms log_radNat_triple_of_add_coprime

end AbcLogRadicalSplit
