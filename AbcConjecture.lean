import Mathlib

noncomputable section

namespace AbcRadicalExcess

def radNat (n : ℕ) : ℝ :=
  ((n.primeFactors).prod fun p => (p : ℝ))

lemma radNat_pos_of_pos {n : ℕ} (_hn : 0 < n) : 0 < radNat n := by
  unfold radNat
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp_prime.pos

lemma prime_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (0 : ℝ) < (p : ℝ) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp_prime.pos

lemma prime_pow_factorization_prod_eq_self (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · have hk_gt_one : 1 < n := by
      rcases Nat.pos_iff_ne_zero.mpr hn with hpos
      exact lt_of_le_of_ne (Nat.succ_le_of_lt hpos) (Ne.symm hn1)
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk_gt_one.ne'
    have hp_prime' : Nat.Prime p := hp_prime
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime', hp_dvd, hn⟩
    set e : ℕ := n.factorization p
    have he_pos : 0 < e := hp_prime'.factorization_pos_of_dvd hn hp_dvd
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe_pos : 0 < p ^ e := pow_pos hp_prime'.pos e
    set m : ℕ := n / p ^ e
    have hm_mul : m * p ^ e = n := Nat.div_mul_cancel hpe_dvd
    have hm_pos : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 => ?_
      rw [hm0, zero_mul] at hm_mul
      exact hn hm_mul.symm
    have hpe_gt_one : 1 < p ^ e := one_lt_pow₀ hp_prime'.one_lt he_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hpe_gt_one
    have hp_not_dvd_m : ¬ p ∣ m := by
      intro hpm
      have hpe1_dvd_n : p ^ (e + 1) ∣ n := by
        rcases hpm with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        calc n = m * p ^ e := hm_mul.symm
          _ = (p * r) * p ^ e := by rw [hr]
          _ = p ^ (e + 1) * r := by rw [pow_succ]; ring
      have hpe1_ne : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp_prime'.ne_zero
      have hfac_le : (p ^ (e + 1)).factorization p ≤ n.factorization p := by
        have hle_finsupp : (p ^ (e + 1)).factorization ≤ n.factorization :=
          (Nat.factorization_le_iff_dvd hpe1_ne hn).mpr hpe1_dvd_n
        exact hle_finsupp p
      dsimp only [e] at hfac_le
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hp_prime'.factorization_self, mul_one] at hfac_le
      exact Nat.not_succ_le_self (n.factorization p) hfac_le
    have hpf_m : m.primeFactors = n.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hq_prime, hqm, _⟩
        have hqk : q ∣ n := by
          rw [← hm_mul]
          exact dvd_mul_of_dvd_left hqm (p ^ e)
        refine ⟨?_, hq_prime, hqk, hn⟩
        rintro rfl
        exact hp_not_dvd_m hqm
      · rintro ⟨hqp, hq_prime, hqk, _⟩
        refine ⟨hq_prime, ?_, hm_pos.ne'⟩
        have hq_cop : Nat.Coprime q (p ^ e) :=
          ((Nat.coprime_primes hq_prime hp_prime').mpr hqp).pow_right e
        have hqk_mul : q ∣ m * p ^ e := by
          simpa [hm_mul] using hqk
        exact hq_cop.dvd_of_dvd_mul_right hqk_mul
    have h_ih : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
      prime_pow_factorization_prod_eq_self m hm_pos.ne'
    have hfac_m :
        (∏ q ∈ m.primeFactors, q ^ m.factorization q) =
          ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
      rw [hpf_m]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hq).1
      have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp
        (Finset.mem_of_mem_erase hq)).1
      have hfac_mul :
          n.factorization q = m.factorization q + (p ^ e).factorization q := by
        have h1 : n.factorization = m.factorization + (p ^ e).factorization := by
          conv_lhs => rw [← hm_mul]
          exact Nat.factorization_mul hm_pos.ne' hpe_pos.ne'
        simpa [Finsupp.add_apply] using congr_arg (fun f => f q) h1
      have hfac_pe_zero : (p ^ e).factorization q = 0 := by
        by_contra hne
        have hpos : 0 < (p ^ e).factorization q := Nat.pos_of_ne_zero hne
        have hq_dvd_pow : q ∣ q ^ (p ^ e).factorization q := dvd_pow_self q hpos.ne'
        have hq_dvd_pe : q ∣ p ^ e := hq_dvd_pow.trans (Nat.ordProj_dvd (p ^ e) q)
        have hq_cop_pe : Nat.Coprime q (p ^ e) :=
          ((Nat.coprime_primes hq_prime hp_prime').mpr hq_ne_p).pow_right e
        have hg : q ∣ q.gcd (p ^ e) := Nat.dvd_gcd dvd_rfl hq_dvd_pe
        rw [hq_cop_pe.gcd_eq_one] at hg
        exact hq_prime.not_dvd_one hg
      rw [hfac_mul, hfac_pe_zero, add_zero]
    have h_split :
        (∏ q ∈ n.primeFactors, q ^ n.factorization q) =
          p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q :=
      (Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp_mem).symm
    rw [h_split, ← hfac_m, h_ih]
    simpa [mul_comm] using hm_mul
  termination_by n
  decreasing_by
    exact hm_lt

/-- Express `Real.log (n : ℝ) - Real.log (radNat n)` as a finite sum over `n.primeFactors`
    of `(n.factorization p - 1) * Real.log p` for any `n ≠ 0`. -/
theorem log_sub_log_radNat_eq_sum {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) - Real.log (radNat n) =
      ∑ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ) := by
  have hprod_nat : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    prime_pow_factorization_prod_eq_self n hn
  have hprod_real :
      (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
    have hcast :
        (((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ)) = (n : ℝ) := by
      exact_mod_cast hprod_nat
    simpa [Nat.cast_prod, Nat.cast_pow] using hcast
  have hlog_n :
      Real.log (n : ℝ) =
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← hprod_real, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _hp => ?_
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (prime_pos_of_mem_primeFactors hp).ne'
  have hlog_rad :
      Real.log (radNat n) =
        ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    unfold radNat
    rw [Real.log_prod]
    intro p hp
    exact (prime_pos_of_mem_primeFactors hp).ne'
  rw [hlog_n, hlog_rad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _hp => ?_
  ring

#print axioms log_sub_log_radNat_eq_sum

end AbcRadicalExcess
