import Mathlib

noncomputable section

namespace ABCConjectureAudit

def radNat (n : ℕ) : ℝ :=
  (n.primeFactors).prod fun p => (p : ℝ)

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors,
    (((n.factorization p : ℕ) : ℝ) - 1) *
      Real.log (p : ℝ)

def SingleIntegerExcessIdentity : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log (n : ℝ) - Real.log (radNat n) =
      excessSum n

lemma prime_pos_of_mem_primeFactors
    {n p : ℕ}
    (hp : p ∈ n.primeFactors) :
    (0 : ℝ) < (p : ℝ) := by
  have hp' : Nat.Prime p :=
    (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp'.pos

private lemma prime_pow_prod_eq_self :
    ∀ n : ℕ, n ≠ 0 →
      (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · have hgt : 1 < n := by
        have hpos : 0 < n := Nat.pos_iff_ne_zero.mpr hn
        omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
      have hp_mem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn⟩
      let e : ℕ := n.factorization p
      have he_pos : 0 < e := hp_prime.factorization_pos_of_dvd hn hp_dvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m : ℕ := n / p ^ e
      have hm_mul : m * p ^ e = n := Nat.div_mul_cancel hpe_dvd
      have hm_ne : m ≠ 0 := by
        intro hm
        rw [hm, zero_mul] at hm_mul
        exact hn hm_mul.symm
      have hm_lt : m < n := by
        apply Nat.div_lt_self
        · exact Nat.pos_iff_ne_zero.mpr hn
        · exact one_lt_pow₀ hp_prime.one_lt he_pos.ne'
      have hrec : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
        ih m hm_lt hm_ne
      have hsplit :
          (∏ q ∈ n.primeFactors, q ^ n.factorization q) =
            p ^ n.factorization p *
              ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q :=
        (Finset.mul_prod_erase n.primeFactors
          (fun q => q ^ n.factorization q) hp_mem).symm
      have hpf : m.primeFactors = n.primeFactors.erase p := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hq, hqm, _⟩
          refine ⟨?_, hq, ?_, hn⟩
          · intro hqp
            subst q
            have hpow1 : p ^ (e + 1) ∣ n := by
              obtain ⟨r, hr⟩ := hqm
              refine ⟨r, ?_⟩
              rw [← hm_mul, hr, pow_succ]
              ring
            have hle : (p ^ (e + 1)).factorization p ≤ n.factorization p :=
              (((Nat.factorization_le_iff_dvd
                (pow_ne_zero _ hp_prime.ne_zero) hn).mpr hpow1) p)
            dsimp [e] at hle
            simp [hp_prime.factorization_self] at hle
          · rw [← hm_mul]
            exact dvd_mul_of_dvd_left hqm _
        · rintro ⟨hqp, hq, hqn, _⟩
          refine ⟨hq, ?_, hm_ne⟩
          have hcop : Nat.Coprime q (p ^ e) :=
            ((Nat.coprime_primes hq hp_prime).mpr hqp).pow_right e
          have hqmul : q ∣ m * p ^ e := by
            simpa [hm_mul] using hqn
          exact hcop.dvd_of_dvd_mul_right hqmul
      have herase_eq :
          (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) =
            ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        rw [hpf]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hqprime : Nat.Prime q :=
          (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1
        have hfac :
            n.factorization q = m.factorization q + (p ^ e).factorization q := by
          have hfun : n.factorization = m.factorization + (p ^ e).factorization := by
            rw [← hm_mul]
            exact Nat.factorization_mul hm_ne (pow_ne_zero _ hp_prime.ne_zero)
          simpa [Finsupp.add_apply] using congr_arg (fun f => f q) hfun
        have hzero : (p ^ e).factorization q = 0 := by
          by_contra hz
          have hpos : 0 < (p ^ e).factorization q := Nat.pos_of_ne_zero hz
          have hqpow : q ∣ p ^ e :=
            (dvd_pow_self q hpos.ne').trans (Nat.ordProj_dvd (p ^ e) q)
          have hqcop : Nat.Coprime q (p ^ e) :=
            ((Nat.coprime_primes hqprime hp_prime).mpr hqp).pow_right e
          have hdvd : q ∣ Nat.gcd q (p ^ e) := Nat.dvd_gcd dvd_rfl hqpow
          rw [hqcop.gcd_eq_one] at hdvd
          exact hqprime.not_dvd_one hdvd
        rw [hfac, hzero, add_zero]
      rw [hsplit, herase_eq, hrec]
      simpa [e, m, mul_comm] using hm_mul

theorem singleIntegerExcessIdentity_holds :
    SingleIntegerExcessIdentity := by
  intro n hn
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hprod_nat : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    prime_pow_prod_eq_self n hne
  have hprod_real :
      (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    have hcast :
        (((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ)) = (n : ℝ) := by
      exact_mod_cast hprod_nat
    simp only [Nat.cast_prod, Nat.cast_pow] at hcast
    exact hcast
  have hlog_n :
      Real.log (n : ℝ) =
        ∑ p ∈ n.primeFactors,
          (n.factorization p : ℝ) * Real.log (p : ℝ) := by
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
  unfold excessSum
  refine Finset.sum_congr rfl fun p _hp => ?_
  ring

#print axioms singleIntegerExcessIdentity_holds

end ABCConjectureAudit
