import Mathlib

noncomputable section

namespace ABCConjectureAudit

/-! ## 1. Core Definitions -/

def radNat (n : ℕ) : ℝ :=
  (n.primeFactors).prod fun p => (p : ℝ)

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors,
    (((n.factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ)

structure IsPrimitiveTriple (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hsum : a + b = c
  hcop : Nat.Coprime a b

def tripleExcess (a b c : ℕ) : ℝ :=
  excessSum a + excessSum b + excessSum c

def tripleRadLog (a b c : ℕ) : ℝ :=
  Real.log (radNat (a * b * c))

def summandLog (a b : ℕ) : ℝ :=
  Real.log (a : ℝ) + Real.log (b : ℝ)

def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ {a b c : ℕ}, IsPrimitiveTriple a b c →
        (c : ℝ) ≤ K * Real.rpow (radNat (a * b * c)) (1 + ε)

def ABCLogBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ,
      ∀ {a b c : ℕ}, IsPrimitiveTriple a b c →
        Real.log (c : ℝ) ≤ (1 + ε) * Real.log (radNat (a * b * c)) + C

def SingleIntegerExcessIdentity : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log (n : ℝ) - Real.log (radNat n) = excessSum n

def PrimitiveTripleExcessIdentity : Prop :=
  ∀ {a b c : ℕ}, IsPrimitiveTriple a b c →
    excessSum (a * b * c) = tripleExcess a b c

def RadicalExcessSpec : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ,
      ∀ {a b c : ℕ}, IsPrimitiveTriple a b c →
        tripleExcess a b c ≤ δ * tripleRadLog a b c + C

def CorrectedExcessBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ,
      ∀ {a b c : ℕ}, IsPrimitiveTriple a b c →
        tripleExcess a b c ≤ summandLog a b + ε * tripleRadLog a b c + C

/-! ## 2. Elementary Radical and Excess Bounds -/

lemma one_le_radNat {n : ℕ} : (1 : ℝ) ≤ radNat n := by
  unfold radNat
  have h : 1 ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.one_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.one_le
  have hcast :
      (((∏ p ∈ n.primeFactors, p : ℕ)) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Nat.cast_prod (fun p => p) n.primeFactors
  rw [← hcast]
  exact Nat.one_le_cast.mpr h

lemma radNat_pos {n : ℕ} : 0 < radNat n :=
  lt_of_lt_of_le zero_lt_one one_le_radNat

lemma excessSum_nonneg {n : ℕ} : 0 ≤ excessSum n := by
  refine Finset.sum_nonneg fun p hp => ?_
  have hp' := Nat.mem_primeFactors.mp hp
  have hfac : 0 < n.factorization p :=
    hp'.1.factorization_pos_of_dvd hp'.2.2 hp'.2.1
  exact mul_nonneg
    (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hfac)))
    (Real.log_nonneg ((Nat.cast_le (α := ℝ)).mpr hp'.1.one_le))

/-! ## 3. Power-Family Counterexample to `RadicalExcessSpec` -/

lemma two_le_two_pow {m : ℕ} (hm : 0 < m) : 2 ≤ 2 ^ m := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 hk
      _ = 2 ^ (k + 1) := by rw [pow_succ]

lemma two_pow_pos {m : ℕ} (hm : 0 < m) : 0 < 2 ^ m :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_two_pow hm)

lemma sub_one_pos_of_two_le {x : ℕ} (hx : 2 ≤ x) : 0 < x - 1 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hx)

lemma powerFamily_is_primitive {m : ℕ} (hm : 0 < m) :
    IsPrimitiveTriple 1 (2 ^ m - 1) (2 ^ m) := by
  have hpow : 2 ≤ 2 ^ m := two_le_two_pow hm
  have hsub_pos : 0 < 2 ^ m - 1 := sub_one_pos_of_two_le hpow
  have hsum : 1 + (2 ^ m - 1) = 2 ^ m :=
    Nat.add_sub_of_le (le_trans (by decide : 1 ≤ 2) hpow)
  exact ⟨by decide, hsub_pos, hsum, Nat.coprime_one_left _⟩

private lemma primeFactors_singleton_of_prime {p : ℕ} (hp : Nat.Prime p) :
    Nat.primeFactors p = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · exact absurd h1 hq.ne_one
    · exact h2
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

lemma excessSum_two_pow {m : ℕ} (hm : 0 < m) :
    excessSum (2 ^ m) = ((m : ℝ) - 1) * Real.log 2 := by
  unfold excessSum
  have hfac : (2 ^ m).factorization 2 = m := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [Nat.primeFactors_pow 2 hm.ne', primeFactors_singleton_of_prime Nat.prime_two,
    Finset.sum_singleton, hfac]
  all_goals norm_num

lemma log_radNat_powerFamily_le {m : ℕ} (hm : 0 < m) :
    Real.log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) ≤ 2 * ((m : ℝ) * Real.log 2) := by
  have hpow : 2 ≤ 2 ^ m := two_le_two_pow hm
  have hsub_pos : 0 < 2 ^ m - 1 := sub_one_pos_of_two_le hpow
  have h2nat_pos : 0 < 2 ^ m := two_pow_pos hm
  have hpos : 0 < 1 * (2 ^ m - 1) * 2 ^ m :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 1) hsub_pos) h2nat_pos
  have hdvd : (1 * (2 ^ m - 1) * 2 ^ m).primeFactors.prod id ∣ 1 * (2 ^ m - 1) * 2 ^ m :=
    Nat.prod_primeFactors_dvd _
  have hrad_le_prod : radNat (1 * (2 ^ m - 1) * 2 ^ m) ≤ (((1 * (2 ^ m - 1) * 2 ^ m : ℕ) : ℝ)) := by
    have hle : (1 * (2 ^ m - 1) * 2 ^ m).primeFactors.prod id ≤ 1 * (2 ^ m - 1) * 2 ^ m :=
      Nat.le_of_dvd hpos hdvd
    simpa [radNat, id] using ((Nat.cast_le (α := ℝ)).mpr hle)
  have hprod_le_sq : (((1 * (2 ^ m - 1) * 2 ^ m : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m) := by
    have hsub_le : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
    have hnat : 1 * (2 ^ m - 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := by
      have h1 : 1 * (2 ^ m - 1) * 2 ^ m = (2 ^ m - 1) * 2 ^ m := by rw [one_mul]
      rw [h1]
      exact Nat.mul_le_mul hsub_le le_rfl
    have hcast : (((1 * (2 ^ m - 1) * 2 ^ m : ℕ) : ℝ)) ≤ (((2 ^ m * 2 ^ m : ℕ) : ℝ)) :=
      (Nat.cast_le (α := ℝ)).mpr hnat
    have hrhs : (((2 ^ m * 2 ^ m : ℕ) : ℝ)) = ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m) := by
      simp [Nat.cast_mul, Nat.cast_pow]
    rw [hrhs] at hcast
    exact hcast
  have hlog_mono :
      Real.log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) ≤
        Real.log (((2 : ℝ) ^ m) * ((2 : ℝ) ^ m)) :=
    Real.log_le_log radNat_pos (le_trans hrad_le_prod hprod_le_sq)
  have h2pow_real_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num : (0 : ℝ) < 2) m
  rw [Real.log_mul h2pow_real_pos.ne' h2pow_real_pos.ne', Real.log_pow] at hlog_mono
  have heq : ((m : ℝ) * Real.log 2) + ((m : ℝ) * Real.log 2) = 2 * ((m : ℝ) * Real.log 2) := by
    ring
  rw [heq] at hlog_mono
  exact hlog_mono

theorem not_radicalExcessSpec : ¬ RadicalExcessSpec := by
  intro hspec
  obtain ⟨C, hC⟩ := hspec (1 / 4 : ℝ) (by norm_num)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) * Real.log 2 := mul_pos (by norm_num) hlog2
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log 2 + C + 1) / ((1 / 2 : ℝ) * Real.log 2))
  let m : ℕ := k + 1
  have hm : 0 < m := Nat.succ_pos k
  have htrip := powerFamily_is_primitive hm
  have hbound := hC htrip
  have hex2 := excessSum_two_pow hm
  have hlog_rad := log_radNat_powerFamily_le hm
  have hsum_ge : ((m : ℝ) - 1) * Real.log 2 ≤ tripleExcess 1 (2 ^ m - 1) (2 ^ m) := by
    unfold tripleExcess
    have h1 : excessSum (2 ^ m) ≤ excessSum (2 ^ m - 1) + excessSum (2 ^ m) :=
      le_add_of_nonneg_left excessSum_nonneg
    have h2 :
        excessSum (2 ^ m - 1) + excessSum (2 ^ m) ≤
          excessSum 1 + (excessSum (2 ^ m - 1) + excessSum (2 ^ m)) :=
      le_add_of_nonneg_left excessSum_nonneg
    have h3 :
        excessSum 1 + (excessSum (2 ^ m - 1) + excessSum (2 ^ m)) =
          excessSum 1 + excessSum (2 ^ m - 1) + excessSum (2 ^ m) := by
      ring
    have hle_mid :
        excessSum (2 ^ m) ≤ excessSum 1 + excessSum (2 ^ m - 1) + excessSum (2 ^ m) := by
      rw [← h3]
      exact le_trans h1 h2
    rw [← hex2]
    exact hle_mid
  have hmain : ((m : ℝ) - 1) * Real.log 2 ≤ (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) + C := by
    have hq :
        (1 / 4 : ℝ) * Real.log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) ≤
          (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_rad (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have heq : (1 / 4 : ℝ) * (2 * ((m : ℝ) * Real.log 2)) = (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) := by
        ring
      rw [heq] at hmul
      exact hmul
    have hq_c :
        (1 / 4 : ℝ) * Real.log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) + C ≤
          (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) + C :=
      add_le_add hq (le_refl C)
    have hbound' :
        tripleExcess 1 (2 ^ m - 1) (2 ^ m) ≤
          (1 / 4 : ℝ) * Real.log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) + C := by
      simpa [tripleRadLog] using hbound
    exact le_trans (le_trans hsum_ge hbound') hq_c
  have hm_gt_k : (k : ℝ) < (m : ℝ) := (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_succ_self k)
  have hmul_gt : Real.log 2 + C + 1 < (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) := by
    have h1 := mul_lt_mul_of_pos_right hk hhalf
    have h2 := mul_lt_mul_of_pos_right hm_gt_k hhalf
    have h3 := lt_trans h1 h2
    rw [div_mul_cancel₀ _ hhalf.ne'] at h3
    have hcomm : (m : ℝ) * ((1 / 2 : ℝ) * Real.log 2) = (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) := by
      ring
    rw [hcomm] at h3
    exact h3
  have hdiff : ((m : ℝ) - 1) * Real.log 2 - ((1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) + C) ≤ 0 :=
    sub_nonpos.mpr hmain
  have hpos : 0 < ((m : ℝ) - 1) * Real.log 2 - ((1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) + C) := by
    have heq :
        ((m : ℝ) - 1) * Real.log 2 - ((1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) + C) =
          (1 / 2 : ℝ) * ((m : ℝ) * Real.log 2) - (Real.log 2 + C) := by
      ring
    rw [heq]
    exact sub_pos.mpr (lt_trans (lt_add_of_pos_right (Real.log 2 + C) zero_lt_one) hmul_gt)
  exact not_lt_of_ge hdiff hpos

/-! ## 4. Single-Integer and Primitive-Triple Excess Identities -/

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
    · have hgt : 1 < n :=
        lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)) (Ne.symm hn1)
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
      have hm_lt : m < n :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hn)
          (one_lt_pow₀ hp_prime.one_lt he_pos.ne')
      have hrec : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
        ih m hm_lt hm_ne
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
              have hcomm_pe : p * p ^ e = p ^ e * p := by
                rw [Nat.mul_comm p (p ^ e)]
              calc
                n = m * p ^ e := hm_mul.symm
                _ = (p * r) * p ^ e := by rw [hr]
                _ = r * (p * p ^ e) := by ring
                _ = r * (p ^ e * p) := congrArg (fun x => r * x) hcomm_pe
                _ = p ^ (e + 1) * r := by rw [Nat.pow_succ, Nat.mul_comm]
            have hle : (p ^ (e + 1)).factorization p ≤ n.factorization p :=
              (((Nat.factorization_le_iff_dvd (pow_ne_zero _ hp_prime.ne_zero) hn).mpr hpow1) p)
            dsimp [e] at hle
            simp [hp_prime.factorization_self] at hle
          · rw [← hm_mul]
            exact dvd_mul_of_dvd_left hqm _
        · rintro ⟨hpq, hq, hqn, _⟩
          refine ⟨hq, ?_, hm_ne⟩
          have hcop : Nat.Coprime q (p ^ e) :=
            ((Nat.coprime_primes hq hp_prime).mpr hpq).pow_right e
          exact hcop.dvd_of_dvd_mul_right (by simpa [hm_mul] using hqn)
      have herase_eq :
          (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) =
            ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        rw [hpf]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hqprime : Nat.Prime q :=
          (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1
        have hfac : n.factorization q = m.factorization q + (p ^ e).factorization q := by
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
      rw [← Finset.mul_prod_erase n.primeFactors _ hp_mem, herase_eq, hrec]
      simpa [e, m, mul_comm] using hm_mul

theorem singleIntegerExcessIdentity_holds : SingleIntegerExcessIdentity := by
  intro n hn
  have hprod_real : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) (prime_pow_prod_eq_self n hn.ne')
    simpa [Nat.cast_prod, Nat.cast_pow] using hcast
  have hlog_n : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← hprod_real, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'
  have hlog_rad : Real.log (radNat n) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    unfold radNat
    rw [Real.log_prod]
    intro p hp
    exact (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'
  rw [hlog_n, hlog_rad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hterm :
      (((n.factorization p : ℕ) : ℝ)) * Real.log (p : ℝ) - Real.log (p : ℝ) =
        (((n.factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ) := by
    ring
  exact hterm

private lemma factorization_mul_of_not_mem
    {x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hp_not_y : p ∉ y.primeFactors) :
    (x * y).factorization p = x.factorization p := by
  have hmul : (x * y).factorization p = x.factorization p + y.factorization p := by
    simpa [Finsupp.add_apply] using congr_arg (fun f => f p) (Nat.factorization_mul hx hy)
  have hy_zero : y.factorization p = 0 := by
    by_contra hz
    have hpos : 0 < y.factorization p := Nat.pos_of_ne_zero hz
    have hdvd : p ∣ y := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd y p)
    by_cases hp_prime : Nat.Prime p
    · exact hp_not_y (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hy⟩)
    · exact hz (Nat.factorization_eq_zero_of_not_prime y hp_prime)
  rw [hmul, hy_zero, add_zero]

private lemma excessSum_mul_of_coprime
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hcop : Nat.Coprime x y) :
    excessSum (x * y) = excessSum x + excessSum y := by
  have hdisj : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpx hpy
    have hpx' := Nat.mem_primeFactors.mp hpx
    have hpy' := Nat.mem_primeFactors.mp hpy
    have hdvd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx'.2.1 hpy'.2.1
    rw [hcop.gcd_eq_one] at hdvd
    exact hpx'.1.not_dvd_one hdvd
  unfold excessSum
  rw [Nat.primeFactors_mul hx hy, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [factorization_mul_of_not_mem hx hy ((Finset.disjoint_left.mp hdisj) hp)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hmul : (x * y).factorization p = x.factorization p + y.factorization p := by
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) (Nat.factorization_mul hx hy)
    have hx_zero : x.factorization p = 0 := by
      by_contra hz
      have hpos : 0 < x.factorization p := Nat.pos_of_ne_zero hz
      have hdvd : p ∣ x := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd x p)
      by_cases hp_prime : Nat.Prime p
      · exact ((Finset.disjoint_right.mp hdisj) hp) (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hx⟩)
      · exact hz (Nat.factorization_eq_zero_of_not_prime x hp_prime)
    rw [hmul, hx_zero, zero_add]

theorem primitiveTripleExcessIdentity_holds : PrimitiveTripleExcessIdentity := by
  intro a b c h
  obtain ⟨ha, hb, hsum, hcop_ab⟩ := h
  have hc : 0 < c := by
    rw [← hsum]
    exact Nat.add_pos_left ha b
  have hcop_ac : Nat.Coprime a c := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop_ab
  have hcop_bc : Nat.Coprime b c := by rw [← hsum, Nat.add_comm]; exact Nat.coprime_self_add_right.mpr hcop_ab.symm
  calc
    excessSum (a * b * c) = excessSum (a * b) + excessSum c :=
      excessSum_mul_of_coprime (mul_ne_zero ha.ne' hb.ne') hc.ne' (hcop_ac.mul_left hcop_bc)
    _ = (excessSum a + excessSum b) + excessSum c := by
      rw [excessSum_mul_of_coprime ha.ne' hb.ne' hcop_ab]
    _ = excessSum a + excessSum b + excessSum c := by ring

/-! ## 5. Logarithmic Identities and Bound Equivalences -/

theorem log_abc_eq_rad_plus_excess
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity)
    {a b c : ℕ} (h : IsPrimitiveTriple a b c) :
    Real.log (((a * b * c : ℕ) : ℝ)) = Real.log (radNat (a * b * c)) + tripleExcess a b c := by
  have hc : 0 < c := by
    rw [← h.hsum]
    exact Nat.add_pos_left h.ha b
  have hid :
      Real.log (((a * b * c : ℕ) : ℝ)) - Real.log (radNat (a * b * c)) = tripleExcess a b c := by
    rw [hsingle (a * b * c) (Nat.mul_pos (Nat.mul_pos h.ha h.hb) hc), htriple h]
  have hadd := congrArg (fun x => x + Real.log (radNat (a * b * c))) hid
  rw [sub_add_cancel] at hadd
  calc
    Real.log (((a * b * c : ℕ) : ℝ))
      = tripleExcess a b c + Real.log (radNat (a * b * c)) := hadd
    _ = Real.log (radNat (a * b * c)) + tripleExcess a b c := by ring

private lemma log_abc_eq_log_a_add_log_b_add_log_c
    {a b c : ℕ} (h : IsPrimitiveTriple a b c) :
    Real.log (((a * b * c : ℕ) : ℝ)) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by
  have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr h.ha
  have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr h.hb
  have hc : (0 : ℝ) < (c : ℝ) := by
    rw [← h.hsum]
    exact Nat.cast_pos.mpr (Nat.add_pos_left h.ha b)
  have hab : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha hb
  have hcast : (((a * b * c : ℕ) : ℝ)) = ((a : ℝ) * (b : ℝ)) * (c : ℝ) := by
    simp [Nat.cast_mul, mul_assoc]
  calc
    Real.log (((a * b * c : ℕ) : ℝ))
      = Real.log (((a : ℝ) * (b : ℝ)) * (c : ℝ)) := by rw [hcast]
    _ = Real.log ((a : ℝ) * (b : ℝ)) + Real.log (c : ℝ) := Real.log_mul hab.ne' hc.ne'
    _ = (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ) := by rw [Real.log_mul ha.ne' hb.ne']
    _ = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by ring

theorem abcLogBound_of_correctedExcessBound
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity)
    (hcorrected : CorrectedExcessBound) :
    ABCLogBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := hcorrected ε hε
  refine ⟨C, fun {a b c} h => ?_⟩
  have hidentity := log_abc_eq_rad_plus_excess hsingle htriple h
  have hproduct := log_abc_eq_log_a_add_log_b_add_log_c h
  have hbound_unfolded :
      excessSum a + excessSum b + excessSum c ≤
        (Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C := by
    simpa [tripleExcess, summandLog, tripleRadLog] using hC h
  have hprod_step :
      Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) ≤
        Real.log (radNat (a * b * c)) +
          ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C) := by
    rw [← hproduct, hidentity]
    exact add_le_add (le_refl _) hbound_unfolded
  have h1 :
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ) ≤
        (Real.log (a : ℝ) + Real.log (b : ℝ)) + ((1 + ε) * Real.log (radNat (a * b * c)) + C) := by
    calc
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ)
        = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by ring
      _ ≤ Real.log (radNat (a * b * c)) +
            ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C) :=
          hprod_step
      _ = (Real.log (a : ℝ) + Real.log (b : ℝ)) + ((1 + ε) * Real.log (radNat (a * b * c)) + C) := by
          ring
  have hsub := sub_le_sub_right h1 (Real.log (a : ℝ) + Real.log (b : ℝ))
  have hlhs_sub :
      ((Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ)) -
          (Real.log (a : ℝ) + Real.log (b : ℝ)) = Real.log (c : ℝ) := by
    ring
  have hrhs_sub :
      ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ((1 + ε) * Real.log (radNat (a * b * c)) + C)) -
          (Real.log (a : ℝ) + Real.log (b : ℝ)) =
        (1 + ε) * Real.log (radNat (a * b * c)) + C := by
    ring
  rw [hlhs_sub, hrhs_sub] at hsub
  exact hsub

theorem correctedExcessBound_of_abcLogBound
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity)
    (hlog : ABCLogBound) :
    CorrectedExcessBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := hlog ε hε
  refine ⟨C, fun {a b c} h => ?_⟩
  have hidentity := log_abc_eq_rad_plus_excess hsingle htriple h
  have hproduct := log_abc_eq_log_a_add_log_b_add_log_c h
  have hab_add_log_c :
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ) ≤
        (Real.log (a : ℝ) + Real.log (b : ℝ)) + ((1 + ε) * Real.log (radNat (a * b * c)) + C) :=
    add_le_add (le_refl _) (hC h)
  have hlhs_eq :
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ) =
        Real.log (radNat (a * b * c)) + tripleExcess a b c := by
    calc
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ)
        = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by ring
      _ = Real.log (((a * b * c : ℕ) : ℝ)) := hproduct.symm
      _ = Real.log (radNat (a * b * c)) + tripleExcess a b c := hidentity
  have hwith_rad :
      Real.log (radNat (a * b * c)) + tripleExcess a b c ≤
        Real.log (radNat (a * b * c)) +
          ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C) := by
    rw [← hlhs_eq]
    calc
      (Real.log (a : ℝ) + Real.log (b : ℝ)) + Real.log (c : ℝ)
        ≤ (Real.log (a : ℝ) + Real.log (b : ℝ)) +
            ((1 + ε) * Real.log (radNat (a * b * c)) + C) := hab_add_log_c
      _ = Real.log (radNat (a * b * c)) +
            ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C) := by
          ring
  have hsub_rad := sub_le_sub_right hwith_rad (Real.log (radNat (a * b * c)))
  have hlhs_rad_sub :
      (Real.log (radNat (a * b * c)) + tripleExcess a b c) - Real.log (radNat (a * b * c)) =
        tripleExcess a b c := by
    ring
  have hrhs_rad_sub :
      (Real.log (radNat (a * b * c)) +
          ((Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C)) -
          Real.log (radNat (a * b * c)) =
        (Real.log (a : ℝ) + Real.log (b : ℝ)) + ε * Real.log (radNat (a * b * c)) + C := by
    ring
  rw [hlhs_rad_sub, hrhs_rad_sub] at hsub_rad
  simpa [summandLog, tripleRadLog] using hsub_rad

theorem correctedExcessBound_iff_abcLogBound
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity) :
    CorrectedExcessBound ↔ ABCLogBound :=
  ⟨abcLogBound_of_correctedExcessBound hsingle htriple,
   correctedExcessBound_of_abcLogBound hsingle htriple⟩

theorem abcConjecture_of_abcLogBound (hlog : ABCLogBound) : ABCConjecture := by
  intro ε hε
  obtain ⟨C, hC⟩ := hlog ε hε
  refine ⟨Real.exp C, Real.exp_pos C, fun {a b c} h => ?_⟩
  have hc : 0 < c := by
    rw [← h.hsum]
    exact Nat.add_pos_left h.ha b
  have hexp_le :
      Real.exp (Real.log (c : ℝ)) ≤
        Real.exp ((1 + ε) * Real.log (radNat (a * b * c)) + C) :=
    Real.exp_le_exp.mpr (hC h)
  have hrpow_base :
      (radNat (a * b * c)).rpow (1 + ε) =
        Real.exp (Real.log (radNat (a * b * c)) * (1 + ε)) :=
    Real.rpow_def_of_pos radNat_pos (1 + ε)
  have hexp_comm :
      Real.exp (Real.log (radNat (a * b * c)) * (1 + ε)) =
        Real.exp ((1 + ε) * Real.log (radNat (a * b * c))) := by
    congr 1
    ring
  rw [Real.exp_log (Nat.cast_pos.mpr hc), Real.exp_add, ← hrpow_base.trans hexp_comm, mul_comm] at hexp_le
  exact hexp_le

lemma abcLogBound_of_abcConjecture (habc : ABCConjecture) : ABCLogBound := by
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ := habc ε hε
  refine ⟨Real.log K, fun {a b c} h => ?_⟩
  have hc : 0 < c := by
    rw [← h.hsum]
    exact Nat.add_pos_left h.ha b
  have hlog_c : Real.log (c : ℝ) ≤ Real.log (K * Real.rpow (radNat (a * b * c)) (1 + ε)) :=
    Real.log_le_log (Nat.cast_pos.mpr hc) (hK h)
  have hrpow_pos : 0 < Real.rpow (radNat (a * b * c)) (1 + ε) :=
    Real.rpow_pos_of_pos radNat_pos (1 + ε)
  have hrpow_log :
      Real.log (Real.rpow (radNat (a * b * c)) (1 + ε)) =
        (1 + ε) * Real.log (radNat (a * b * c)) :=
    Real.log_rpow radNat_pos (1 + ε)
  calc
    Real.log (c : ℝ)
      ≤ Real.log (K * Real.rpow (radNat (a * b * c)) (1 + ε)) := hlog_c
    _ = Real.log K + Real.log (Real.rpow (radNat (a * b * c)) (1 + ε)) :=
        Real.log_mul hK_pos.ne' hrpow_pos.ne'
    _ = Real.log K + (1 + ε) * Real.log (radNat (a * b * c)) := by
        rw [hrpow_log]
    _ = (1 + ε) * Real.log (radNat (a * b * c)) + Real.log K := by
        ring

theorem abcConjecture_iff_abcLogBound :
    ABCConjecture ↔ ABCLogBound :=
  ⟨abcLogBound_of_abcConjecture, abcConjecture_of_abcLogBound⟩

theorem correctedExcessBound_iff_abcConjecture
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity) :
    CorrectedExcessBound ↔ ABCConjecture :=
  (correctedExcessBound_iff_abcLogBound hsingle htriple).trans
    abcConjecture_iff_abcLogBound.symm

theorem abcConjecture_of_correctedExcessBound
    (hsingle : SingleIntegerExcessIdentity)
    (htriple : PrimitiveTripleExcessIdentity)
    (hcorrected : CorrectedExcessBound) :
    ABCConjecture :=
  abcConjecture_of_abcLogBound
    (abcLogBound_of_correctedExcessBound hsingle htriple hcorrected)

theorem abcAuditCoreBundle :
    SingleIntegerExcessIdentity ∧
      PrimitiveTripleExcessIdentity ∧
      (CorrectedExcessBound ↔ ABCLogBound) :=
  ⟨singleIntegerExcessIdentity_holds,
   primitiveTripleExcessIdentity_holds,
   correctedExcessBound_iff_abcLogBound
     singleIntegerExcessIdentity_holds
     primitiveTripleExcessIdentity_holds⟩

theorem abcConjecture_of_bundle_and_correctedExcessBound
    (hbundle :
      SingleIntegerExcessIdentity ∧
        PrimitiveTripleExcessIdentity ∧
        (CorrectedExcessBound ↔ ABCLogBound))
    (hcorrected : CorrectedExcessBound) :
    ABCConjecture :=
  abcConjecture_of_abcLogBound (hbundle.2.2.mp hcorrected)

/-! ## 6. Concrete Triple Evaluations (`1 + 8 = 9` and `1 + 80 = 81`) -/

lemma excessSum_one : excessSum 1 = 0 := by
  simp [excessSum]

lemma tripleExcess_one_eight_nine :
    tripleExcess 1 8 9 = 2 * Real.log 2 + Real.log 3 := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  have hfac8 : (8 : ℕ).factorization 2 = 3 := by
    rw [h8, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hfac9 : (9 : ℕ).factorization 3 = 2 := by
    rw [h9, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf8 : (8 : ℕ).primeFactors = {2} := by
    rw [h8, Nat.primeFactors_pow 2 (by norm_num),
      primeFactors_singleton_of_prime Nat.prime_two]
  have hpf9 : (9 : ℕ).primeFactors = {3} := by
    rw [h9, Nat.primeFactors_pow 3 (by norm_num),
      primeFactors_singleton_of_prime Nat.prime_three]
  have hex8 : excessSum 8 = 2 * Real.log 2 := by
    unfold excessSum
    rw [hpf8, Finset.sum_singleton, hfac8]
    norm_num
  have hex9 : excessSum 9 = Real.log 3 := by
    unfold excessSum
    rw [hpf9, Finset.sum_singleton, hfac9]
    norm_num
  unfold tripleExcess
  rw [excessSum_one, hex8, hex9]
  ring

lemma tripleExcess_one_eighty_eightyOne :
    tripleExcess 1 80 81 = 3 * Real.log 2 + 3 * Real.log 3 := by
  have h80 : (80 : ℕ) = 16 * 5 := by norm_num
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
  have hfac80_2 : (80 : ℕ).factorization 2 = 4 := by
    have hfun : (80 : ℕ).factorization = (16 : ℕ).factorization + (5 : ℕ).factorization := by
      rw [h80, Nat.factorization_mul (by norm_num) (by norm_num)]
    have happ := congr_arg (fun f => f 2) hfun
    simp only [Finsupp.add_apply] at happ
    have h16_2 : (16 : ℕ).factorization 2 = 4 := by
      rw [h16, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h5_2 : (5 : ℕ).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      norm_num
    rw [happ, h16_2, h5_2, add_zero]
  have hfac80_5 : (80 : ℕ).factorization 5 = 1 := by
    have hfun : (80 : ℕ).factorization = (16 : ℕ).factorization + (5 : ℕ).factorization := by
      rw [h80, Nat.factorization_mul (by norm_num) (by norm_num)]
    have happ := congr_arg (fun f => f 5) hfun
    simp only [Finsupp.add_apply] at happ
    have h16_5 : (16 : ℕ).factorization 5 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      norm_num
    have h5_5 : (5 : ℕ).factorization 5 = 1 := by
      rw [Nat.Prime.factorization_self Nat.prime_five]
    rw [happ, h16_5, h5_5, zero_add]
  have hpf80 : (80 : ℕ).primeFactors = insert 2 {5} := by
    rw [h80, Nat.primeFactors_mul (by norm_num) (by norm_num),
      h16, Nat.primeFactors_pow 2 (by norm_num),
      primeFactors_singleton_of_prime Nat.prime_two,
      primeFactors_singleton_of_prime Nat.prime_five]
    ext p
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hpf81 : (81 : ℕ).primeFactors = {3} := by
    rw [h81, Nat.primeFactors_pow 3 (by norm_num),
      primeFactors_singleton_of_prime Nat.prime_three]
  have hfac81_3 : (81 : ℕ).factorization 3 = 4 := by
    rw [h81, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hex80 : excessSum 80 = 3 * Real.log 2 := by
    unfold excessSum
    rw [hpf80, Finset.sum_insert (by simp), Finset.sum_singleton, hfac80_2, hfac80_5]
    norm_num
  have hex81 : excessSum 81 = 3 * Real.log 3 := by
    unfold excessSum
    rw [hpf81, Finset.sum_singleton, hfac81_3]
    norm_num
  unfold tripleExcess
  rw [excessSum_one, hex80, hex81]
  ring

/-! ## 7. Axiom Audit -/

#print axioms one_le_radNat
#print axioms radNat_pos
#print axioms excessSum_nonneg
#print axioms not_radicalExcessSpec
#print axioms singleIntegerExcessIdentity_holds
#print axioms primitiveTripleExcessIdentity_holds
#print axioms correctedExcessBound_iff_abcLogBound
#print axioms abcConjecture_of_abcLogBound
#print axioms abcLogBound_of_abcConjecture
#print axioms abcConjecture_iff_abcLogBound
#print axioms correctedExcessBound_iff_abcConjecture
#print axioms abcConjecture_of_correctedExcessBound
#print axioms abcAuditCoreBundle
#print axioms abcConjecture_of_bundle_and_correctedExcessBound
#print axioms tripleExcess_one_eight_nine
#print axioms tripleExcess_one_eighty_eightyOne

end ABCConjectureAudit
