import Mathlib

noncomputable section

namespace AbcTripleExcess

def radNat (n : ℕ) : ℝ :=
  ((n.primeFactors).prod fun p => (p : ℝ))

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ)

lemma radNat_pos_of_ne_zero {n : ℕ} (_hn : n ≠ 0) : 0 < radNat n := by
  unfold radNat
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp_prime.pos

lemma prime_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (0 : ℝ) < (p : ℝ) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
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

lemma disjoint_primeFactors_of_coprime {x y : ℕ}
    (_hx : x ≠ 0) (_hy : y ≠ 0) (hcop : Nat.Coprime x y) :
    Disjoint x.primeFactors y.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hpx).1
  have hpx_dvd : p ∣ x := (Nat.mem_primeFactors.mp hpx).2.1
  have hpy_dvd : p ∣ y := (Nat.mem_primeFactors.mp hpy).2.1
  have hg : p ∣ x.gcd y := Nat.dvd_gcd hpx_dvd hpy_dvd
  rw [hcop.gcd_eq_one] at hg
  exact hp_prime.not_dvd_one hg

lemma radNat_mul_of_coprime {x y : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hcop : Nat.Coprime x y) :
    radNat (x * y) = radNat x * radNat y := by
  unfold radNat
  have hpf : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors :=
    Nat.primeFactors_mul hx hy
  have hdisj : Disjoint x.primeFactors y.primeFactors :=
    disjoint_primeFactors_of_coprime hx hy hcop
  rw [hpf, Finset.prod_union hdisj]

lemma radNat_triple_of_add_coprime {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    radNat (a * b * c) = radNat a * radNat b * radNat c := by
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha hb
  have hac : Nat.Coprime a c := coprime_ac_of_add_coprime hsum hcop
  have hbc : Nat.Coprime b c := coprime_bc_of_add_coprime hsum hcop
  have habc_cop : Nat.Coprime (a * b) c := hac.mul_left hbc
  rw [radNat_mul_of_coprime hab_ne hc habc_cop,
    radNat_mul_of_coprime ha hb hcop]

lemma sum_primeFactors_mul_of_coprime {x y : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hcop : Nat.Coprime x y)
    (f : ℕ → ℝ) :
    (∑ p ∈ (x * y).primeFactors, f p) =
      (∑ p ∈ x.primeFactors, f p) + (∑ p ∈ y.primeFactors, f p) := by
  rw [Nat.primeFactors_mul hx hy,
    Finset.sum_union (disjoint_primeFactors_of_coprime hx hy hcop)]

lemma excessSum_triple_of_add_coprime {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    excessSum (a * b * c) = excessSum a + excessSum b + excessSum c := by
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha hb
  have hac : Nat.Coprime a c := coprime_ac_of_add_coprime hsum hcop
  have hbc : Nat.Coprime b c := coprime_bc_of_add_coprime hsum hcop
  have habc_cop : Nat.Coprime (a * b) c := hac.mul_left hbc
  let g : ℕ → ℝ := fun p =>
    ((((a * b * c).factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ)
  have h_abc_eq :
      (∑ p ∈ (a * b * c).primeFactors, g p) =
        (∑ p ∈ (a * b).primeFactors, g p) + (∑ p ∈ c.primeFactors, g p) :=
    sum_primeFactors_mul_of_coprime hab_ne hc habc_cop g
  have h_ab_eq :
      (∑ p ∈ (a * b).primeFactors, g p) =
        (∑ p ∈ a.primeFactors, g p) + (∑ p ∈ b.primeFactors, g p) :=
    sum_primeFactors_mul_of_coprime ha hb hcop g
  have h_a_term : (∑ p ∈ a.primeFactors, g p) = excessSum a := by
    unfold excessSum
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [g]
    have hfac_abc :
        (a * b * c).factorization p =
          (a * b).factorization p + c.factorization p := by
      have h1 : (a * b * c).factorization =
          (a * b).factorization + c.factorization :=
        Nat.factorization_mul hab_ne hc
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) h1
    have hfac_ab :
        (a * b).factorization p = a.factorization p + b.factorization p := by
      have h2 : (a * b).factorization = a.factorization + b.factorization :=
        Nat.factorization_mul ha hb
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) h2
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hpa : p ∣ a := (Nat.mem_primeFactors.mp hp).2.1
    have hpb_zero : b.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < b.factorization p := Nat.pos_of_ne_zero hne
      have hpb : p ∣ b := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd b p)
      have hg : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    have hpc_zero : c.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < c.factorization p := Nat.pos_of_ne_zero hne
      have hpc : p ∣ c := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd c p)
      have hg : p ∣ a.gcd c := Nat.dvd_gcd hpa hpc
      rw [hac.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    rw [hfac_abc, hfac_ab, hpb_zero, hpc_zero, add_zero, add_zero]
  have h_b_term : (∑ p ∈ b.primeFactors, g p) = excessSum b := by
    unfold excessSum
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [g]
    have hfac_abc :
        (a * b * c).factorization p =
          (a * b).factorization p + c.factorization p := by
      have h1 : (a * b * c).factorization =
          (a * b).factorization + c.factorization :=
        Nat.factorization_mul hab_ne hc
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) h1
    have hfac_ab :
        (a * b).factorization p = a.factorization p + b.factorization p := by
      have h2 : (a * b).factorization = a.factorization + b.factorization :=
        Nat.factorization_mul ha hb
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) h2
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hpb : p ∣ b := (Nat.mem_primeFactors.mp hp).2.1
    have hpa_zero : a.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < a.factorization p := Nat.pos_of_ne_zero hne
      have hpa : p ∣ a := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd a p)
      have hg : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    have hpc_zero : c.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < c.factorization p := Nat.pos_of_ne_zero hne
      have hpc : p ∣ c := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd c p)
      have hg : p ∣ b.gcd c := Nat.dvd_gcd hpb hpc
      rw [hbc.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    rw [hfac_abc, hfac_ab, hpa_zero, hpc_zero, zero_add, add_zero]
  have h_c_term : (∑ p ∈ c.primeFactors, g p) = excessSum c := by
    unfold excessSum
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [g]
    have hfac_abc :
        (a * b * c).factorization p =
          (a * b).factorization p + c.factorization p := by
      have h1 : (a * b * c).factorization =
          (a * b).factorization + c.factorization :=
        Nat.factorization_mul hab_ne hc
      simpa [Finsupp.add_apply] using congr_arg (fun f => f p) h1
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hpc : p ∣ c := (Nat.mem_primeFactors.mp hp).2.1
    have hpa_zero : a.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < a.factorization p := Nat.pos_of_ne_zero hne
      have hpa : p ∣ a := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd a p)
      have hg : p ∣ a.gcd c := Nat.dvd_gcd hpa hpc
      rw [hac.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    have hpb_zero : b.factorization p = 0 := by
      by_contra hne
      have hpos : 0 < b.factorization p := Nat.pos_of_ne_zero hne
      have hpb : p ∣ b := (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd b p)
      have hg : p ∣ b.gcd c := Nat.dvd_gcd hpb hpc
      rw [hbc.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    have hab_zero : (a * b).factorization p = 0 := by
      have h2 : (a * b).factorization = a.factorization + b.factorization :=
        Nat.factorization_mul ha hb
      simp [Finsupp.add_apply, h2, hpa_zero, hpb_zero]
    rw [hfac_abc, hab_zero, zero_add]
  have h_lhs : excessSum (a * b * c) = ∑ p ∈ (a * b * c).primeFactors, g p := by
    rfl
  rw [h_lhs, h_abc_eq, h_ab_eq, h_a_term, h_b_term, h_c_term, add_assoc]

theorem log_div_radNat_triple_eq_excessSum {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b = c) (hcop : Nat.Coprime a b)
    (h_log_diff : ∀ n : ℕ, n ≠ 0 →
      Real.log (n : ℝ) - Real.log (radNat n) = excessSum n) :
    Real.log (((a * b * c : ℕ) : ℝ) / radNat (a * b * c)) =
      excessSum a + excessSum b + excessSum c := by
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hprod_pos : (0 : ℝ) < ((a * b * c : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero habc_ne)
  have hrad_pos : 0 < radNat (a * b * c) :=
    radNat_pos_of_ne_zero habc_ne
  rw [Real.log_div hprod_pos.ne' hrad_pos.ne', h_log_diff (a * b * c) habc_ne,
    excessSum_triple_of_add_coprime ha hb hc hsum hcop]

#print axioms excessSum_triple_of_add_coprime
#print axioms log_div_radNat_triple_eq_excessSum

end AbcTripleExcess
