import Mathlib

noncomputable section

namespace ABCConjectureAudit

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors,
    (((n.factorization p : ℕ) : ℝ) - 1) *
      Real.log (p : ℝ)

structure IsPrimitiveTriple (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hsum : a + b = c
  hcop : Nat.Coprime a b

def PrimitiveTripleExcessIdentity : Prop :=
  ∀ {a b c : ℕ},
    IsPrimitiveTriple a b c →
    excessSum (a * b * c) =
      excessSum a + excessSum b + excessSum c

theorem coprime_ac_of_primitive
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    Nat.Coprime a c := by
  obtain ⟨_, _, hsum, hcop⟩ := h
  rw [← hsum]
  exact Nat.coprime_self_add_right.mpr hcop

theorem coprime_bc_of_primitive
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    Nat.Coprime b c := by
  obtain ⟨_, _, hsum, hcop⟩ := h
  rw [← hsum, Nat.add_comm]
  exact Nat.coprime_self_add_right.mpr hcop.symm

private lemma primeFactors_disjoint_of_coprime
    {x y : ℕ}
    (hcop : Nat.Coprime x y) :
    Disjoint x.primeFactors y.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  have hpx' := Nat.mem_primeFactors.mp hpx
  have hpy' := Nat.mem_primeFactors.mp hpy
  have hdvd_gcd : p ∣ Nat.gcd x y :=
    Nat.dvd_gcd hpx'.2.1 hpy'.2.1
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact hpx'.1.not_dvd_one hdvd_gcd

private lemma factorization_mul_eq_left_of_not_mem
    {x y p : ℕ}
    (hx : x ≠ 0)
    (hy : y ≠ 0)
    (hp_not_y : p ∉ y.primeFactors) :
    (x * y).factorization p = x.factorization p := by
  have hmul : (x * y).factorization p = x.factorization p + y.factorization p := by
    have hfun : (x * y).factorization = x.factorization + y.factorization :=
      Nat.factorization_mul hx hy
    simpa [Finsupp.add_apply] using congr_arg (fun f => f p) hfun
  have hy_zero : y.factorization p = 0 := by
    by_contra hz
    have hpos : 0 < y.factorization p := Nat.pos_of_ne_zero hz
    have hdvd : p ∣ y :=
      (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd y p)
    by_cases hp_prime : Nat.Prime p
    · exact hp_not_y (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hy⟩)
    · have hzero_nonprime : y.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_prime y hp_prime
      exact hz hzero_nonprime
  rw [hmul, hy_zero, add_zero]

private lemma factorization_mul_eq_right_of_not_mem
    {x y p : ℕ}
    (hx : x ≠ 0)
    (hy : y ≠ 0)
    (hp_not_x : p ∉ x.primeFactors) :
    (x * y).factorization p = y.factorization p := by
  have hmul : (x * y).factorization p = x.factorization p + y.factorization p := by
    have hfun : (x * y).factorization = x.factorization + y.factorization :=
      Nat.factorization_mul hx hy
    simpa [Finsupp.add_apply] using congr_arg (fun f => f p) hfun
  have hx_zero : x.factorization p = 0 := by
    by_contra hz
    have hpos : 0 < x.factorization p := Nat.pos_of_ne_zero hz
    have hdvd : p ∣ x :=
      (dvd_pow_self p hpos.ne').trans (Nat.ordProj_dvd x p)
    by_cases hp_prime : Nat.Prime p
    · exact hp_not_x (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hx⟩)
    · have hzero_nonprime : x.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_prime x hp_prime
      exact hz hzero_nonprime
  rw [hmul, hx_zero, zero_add]

private lemma excessSum_mul_of_coprime
    {x y : ℕ}
    (hx : x ≠ 0)
    (hy : y ≠ 0)
    (hcop : Nat.Coprime x y) :
    excessSum (x * y) = excessSum x + excessSum y := by
  unfold excessSum
  have hpf : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors :=
    Nat.primeFactors_mul hx hy
  have hdisj : Disjoint x.primeFactors y.primeFactors :=
    primeFactors_disjoint_of_coprime hcop
  rw [hpf, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_not_y : p ∉ y.primeFactors :=
      (Finset.disjoint_left.mp hdisj) hp
    rw [factorization_mul_eq_left_of_not_mem hx hy hp_not_y]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_not_x : p ∉ x.primeFactors :=
      (Finset.disjoint_right.mp hdisj) hp
    rw [factorization_mul_eq_right_of_not_mem hx hy hp_not_x]

theorem primitiveTripleExcessIdentity_holds :
    PrimitiveTripleExcessIdentity := by
  intro a b c h
  obtain ⟨ha, hb, hsum, hcop_ab⟩ := h
  have htrip : IsPrimitiveTriple a b c := ⟨ha, hb, hsum, hcop_ab⟩
  have hc : 0 < c := by omega
  have ha_ne : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
  have hb_ne : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
  have hc_ne : c ≠ 0 := Nat.pos_iff_ne_zero.mp hc
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
  have hcop_ac : Nat.Coprime a c := coprime_ac_of_primitive htrip
  have hcop_bc : Nat.Coprime b c := coprime_bc_of_primitive htrip
  have hcop_abc : Nat.Coprime (a * b) c :=
    hcop_ac.mul_left hcop_bc
  calc
    excessSum (a * b * c) = excessSum (a * b) + excessSum c :=
      excessSum_mul_of_coprime hab_ne hc_ne hcop_abc
    _ = (excessSum a + excessSum b) + excessSum c := by
      rw [excessSum_mul_of_coprime ha_ne hb_ne hcop_ab]
    _ = excessSum a + excessSum b + excessSum c := by
      ring

#print axioms primitiveTripleExcessIdentity_holds

end ABCConjectureAudit
