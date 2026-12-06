import Mathlib

noncomputable section

namespace AbcExcessBound

def radNat (n : ℕ) : ℝ :=
  ((n.primeFactors).prod fun p => (p : ℝ))

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ) - 1) * Real.log (p : ℝ)

lemma radNat_pos_of_ne_zero {n : ℕ} (_hn : n ≠ 0) : 0 < radNat n := by
  unfold radNat
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp_prime.pos

/-- Given an ABC-style upper bound on `Real.log ((a * b * c : ℕ) : ℝ) - Real.log (radNat (a * b * c))`,
    transfer that upper bound directly to `excessSum a + excessSum b + excessSum c`. -/
theorem excessSum_triple_le_of_log_diff_le {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h_triple_eq :
      ∀ n : ℕ, n ≠ 0 →
        Real.log (n : ℝ) - Real.log (radNat n) = excessSum n)
    (h_split :
      excessSum (a * b * c) = excessSum a + excessSum b + excessSum c)
    {bound : ℝ}
    (h_bound :
      Real.log (((a * b * c : ℕ) : ℝ)) - Real.log (radNat (a * b * c)) ≤ bound) :
    excessSum a + excessSum b + excessSum c ≤ bound := by
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have h_re :
      Real.log (((a * b * c : ℕ) : ℝ)) - Real.log (radNat (a * b * c)) =
        excessSum a + excessSum b + excessSum c := by
    calc
      Real.log (((a * b * c : ℕ) : ℝ)) - Real.log (radNat (a * b * c))
          = excessSum (a * b * c) := h_triple_eq (a * b * c) habc_ne
      _ = excessSum a + excessSum b + excessSum c := h_split
  linarith

#print axioms excessSum_triple_le_of_log_diff_le

end AbcExcessBound
