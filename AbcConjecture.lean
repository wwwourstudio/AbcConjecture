import Mathlib

noncomputable section

namespace ABCConjectureAudit

/-!
ABCConjectureAudit.lean

Revised ABC research framework.

The proposed RadicalExcessSpec is retained as a target
for explicit refutation, not as an assumption in an
ABC proof.

No conjectural result is introduced as an axiom.
No sorry is intentionally used.
-/

/-! ## 1. Radical and prime-power excess -/

def radNat (n : ℕ) : ℝ :=
  (n.primeFactors).prod fun p => (p : ℝ)

def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors,
    (((n.factorization p : ℕ) : ℝ) - 1) *
      Real.log (p : ℝ)

/-! ## 2. Primitive triples -/

structure IsPrimitiveTriple (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hsum : a + b = c
  hcop : Nat.Coprime a b

theorem primitive_c_positive
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    0 < c := by
  obtain ⟨ha, hb, hsum, _⟩ := h
  rw [← hsum]
  omega

theorem primitive_c_at_least_two
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    2 ≤ c := by
  obtain ⟨ha, hb, hsum, _⟩ := h
  rw [← hsum]
  omega

/-! ## 3. Standard ABC conjecture -/

def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        (c : ℝ) ≤
          K * Real.rpow
            (radNat (a * b * c))
            (1 + ε)

def ABCLogBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ,
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        Real.log (c : ℝ) ≤
          (1 + ε) *
            Real.log (radNat (a * b * c)) + C

/-! ## 4. Exact excess identities -/

def SingleIntegerExcessIdentity : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log (n : ℝ) - Real.log (radNat n) =
      excessSum n

def PrimitiveTripleExcessIdentity : Prop :=
  ∀ {a b c : ℕ},
    IsPrimitiveTriple a b c →
    excessSum (a * b * c) =
      excessSum a + excessSum b + excessSum c

/-! ## 5. Proposed excess estimate -/

/--
This proposed estimate is retained for audit purposes.
It is not assumed in any proof of ABC.
-/
def RadicalExcessSpec : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ,
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        excessSum a + excessSum b + excessSum c ≤
          δ * Real.log (radNat (a * b * c)) + C

/-! ## 6. Power-family counterexample construction -/

/-- The power-family triple. -/
def powerFamily (m : ℕ) : ℕ × ℕ × ℕ :=
  (1, 2 ^ m - 1, 2 ^ m)

/--
For every positive m, 2^m is at least 2.

The proof uses the successor form of m and the elementary
fact that every natural power of 2 is positive.
-/
theorem two_le_two_pow
    {m : ℕ}
    (hm : 0 < m) :
    2 ≤ 2 ^ m := by
  cases m with
  | zero =>
      omega
  | succ k =>
      have hk : 1 ≤ 2 ^ k :=
        Nat.one_le_pow k 2 (by norm_num)
      calc
        2 = 1 * 2 := by norm_num
        _ ≤ 2 ^ k * 2 :=
          Nat.mul_le_mul_right 2 hk
        _ = 2 ^ (k + 1) := by
          rw [pow_succ]

/--
The power-family construction gives a positive primitive
additive triple.
-/
theorem powerFamily_is_primitive
    {m : ℕ}
    (hm : 0 < m) :
    IsPrimitiveTriple 1 (2 ^ m - 1) (2 ^ m) := by
  have hpow : 2 ≤ 2 ^ m :=
    two_le_two_pow hm
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Nat.coprime_one_left (2 ^ m - 1)

/-! ## 7. Counterexample proof obligations -/

/--
For any constant C, taking m large enough makes (m - 1) * log 2
exceed (1 / 4) * log (radNat (1 * (2 ^ m - 1) * 2 ^ m)) + C.
-/
def PowerFamilyContradictionEstimate : Prop :=
  ∀ C : ℝ,
    ∃ m : ℕ,
      0 < m ∧
      ¬ ((m : ℝ) * Real.log 2 - Real.log 2 ≤
        (1 / 4 : ℝ) *
          Real.log
            (radNat (1 * (2 ^ m - 1) * 2 ^ m)) + C)

/-- The intended refutation of the proposed excess estimate. -/
def RadicalExcessCounterexampleTarget : Prop :=
  ¬ RadicalExcessSpec

/-! ## 8. Research targets -/

def MainABCTarget : Prop :=
  ABCConjecture

def ExactExcessIdentitiesTarget : Prop :=
  SingleIntegerExcessIdentity ∧
  PrimitiveTripleExcessIdentity

theorem abc_target_is_explicit :
    MainABCTarget = ABCConjecture := by
  rfl

theorem exact_identities_are_explicit :
    ExactExcessIdentitiesTarget =
      (SingleIntegerExcessIdentity ∧
       PrimitiveTripleExcessIdentity) := by
  rfl

/-! ## 9. Axiom audit -/

#print axioms IsPrimitiveTriple
#print axioms primitive_c_positive
#print axioms primitive_c_at_least_two

#print axioms two_le_two_pow
#print axioms powerFamily_is_primitive

#print axioms ABCConjecture
#print axioms ABCLogBound

#print axioms SingleIntegerExcessIdentity
#print axioms PrimitiveTripleExcessIdentity

#print axioms RadicalExcessSpec
#print axioms PowerFamilyContradictionEstimate
#print axioms RadicalExcessCounterexampleTarget

#print axioms MainABCTarget
#print axioms ExactExcessIdentitiesTarget

end ABCConjectureAudit
