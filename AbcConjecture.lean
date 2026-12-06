
import Mathlib

noncomputable section

namespace ABCConjectureAudit

/-!
ABCConjectureAudit.lean

A consolidated formalization framework for the ABC conjecture.

Research components:
1. Primitive additive triples.
2. The radical of an integer.
3. Prime-power excess.
4. The standard ABC inequality.
5. The proposed radical-excess estimate.
6. Robin's inequality as a separate RH-related target.

No conjectural result is introduced as an axiom.
No `sorry` is used.

This file formalizes the conjecture and research targets.
It does not prove the ABC conjecture.
-/

/-! ## 1. Radical and prime-power excess -/

/-- The radical of a natural number, regarded as a real number. -/
def radNat (n : ℕ) : ℝ :=
  (n.primeFactors).prod fun p => (p : ℝ)

/--
The logarithmic prime-power excess:
sum over prime divisors p of (v_p(n) - 1) log p.
-/
def excessSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors,
    (((n.factorization p : ℕ) : ℝ) - 1) *
      Real.log (p : ℝ)

/-- Every prime factor is positive as a real number. -/
lemma prime_pos_of_mem_primeFactors
    {n p : ℕ}
    (hp : p ∈ n.primeFactors) :
    (0 : ℝ) < (p : ℝ) := by
  have hp' : Nat.Prime p :=
    (Nat.mem_primeFactors.mp hp).1
  exact Nat.cast_pos.mpr hp'.pos

/-! ## 2. Primitive additive triples -/

/--
A positive primitive ABC triple:
a + b = c and gcd(a,b) = 1.
-/
structure IsPrimitiveTriple (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hsum : a + b = c
  hcop : Nat.Coprime a b

/-- A primitive triple has positive c. -/
theorem primitive_c_positive
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    0 < c := by
  obtain ⟨ha, hb, hsum, _⟩ := h
  rw [← hsum]
  omega

/-- A primitive triple has c at least 2. -/
theorem primitive_c_at_least_two
    {a b c : ℕ}
    (h : IsPrimitiveTriple a b c) :
    2 ≤ c := by
  obtain ⟨ha, hb, hsum, _⟩ := h
  rw [← hsum]
  omega

/-! ## 3. The standard ABC conjecture -/

/--
The multiplicative form of the ABC conjecture.

For every positive epsilon, there is a positive constant K
such that every positive primitive additive triple satisfies

  c ≤ K * rad(abc)^(1 + epsilon).
-/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        (c : ℝ) ≤
          K * Real.rpow
            (radNat (a * b * c))
            (1 + ε)

/-! ## 4. Logarithmic form of the ABC target -/

/--
A logarithmic ABC bound.

This is an alternative target for estimates involving
prime-power excess and logarithms.
-/
def ABCLogBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ,
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        Real.log (c : ℝ) ≤
          (1 + ε) *
            Real.log (radNat (a * b * c)) + C

/-! ## 5. Proposed prime-power excess estimate -/

/--
The radical-sensitive excess estimate.

It asserts that the combined prime-power excess of every
primitive triple is bounded by an arbitrarily small
multiple of the logarithm of the radical, plus a constant.

This is a proposed route toward ABC, not a proved theorem.
-/
def RadicalExcessSpec : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ,
      ∀ {a b c : ℕ},
        IsPrimitiveTriple a b c →
        excessSum a + excessSum b + excessSum c ≤
          δ * Real.log (radNat (a * b * c)) + C

/-! ## 6. Exact excess identity: formal target -/

/--
The single-integer logarithmic excess identity.

For n > 0, the intended identity is:

  log(n) - log(rad(n)) = excessSum(n).

This is an explicit proof obligation, not an established theorem
in this file.
-/
def SingleIntegerExcessIdentity : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log (n : ℝ) - Real.log (radNat n) =
      excessSum n

/--
The primitive-triple excess decomposition.

For a primitive triple, pairwise coprimality should give:

  excessSum(abc) = excessSum(a) + excessSum(b) + excessSum(c).

This is an explicit proof obligation, not an established theorem
in this file.
-/
def PrimitiveTripleExcessIdentity : Prop :=
  ∀ {a b c : ℕ},
    IsPrimitiveTriple a b c →
    excessSum (a * b * c) =
      excessSum a + excessSum b + excessSum c

/-! ## 7. Conditional ABC reduction hypotheses -/

/--
The assumptions required by the proposed excess route.

This structure does not prove its fields. It records them
as explicit obligations so they cannot be mistaken for
proved results.
-/
structure ExcessReductionHypotheses : Prop where
  single_identity : SingleIntegerExcessIdentity
  triple_identity : PrimitiveTripleExcessIdentity
  excess_bound : RadicalExcessSpec

/--
The complete excess-route target.

All three components must be established independently
before this route can be used as a proof.
-/
def ExcessRouteTarget : Prop :=
  SingleIntegerExcessIdentity ∧
  PrimitiveTripleExcessIdentity ∧
  RadicalExcessSpec

/-! ## 8. Robin's criterion: separate RH target -/

/-- Euler's constant. -/
def robinGamma : ℝ :=
  Real.eulerMascheroniConstant

/-- The exponential of Euler's constant. -/
def robinConstant : ℝ :=
  Real.exp robinGamma

/-- The divisor sum as a natural number. -/
def divisorSum (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- The divisor sum regarded as a real number. -/
def divisorSumReal (n : ℕ) : ℝ :=
  (divisorSum n : ℝ)

/--
The division-free Robin inequality.

For n > 5040, Robin's theorem states that this inequality
for every such n is equivalent to the Riemann Hypothesis.
-/
def RobinInequality (n : ℕ) : Prop :=
  divisorSumReal n <
    robinConstant * (n : ℝ) *
      Real.log (Real.log (n : ℝ))

/-- Robin's exceptional boundary. -/
def robinBoundary : ℕ := 5040

/-- The global Robin criterion beyond 5040. -/
def RobinBoundBeyond5040 : Prop :=
  ∀ n : ℕ, robinBoundary < n →
    RobinInequality n

/-- The Robin gap. -/
def RobinGap (n : ℕ) : ℝ :=
  robinConstant * (n : ℝ) *
    Real.log (Real.log (n : ℝ)) -
    divisorSumReal n

/-- The gap formulation of Robin's inequality. -/
theorem robin_inequality_iff_positive_gap
    (n : ℕ) :
    RobinInequality n ↔ 0 < RobinGap n := by
  unfold RobinInequality RobinGap
  constructor <;> intro h <;> linarith

/--
A uniform positive Robin gap is a sufficient condition
for Robin's inequality beyond 5040.

It is stronger than Robin's criterion itself.
-/
def UniformRobinGapTarget : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, robinBoundary < n →
      ε ≤ RobinGap n

theorem robin_bound_of_uniform_gap
    (h : UniformRobinGapTarget) :
    RobinBoundBeyond5040 := by
  obtain ⟨ε, hε, hgap⟩ := h
  intro n hn
  apply (robin_inequality_iff_positive_gap n).2
  exact lt_of_lt_of_le hε (hgap n hn)

/-! ## 9. Main research targets -/

/-- The main ABC target: the conjecture itself. -/
def MainABCTarget : Prop :=
  ABCConjecture

/--
The proposed route through prime-power excess.
The missing work is to prove the excess estimate and
both identities without additional assumptions.
-/
def ExcessRouteTarget' : Prop :=
  SingleIntegerExcessIdentity ∧
  PrimitiveTripleExcessIdentity ∧
  RadicalExcessSpec

/--
The Robin route is a separate RH-equivalent target.
It must not be substituted for an ABC proof.
-/
def RobinRouteTarget : Prop :=
  RobinBoundBeyond5040

/-! ## 10. Basic consistency and audit checks -/

theorem abc_target_is_explicit :
    MainABCTarget = ABCConjecture := by
  rfl

theorem excess_route_is_explicit :
    ExcessRouteTarget =
      (SingleIntegerExcessIdentity ∧
       PrimitiveTripleExcessIdentity ∧
       RadicalExcessSpec) := by
  rfl

theorem robin_route_is_explicit :
    RobinRouteTarget = RobinBoundBeyond5040 := by
  rfl

/-! ## 11. Axiom audit -/

#print axioms IsPrimitiveTriple
#print axioms primitive_c_positive
#print axioms primitive_c_at_least_two

#print axioms ABCConjecture
#print axioms ABCLogBound
#print axioms RadicalExcessSpec

#print axioms SingleIntegerExcessIdentity
#print axioms PrimitiveTripleExcessIdentity
#print axioms ExcessReductionHypotheses

#print axioms RobinInequality
#print axioms robin_inequality_iff_positive_gap
#print axioms robin_bound_of_uniform_gap

#print axioms MainABCTarget
#print axioms ExcessRouteTarget
#print axioms RobinRouteTarget

end ABCConjectureAudit
