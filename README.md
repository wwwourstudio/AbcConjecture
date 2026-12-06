# AbcConjecture (Lean 4)

Formal Lean 4 development for the subpolynomial ABC / CM-twist envelope and `log b` absorption chain.

## Contents

- `AbcConjecture.lean`: Definitions (`log2R`, `log3R`, `iteratedLogFactor`, `subpolyExponent`, `tailEnvelope`, `CmTwistLogBound`, `cmTwistConductorDiscLog`, `UniformInBExpandedCmTwistBound`), convergence proofs (`log2R_tendsto_atTop`, `logCubeDiv_tendsto_zero`, `iteratedLogFactor_tendsto_zero`, `tailEnvelope_tendsto_zero`), eventual coefficient absorption (`eventually_two_mul_C₀_mul_tailEnvelope_le_one`), CM-twist specialization (`absorb_logb_from_expanded_cmTwist`, `eventually_absorb_logb_from_expanded_cmTwist_auto_cap`, `eventually_absorb_logb_from_conductor_disc_cmTwist`), conditional counterexample contradiction (`no_abc_counterexample_above_cutoff`), and `#print axioms` checks.
- `lakefile.lean` & `lean-toolchain`: Lake project configuration targeting Mathlib.

## Running

```bash
lake env lean AbcConjecture.lean
```
