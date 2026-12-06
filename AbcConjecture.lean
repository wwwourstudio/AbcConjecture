import Mathlib

noncomputable section

open Filter Topology Set

namespace AbcConjecture

def log2R (x : ℝ) : ℝ :=
  Real.log (max 3 (Real.log x))

def log3R (x : ℝ) : ℝ :=
  Real.log (max 3 (Real.log (max 3 (Real.log x))))

def iteratedLogFactor (x : ℝ) : ℝ :=
  (log3R x) ^ 3 / log2R x

def subpolyExponent (C₀ x : ℝ) : ℝ :=
  C₀ * Real.log x * iteratedLogFactor x

/-- Subpolynomial ABC conjecture schema parameterizing the exponent factor by `C₀ > 0`. -/
def Statement (C₀ : ℝ) : Prop :=
  0 < C₀ ∧
    ∀ (R₀ b : ℝ),
      1 ≤ R₀ → 1 ≤ b → 4 ≤ R₀ * b ^ 2 →
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * iteratedLogFactor R₀ * Real.log R₀ +
          2 * (C₀ * iteratedLogFactor R₀) * Real.log b

/-- Envelope version of the subpolynomial exponent bound: uses an upper envelope
    `env : ℝ → ℝ` on `[1, ∞)` rather than assuming global antitonicity. -/
def EnvelopeBound (C₀ : ℝ) (env : ℝ → ℝ) : Prop :=
  0 < C₀ ∧
    ∀ (R₀ b : ℝ),
      1 ≤ R₀ → 1 ≤ b → 4 ≤ R₀ * b ^ 2 →
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * env R₀ * Real.log R₀ + 2 * (C₀ * env R₀) * Real.log b

lemma log2R_pos_of_one_le {x : ℝ} (_hx : 1 ≤ x) : 0 < log2R x := by
  have hthree : (3 : ℝ) ≤ max 3 (Real.log x) := le_max_left 3 (Real.log x)
  have hgt_one : (1 : ℝ) < max 3 (Real.log x) := by linarith
  exact Real.log_pos hgt_one

lemma continuousOn_iteratedLogFactor_Icc {X₁ : ℝ} (_hX₁ : 1 ≤ X₁) :
    ContinuousOn iteratedLogFactor (Icc (1 : ℝ) X₁) := by
  have hlogx : ContinuousOn Real.log (Icc (1 : ℝ) X₁) := by
    apply Real.continuousOn_log.mono
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hy.1]
  have hmax1 : ContinuousOn (fun y : ℝ => max 3 (Real.log y)) (Icc (1 : ℝ) X₁) :=
    continuous_const.continuousOn.sup hlogx
  have hlog2 : ContinuousOn log2R (Icc (1 : ℝ) X₁) := by
    apply Real.continuousOn_log.comp hmax1
    intro y _
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have h3 : (3 : ℝ) ≤ max 3 (Real.log y) := le_max_left 3 (Real.log y)
    linarith
  have hmax2 :
      ContinuousOn (fun y : ℝ => max 3 (Real.log (max 3 (Real.log y)))) (Icc (1 : ℝ) X₁) :=
    continuous_const.continuousOn.sup hlog2
  have hlog3 : ContinuousOn log3R (Icc (1 : ℝ) X₁) := by
    apply Real.continuousOn_log.comp hmax2
    intro y _
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have h3 :
        (3 : ℝ) ≤ max 3 (Real.log (max 3 (Real.log y))) :=
      le_max_left 3 (Real.log (max 3 (Real.log y)))
    linarith
  have hnum : ContinuousOn (fun y : ℝ => (log3R y) ^ 3) (Icc (1 : ℝ) X₁) :=
    hlog3.pow 3
  have hne : ∀ y ∈ Icc (1 : ℝ) X₁, log2R y ≠ 0 := by
    intro y hy
    exact (log2R_pos_of_one_le hy.1).ne'
  exact hnum.div hlog2 hne

theorem bounded_R₀_unified_cap
    (C₀ X₁ : ℝ) (hX₁_one : 1 ≤ X₁)
    (hTail : ∀ x : ℝ, X₁ ≤ x → iteratedLogFactor x ≤ 1 / (4 * C₀)) :
    ∃ M_all : ℝ, 0 ≤ M_all ∧ ∀ R₀ : ℝ, 1 ≤ R₀ → iteratedLogFactor R₀ ≤ M_all := by
  have hCompact : IsCompact (Icc (1 : ℝ) X₁) := isCompact_Icc
  have hCont : ContinuousOn iteratedLogFactor (Icc (1 : ℝ) X₁) :=
    continuousOn_iteratedLogFactor_Icc hX₁_one
  obtain ⟨xMid, _, hxMid_max⟩ :=
    hCompact.exists_isMaxOn ⟨1, le_rfl, hX₁_one⟩ hCont
  let M_all : ℝ := max 0 (max (iteratedLogFactor xMid) (1 / (4 * C₀)))
  have hM_nonneg : 0 ≤ M_all := le_max_left _ _
  refine ⟨M_all, hM_nonneg, fun R₀ hR₀ => ?_⟩
  by_cases hle : R₀ ≤ X₁
  · have h1 : iteratedLogFactor R₀ ≤ iteratedLogFactor xMid :=
      hxMid_max ⟨hR₀, hle⟩
    have h2 : iteratedLogFactor xMid ≤ max (iteratedLogFactor xMid) (1 / (4 * C₀)) :=
      le_max_left _ _
    exact le_trans h1 (le_trans h2 (le_max_right _ _))
  · push Not at hle
    have h1 : iteratedLogFactor R₀ ≤ 1 / (4 * C₀) := hTail R₀ hle.le
    have h2 : 1 / (4 * C₀) ≤ max (iteratedLogFactor xMid) (1 / (4 * C₀)) :=
      le_max_right _ _
    exact le_trans h1 (le_trans h2 (le_max_right _ _))

/-- Any constant bound `M_all` on `[1, ∞)` induces a valid constant envelope `fun _ => M_all`
    for `subpolyExponent C₀ (R₀ * b ^ 2)`. -/
theorem constant_envelope_holds
    {C₀ M_all : ℝ} (hC₀ : 0 < C₀)
    (hCapAll : ∀ x : ℝ, 1 ≤ x → iteratedLogFactor x ≤ M_all) :
    EnvelopeBound C₀ (fun _ => M_all) := by
  refine ⟨hC₀, fun R₀ b hR₀ hb _hx4 => ?_⟩
  have hR₀_pos : 0 < R₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_sq_ge_one : (1 : ℝ) ≤ b ^ 2 := by nlinarith
  have hprod_ge_one : (1 : ℝ) ≤ R₀ * b ^ 2 := by nlinarith
  have hlog_eq :
      Real.log (R₀ * b ^ 2) = Real.log R₀ + 2 * Real.log b := by
    rw [Real.log_mul hR₀_pos.ne' (pow_ne_zero 2 hb_pos.ne'), Real.log_pow]
    ring
  have hlog_nonneg : 0 ≤ Real.log (R₀ * b ^ 2) := Real.log_nonneg hprod_ge_one
  have hF_le : iteratedLogFactor (R₀ * b ^ 2) ≤ M_all :=
    hCapAll (R₀ * b ^ 2) hprod_ge_one
  have hprod_le :
      Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2) ≤
        Real.log (R₀ * b ^ 2) * M_all :=
    mul_le_mul_of_nonneg_left hF_le hlog_nonneg
  have hC₀_mul :
      C₀ * (Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)) ≤
        C₀ * (Real.log (R₀ * b ^ 2) * M_all) :=
    mul_le_mul_of_nonneg_left hprod_le hC₀.le
  unfold subpolyExponent
  calc
    C₀ * Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)
        = C₀ * (Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)) := by ring
    _ ≤ C₀ * (Real.log (R₀ * b ^ 2) * M_all) := hC₀_mul
    _ = C₀ * M_all * (Real.log R₀ + 2 * Real.log b) := by
        rw [hlog_eq]
        ring
    _ = C₀ * M_all * Real.log R₀ + 2 * (C₀ * M_all) * Real.log b := by ring

/-- Absorbs the `log b` term under `EnvelopeBound C₀ env` whenever `2 * (C₀ * env R₀) ≤ 1`. -/
theorem absorb_logb_from_envelope
    {rhs C₀ R₀ b : ℝ} {env : ℝ → ℝ}
    (hEnv : EnvelopeBound C₀ env)
    (hCoeff : 2 * (C₀ * env R₀) ≤ 1)
    (hR₀ : 1 ≤ R₀) (hb : 1 ≤ b) (hx4 : 4 ≤ R₀ * b ^ 2)
    (hBound :
      2 * Real.log b ≤ rhs + subpolyExponent C₀ (R₀ * b ^ 2)) :
    Real.log b ≤ rhs + C₀ * env R₀ * Real.log R₀ := by
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb
  have hsplit := hEnv.2 R₀ b hR₀ hb hx4
  have _habsorb :
      2 * (C₀ * env R₀) * Real.log b ≤ Real.log b := by
    have hmul : (2 * (C₀ * env R₀)) * Real.log b ≤ 1 * Real.log b :=
      mul_le_mul_of_nonneg_right hCoeff hlogb_nonneg
    simpa using hmul
  linarith

/-- Tail envelope `F*(R₀) = max 0 (sSup (iteratedLogFactor '' Ici R₀))`. -/
def tailEnvelope (R₀ : ℝ) : ℝ :=
  max 0 (sSup (iteratedLogFactor '' Ici R₀))

lemma bddAbove_image_Ici
    {M : ℝ} (hCap : ∀ x : ℝ, 1 ≤ x → iteratedLogFactor x ≤ M) {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    BddAbove (iteratedLogFactor '' Ici R₀) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hCap x (le_trans hR₀ (mem_Ici.mp hx))

lemma nonempty_image_Ici (R₀ : ℝ) :
    (iteratedLogFactor '' Ici R₀).Nonempty :=
  ⟨iteratedLogFactor R₀, ⟨R₀, mem_Ici.mpr le_rfl, rfl⟩⟩

/-- `iteratedLogFactor x ≤ tailEnvelope R₀` whenever `1 ≤ R₀` and `R₀ ≤ x`. -/
theorem tailEnvelope_bounds
    {M R₀ x : ℝ} (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hR₀ : 1 ≤ R₀) (hrx : R₀ ≤ x) :
    iteratedLogFactor x ≤ tailEnvelope R₀ := by
  have hle_sup : iteratedLogFactor x ≤ sSup (iteratedLogFactor '' Ici R₀) :=
    le_csSup (bddAbove_image_Ici hCap hR₀) ⟨x, mem_Ici.mpr hrx, rfl⟩
  exact le_trans hle_sup (le_max_right _ _)

lemma tailEnvelope_nonneg (R₀ : ℝ) : 0 ≤ tailEnvelope R₀ :=
  le_max_left _ _

/-- Given `Tendsto iteratedLogFactor atTop (𝓝 0)` and a global cap on `[1, ∞)`,
    `Tendsto tailEnvelope atTop (𝓝 0)`. -/
theorem tailEnvelope_tendsto_zero
    {M : ℝ} (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hTendsto : Tendsto iteratedLogFactor atTop (𝓝 0)) :
    Tendsto tailEnvelope atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε_half : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTendsto) (ε / 2) hε_half
  let N₁ : ℝ := max 1 N
  have hN₁_one : (1 : ℝ) ≤ N₁ := le_max_left 1 N
  refine ⟨N₁, fun R₀ hR₀ => ?_⟩
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans hN₁_one hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hnonneg : 0 ≤ tailEnvelope R₀ := tailEnvelope_nonneg R₀
  have _hsup_bdd : BddAbove (iteratedLogFactor '' Ici R₀) :=
    bddAbove_image_Ici hCap hR₀_one
  have hsup_ne : (iteratedLogFactor '' Ici R₀).Nonempty :=
    nonempty_image_Ici R₀
  have hsup_le_half : sSup (iteratedLogFactor '' Ici R₀) ≤ ε / 2 := by
    apply csSup_le hsup_ne
    rintro _ ⟨x, hx, rfl⟩
    have hxN : N ≤ x := le_trans hR₀_N (mem_Ici.mp hx)
    have hdist : dist (iteratedLogFactor x) 0 < ε / 2 := hN x hxN
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_le.mp hdist.le).2
  have henv_le_half : tailEnvelope R₀ ≤ ε / 2 :=
    max_le hε_half.le hsup_le_half
  have hlt_ε : tailEnvelope R₀ < ε := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt_ε

/-- Absorbs the `log b` term whenever `2 * (C₀ * tailEnvelope R₀) ≤ 1`
    and `subpolyExponent C₀ (R₀ * b ^ 2)` is bounded by the `tailEnvelope R₀` split. -/
theorem absorb_logb_from_tailEnvelope
    {rhs C₀ R₀ b : ℝ}
    (hb : 1 ≤ b)
    (hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1)
    (hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b)
    (hBound :
      2 * Real.log b ≤ rhs + subpolyExponent C₀ (R₀ * b ^ 2)) :
    Real.log b ≤ rhs + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb
  have _habsorb :
      2 * (C₀ * tailEnvelope R₀) * Real.log b ≤ Real.log b := by
    have hmul :
        (2 * (C₀ * tailEnvelope R₀)) * Real.log b ≤ 1 * Real.log b :=
      mul_le_mul_of_nonneg_right hCoeff hlogb_nonneg
    simpa using hmul
  linarith

/-- Derives the `subpolyExponent C₀ (R₀ * b ^ 2)` split in terms of `tailEnvelope R₀`
    using `tailEnvelope_bounds`. -/
theorem subpolyExponent_tailEnvelope_split
    {M C₀ R₀ b : ℝ} (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hR₀ : 1 ≤ R₀) (hb : 1 ≤ b) :
    subpolyExponent C₀ (R₀ * b ^ 2) ≤
      C₀ * tailEnvelope R₀ * Real.log R₀ +
        2 * (C₀ * tailEnvelope R₀) * Real.log b := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_sq_ge_one : (1 : ℝ) ≤ b ^ 2 := by nlinarith
  have hR₀_le_prod : R₀ ≤ R₀ * b ^ 2 := by nlinarith
  have hprod_ge_one : (1 : ℝ) ≤ R₀ * b ^ 2 := le_trans hR₀ hR₀_le_prod
  have hlog_eq :
      Real.log (R₀ * b ^ 2) = Real.log R₀ + 2 * Real.log b := by
    rw [Real.log_mul hR₀_pos.ne' (pow_ne_zero 2 hb_pos.ne'), Real.log_pow]
    ring
  have hlog_nonneg : 0 ≤ Real.log (R₀ * b ^ 2) := Real.log_nonneg hprod_ge_one
  have hF_le : iteratedLogFactor (R₀ * b ^ 2) ≤ tailEnvelope R₀ :=
    tailEnvelope_bounds hCap hR₀ hR₀_le_prod
  have hprod_le :
      Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2) ≤
        Real.log (R₀ * b ^ 2) * tailEnvelope R₀ :=
    mul_le_mul_of_nonneg_left hF_le hlog_nonneg
  have hC₀_mul :
      C₀ * (Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)) ≤
        C₀ * (Real.log (R₀ * b ^ 2) * tailEnvelope R₀) :=
    mul_le_mul_of_nonneg_left hprod_le hC₀.le
  unfold subpolyExponent
  calc
    C₀ * Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)
        = C₀ * (Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)) := by ring
    _ ≤ C₀ * (Real.log (R₀ * b ^ 2) * tailEnvelope R₀) := hC₀_mul
    _ = C₀ * tailEnvelope R₀ * (Real.log R₀ + 2 * Real.log b) := by
        rw [hlog_eq]
        ring
    _ = C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b := by ring

/-- Eventually `2 * (C₀ * tailEnvelope R₀) ≤ 1` for `C₀ > 0`. -/
theorem eventually_two_mul_C₀_mul_tailEnvelope_le_one
    {M C₀ : ℝ} (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hTendsto : Tendsto iteratedLogFactor atTop (𝓝 0)) :
    ∀ᶠ R₀ : ℝ in atTop, 2 * (C₀ * tailEnvelope R₀) ≤ 1 := by
  have hEnvTendsto : Tendsto tailEnvelope atTop (𝓝 0) :=
    tailEnvelope_tendsto_zero hCap hTendsto
  have hfourC₀_pos : 0 < 4 * C₀ := by linarith
  have hε_pos : 0 < 1 / (4 * C₀) := div_pos zero_lt_one hfourC₀_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hEnvTendsto) (1 / (4 * C₀)) hε_pos
  rw [eventually_atTop]
  refine ⟨N, fun R₀ hR₀ => ?_⟩
  have hdist : dist (tailEnvelope R₀) 0 < 1 / (4 * C₀) := hN R₀ hR₀
  rw [Real.dist_eq, sub_zero] at hdist
  have henv_le : tailEnvelope R₀ ≤ 1 / (4 * C₀) := (abs_le.mp hdist.le).2
  have hC₀_mul : C₀ * tailEnvelope R₀ ≤ C₀ * (1 / (4 * C₀)) :=
    mul_le_mul_of_nonneg_left henv_le hC₀.le
  have _htwo_mul : 2 * (C₀ * tailEnvelope R₀) ≤ 2 * (C₀ * (1 / (4 * C₀))) :=
    mul_le_mul_of_nonneg_left hC₀_mul (by norm_num)
  have hC₀_ne : C₀ ≠ 0 := hC₀.ne'
  have hrhs : 2 * (C₀ * (1 / (4 * C₀))) = 1 / 2 := by
    field_simp [hC₀_ne]
    norm_num
  linarith

/-- Combines eventual coefficient smallness, the `tailEnvelope` split, and `log b` absorption. -/
theorem eventually_absorb_logb_from_tailEnvelope
    {rhs M C₀ : ℝ} (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hTendsto : Tendsto iteratedLogFactor atTop (𝓝 0)) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      2 * Real.log b ≤ rhs + subpolyExponent C₀ (R₀ * b ^ 2) →
      Real.log b ≤ rhs + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (eventually_two_mul_C₀_mul_tailEnvelope_le_one hC₀ hCap hTendsto)
  refine ⟨N, fun R₀ b hR₀ hb hBound => ?_⟩
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans (le_max_left 1 N) hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1 := hN R₀ hR₀_N
  have hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b :=
    subpolyExponent_tailEnvelope_split hC₀ hCap hR₀_one hb
  exact absorb_logb_from_tailEnvelope hb hCoeff hSplit hBound

/-- Corollary specializing eventual `log b` absorption to any `R₀ ≥ max 1 N`. -/
theorem absorb_logb_for_R₀_ge_cutoff
    {rhs M C₀ R₀ N : ℝ} (hC₀ : 0 < C₀)
    (_hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (_hTendsto : Tendsto iteratedLogFactor atTop (𝓝 0))
    (hCutoff : ∀ x : ℝ, N ≤ x → 2 * (C₀ * tailEnvelope x) ≤ 1)
    (hR₀ : max 1 N ≤ R₀) :
    ∀ b : ℝ, 1 ≤ b →
      2 * Real.log b ≤ rhs + subpolyExponent C₀ (R₀ * b ^ 2) →
      Real.log b ≤ rhs + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  intro b hb hBound
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans (le_max_left 1 N) hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1 := hCutoff R₀ hR₀_N
  have hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b :=
    subpolyExponent_tailEnvelope_split hC₀ _hCap hR₀_one hb
  exact absorb_logb_from_tailEnvelope hb hCoeff hSplit hBound

lemma tendsto_zero_of_eventually_nonneg_le
    {f g : ℝ → ℝ}
    (h0_ev : ∀ᶠ x : ℝ in atTop, 0 ≤ f x)
    (hle_ev : ∀ᶠ x : ℝ in atTop, f x ≤ g x)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h0_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hle_ev
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hg) ε hε
  refine ⟨max N₁ (max N₂ N₃), fun x hx => ?_⟩
  have hx1 : N₁ ≤ x := le_trans (le_max_left N₁ (max N₂ N₃)) hx
  have hx23 : max N₂ N₃ ≤ x := le_trans (le_max_right N₁ (max N₂ N₃)) hx
  have hx2 : N₂ ≤ x := le_trans (le_max_left N₂ N₃) hx23
  have hx3 : N₃ ≤ x := le_trans (le_max_right N₂ N₃) hx23
  have hf0 : 0 ≤ f x := hN₁ x hx1
  have hfg : f x ≤ g x := hN₂ x hx2
  have hg_dist : dist (g x) 0 < ε := hN₃ x hx3
  rw [Real.dist_eq, sub_zero] at hg_dist ⊢
  have hg_lt : g x < ε := (abs_lt.mp hg_dist).2
  rw [abs_of_nonneg hf0]
  exact lt_of_le_of_lt hfg hg_lt

lemma log2R_tendsto_atTop : Tendsto log2R atTop atTop := by
  have hlogx : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hmax1 : Tendsto (fun x : ℝ => max 3 (Real.log x)) atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_right 3 (Real.log x)) hlogx
  exact Real.tendsto_log_atTop.comp hmax1

lemma iteratedLogFactor_nonneg_eventually :
    ∀ᶠ x : ℝ in atTop, 0 ≤ iteratedLogFactor x := by
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have _hmax1_ge_three : (3 : ℝ) ≤ max 3 (Real.log x) := le_max_left 3 (Real.log x)
  have hlog2_pos : 0 < log2R x :=
    Real.log_pos (by linarith)
  have _hmax2_ge_three : (3 : ℝ) ≤ max 3 (Real.log (max 3 (Real.log x))) :=
    le_max_left 3 _
  have hlog3_nonneg : 0 ≤ log3R x :=
    Real.log_nonneg (by linarith)
  have hnum_nonneg : 0 ≤ (log3R x) ^ 3 := pow_nonneg hlog3_nonneg 3
  exact div_nonneg hnum_nonneg hlog2_pos.le

lemma iteratedLogFactor_le_logCubeDiv_eventually :
    ∀ᶠ x : ℝ in atTop, iteratedLogFactor x ≤ (Real.log (log2R x)) ^ 3 / log2R x := by
  filter_upwards [log2R_tendsto_atTop.eventually_ge_atTop (3 : ℝ)] with x h3_le_log2R
  have hlog2R_pos : 0 < log2R x := by linarith
  have hlog3_eq : log3R x = Real.log (log2R x) := by
    change Real.log (max 3 (log2R x)) = Real.log (log2R x)
    rw [max_eq_right h3_le_log2R]
  have hlog3_nonneg : 0 ≤ log3R x := by
    rw [hlog3_eq]
    exact Real.log_nonneg (by linarith)
  have hpow_le : (log3R x) ^ 3 ≤ (Real.log (log2R x)) ^ 3 := by
    rw [hlog3_eq]
  exact div_le_div_of_nonneg_right hpow_le hlog2R_pos.le

lemma logCubeDiv_tendsto_zero :
    Tendsto (fun u : ℝ => (Real.log u) ^ 3 / u) atTop (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hinv_rpow : Tendsto (fun u : ℝ => (8 : ℝ) / u ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
      have hrpow_atTop : Tendsto (fun u : ℝ => u ^ (1 / 8 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hrpow_atTop))
    have h0_ev : ∀ᶠ u : ℝ in atTop, 0 ≤ Real.log u / u ^ (1 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      exact div_nonneg (Real.log_nonneg hu) (Real.rpow_nonneg hu_pos.le _)
    have hle_ev :
        ∀ᶠ u : ℝ in atTop,
          Real.log u / u ^ (1 / 4 : ℝ) ≤ (8 : ℝ) / u ^ (1 / 8 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hv_pos : 0 < u ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hu_pos _
      have hv_ne : u ^ (1 / 8 : ℝ) ≠ 0 := hv_pos.ne'
      have _hlog_v_sub : Real.log (u ^ (1 / 8 : ℝ)) ≤ u ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hv_pos
      have _hlog_v_rpow : Real.log (u ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log u :=
        Real.log_rpow hu_pos (1 / 8 : ℝ)
      have hlog_u_le : Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by linarith
      have hq_eq : u ^ (1 / 4 : ℝ) = u ^ (1 / 8 : ℝ) * u ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hu_pos]
        congr 1
        norm_num
      calc
        Real.log u / u ^ (1 / 4 : ℝ)
            = Real.log u / (u ^ (1 / 8 : ℝ) * u ^ (1 / 8 : ℝ)) := by rw [hq_eq]
        _ = (Real.log u / u ^ (1 / 8 : ℝ)) / u ^ (1 / 8 : ℝ) := by
            rw [div_div]
        _ ≤ ((8 * u ^ (1 / 8 : ℝ)) / u ^ (1 / 8 : ℝ)) / u ^ (1 / 8 : ℝ) := by
            gcongr
        _ = (8 : ℝ) / u ^ (1 / 8 : ℝ) := by
            rw [mul_div_cancel_right₀ 8 hv_ne]
    exact tendsto_zero_of_eventually_nonneg_le h0_ev hle_ev hinv_rpow
  have hcube :
      Tendsto (fun u : ℝ => (Real.log u / u ^ (1 / 4 : ℝ)) ^ 3) atTop (𝓝 0) := by
    have hzero_cube : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [← hzero_cube]
    exact hbase.pow 3
  have hnonneg_ev : ∀ᶠ u : ℝ in atTop, 0 ≤ (Real.log u) ^ 3 / u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu
    exact div_nonneg (pow_nonneg hlog_nonneg 3) hu_pos.le
  have hle_ev :
      ∀ᶠ u : ℝ in atTop,
        (Real.log u) ^ 3 / u ≤ (Real.log u / u ^ (1 / 4 : ℝ)) ^ 3 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu
    have hnum_nonneg : 0 ≤ (Real.log u) ^ 3 := pow_nonneg hlog_nonneg 3
    have h34_pos : 0 < u ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have h_rhs_eq :
        (Real.log u / u ^ (1 / 4 : ℝ)) ^ 3 = (Real.log u) ^ 3 / u ^ (3 / 4 : ℝ) := by
      rw [div_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hu_pos.le]
      congr 2
      norm_num
    have h34_le_u : u ^ (3 / 4 : ℝ) ≤ u := by
      calc u ^ (3 / 4 : ℝ) ≤ u ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
        _ = u := Real.rpow_one u
    rw [h_rhs_eq]
    exact div_le_div_of_nonneg_left hnum_nonneg h34_pos h34_le_u
  exact tendsto_zero_of_eventually_nonneg_le hnonneg_ev hle_ev hcube

theorem iteratedLogFactor_tendsto_zero :
    Tendsto iteratedLogFactor atTop (𝓝 0) := by
  have hcomp :
      Tendsto (fun x : ℝ => (Real.log (log2R x)) ^ 3 / log2R x) atTop (𝓝 0) :=
    logCubeDiv_tendsto_zero.comp log2R_tendsto_atTop
  exact tendsto_zero_of_eventually_nonneg_le
    iteratedLogFactor_nonneg_eventually
    iteratedLogFactor_le_logCubeDiv_eventually
    hcomp

/-- Interface capturing a CM-twist arithmetic inequality rewritten into the
    `2 * Real.log b ≤ cmTwistRhs + subpolyExponent C₀ (R₀ * b ^ 2)` normal form. -/
def CmTwistLogBound (cmTwistRhs C₀ R₀ b : ℝ) : Prop :=
  2 * Real.log b ≤ cmTwistRhs + subpolyExponent C₀ (R₀ * b ^ 2)

/-- Applies `absorb_logb_from_tailEnvelope` directly to a `CmTwistLogBound` witness
    once the envelope split and `2 * (C₀ * tailEnvelope R₀) ≤ 1` hold. -/
theorem absorb_logb_from_cmTwist
    {cmTwistRhs C₀ R₀ b : ℝ}
    (hb : 1 ≤ b)
    (hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1)
    (hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b)
    (hCmTwist : CmTwistLogBound cmTwistRhs C₀ R₀ b) :
    Real.log b ≤ cmTwistRhs + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb
  have _habsorb :
      2 * (C₀ * tailEnvelope R₀) * Real.log b ≤ Real.log b := by
    have hmul :
        (2 * (C₀ * tailEnvelope R₀)) * Real.log b ≤ 1 * Real.log b :=
      mul_le_mul_of_nonneg_right hCoeff hlogb_nonneg
    simpa using hmul
  dsimp [CmTwistLogBound] at hCmTwist
  linarith

/-- Combines `tailEnvelope_bounds` (via `subpolyExponent_tailEnvelope_split`) with
    `absorb_logb_from_cmTwist` when `2 * (C₀ * tailEnvelope R₀) ≤ 1`. -/
theorem absorb_logb_from_cmTwist_and_envelope
    {cmTwistRhs M C₀ R₀ b : ℝ}
    (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hR₀ : 1 ≤ R₀) (hb : 1 ≤ b)
    (hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1)
    (hCmTwist : CmTwistLogBound cmTwistRhs C₀ R₀ b) :
    Real.log b ≤ cmTwistRhs + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have _hb_sq_ge_one : (1 : ℝ) ≤ b ^ 2 := by nlinarith
  have hR₀_le_prod : R₀ ≤ R₀ * b ^ 2 := by nlinarith
  have _hEnvAtProd : iteratedLogFactor (R₀ * b ^ 2) ≤ tailEnvelope R₀ :=
    tailEnvelope_bounds hCap hR₀ hR₀_le_prod
  have hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b :=
    subpolyExponent_tailEnvelope_split hC₀ hCap hR₀ hb
  exact absorb_logb_from_cmTwist hb hCoeff hSplit hCmTwist

lemma cmTwistLogBound_of_raw_log_ineq
    {cmTwistRhs C₀ R₀ b : ℝ}
    (hb : 1 ≤ b) (hR₀ : 1 ≤ R₀)
    (hRaw :
      2 * Real.log b ≤
        cmTwistRhs + C₀ * Real.log (R₀ * b ^ 2) * iteratedLogFactor (R₀ * b ^ 2)) :
    CmTwistLogBound cmTwistRhs C₀ R₀ b := by
  have _hb : 1 ≤ b := hb
  have _hR₀ : 1 ≤ R₀ := hR₀
  dsimp [CmTwistLogBound, subpolyExponent]
  simpa [mul_assoc] using hRaw

lemma cmTwistLogBound_of_expanded_log_ineq
    {twistTerm C₀ R₀ b : ℝ}
    (hb : 1 ≤ b) (hR₀ : 1 ≤ R₀)
    (hExpanded :
      2 * Real.log b ≤
        twistTerm +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) :
    CmTwistLogBound twistTerm C₀ R₀ b := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_eq :
      Real.log (R₀ * b ^ 2) = Real.log R₀ + 2 * Real.log b := by
    rw [Real.log_mul hR₀_pos.ne' (pow_ne_zero 2 hb_pos.ne'), Real.log_pow]
    ring
  dsimp [CmTwistLogBound, subpolyExponent]
  rw [hlog_eq]
  simpa [mul_assoc] using hExpanded

/-- Derives `Real.log b ≤ twistTerm + C₀ * tailEnvelope R₀ * Real.log R₀` directly from
    the expanded CM-twist logarithm inequality via `cmTwistLogBound_of_expanded_log_ineq`
    and `absorb_logb_from_cmTwist_and_envelope`. -/
theorem absorb_logb_from_expanded_cmTwist
    {twistTerm M C₀ R₀ b : ℝ}
    (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hR₀ : 1 ≤ R₀) (hb : 1 ≤ b)
    (hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1)
    (hExpanded :
      2 * Real.log b ≤
        twistTerm +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) :
    Real.log b ≤ twistTerm + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hCmTwist : CmTwistLogBound twistTerm C₀ R₀ b :=
    cmTwistLogBound_of_expanded_log_ineq hb hR₀ hExpanded
  exact absorb_logb_from_cmTwist_and_envelope hC₀ hCap hR₀ hb hCoeff hCmTwist

/-- Eventually absorbs `2 * Real.log b` into `twistTerm + C₀ * tailEnvelope R₀ * Real.log R₀`
    from the expanded CM-twist inequality using `iteratedLogFactor_tendsto_zero` and
    `eventually_two_mul_C₀_mul_tailEnvelope_le_one`. -/
theorem eventually_absorb_logb_from_expanded_cmTwist
    {twistTerm M C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      (2 * Real.log b ≤
        twistTerm +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) →
      Real.log b ≤ twistTerm + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp
      (eventually_two_mul_C₀_mul_tailEnvelope_le_one hC₀ hCap iteratedLogFactor_tendsto_zero)
  refine ⟨N, fun R₀ b hR₀ hb hExpanded => ?_⟩
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans (le_max_left 1 N) hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1 := hN R₀ hR₀_N
  exact absorb_logb_from_expanded_cmTwist hC₀ hCap hR₀_one hb hCoeff hExpanded

/-- Removes the explicit `hCap` hypothesis by constructing a global cap on `[1, ∞)`
    from `bounded_R₀_unified_cap` and `iteratedLogFactor_tendsto_zero`. -/
theorem eventually_absorb_logb_from_expanded_cmTwist_auto_cap
    {twistTerm C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      (2 * Real.log b ≤
        twistTerm +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) →
      Real.log b ≤ twistTerm + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hbound_pos : 0 < 1 / (4 * C₀) := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp iteratedLogFactor_tendsto_zero) (1 / (4 * C₀)) hbound_pos
  let X₁ : ℝ := max 1 N₀
  have hX₁_one : (1 : ℝ) ≤ X₁ := le_max_left 1 N₀
  have hTail : ∀ x : ℝ, X₁ ≤ x → iteratedLogFactor x ≤ 1 / (4 * C₀) := by
    intro x hx
    have hxN₀ : N₀ ≤ x := le_trans (le_max_right 1 N₀) hx
    have hdist : dist (iteratedLogFactor x) 0 < 1 / (4 * C₀) := hN₀ x hxN₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_le.mp hdist.le).2
  obtain ⟨M_all, _, hCapAll⟩ := bounded_R₀_unified_cap C₀ X₁ hX₁_one hTail
  exact eventually_absorb_logb_from_expanded_cmTwist hC₀ hCapAll

/-- Logarithmic contribution of conductor and discriminant weights `α, β` to `twistTerm`. -/
def cmTwistConductorDiscLog (α β conductor disc : ℝ) : ℝ :=
  α * Real.log conductor + β * Real.log disc

/-- Corollary specializing `twistTerm` in `eventually_absorb_logb_from_expanded_cmTwist_auto_cap`
    to conductor and discriminant logarithmic terms `α * Real.log conductor + β * Real.log disc`. -/
theorem eventually_absorb_logb_from_conductor_disc_cmTwist
    {α β conductor disc C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      (2 * Real.log b ≤
        cmTwistConductorDiscLog α β conductor disc +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) →
      Real.log b ≤
        cmTwistConductorDiscLog α β conductor disc +
          C₀ * tailEnvelope R₀ * Real.log R₀ :=
  eventually_absorb_logb_from_expanded_cmTwist_auto_cap
    (twistTerm := cmTwistConductorDiscLog α β conductor disc) hC₀

/-- Explicit unfolded variant for `α * Real.log conductor + β * Real.log disc`. -/
theorem eventually_absorb_logb_conductor_disc_explicit
    {α β conductor disc C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      (2 * Real.log b ≤
        (α * Real.log conductor + β * Real.log disc) +
          C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)) →
      Real.log b ≤
        (α * Real.log conductor + β * Real.log disc) +
          C₀ * tailEnvelope R₀ * Real.log R₀ := by
  obtain ⟨N, hN⟩ :=
    eventually_absorb_logb_from_conductor_disc_cmTwist
      (α := α) (β := β) (conductor := conductor) (disc := disc) hC₀
  refine ⟨N, fun R₀ b hR₀ hb hBound => ?_⟩
  simpa [cmTwistConductorDiscLog] using
    hN R₀ b hR₀ hb (by simpa [cmTwistConductorDiscLog] using hBound)

/-- Explicit specification requiring `twistTerm` to depend only on `R₀`
    (independent of `b`) in the expanded CM-twist inequality. -/
def UniformInBExpandedCmTwistBound
    (twistTermOf : ℝ → ℝ) (C₀ R₀ : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b →
    2 * Real.log b ≤
      twistTermOf R₀ +
        C₀ * (Real.log R₀ + 2 * Real.log b) * iteratedLogFactor (R₀ * b ^ 2)

/-- End-to-end conditional contradiction theorem:
    Given `C₀ > 0` and a `b`-independent `twistTermOf R₀`, there exists an explicit cutoff
    `N` such that for any `R₀ ≥ max 1 N`, if the expanded CM-twist inequality holds
    uniformly for `b ≥ 1`, then no `b ≥ 1` can satisfy the ABC counterexample lower bound
    `twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ < Real.log b`. -/
theorem no_abc_counterexample_above_cutoff
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (twistTermOf : ℝ → ℝ) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      UniformInBExpandedCmTwistBound twistTermOf C₀ R₀ →
      ¬ (twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ < Real.log b) := by
  have hbound_pos : 0 < 1 / (4 * C₀) := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp iteratedLogFactor_tendsto_zero) (1 / (4 * C₀)) hbound_pos
  let X₁ : ℝ := max 1 N₀
  have hX₁_one : (1 : ℝ) ≤ X₁ := le_max_left 1 N₀
  have hTail : ∀ x : ℝ, X₁ ≤ x → iteratedLogFactor x ≤ 1 / (4 * C₀) := by
    intro x hx
    have hxN₀ : N₀ ≤ x := le_trans (le_max_right 1 N₀) hx
    have hdist : dist (iteratedLogFactor x) 0 < 1 / (4 * C₀) := hN₀ x hxN₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_le.mp hdist.le).2
  obtain ⟨M_all, _, hCapAll⟩ := bounded_R₀_unified_cap C₀ X₁ hX₁_one hTail
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp
      (eventually_two_mul_C₀_mul_tailEnvelope_le_one hC₀ hCapAll iteratedLogFactor_tendsto_zero)
  refine ⟨N, fun R₀ b hR₀ hb hUnif hCounter => ?_⟩
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans (le_max_left 1 N) hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hR₀_pos : 0 < R₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1 := hN R₀ hR₀_N
  have hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b :=
    subpolyExponent_tailEnvelope_split hC₀ hCapAll hR₀_one hb
  have hlog_eq :
      Real.log (R₀ * b ^ 2) = Real.log R₀ + 2 * Real.log b := by
    rw [Real.log_mul hR₀_pos.ne' (pow_ne_zero 2 hb_pos.ne'), Real.log_pow]
    ring
  have hBound :
      2 * Real.log b ≤ twistTermOf R₀ + subpolyExponent C₀ (R₀ * b ^ 2) := by
    have hExp := hUnif b hb
    unfold subpolyExponent
    rw [hlog_eq]
    linarith
  have hUpper :
      Real.log b ≤ twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ :=
    absorb_logb_from_tailEnvelope hb hCoeff hSplit hBound
  linarith

-- Axiom checks for every definition, lemma, and theorem
#print axioms log2R
#print axioms log3R
#print axioms iteratedLogFactor
#print axioms subpolyExponent
#print axioms Statement
#print axioms EnvelopeBound
#print axioms log2R_pos_of_one_le
#print axioms continuousOn_iteratedLogFactor_Icc
#print axioms bounded_R₀_unified_cap
#print axioms constant_envelope_holds
#print axioms absorb_logb_from_envelope
#print axioms tailEnvelope
#print axioms bddAbove_image_Ici
#print axioms nonempty_image_Ici
#print axioms tailEnvelope_bounds
#print axioms tailEnvelope_nonneg
#print axioms tailEnvelope_tendsto_zero
#print axioms absorb_logb_from_tailEnvelope
#print axioms subpolyExponent_tailEnvelope_split
#print axioms eventually_two_mul_C₀_mul_tailEnvelope_le_one
#print axioms eventually_absorb_logb_from_tailEnvelope
#print axioms absorb_logb_for_R₀_ge_cutoff
#print axioms tendsto_zero_of_eventually_nonneg_le
#print axioms log2R_tendsto_atTop
#print axioms iteratedLogFactor_nonneg_eventually
#print axioms iteratedLogFactor_le_logCubeDiv_eventually
#print axioms logCubeDiv_tendsto_zero
#print axioms iteratedLogFactor_tendsto_zero
#print axioms CmTwistLogBound
#print axioms absorb_logb_from_cmTwist
#print axioms absorb_logb_from_cmTwist_and_envelope
#print axioms cmTwistLogBound_of_raw_log_ineq
#print axioms cmTwistLogBound_of_expanded_log_ineq
#print axioms absorb_logb_from_expanded_cmTwist
#print axioms eventually_absorb_logb_from_expanded_cmTwist
#print axioms eventually_absorb_logb_from_expanded_cmTwist_auto_cap
#print axioms cmTwistConductorDiscLog
#print axioms eventually_absorb_logb_from_conductor_disc_cmTwist
#print axioms eventually_absorb_logb_conductor_disc_explicit
#print axioms UniformInBExpandedCmTwistBound
#print axioms no_abc_counterexample_above_cutoff

end AbcConjecture
