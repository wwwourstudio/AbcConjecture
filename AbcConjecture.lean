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

/-- Tail envelope `F*(R₀) = max 0 (sSup (iteratedLogFactor '' Ici R₀))`. -/
def tailEnvelope (R₀ : ℝ) : ℝ :=
  max 0 (sSup (iteratedLogFactor '' Ici R₀))

/-- Canonical CM-twist / subpolynomial inequality interface.
    `twistTermOf : ℝ → ℝ` depends only on `R₀` (explicitly independent of `b`). -/
def SubpolyLogAbsorptionBound
    (twistTermOf : ℝ → ℝ) (C₀ R₀ : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b →
    2 * Real.log b ≤
      twistTermOf R₀ + subpolyExponent C₀ (R₀ * b ^ 2)

/-- Milestone interface tracking explicit `b`-dependence in a CM-twist arithmetic bound
    before discharging the `b`-growth so `SubpolyLogAbsorptionBound` can be derived. -/
def ExplicitBCmTwistBound
    (baseTermOf : ℝ → ℝ) (bCoeffOf : ℝ → ℝ → ℝ) (C₀ R₀ b : ℝ) : Prop :=
  2 * Real.log b ≤
    baseTermOf R₀ + bCoeffOf R₀ b * Real.log b +
      subpolyExponent C₀ (R₀ * b ^ 2)

/-- Derives `SubpolyLogAbsorptionBound` from an explicit `b`-tracked CM-twist bound
    once `baseTermOf R₀ + bCoeffOf R₀ b * Real.log b` is bounded by the
    `b`-independent residual `residualOf R₀` for every `b ≥ 1`. -/
theorem subpolyLogAbsorptionBound_of_explicit_b
    {baseTermOf residualOf : ℝ → ℝ} {bCoeffOf : ℝ → ℝ → ℝ} {C₀ R₀ : ℝ}
    (hExplicit :
      ∀ b : ℝ, 1 ≤ b →
        ExplicitBCmTwistBound baseTermOf bCoeffOf C₀ R₀ b)
    (hBControl :
      ∀ b : ℝ, 1 ≤ b →
        baseTermOf R₀ + bCoeffOf R₀ b * Real.log b ≤ residualOf R₀) :
    SubpolyLogAbsorptionBound residualOf C₀ R₀ := by
  intro b hb
  have h1 :
      2 * Real.log b ≤
        baseTermOf R₀ + bCoeffOf R₀ b * Real.log b +
          subpolyExponent C₀ (R₀ * b ^ 2) :=
    hExplicit b hb
  have h2 :
      baseTermOf R₀ + bCoeffOf R₀ b * Real.log b ≤ residualOf R₀ :=
    hBControl b hb
  linarith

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

/-- Derives `Real.log b ≤ twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀`
    from a `b`-independent `SubpolyLogAbsorptionBound` once `2 * (C₀ * tailEnvelope R₀) ≤ 1`. -/
theorem absorb_logb_from_subpoly_bound
    {twistTermOf : ℝ → ℝ} {M C₀ R₀ b : ℝ}
    (hC₀ : 0 < C₀)
    (hCap : ∀ y : ℝ, 1 ≤ y → iteratedLogFactor y ≤ M)
    (hR₀ : 1 ≤ R₀) (hb : 1 ≤ b)
    (hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1)
    (hBound : SubpolyLogAbsorptionBound twistTermOf C₀ R₀) :
    Real.log b ≤ twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ := by
  have hSplit :
      subpolyExponent C₀ (R₀ * b ^ 2) ≤
        C₀ * tailEnvelope R₀ * Real.log R₀ +
          2 * (C₀ * tailEnvelope R₀) * Real.log b :=
    subpolyExponent_tailEnvelope_split hC₀ hCap hR₀ hb
  exact absorb_logb_from_tailEnvelope hb hCoeff hSplit (hBound b hb)

/-- End-to-end conditional contradiction theorem:
    Given `C₀ > 0`, there exists an explicit cutoff `N` such that for any `R₀ ≥ max 1 N`,
    if `SubpolyLogAbsorptionBound twistTermOf C₀ R₀` holds with `twistTermOf R₀` independent
    of `b`, then no `b ≥ 1` can satisfy the counterexample lower bound
    `twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ < Real.log b`. -/
theorem no_abc_counterexample_above_cutoff
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (twistTermOf : ℝ → ℝ) :
    ∃ N : ℝ, ∀ (R₀ b : ℝ),
      max 1 N ≤ R₀ → 1 ≤ b →
      SubpolyLogAbsorptionBound twistTermOf C₀ R₀ →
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
  refine ⟨N, fun R₀ b hR₀ hb hBound hCounter => ?_⟩
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_trans (le_max_left 1 N) hR₀
  have hR₀_N : N ≤ R₀ := le_trans (le_max_right 1 N) hR₀
  have hCoeff : 2 * (C₀ * tailEnvelope R₀) ≤ 1 := hN R₀ hR₀_N
  have hUpper :
      Real.log b ≤ twistTermOf R₀ + C₀ * tailEnvelope R₀ * Real.log R₀ :=
    absorb_logb_from_subpoly_bound hC₀ hCapAll hR₀_one hb hCoeff hBound
  linarith

#print axioms log2R_tendsto_atTop
#print axioms logCubeDiv_tendsto_zero
#print axioms iteratedLogFactor_tendsto_zero
#print axioms tailEnvelope_tendsto_zero
#print axioms eventually_two_mul_C₀_mul_tailEnvelope_le_one
#print axioms absorb_logb_from_subpoly_bound
#print axioms no_abc_counterexample_above_cutoff

end AbcConjecture
