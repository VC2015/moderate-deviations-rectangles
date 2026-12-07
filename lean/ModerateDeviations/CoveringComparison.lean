import ModerateDeviations.CoveringDyadicChain
import ModerateDeviations.CoveringGaussianWidth
import ModerateDeviations.MaximumReduction

/-! Relative rectangle comparison for the actual ordinary sum on a coordinate cover. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLTArxivV1 GenericChaining
open scoped BigOperators NNReal Interval

noncomputable section

/-- The Gaussian increment has the exact squared canonical distance as its MGF proxy. -/
theorem gaussianLaw_coordinateIncrement_hasSubgaussianMGF {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j l : Fin d) :
    HasSubgaussianMGF (fun z : Vector d => z j - z l)
      ((gaussianCoordinateDistance A j l) ^ 2).toNNReal (gaussianLaw A) := by
  let a := factorRows A j - factorRows A l
  have hPull (g : Vector d) : A.mulVec g j - A.mulVec g l = gaussianLinear a g := by
    rw [gaussianLinear_sub, gaussianLinear_factorRows, gaussianLinear_factorRows]
  constructor
  · intro t
    have hm : Measurable (fun z : Vector d => Real.exp (t * (z j - z l))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        ((measurable_pi_apply j).sub (measurable_pi_apply l)))
    unfold gaussianLaw
    rw [integrable_map_measure hm.aestronglyMeasurable (measurable_mulVec A).aemeasurable]
    change Integrable (fun g => Real.exp (t * (A.mulVec g j - A.mulVec g l)))
      (GenericChaining.standardGaussian d)
    simp_rw [hPull]
    exact gaussianLinear_integrable_exp_mul a t
  · intro t
    have hm : Measurable (fun z : Vector d => Real.exp (t * (z j - z l))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        ((measurable_pi_apply j).sub (measurable_pi_apply l)))
    rw [mgf, gaussianLaw, integral_map (measurable_mulVec A).aemeasurable hm.aestronglyMeasurable]
    simp only [hPull]
    change mgf (gaussianLinear a) (GenericChaining.standardGaussian d) t ≤ _
    rw [gaussianLinear_mgf, Real.coe_toNNReal _ (sq_nonneg _)]
    exact le_rfl

private def gaussianCoverSizes {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.univ.powerset.filter (fun S : Finset (Fin d) =>
    ∀ j, ∃ l ∈ S, gaussianCoordinateDistance A j l ≤ max t 0))).image Finset.card

private theorem mem_gaussianCoverSizes {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) {m : ℕ} :
    m ∈ gaussianCoverSizes A t ↔ ∃ S : Finset (Fin d),
      (∀ j, ∃ l ∈ S, gaussianCoordinateDistance A j l ≤ max t 0) ∧ S.card = m := by
  classical
  simp only [gaussianCoverSizes, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and]

private theorem card_univ_mem_gaussianCoverSizes {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    d ∈ gaussianCoverSizes A t := by
  refine (mem_gaussianCoverSizes A t).mpr ⟨Finset.univ, fun j => ⟨j, Finset.mem_univ j, ?_⟩, by simp⟩
  simpa only [gaussianCoordinateDistance, sub_self, norm_zero] using le_max_right t 0

/-- The minimum cardinality of a closed cover by coordinate centers. -/
def gaussianCoordinateCoveringNumber {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : ℕ :=
  (gaussianCoverSizes A t).min' ⟨d, card_univ_mem_gaussianCoverSizes A t⟩

private theorem gaussianCoordinateCoveringNumber_attained {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    ∃ S : Finset (Fin d), (∀ j, ∃ l ∈ S, gaussianCoordinateDistance A j l ≤ max t 0) ∧
      S.card = gaussianCoordinateCoveringNumber A t :=
  (mem_gaussianCoverSizes A t).mp (Finset.min'_mem _ _)

theorem gaussianCoordinateCoveringNumber_cover {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (ht : 0 ≤ t) : ∃ S : Finset (Fin d), S.card = gaussianCoordinateCoveringNumber A t ∧
      ∀ j, ∃ l ∈ S, gaussianCoordinateDistance A j l ≤ t := by
  obtain ⟨S, hCover, hCard⟩ := gaussianCoordinateCoveringNumber_attained A t
  exact ⟨S, hCard, by simpa only [max_eq_left ht] using hCover⟩

theorem gaussianCoordinateCoveringNumber_antitone {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Antitone (gaussianCoordinateCoveringNumber A) := by
  intro s t hst
  obtain ⟨S, hS, hcard⟩ := gaussianCoordinateCoveringNumber_attained A s
  apply Finset.min'_le
  apply (mem_gaussianCoverSizes A t).mpr
  refine ⟨S, fun j => ?_, hcard⟩
  obtain ⟨l, hl, hd⟩ := hS j
  exact ⟨l, hl, hd.trans (max_le_max_right 0 hst)⟩

theorem gaussianCoordinateCoveringNumber_le_dimension {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    gaussianCoordinateCoveringNumber A t ≤ d := Finset.min'_le _ _ (card_univ_mem_gaussianCoverSizes A t)

theorem gaussianCoordinateCoveringNumber_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (t : ℝ) : 1 ≤ gaussianCoordinateCoveringNumber A t := by
  obtain ⟨S, hS, hCard⟩ := gaussianCoordinateCoveringNumber_attained A t
  obtain ⟨l, hl, _⟩ := hS ⟨0, hd⟩
  rw [← hCard]
  exact Finset.card_pos.mpr ⟨l, hl⟩

theorem gaussianCoordinateCoveringNumber_entropy_integrable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) {ε : ℝ} (_hε : 0 ≤ ε) :
    IntervalIntegrable (dyadicCoverEntropy (gaussianCoordinateCoveringNumber A)) volume 0 ε := by
  let N := gaussianCoordinateCoveringNumber A
  let E := dyadicCoverEntropy N
  let C := Real.sqrt (Real.log (2 * (d : ℝ)))
  have hN : Measurable N := (gaussianCoordinateCoveringNumber_antitone A).measurable
  have hm : Measurable E := by
    unfold E dyadicCoverEntropy
    exact Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.mul ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp hN)))
  apply (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  change ‖Real.sqrt (Real.log (2 * (N t : ℝ)))‖ ≤ C
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hPos : (0 : ℝ) < N t := Nat.cast_pos.mpr (gaussianCoordinateCoveringNumber_pos A hd t)
  have hBound : (N t : ℝ) ≤ d := by exact_mod_cast gaussianCoordinateCoveringNumber_le_dimension A t
  exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hBound (by norm_num)))

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The quadratic average of the observation-specific ψ₂ scales in Appendix D. -/
def CoveringPsiTwo (h : Observations μ X) (K : ℝ) : Prop :=
  ∀ j l : Fin d, ∃ s : Fin n → ℝ≥0,
    (∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (s i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0)) ∧
    (∑ i, (s i) ^ 2) / (n : ℝ≥0) ≤ ((K * gaussianCoordinateDistance h.gaussianFactor j l) ^ 2).toNNReal

private theorem copied_net_index_apply {k m : ℕ} (select : Fin m → Fin d)
    (representative : Fin d → Fin m) (b : Fin k) (j : Fin d) :
    copiedNetSelect (k := k) select (copiedNetRepresentative representative (finProdFinEquiv (b, j))) =
      finProdFinEquiv (b, select (representative j)) := by
  simp only [copiedNetSelect, copiedNetRepresentative, Equiv.symm_apply_apply]

private theorem copied_sample_oscillation_eq {k m : ℕ} (Y : Ω → Vector d)
    (select : Fin m → Fin d) (representative : Fin d → Fin m) (r : ℝ) :
    {x | ∃ j, r < |copiedNetStatistic (k := k) Y x j -
      ordinarySum (copyArray (k := k) X) x (copiedNetSelect select (copiedNetRepresentative representative j))|} =
      {x | ∃ b : Fin k, ∃ j, r < |Y (x b) j - ordinarySum X (x b) (select (representative j))|} := by
  ext x
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact ⟨b, j, by simpa only [copied_net_index_apply, copiedNetStatistic_apply,
      ordinarySum_copyArray_apply] using hi⟩
  · rintro ⟨b, j, hj⟩
    exact ⟨finProdFinEquiv (b, j), by simpa only [copied_net_index_apply, copiedNetStatistic_apply,
      ordinarySum_copyArray_apply] using hj⟩

private theorem copied_gaussian_oscillation_eq (h : Observations μ X) {k m : ℕ} (hk : 0 < k)
    (select : Fin m → Fin d) (representative : Fin d → Fin m) (r : ℝ) :
    (observations_copyArray (k := k) h hk).gaussianTarget.real
      {g | ∃ j, r < |g j - g (copiedNetSelect select (copiedNetRepresentative representative j))|} =
      (copyMeasure k h.gaussianTarget).real
        {x | ∃ b : Fin k, ∃ j, r < |x b j - x b (select (representative j))|} := by
  let E : Set (Fin k → Vector d) :=
    {x | ∃ b : Fin k, ∃ j, r < |x b j - x b (select (representative j))|}
  have hE : MeasurableSet E := by
    simp only [E, setOf_exists]
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSet.iUnion
    intro j
    have hEval (l : Fin d) : Measurable (fun x : Fin k → Vector d => x b l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply b)
    exact measurableSet_lt measurable_const ((hEval j).sub (hEval _)).abs
  have hPrior : (copyMeasure k h.gaussianTarget).real E =
      (gaussianLaw (gaussianBlockFactor k h.gaussianFactor)).real ((@splitGaussianSample k d) ⁻¹' E) := by
    change (copyMeasure k (gaussianLaw h.gaussianFactor)).real E = _
    rw [← map_splitGaussianLaw_blockFactor h.gaussianFactor,
      map_measureReal_apply measurable_splitGaussianSample hE]
  rw [gaussianTarget_copyArray h hk, ← show _ = (copyMeasure k h.gaussianTarget).real E from hPrior.symm]
  congr 1
  ext g
  simp only [mem_preimage, mem_setOf_eq, E]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact ⟨b, j, by simpa only [copied_net_index_apply, splitGaussianSample, blockIndex] using hi⟩
  · rintro ⟨b, j, hj⟩
    exact ⟨finProdFinEquiv (b, j), by
      simpa only [copied_net_index_apply, splitGaussianSample, blockIndex] using hj⟩

theorem dyadic_covering_relative (h : Observations μ X) {N : ℝ → ℕ} {ε α : ℝ}
    (D : DyadicCoordinateChain (gaussianCoordinateDistance h.gaussianFactor) N ε)
    (hε : 0 < ε) (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε)
    (Y : Ω → Vector d) (hY : Measurable Y) (A : ClosedRectangle d)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ))
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    {ηS βS δ : ℝ} (hηS : 0 ≤ ηS) (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      βS + Real.exp (-1) / (2 * (n : ℝ) ^ 2) +
        2 * (ηS + 24 * coveringOscillationScale N n α ε) * tailAdjustedWidth h.gaussianWidth α ≤ δ)
    (hSample : ∀ k : ℕ, (k : ℝ) ≤ 1 / α →
      (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
        ηS < |Y (x b) j - ordinarySum X (x b) (D.project 0 j)|} ≤ βS) :
    |exitProbability μ Y A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  classical
  let C := D.centers 0
  letI : Nonempty C := ⟨⟨D.project 0 ⟨0, h.dimension⟩, D.project_mem _ _⟩⟩
  have hCard : Fintype.card C ≤ N ε := by
    simpa only [C, Fintype.card_coe, dyadicCoverRadius_zero] using D.centers_card_le 0
  obtain ⟨f, hf⟩ := GenericChaining.exists_surjection_fin (N ε) hCard
  have he (j : Fin d) : ∃ a, f a = ⟨D.project 0 j, D.project_mem _ _⟩ := hf ⟨_, D.project_mem _ _⟩
  choose representative hr using he
  let select : Fin (N ε) → Fin d := fun j => (f j).val
  have hSelect (j : Fin d) : select (representative j) = D.project 0 j :=
    congrArg Subtype.val (hr j)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hp₁ : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hηG : 0 ≤ 24 * coveringOscillationScale N n α ε := by
    have hIntNonneg : 0 ≤ coveringEntropyIntegral N ε :=
      intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _)
    unfold coveringOscillationScale
    positivity
  apply coordinateNet_relative h (hPos ε ⟨hε, le_rfl⟩) select representative Y hY A
    hEnvelope hα hTail hηS hηG hSmall hRate
  intro k hk
  have hk' : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  constructor
  · simp only [copied_sample_oscillation_eq, hSelect]
    exact hSample k hk'
  · simp only [copied_gaussian_oscillation_eq h hk, hSelect]
    simpa only [mul_one, id_eq] using D.copied_oscillation_le (id : Vector d → Vector d)
      measurable_id hn hα (hTail.trans hp₁)
      hk' hε (by norm_num : (0 : ℝ) < 1) (fun _ _ => norm_nonneg _)
      (fun j l => norm_sub_rev _ _) (fun j l m => by
        simpa only [gaussianCoordinateDistance, dist_eq_norm] using
          dist_triangle (factorRows h.gaussianFactor j) (factorRows h.gaussianFactor l)
            (factorRows h.gaussianFactor m))
      hN hPos hInt (fun j l => by simpa only [one_mul, id_eq] using
        gaussianLaw_coordinateIncrement_hasSubgaussianMGF h.gaussianFactor j l)

private theorem dyadic_ordinary_relative (h : Observations μ X) {N : ℝ → ℕ} {ε α K δ : ℝ}
    (D : DyadicCoordinateChain (gaussianCoordinateDistance h.gaussianFactor) N ε)
    (hε : 0 < ε) (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (A : ClosedRectangle d) (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      Real.exp (-1) / (2 * (n : ℝ) ^ 2) + Real.exp (-1) / (2 * (n : ℝ) ^ 2) +
      2 * (24 * (Real.sqrt 8 * K) * coveringOscillationScale N n α ε +
        24 * coveringOscillationScale N n α ε) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  have hM : 0 < Real.sqrt 8 * K := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hK
  have hOsc : 0 ≤ coveringOscillationScale N n α ε := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  have hη : 0 ≤ 24 * (Real.sqrt 8 * K) * coveringOscillationScale N n α ε := by positivity
  apply dyadic_covering_relative h D hε hN hPos hInt (ordinarySum X) h.measurable_ordinarySum
    A hEnvelope hα hTail hη hSmall hRate
  intro k hk
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hp : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  exact D.copied_oscillation_le (ordinarySum X) h.measurable_ordinarySum hn hα (hTail.trans hp)
    hk hε hM (fun _ _ => norm_nonneg _) (fun _ _ => norm_sub_rev _ _)
    (fun j l m => by
      simpa only [gaussianCoordinateDistance, dist_eq_norm] using
        dist_triangle (factorRows h.gaussianFactor j) (factorRows h.gaussianFactor l)
          (factorRows h.gaussianFactor m))
    hN hPos hInt (fun j l => by
      obtain ⟨s, hs, hBudget⟩ := hPsi j l
      simpa only [mul_assoc] using h.ordinarySum_dyadicMGF s hs hBudget)

private theorem canonical_dyadic_chain (h : Observations μ X) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (DyadicCoordinateChain (gaussianCoordinateDistance h.gaussianFactor)
      (gaussianCoordinateCoveringNumber h.gaussianFactor) ε) := by
  apply exists_dyadicCoordinateChain _ _ hε (fun _ _ => norm_nonneg _)
  intro t ht
  obtain ⟨S, hS, hCov⟩ := gaussianCoordinateCoveringNumber_cover h.gaussianFactor ht.1.le
  exact ⟨S, hS.le, hCov⟩

/-- The coordinate-covering rate in Theorem 2.12. -/
def coordinateCoveringRelativeRate (n : ℕ) (N : ℝ → ℕ) (g α ε : ℝ) : ℝ :=
  tailAdjustedWidth g α *
    (rectangleLogScale n (N ε) α * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ) +
      coveringOscillationScale N n α ε)

def ordinaryCoveringConstant (B K : ℝ) : ℝ :=
  intrinsicUniversalConstant * B + 48 * (Real.sqrt 8 * K + 1) + (Real.sqrt (2 / Real.pi))⁻¹

/-- The ordinary-sum part of Theorem 2.12 for the actual canonical covering numbers. -/
theorem Observations.ordinarySum_covering_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hε : 0 < ε) (A : ClosedRectangle d) (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : ordinaryCoveringConstant (B : ℝ) K * coordinateCoveringRelativeRate n
      (gaussianCoordinateCoveringNumber h.gaussianFactor) h.gaussianWidth α ε ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (ordinaryCoveringConstant (B : ℝ) K * coordinateCoveringRelativeRate n
        (gaussianCoordinateCoveringNumber h.gaussianFactor) h.gaussianWidth α ε) := by
  obtain ⟨D⟩ := canonical_dyadic_chain h hε
  let N := gaussianCoordinateCoveringNumber h.gaussianFactor
  let S := rectangleLogScale n (N ε) α * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)
  let m := coveringOscillationScale N n α ε
  let w := tailAdjustedWidth h.gaussianWidth α
  let c₀ := Real.sqrt (2 / Real.pi)
  let c₁ := intrinsicUniversalConstant * (B : ℝ)
  let c₂ := 48 * (Real.sqrt 8 * K + 1)
  let β := Real.exp (-1) / (2 * (n : ℝ) ^ 2)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα₁ : α ≤ 1 := hTail.trans (show gaussianExitProbability h.gaussianTarget A ≤ 1 from measureReal_le_one)
  have hN₁ : 1 ≤ N ε := gaussianCoordinateCoveringNumber_pos _ h.dimension _
  have hH : 1 ≤ rectangleLogScale n (N ε) α := by
    refine (log_exp_mul_nat_ge_one hN₁).trans ?_
    simpa only [one_mul] using copied_dimensionLog_le (k := 1) hn hN₁ (by decide) hα
      (by simpa only [Nat.cast_one] using (one_le_div hα).mpr hα₁)
  have hS : 1 / Real.sqrt (n : ℝ) ≤ S := div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hH (Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn))) (Real.sqrt_nonneg _)
  have hS₀ : 0 ≤ S := (by positivity : 0 ≤ 1 / Real.sqrt (n : ℝ)).trans hS
  have hm : 0 ≤ m := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hWidth : c₀ ≤ w := by
    apply le_add_of_le_of_nonneg _ (Real.sqrt_nonneg _)
    exact sqrt_two_div_pi_le_gaussianMaximumMean h.dimension h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])
  have hw : 0 ≤ w := hc₀.le.trans hWidth
  have hβ : β + β ≤ 1 / (n : ℝ) ^ 2 := by
    unfold β
    rw [mul_comm (2 : ℝ), ← div_div, add_halves]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num)) (sq_nonneg _)
  have hInv : 1 / (n : ℝ) ^ 2 ≤ 1 / Real.sqrt (n : ℝ) := by
    have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hnR) hnR
    exact one_div_le_one_div_of_le (by positivity)
      (((Real.sqrt_le_left (zero_le_one.trans hnR)).mpr hSq).trans hSq)
  have hAbsorb : β + β ≤ c₀⁻¹ * (w * (S + m)) := by
    have hmul : c₀ * (β + β) ≤ w * (S + m) := by
      exact mul_le_mul (hWidth) (hβ.trans (hInv.trans (hS.trans (le_add_of_nonneg_right hm))))
        (by positivity) hw
    have hh := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc₀.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at hh
  have hCLT : intrinsicUniversalConstant *
      (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) = c₁ * w * S := by
    unfold c₁ w S boundedRelativeRate
    ring
  have hShell : 2 * (24 * (Real.sqrt 8 * K) * m + 24 * m) * w = c₂ * w * m := by unfold c₂; ring
  have hc₁ : 0 ≤ c₁ := mul_nonneg intrinsicUniversalConstant_pos.le B.coe_nonneg
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  apply dyadic_ordinary_relative h D hε ((gaussianCoordinateCoveringNumber_antitone _).antitoneOn (Ioc 0 ε))
    (fun t _ => gaussianCoordinateCoveringNumber_pos _ h.dimension t)
    (gaussianCoordinateCoveringNumber_entropy_integrable _ h.dimension hε.le) hEnvelope hK hPsi
    A hα hTail hSmall
  change intrinsicUniversalConstant *
      (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      β + β + 2 * (24 * (Real.sqrt 8 * K) * m + 24 * m) * w ≤
      (c₁ + c₂ + c₀⁻¹) * (w * (S + m))
  rw [hCLT, hShell]
  nlinarith only [hAbsorb, mul_nonneg (mul_nonneg hc₁ hw) hm, mul_nonneg (mul_nonneg hc₂ hw) hS₀]

def polynomialOrdinaryCoveringConstant (B K A₀ v : ℝ) : ℝ :=
  (intrinsicUniversalConstant * B + 2 * (24 * (Real.sqrt 8 * K + 1))) *
    ((polynomialGaussianWidthConstant A₀ v + Real.sqrt 2) *
      (polynomialCoveringLogConstant A₀ v + polynomialCoveringOscillationConstant A₀ v)) + 1

/-- The ordinary-sum polynomial covering corollary, with the published dimension-free rate. -/
theorem Observations.ordinarySum_polynomialCovering_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K A₀ v α : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hA₀ : 1 ≤ A₀) (hv : 0 ≤ v)
    (hPoly : ∀ t ∈ Ioc 0 1, (gaussianCoordinateCoveringNumber h.gaussianFactor t : ℝ) ≤ (A₀ / t) ^ v)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : polynomialOrdinaryCoveringConstant (B : ℝ) K A₀ v * polynomialCoveringRate n α ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (polynomialOrdinaryCoveringConstant (B : ℝ) K A₀ v * polynomialCoveringRate n α) := by
  let N := gaussianCoordinateCoveringNumber h.gaussianFactor
  let ε := polynomialNetRadius n
  let m := coveringOscillationScale N n α ε
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hε := polynomialNetRadius_mem_Ioc hn
  have hα₁ : α ≤ 1 := hTail.trans (show gaussianExitProbability h.gaussianTarget A ≤ 1 from measureReal_le_one)
  have hN₁ : 1 ≤ N ε := gaussianCoordinateCoveringNumber_pos h.gaussianFactor h.dimension ε
  have hH : 0 ≤ rectangleLogScale n (N ε) α := by
    refine zero_le_one.trans ((log_exp_mul_nat_ge_one hN₁).trans ?_)
    simpa only [one_mul] using copied_dimensionLog_le (k := 1) hn
      hN₁ (by decide) hα
      (by simpa only [Nat.cast_one] using (one_le_div hα).mpr hα₁)
  have hWidth := h.gaussianWidth_le_polynomialCover hA₀ (v := v) (fun t ht => by
    obtain ⟨S, hS, hCov⟩ := gaussianCoordinateCoveringNumber_cover h.gaussianFactor ht.1.le
    exact ⟨S, by rw [hS]; exact hPoly t ht, hCov⟩)
  obtain ⟨D⟩ := canonical_dyadic_chain h hε.1
  apply dyadic_ordinary_relative h D hε.1 ((gaussianCoordinateCoveringNumber_antitone _).antitoneOn (Ioc 0 ε))
    (fun t _ => gaussianCoordinateCoveringNumber_pos _ h.dimension t)
    (gaussianCoordinateCoveringNumber_entropy_integrable _ h.dimension hε.1.le) hEnvelope hK hPsi
    A hα hTail hSmall
  refine polynomialCovering_transferBudget_le (gaussianCoordinateCoveringNumber_antitone _).measurable
    hn hA₀ hv hα hα₁ (fun t _ => gaussianCoordinateCoveringNumber_pos _ h.dimension t) hPoly
    (gaussianMaximumMean_nonneg _) hWidth B.coe_nonneg
    (show 0 ≤ 24 * (Real.sqrt 8 * K + 1) by positivity) (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_
  · change 24 * (Real.sqrt 8 * K) * m + 24 * m ≤
      24 * (Real.sqrt 8 * K + 1) * (m + rectangleLogScale n (N ε) α / Real.sqrt (n : ℝ))
    have hh := mul_nonneg (show 0 ≤ 24 * (Real.sqrt 8 * K + 1) by positivity)
      (div_nonneg hH (Real.sqrt_nonneg (n : ℝ)))
    linarith only [hh]
  · rw [mul_comm (2 : ℝ), ← div_div, add_halves]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num)) (sq_nonneg _)

def polynomialCoveringMaximumRate (n : ℕ) (b : ℝ) : ℝ :=
  let J := dimensionLog n + b ^ 2
  J * Real.sqrt J * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)

def polynomialOrdinaryCoveringMaximumConstant (B K A₀ v : ℝ) : ℝ :=
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  let D := |Real.log C| + 2
  polynomialOrdinaryCoveringConstant B K A₀ v * ((1 + Real.sqrt D) * (1 + D))

/-- The polynomial covering bound at either maximum, uniformly below the cutoff `b`. -/
theorem Observations.ordinarySum_polynomialCovering_maximum_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K A₀ v b x : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hA₀ : 1 ≤ A₀) (hv : 0 ≤ v)
    (hPoly : ∀ t ∈ Ioc 0 1, (gaussianCoordinateCoveringNumber h.gaussianFactor t : ℝ) ≤ (A₀ / t) ^ v)
    (kind : MaximumKind) (hb : 0 ≤ b) (hxb : x ≤ b)
    (hSmall : polynomialOrdinaryCoveringMaximumConstant (B : ℝ) K A₀ v *
      polynomialCoveringMaximumRate n b ≤ 1 / 8) :
    |maximumExit kind μ (ordinarySum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      16 * (polynomialOrdinaryCoveringMaximumConstant (B : ℝ) K A₀ v * polynomialCoveringMaximumRate n b) := by
  let α := (gaussianReal 0 1).real (Ioi b)
  let C := polynomialOrdinaryCoveringConstant (B : ℝ) K A₀ v
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hα : 0 < α := standardUpperTail_pos hb
  have hTail : α ≤ maximumExit kind h.gaussianTarget id x :=
    gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j]) hxb
  have hC : 0 ≤ C := by
    have hG := (polynomialGaussianWidthConstant_pos A₀ v).le
    have hLog := mul_nonneg hv (Real.log_nonneg hA₀)
    have hUni := intrinsicUniversalConstant_pos.le
    unfold C polynomialOrdinaryCoveringConstant polynomialCoveringLogConstant polynomialCoveringOscillationConstant
    positivity
  have hScaled : C * polynomialCoveringRate n α ≤
      polynomialOrdinaryCoveringMaximumConstant (B : ℝ) K A₀ v * polynomialCoveringMaximumRate n b := by
    unfold polynomialOrdinaryCoveringMaximumConstant polynomialCoveringMaximumRate
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (polynomialCoveringRate_standardGaussianTail_le hn hb) hC
  exact (h.ordinarySum_polynomialCovering_relative hEnvelope hK hPsi hA₀ hv hPoly
    (kind.rectangle d x) hα hTail (hScaled.trans hSmall)).trans
    (mul_le_mul_of_nonneg_left hScaled (by norm_num))

end Observations

end

end ModerateDeviations
