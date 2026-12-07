import ModerateDeviations.TransitionInnerClippingConcentration

/-! A single event for the three inner-clipping Bernstein estimates. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set

noncomputable section

/-- The actual conditional row means, square means, and covariance entries
satisfy their simultaneous corridor outside probability `6 exp(-m H)`. -/
theorem transitionInner_corridor_failure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hd : 0 < d) (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    (hInd : iIndepFun Y μ) {h v β M H m x r δ : ℝ} (hh : 0 < h) (hhv : h ≤ v)
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (hH : 0 < H) (hm : 0 ≤ m) (hDim : Real.log (d : ℝ) ≤ H)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hThird : (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ β)
    (hMean : ∀ j, (∑ i, (∫ ω, Y i ω j ∂μ) ^ 2) ≤ M)
    (hSecond : ∀ j, (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1) :
    let u := (m + 2) * H
    let aD := 2 * Real.sqrt u * Real.sqrt (4 * M + 10 * β / h) + 4 * v * u
    let aV := 2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u
    let aQ := 2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u
    (∀ j, |∑ i, ∫ ω, Y i ω j ∂μ| + aD ≤ r * x) → aV ≤ r → aQ ≤ δ →
    let P := fun i => μ.map (Y i)
    let D (ω : Ω) (j : Fin d) := ∑ i, transitionInnerD (P i) h (Y i ω) j
    let V (ω : Ω) (j : Fin d) := ∑ i, transitionInnerV (P i) h (Y i ω) j
    let Q (ω : Ω) (j k : Fin d) := ∑ i, transitionInnerQ (P i) h (Y i ω) j k
    let Q₀ (j k : Fin d) := ∑ i, ∫ ω, transitionInnerQ (P i) h (Y i ω) j k ∂μ
    μ.real {ω | (∃ j, r * x < |D ω j|) ∨ (∃ j, r < |V ω j - 1|) ∨
      (∃ j k, δ < |Q ω j k - Q₀ j k|)} ≤ 6 * Real.exp (-(m * H)) := by
  intro u aD aV aQ hD hV hQ P D V Q Q₀
  have hu : 0 < u := mul_pos (by linarith) hH
  let ED (j : Fin d) := {ω | aD < |D ω j - ∑ i, ∫ y, Y i y j ∂μ|}
  let EV (j : Fin d) := {ω | aV < |V ω j - 1|}
  let EQ (jk : Fin d × Fin d) := {ω | aQ < |Q ω jk.1 jk.2 - Q₀ jk.1 jk.2|}
  have hTail (j k : Fin d) := transitionInner_coordinate_tails Y hY hInd hh hhv hβ hM hu
    hBound hThird hMean hSecond j k
  let j₀ : Fin d := ⟨0, hd⟩
  have hSub : {ω | (∃ j, r * x < |D ω j|) ∨ (∃ j, r < |V ω j - 1|) ∨
      (∃ j k, δ < |Q ω j k - Q₀ j k|)} ⊆ (⋃ j, ED j) ∪ (⋃ j, EV j) ∪ (⋃ jk, EQ jk) := by
    intro ω hω
    rcases hω with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, k, hj⟩
    · apply Or.inl (Or.inl (mem_iUnion.mpr ⟨j, ?_⟩))
      change aD < |D ω j - ∑ i, ∫ y, Y i y j ∂μ|
      have he := abs_sub_le (D ω j) (∑ i, ∫ y, Y i y j ∂μ) 0
      rw [sub_zero, sub_zero] at he
      linarith only [hj, he, hD j]
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hV.trans_lt hj⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨(j, k), hQ.trans_lt hj⟩)
  have hED : μ.real (⋃ j, ED j) ≤ (d : ℝ) * (2 * Real.exp (-u)) := by
    refine (measureReal_iUnion_fintype_le ED).trans ?_
    convert Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hTail j j₀).1) using 1
    simp
  have hEV : μ.real (⋃ j, EV j) ≤ (d : ℝ) * (2 * Real.exp (-u)) := by
    refine (measureReal_iUnion_fintype_le EV).trans ?_
    convert Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hTail j j₀).2.1) using 1
    simp
  have hEQ : μ.real (⋃ jk, EQ jk) ≤ (d : ℝ) ^ 2 * (2 * Real.exp (-u)) := by
    refine (measureReal_iUnion_fintype_le EQ).trans ?_
    convert Finset.sum_le_sum (fun jk : Fin d × Fin d => fun (_ : jk ∈ Finset.univ) =>
      (hTail jk.1 jk.2).2.2) using 1
    simp [pow_two, Nat.cast_mul]
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₂ : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [mul_nonneg hd₀.le (sub_nonneg.mpr hd₁)]
  have hExp : (d : ℝ) ^ 2 * Real.exp (-u) ≤ Real.exp (-(m * H)) := by
    have hh : (d : ℝ) ≤ Real.exp H := by rw [← Real.exp_log hd₀]; exact Real.exp_le_exp.mpr hDim
    have hsq := pow_le_pow_left₀ hd₀.le hh 2
    calc
      _ ≤ (Real.exp H) ^ 2 * Real.exp (-u) := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = _ := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [u]; ring
  calc
    _ ≤ (μ.real (⋃ j, ED j) + μ.real (⋃ j, EV j)) + μ.real (⋃ jk, EQ jk) :=
      (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_union_le _ _) _))
    _ ≤ (d : ℝ) * (2 * Real.exp (-u)) + (d : ℝ) * (2 * Real.exp (-u)) +
        (d : ℝ) ^ 2 * (2 * Real.exp (-u)) := add_le_add (add_le_add hED hEV) hEQ
    _ ≤ 6 * ((d : ℝ) ^ 2 * Real.exp (-u)) := by
      have hh := mul_le_mul_of_nonneg_right hd₂ (Real.exp_nonneg (-u))
      nlinarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by norm_num)

end

end ModerateDeviations
