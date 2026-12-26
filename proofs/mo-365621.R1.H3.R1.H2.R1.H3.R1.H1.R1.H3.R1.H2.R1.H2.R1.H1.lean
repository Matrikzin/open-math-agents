import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Holomorphy of an Abel-difference Dirichlet series on `Re(s) > sigma` under a power bound
`|M(N)| <= C * N^sigma`. Credit: @Matrikzin -/

namespace Mo365621H1

private lemma norm_cpow_sub_succ_le (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivWithinAt f (-s * (t : ℂ) ^ (-s - 1)) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) ht.1
    have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using htpos)
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hslit
    have h2 : HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := h1.comp_ofReal
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hnpos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hnpos ht.1 (by linarith)
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => -s * (t : ℂ) ^ (-s - 1))
    (s := Set.Icc (n : ℝ) ((n : ℝ) + 1)) (C := ‖s‖ * (n : ℝ) ^ (-s.re - 1))
    (x := (n : ℝ)) (y := (n : ℝ) + 1)
    hderiv hbound (convex_Icc _ _) (by simp) (by simp)
  have hdist : ‖((n : ℝ) + 1) - (n : ℝ)‖ = 1 := by simp
  rw [hdist, mul_one] at hmean
  rw [norm_sub_rev]
  simpa [f] using hmean

end Mo365621H1

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro M σ C hσ hC hM0 hMbound s₀ hs₀
  have hs₀' : σ < s₀.re := hs₀
  set r : ℝ := (s₀.re - σ) / 2
  have hr : 0 < r := by positivity
  set σ₁ : ℝ := (s₀.re + σ) / 2
  have hσ₁ : σ < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_pos : 0 < σ₁ := lt_trans hσ hσ₁
  let V : Set ℂ := Metric.ball s₀ r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := Metric.mem_ball_self hr
  let F : ℕ → ℂ → ℂ := fun n s =>
    (M n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 0 else C * (‖s₀‖ + r) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹
  have hu : Summable u := by
    have hbase : Summable (fun n : ℕ => C * (‖s₀‖ + r) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (C * (‖s₀‖ + r))
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
    · dsimp [u]; split_ifs <;> positivity
    · dsimp [u]; split_ifs
      · positivity
      · exact le_rfl
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) V := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : F 0 = fun _ => (0 : ℂ) := by
        ext s; simp [F, hM0]
      rw [hzero]
      exact differentiableOn_const 0
    · have h1 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
        differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
        differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact ((differentiable_const (M n : ℂ)).mul (h1.sub h2)).differentiableOn
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ V → ‖F n w‖ ≤ u n := by
    intro n w hw
    by_cases hn : n = 0
    · subst hn; simp [F, u, hM0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hw_dist : ‖w - s₀‖ < r := by simpa [V, Metric.mem_ball, dist_eq_norm] using hw
      have hw_re : σ₁ < w.re := by
        have hre_diff : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        have : s₀.re - w.re < r := by linarith [(abs_lt.mp (hre_diff.trans_lt hw_dist)).1]
        dsimp [σ₁, r] at *; linarith
      have hw_norm : ‖w‖ ≤ ‖s₀‖ + r := by
        calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ r + ‖s₀‖ := by linarith
          _ = ‖s₀‖ + r := by ring
      have hdiff_le : ‖((n : ℂ) ^ (-w)) - (((n + 1 : ℕ) : ℂ) ^ (-w))‖ ≤
          (‖s₀‖ + r) * (n : ℝ) ^ (-σ₁ - 1) := by
        calc ‖((n : ℂ) ^ (-w)) - (((n + 1 : ℕ) : ℂ) ^ (-w))‖
            ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) :=
              Mo365621H1.norm_cpow_sub_succ_le w (lt_trans hσ₁_pos hw_re) n hn1
          _ ≤ (‖s₀‖ + r) * (n : ℝ) ^ (-σ₁ - 1) := by
              apply mul_le_mul hw_norm _ (Real.rpow_nonneg hnpos.le _) (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
                (by linarith : -w.re - 1 ≤ -σ₁ - 1)
      simp only [u, if_neg hn]
      calc ‖F n w‖ = ‖(M n : ℂ)‖ * ‖((n : ℂ) ^ (-w)) - (((n + 1 : ℕ) : ℂ) ^ (-w))‖ := norm_mul _ _
        _ = |M n| * ‖((n : ℂ) ^ (-w)) - (((n + 1 : ℕ) : ℂ) ^ (-w))‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (C * (n : ℝ) ^ σ) * ((‖s₀‖ + r) * (n : ℝ) ^ (-σ₁ - 1)) :=
            mul_le_mul (hMbound n hn1) hdiff_le (norm_nonneg _) (by positivity)
        _ = C * (‖s₀‖ + r) * ((n : ℝ) ^ σ * (n : ℝ) ^ (-σ₁ - 1)) := by ring
        _ = C * (‖s₀‖ + r) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹ := by
            congr 1
            rw [← Real.rpow_add hnpos, show σ + (-σ₁ - 1) = -(1 + (σ₁ - σ)) by ring,
              Real.rpow_neg hnpos.le]
  have hdiffV : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, F n w) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hV_open hF_le
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt
