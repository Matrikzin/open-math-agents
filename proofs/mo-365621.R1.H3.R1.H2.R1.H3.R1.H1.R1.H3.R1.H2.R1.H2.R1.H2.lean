import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Unconditional Abel summation identity on `Re(s) > 1` equating the Mertens difference series
to the Moebius L-series. Credit: @Matrikzin -/

namespace Mo365621H2

open Filter Topology

private noncomputable def M (n : ℕ) : ℂ :=
  ((∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) : ℝ) : ℂ)

private lemma M_zero : M 0 = 0 := by
  simp [M]

private lemma M_succ_sub (n : ℕ) :
    M (n + 1) - M n = (ArithmeticFunction.moebius (n + 1) : ℂ) := by
  unfold M
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  push_cast
  ring

private lemma norm_moebius_le_one (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  by_cases hk : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hk]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]; simp

private lemma norm_M_le (n : ℕ) : ‖M n‖ ≤ (n : ℝ) := by
  unfold M
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => norm_moebius_le_one k)
    _ = (n : ℝ) := by simp

private lemma partial_sum_abel (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))) =
    (∑ n ∈ Finset.range (N + 1),
      LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n) -
      M N * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero =>
    simp [M_zero, LSeries.term]
  | succ N ih =>
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hterm : LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s (N + 1) =
        (ArithmeticFunction.moebius (N + 1) : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N), Complex.cpow_neg, div_eq_mul_inv]
    rw [hterm, ← M_succ_sub N]
    ring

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

private lemma summable_abel_lhs (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) := by
  have hsum : Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) ^ s.re)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left ‖s‖
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ‖M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))‖
      = ‖M n‖ * ‖((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))‖ := norm_mul _ _
    _ ≤ (n : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
        mul_le_mul (norm_M_le n) (norm_cpow_sub_succ_le s (by linarith) n hn) (norm_nonneg _)
          (Nat.cast_nonneg n)
    _ = ‖s‖ * ((n : ℝ) * (n : ℝ) ^ (-s.re - 1)) := by ring
    _ = ‖s‖ * ((n : ℝ) ^ s.re)⁻¹ := by
        congr 1
        rw [← Real.rpow_one_add' hnpos.le (by linarith : (1 : ℝ) + (-s.re - 1) ≠ 0)]
        rw [show (1 : ℝ) + (-s.re - 1) = -s.re by ring, Real.rpow_neg hnpos.le]

private lemma summable_moebius_lseries (s : ℂ) (hs : 1 < s.re) :
    Summable (LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    have := norm_moebius_le_one n
    simpa [Complex.norm_intCast, Real.norm_eq_abs] using this
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by simp)

private lemma tendsto_tail_zero (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => M N * (((N + 1 : ℕ) : ℂ) ^ (-s))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have ht2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact ht1.comp ht2
  refine squeeze_zero_norm (fun N => ?_) h0
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
  calc ‖M N‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
      ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
        exact (norm_M_le N).trans (by exact_mod_cast Nat.le_succ N)
    _ = ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by
        rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + -s.re ≠ 0)]
        congr 1; ring

end Mo365621H2

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro s hs
  have hL : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        Mo365621H2.M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))
      Filter.atTop
      (nhds (∑' n : ℕ, Mo365621H2.M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))) :=
    (Mo365621H2.summable_abel_lhs s hs).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  have hR1 : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n)
      Filter.atTop
      (nhds (LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) s)) :=
    (Mo365621H2.summable_moebius_lseries s hs).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  have hR : Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n) -
        Mo365621H2.M N * (((N + 1 : ℕ) : ℂ) ^ (-s)))
      Filter.atTop
      (nhds (LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) s - 0)) :=
    hR1.sub (Mo365621H2.tendsto_tail_zero s hs)
  rw [sub_zero] at hR
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
      Mo365621H2.M n * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) =
      (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n) -
        Mo365621H2.M N * (((N + 1 : ℕ) : ℂ) ^ (-s))) :=
    funext (Mo365621H2.partial_sum_abel s)
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR
