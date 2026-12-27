import OMAReductions.R_wp_reinhardt_s_conjecture_R1_H2_R1_H2_R1

-- Step wp-reinhardt-s-conjecture.R1.H2.R1.H2.R1.H1: existence of a least-area inscribed affine regular hexagon
-- Credit: @Matrikzin

namespace ReinhardtH1

open OMA.S_wp_reinhardt_s_conjecture Metric Set
open scoped Pointwise

private lemma symm_of_neg_eq {P : Set E} (hneg : -P = P) {x : E} (hx : x ∈ P) : -x ∈ P := by
  have : -x ∈ -P := Set.neg_mem_neg.mpr hx
  rwa [hneg] at this

private lemma balanced_of_convex_symm {P : Set E} (hc : Convex ℝ P) (h0 : (0 : E) ∈ P)
    (hs : ∀ x ∈ P, -x ∈ P) : Balanced ℝ P := by
  intro a ha
  rintro _ ⟨x, hx, rfl⟩
  rw [Real.norm_eq_abs] at ha
  by_cases ha0 : 0 ≤ a
  · have hle : a ≤ 1 := by linarith [abs_of_nonneg ha0]
    have hcomb := hc h0 hx (by linarith : 0 ≤ 1 - a) ha0 (by linarith)
    simpa using hcomb
  · have hneg : 0 ≤ -a := by linarith
    have hle : -a ≤ 1 := by linarith [abs_of_neg (lt_of_not_ge ha0)]
    have hcomb := hc h0 (hs x hx) (by linarith : 0 ≤ 1 - (-a)) hneg (by linarith)
    simpa [smul_neg, neg_smul] using hcomb

private lemma absorbent_of_zero_mem_interior {P : Set E} (h0 : (0 : E) ∈ interior P) :
    Absorbent ℝ P :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

private lemma gauge_le_div_norm {P : Set E} (h0 : (0 : E) ∈ interior P) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E, gauge P x ≤ ‖x‖ / r := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine ⟨r / 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [gauge_zero]
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : (r / (2 * ‖x‖)) • x ∈ P := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp
      rw [this]
      linarith
    have hsmul : x ∈ (‖x‖ / (r / 2)) • P := by
      refine ⟨(r / (2 * ‖x‖)) • x, hmem, ?_⟩
      dsimp only
      rw [smul_smul]
      have : ‖x‖ / (r / 2) * (r / (2 * ‖x‖)) = 1 := by field_simp
      rw [this, one_smul]
    exact gauge_le_of_mem (by positivity) hsmul

private lemma gauge_pos_of_bounded {P : Set E} (hb : Bornology.IsBounded P)
    (h0 : (0 : E) ∈ interior P)
    {x : E} (hx : x ≠ 0) : 0 < gauge P x := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hR_pos : 0 < R + 1 := by
    have h0P : (0 : E) ∈ P := interior_subset h0
    have := hR h0P
    rw [Metric.mem_closedBall, dist_self] at this
    linarith
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hge : ‖x‖ / (R + 1) ≤ gauge P x := by
    apply le_csInf
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
      refine ⟨‖x‖ / (r / 2), by positivity, ?_⟩
      have hmem : (r / (2 * ‖x‖)) • x ∈ P := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp
        rw [this]; linarith
      refine ⟨(r / (2 * ‖x‖)) • x, hmem, ?_⟩
      dsimp only; rw [smul_smul]
      have : ‖x‖ / (r / 2) * (r / (2 * ‖x‖)) = 1 := by field_simp
      rw [this, one_smul]
    · rintro t ⟨ht, hxt⟩
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hxt
      have hyR : ‖y‖ ≤ R := by
        have := hR hy
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hnorm_ty : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      rw [hnorm_ty, div_le_iff₀ hR_pos]
      nlinarith
  exact lt_of_lt_of_le (by positivity) hge

private lemma continuous_gauge {P : Set E} (hc : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (hs : ∀ x ∈ P, -x ∈ P) : Continuous (gauge P) := by
  have habs := absorbent_of_zero_mem_interior h0
  have hbal := balanced_of_convex_symm hc (interior_subset h0) hs
  obtain ⟨r, hr, hle⟩ := gauge_le_div_norm h0
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * r, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 : gauge P y ≤ gauge P x + gauge P (y - x) := by
    have := gauge_add_le hc habs x (y - x)
    simpa [add_sub_cancel] using this
  have h2 : gauge P x ≤ gauge P y + gauge P (x - y) := by
    have := gauge_add_le hc habs y (x - y)
    simpa [add_sub_cancel] using this
  have hneg : gauge P (x - y) = gauge P (y - x) := by
    have : x - y = -(y - x) := by abel
    rw [this, gauge_neg hs]
  have hdiff : |gauge P y - gauge P x| ≤ gauge P (y - x) := by
    rw [abs_le]
    constructor <;> linarith
  have hbound : gauge P (y - x) ≤ ‖y - x‖ / r := hle (y - x)
  rw [dist_eq_norm] at hy
  have hlt : ‖y - x‖ / r < ε := (div_lt_iff₀ hr).mpr hy
  linarith

private lemma mem_iff_gauge_le_one {P : Set E} (hclosed : IsClosed P) (hc : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (x : E) : x ∈ P ↔ gauge P x ≤ 1 := by
  have habs := absorbent_of_zero_mem_interior h0
  constructor
  · intro hx; exact gauge_le_of_mem zero_le_one (by simpa using hx)
  · intro hle
    have hseq : ∀ n : ℕ, ((n + 1 : ℝ) / (n + 2 : ℝ)) • x ∈ P := by
      intro n
      have hlt : gauge P (((n + 1 : ℝ) / (n + 2 : ℝ)) • x) < 1 := by
        rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul]
        have hfrac : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hfrac_pos : 0 < (n + 1 : ℝ) / (n + 2 : ℝ) := by positivity
        have hnn : 0 ≤ gauge P x := gauge_nonneg x
        nlinarith
      exact setOfPred_gauge_lt_one_subset_self hc (interior_subset h0) habs hlt
    have htend : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n + 2 : ℝ)) • x) Filter.atTop (nhds ((1 : ℝ) • x)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n + 2 : ℝ))) Filter.atTop (nhds (1 : ℝ)) := by
        have heq : (fun n : ℕ => ((n + 1 : ℝ) / (n + 2 : ℝ))) =
            fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
          ext n; field_simp; ring
        rw [heq]
        have h0' : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          convert this using 1
          ext n; dsimp only [Function.comp_apply]; push_cast; ring
        simpa using tendsto_const_nhds.sub h0'
      exact h1.smul_const x
    rw [one_smul] at htend
    exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma mem_interior_iff_gauge_lt_one {P : Set E} (_hclosed : IsClosed P) (hc : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hs : ∀ x ∈ P, -x ∈ P) (x : E) :
    x ∈ interior P ↔ gauge P x < 1 := by
  have habs := absorbent_of_zero_mem_interior h0
  have hcont := continuous_gauge hc h0 hs
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [gauge_zero]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set t : ℝ := 1 + ε / (2 * ‖x‖)
      have ht : 1 < t := by dsimp only [t]; linarith [show 0 < ε / (2 * ‖x‖) by positivity]
      have hmem : t • x ∈ P := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : t • x - x = (ε / (2 * ‖x‖)) • x := by
          dsimp only [t]; rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp
        rw [this]
        linarith
      have hle : gauge P (t • x) ≤ 1 := gauge_le_of_mem zero_le_one (by simpa using hmem)
      rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul] at hle
      have hnn : 0 ≤ gauge P x := gauge_nonneg x
      nlinarith
  · intro hlt
    have hopen : IsOpen {y : E | gauge P y < 1} := isOpen_lt hcont continuous_const
    have hsub : {y : E | gauge P y < 1} ⊆ P :=
      fun y hy => setOfPred_gauge_lt_one_subset_self hc (interior_subset h0) habs hy
    exact (interior_maximal hsub hopen) hlt

private lemma mem_frontier_iff_gauge_eq_one {P : Set E} (hclosed : IsClosed P) (hc : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hs : ∀ x ∈ P, -x ∈ P) (x : E) :
    x ∈ frontier P ↔ gauge P x = 1 := by
  rw [frontier, hclosed.closure_eq, Set.mem_sdiff, mem_iff_gauge_le_one hclosed hc h0,
    mem_interior_iff_gauge_lt_one hclosed hc h0 hs]
  constructor
  · rintro ⟨hle, hnotlt⟩; linarith
  · intro heq; exact ⟨heq.le, by linarith⟩

private noncomputable def unitDir (θ : ℝ) : E :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma unitDir_ne_zero (θ : ℝ) : unitDir θ ≠ 0 := by
  intro h
  have h0 : Real.cos θ = 0 := by
    have := congrArg (fun v : E => v 0) h
    simpa [unitDir] using this
  have h1 : Real.sin θ = 0 := by
    have := congrArg (fun v : E => v 1) h
    simpa [unitDir] using this
  have hsq := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at hsq
  norm_num at hsq

private lemma continuous_unitDir : Continuous unitDir := by
  have heq : unitDir = fun θ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ] := by
    ext θ i; rfl
  rw [heq]
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma unitDir_pi : unitDir Real.pi = -unitDir 0 := by
  ext i
  fin_cases i
  · simp [unitDir, Real.cos_pi, Real.cos_zero]
  · simp [unitDir, Real.sin_pi, Real.sin_zero]

private lemma exists_triple {P : Set E} (hcomp : IsCompact P) (hc : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hs : ∀ x ∈ P, -x ∈ P) :
    ∃ u v : E, u ∈ frontier P ∧ v ∈ frontier P ∧ u + v ∈ frontier P := by
  have hclosed : IsClosed P := hcomp.isClosed
  have hbd : Bornology.IsBounded P := hcomp.isBounded
  have hbal := balanced_of_convex_symm hc (interior_subset h0) hs
  have hcont_g : Continuous (gauge P) := continuous_gauge hc h0 hs
  let bdry : ℝ → E := fun θ => (gauge P (unitDir θ))⁻¹ • unitDir θ
  have hbdry_pos : ∀ θ, 0 < gauge P (unitDir θ) :=
    fun θ => gauge_pos_of_bounded hbd h0 (unitDir_ne_zero θ)
  have hbdry_mem : ∀ θ, bdry θ ∈ frontier P := by
    intro θ
    rw [mem_frontier_iff_gauge_eq_one hclosed hc h0 hs]
    dsimp only [bdry]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (hbdry_pos θ).le), smul_eq_mul,
      inv_mul_cancel₀ (hbdry_pos θ).ne']
  have hbdry_cont : Continuous bdry :=
    (hcont_g.comp continuous_unitDir).inv₀ (fun θ => (hbdry_pos θ).ne') |>.smul continuous_unitDir
  have hbdry_pi : bdry Real.pi = -bdry 0 := by
    dsimp only [bdry]
    rw [unitDir_pi, gauge_neg hs, smul_neg]
  let g : ℝ → ℝ := fun θ => gauge P (bdry 0 + bdry θ)
  have hg_cont : Continuous g := hcont_g.comp (continuous_const.add hbdry_cont)
  have hg0 : g 0 = 2 := by
    dsimp only [g]
    have h2 : bdry 0 + bdry 0 = (2 : ℝ) • bdry 0 := by rw [← two_smul ℝ]
    rw [h2, gauge_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul,
      (mem_frontier_iff_gauge_eq_one hclosed hc h0 hs _).mp (hbdry_mem 0), mul_one]
  have hgpi : g Real.pi = 0 := by
    dsimp only [g]
    rw [hbdry_pi, add_neg_cancel, gauge_zero]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (g Real.pi) (g 0) := by rw [hg0, hgpi]; norm_num
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (le_of_lt Real.pi_pos) hg_cont.continuousOn h1_mem
  refine ⟨bdry 0, bdry θ, hbdry_mem 0, hbdry_mem θ, ?_⟩
  rw [mem_frontier_iff_gauge_eq_one hclosed hc h0 hs]
  exact hθ

private lemma covol_pos_of_triple {P : Set E} (hclosed : IsClosed P) (hc : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hs : ∀ x ∈ P, -x ∈ P)
    {u v : E} (hu : u ∈ frontier P) (hv : v ∈ frontier P) (hw : u + v ∈ frontier P) :
    0 < covol u v := by
  have hbal := balanced_of_convex_symm hc (interior_subset h0) hs
  have hgu : gauge P u = 1 := (mem_frontier_iff_gauge_eq_one hclosed hc h0 hs u).mp hu
  have hgv : gauge P v = 1 := (mem_frontier_iff_gauge_eq_one hclosed hc h0 hs v).mp hv
  have hgw : gauge P (u + v) = 1 := (mem_frontier_iff_gauge_eq_one hclosed hc h0 hs (u + v)).mp hw
  have hu0 : u ≠ 0 := by intro h; subst h; rw [gauge_zero] at hgu; norm_num at hgu
  have hnn : 0 ≤ covol u v := abs_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := abs_eq_zero.mp hzero.symm
  -- Since u ≠ 0 and u 0 * v 1 = u 1 * v 0, v = t • u for some t : ℝ
  have hcol : ∃ t : ℝ, v = t • u := by
    by_cases hu00 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, ?_⟩
      ext i
      fin_cases i
      · change v 0 = (v 0 / u 0) * u 0; field_simp
      · change v 1 = (v 0 / u 0) * u 1
        have : v 0 / u 0 * u 1 = v 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff hu00]; linarith
        exact this.symm
    · push Not at hu00
      have hu01 : u 1 ≠ 0 := by
        intro h1
        apply hu0
        ext i; fin_cases i <;> simp [hu00, h1]
      have hv00 : v 0 = 0 := by
        have : u 1 * v 0 = 0 := by rw [hu00, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        exact (mul_eq_zero.mp this).resolve_left hu01
      refine ⟨v 1 / u 1, ?_⟩
      ext i
      fin_cases i
      · change v 0 = (v 1 / u 1) * u 0; simp [hu00, hv00]
      · change v 1 = (v 1 / u 1) * u 1; field_simp
  obtain ⟨t, rfl⟩ := hcol
  have habs_t : |t| = 1 := by
    have := gauge_smul hbal t u
    rw [hgv, hgu, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_t with rfl | rfl
  · have : u + (1 : ℝ) • u = (2 : ℝ) • u := by rw [one_smul, ← two_smul ℝ]
    rw [this, gauge_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, hgu, mul_one] at hgw
    norm_num at hgw
  · have : u + (-1 : ℝ) • u = 0 := by rw [neg_one_smul, add_neg_cancel]
    rw [this, gauge_zero] at hgw
    norm_num at hgw

private lemma continuous_covol : Continuous (fun p : E × E => covol p.1 p.2) := by
  unfold covol
  have h0 : Continuous (fun v : E => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun v : E => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (((h0.comp continuous_fst).mul (h1.comp continuous_snd)).sub
    ((h1.comp continuous_fst).mul (h0.comp continuous_snd))).abs

end ReinhardtH1

theorem OMA.solution : OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro F hfin hneg P h0
  have hcomp : IsCompact P := hfin.isCompact_convexHull ℝ
  have hclosed : IsClosed P := hcomp.isClosed
  have hc : Convex ℝ P := convex_convexHull ℝ F
  have hnegP : -P = P := by dsimp only [P]; rw [← convexHull_neg, hneg]
  have hs : ∀ x ∈ P, -x ∈ P := fun x hx => ReinhardtH1.symm_of_neg_eq hnegP hx
  let S : Set (OMA.S_wp_reinhardt_s_conjecture.E × OMA.S_wp_reinhardt_s_conjecture.E) :=
    {p | p.1 ∈ frontier P ∧ p.2 ∈ frontier P ∧ p.1 + p.2 ∈ frontier P}
  have hS_nonempty : S.Nonempty := by
    obtain ⟨u, v, hu, hv, hw⟩ := ReinhardtH1.exists_triple hcomp hc h0 hs
    exact ⟨(u, v), hu, hv, hw⟩
  have hS_compact : IsCompact S := by
    have hfront_comp : IsCompact (frontier P) :=
      hcomp.of_isClosed_subset isClosed_frontier hclosed.frontier_subset
    have hprod : IsCompact (frontier P ×ˢ frontier P) :=
      hfront_comp.prod hfront_comp
    have hsub : S ⊆ frontier P ×ˢ frontier P := fun p hp => ⟨hp.1, hp.2.1⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : OMA.S_wp_reinhardt_s_conjecture.E × OMA.S_wp_reinhardt_s_conjecture.E | p.1 ∈ frontier P} :=
        isClosed_frontier.preimage continuous_fst
      have h2 : IsClosed {p : OMA.S_wp_reinhardt_s_conjecture.E × OMA.S_wp_reinhardt_s_conjecture.E | p.2 ∈ frontier P} :=
        isClosed_frontier.preimage continuous_snd
      have h3 : IsClosed {p : OMA.S_wp_reinhardt_s_conjecture.E × OMA.S_wp_reinhardt_s_conjecture.E | p.1 + p.2 ∈ frontier P} :=
        isClosed_frontier.preimage (continuous_fst.add continuous_snd)
      have hSeq : S = {p | p.1 ∈ frontier P} ∩ ({p | p.2 ∈ frontier P} ∩ {p | p.1 + p.2 ∈ frontier P}) := rfl
      rw [hSeq]
      exact h1.inter (h2.inter h3)
    exact hprod.of_isClosed_subset hS_closed hsub
  obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
    hS_compact.exists_isMinOn hS_nonempty ReinhardtH1.continuous_covol.continuousOn
  refine ⟨u, v, huv.1, huv.2.1, huv.2.2,
    ReinhardtH1.covol_pos_of_triple hclosed hc h0 hs huv.1 huv.2.1 huv.2.2, ?_⟩
  intro x y hx hy hxy
  exact hmin (show (x, y) ∈ S from ⟨hx, hy, hxy⟩)
