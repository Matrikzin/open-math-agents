import OMAReductions.R_mo_503833_R3

-- Step mo-503833.R3.H1: Frobenius descent of the Cayley polynomial at a prime Wagstaff quotient
-- Credit: @Matrikzin

namespace Mo503833R3H1

open Polynomial Finset

private lemma W_ge_11 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : 11 ≤ (2 ^ p + 1) / 3 := by
  have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have h5 : 5 ≤ p := by omega
  have hpow : 32 ≤ 2 ^ p := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h5
  omega

private lemma W_odd {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : Odd ((2 ^ p + 1) / 3) := by
  have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have h5 : 5 ≤ p := by omega
  have hpow : 4 ∣ 2 ^ p := by
    have : 2 ^ 2 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd_p
  have h4mod : ∀ j : ℕ, 4 ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have hdiv3 : 3 ∣ 2 ^ p + 1 := by
    have : (2 ^ p + 1) % 3 = 0 := by
      rw [hk, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, pow_one]
      rw [Nat.add_mod, Nat.mul_mod, h4mod]
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨m, hm⟩ := hpow
  obtain ⟨W, hW⟩ := hdiv3
  have hWeq : (2 ^ p + 1) / 3 = W := by rw [hW]; omega
  rw [hWeq]
  rw [Nat.odd_iff]
  omega

private noncomputable def Gpoly (W : ℕ) : (ZMod 3)[X] :=
  ∑ m ∈ Finset.range ((W + 1) / 2),
    C (((-1 : ZMod 3) ^ m) * ((Nat.choose W (2 * m + 1) : ℕ) : ZMod 3)) * X ^ (W - (2 * m + 1))

private lemma cayley_ident {K : Type*} [Field K] [CharP K 3]
    (f : ZMod 3 →+* K) (i : K) (hi : i ^ 2 = -1) (W : ℕ) (hWodd : Odd W) :
    C (2 * i) * (Gpoly W).map f = (X + C i) ^ W - (X - C i) ^ W := by
  rw [add_pow, sub_eq_add_neg X (C i), add_pow, ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ k ∈ Finset.range (W + 1),
        (X ^ k * C i ^ (W - k) * (W.choose k : K[X]) - X ^ k * (-C i) ^ (W - k) * (W.choose k : K[X])) =
      ∑ k ∈ Finset.range (W + 1),
        (X ^ (W - k) * (C i ^ k - (-C i) ^ k) * (W.choose k : K[X])) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkW : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : W + 1 - 1 - k = W - k := by omega
    have h2 : W - (W - k) = k := Nat.sub_sub_self hkW
    rw [h1, h2, Nat.choose_symm hkW]
    ring
  rw [hsum_eq]
  -- Split into even and odd k; even k terms vanish
  have h2m : ∀ k ∈ Finset.range (W + 1),
      (X ^ (W - k) * (C i ^ k - (-C i) ^ k) * (W.choose k : K[X]) : K[X]) =
      if Odd k then C (2 * i) * (C (((-1 : K) ^ (k / 2)) * (W.choose k : K)) * X ^ (W - k)) else 0 := by
    intro k _
    by_cases hk : Odd k
    · rw [if_pos hk]
      obtain ⟨m, rfl⟩ := hk
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hci : (C i : K[X]) ^ (2 * m + 1) = C ((-1 : K) ^ m * i) := by
        rw [← map_pow, pow_succ, pow_mul, hi, mul_comm]
      have hnci : (-C i : K[X]) ^ (2 * m + 1) = -C ((-1 : K) ^ m * i) := by
        rw [Odd.neg_pow ⟨m, rfl⟩, hci]
      rw [hci, hnci, sub_neg_eq_add, ← two_mul]
      have hnat : ((W.choose (2 * m + 1) : ℕ) : K[X]) = C (W.choose (2 * m + 1) : K) := by
        rw [map_natCast]
      rw [hnat]
      have hconst : (2 : K) * ((-1 : K) ^ m * i) * (W.choose (2 * m + 1) : K) =
          (2 * i) * ((-1 : K) ^ m * (W.choose (2 * m + 1) : K)) := by ring
      calc X ^ (W - (2 * m + 1)) * (2 * C ((-1 : K) ^ m * i)) * C (W.choose (2 * m + 1) : K)
        _ = C (2 * ((-1 : K) ^ m * i) * (W.choose (2 * m + 1) : K)) * X ^ (W - (2 * m + 1)) := by
          simp only [map_mul, map_ofNat]; ring
        _ = C ((2 * i) * ((-1 : K) ^ m * (W.choose (2 * m + 1) : K))) * X ^ (W - (2 * m + 1)) := by
          rw [hconst]
        _ = C (2 * i) * (C ((-1 : K) ^ m * (W.choose (2 * m + 1) : K)) * X ^ (W - (2 * m + 1))) := by
          rw [map_mul, mul_assoc]
    · rw [if_neg hk]
      have heven : Even k := Nat.not_odd_iff_even.mp hk
      rw [Even.neg_pow heven, sub_self, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h2m]
  rw [← Finset.sum_filter]
  -- Bijection between (range (W + 1)).filter Odd and range ((W + 1) / 2) via m ↦ 2 * m + 1
  have hbij : ∑ k ∈ (Finset.range (W + 1)).filter Odd,
        C (2 * i) * (C ((-1 : K) ^ (k / 2) * (W.choose k : K)) * X ^ (W - k)) =
      ∑ m ∈ Finset.range ((W + 1) / 2),
        C (2 * i) * (C ((-1 : K) ^ m * (W.choose (2 * m + 1) : K)) * X ^ (W - (2 * m + 1))) := by
    refine Finset.sum_nbij (fun k => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨r, rfl⟩ := hWodd
      obtain ⟨m, rfl⟩ := hk.2
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      obtain ⟨ma, rfl⟩ := ha.2
      obtain ⟨mb, rfl⟩ := hb.2
      dsimp only at hab
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨2 * m + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      obtain ⟨r, rfl⟩ := hWodd
      exact ⟨by omega, ⟨m, rfl⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨m, rfl⟩ := hk.2
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
  rw [hbij, ← Finset.mul_sum]
  congr 1
  unfold Gpoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

private lemma Gpoly_natDegree {W : ℕ} (hW : W.Prime) (hW3 : 3 < W) :
    (Gpoly W).natDegree = W - 1 := by
  have hWodd : Odd W := hW.odd_of_ne_two (by omega)
  have hpos : 0 < (W + 1) / 2 := by omega
  have hsplit : Finset.range ((W + 1) / 2) =
      insert 0 ((Finset.range ((W + 1) / 2)).erase 0) := by
    symm
    exact Finset.insert_erase (Finset.mem_range.mpr hpos)
  unfold Gpoly
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hlead_ne : ((W : ℕ) : ZMod 3) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ W := (ZMod.natCast_eq_zero_iff W 3).mp h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hW).mp hdvd
    omega
  have hterm0 : C (((-1 : ZMod 3) ^ 0) * ((W.choose (2 * 0 + 1) : ℕ) : ZMod 3)) *
      X ^ (W - (2 * 0 + 1)) = C (W : ZMod 3) * X ^ (W - 1) := by
    simp [Nat.choose_one_right]
  rw [hterm0]
  have hdeg0 : (C (W : ZMod 3) * X ^ (W - 1)).natDegree = W - 1 := by
    rw [natDegree_C_mul_X_pow (W - 1) (W : ZMod 3) hlead_ne]
  have hrest_lt : (∑ m ∈ (Finset.range ((W + 1) / 2)).erase 0,
      C (((-1 : ZMod 3) ^ m) * ((W.choose (2 * m + 1) : ℕ) : ZMod 3)) *
        X ^ (W - (2 * m + 1))).natDegree < W - 1 := by
    have hle2 : (∑ m ∈ (Finset.range ((W + 1) / 2)).erase 0,
        C (((-1 : ZMod 3) ^ m) * ((W.choose (2 * m + 1) : ℕ) : ZMod 3)) *
          X ^ (W - (2 * m + 1))).natDegree ≤ W - 2 := by
      refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hm
      have hle : (C (((-1 : ZMod 3) ^ m) * ((W.choose (2 * m + 1) : ℕ) : ZMod 3)) *
          X ^ (W - (2 * m + 1))).natDegree ≤ W - (2 * m + 1) :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
      omega
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg0]; exact hrest_lt), hdeg0]

private lemma eval_pow_three {K : Type*} [Field K] [CharP K 3]
    (f : ZMod 3 →+* K) (A : (ZMod 3)[X]) (x : K) :
    (A.map f).eval (x ^ 3) = ((A.map f).eval x) ^ 3 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, hp, hq, add_pow_char]
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial]
    have ha3 : (f a) ^ 3 = f a := by
      rw [← map_pow]
      congr 1
      exact ZMod.pow_card a
    rw [mul_pow, ha3, ← pow_mul, mul_comm 3 n, pow_mul]

private lemma eval_frob_iter {K : Type*} [Field K] [CharP K 3]
    (f : ZMod 3 →+* K) (A : (ZMod 3)[X]) (x : K) (hx : (A.map f).eval x = 0) :
    ∀ k : ℕ, (A.map f).eval (x ^ (3 ^ k)) = 0 := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, pow_mul, eval_pow_three, ih, zero_pow (by decide)]

private lemma cayley_frob_step {K : Type*} [Field K] [CharP K 3]
    (i : K) (hi : i ^ 2 = -1) (x : K) (hxi : x ≠ i) (hxni : x ≠ -i) :
    x ^ 3 ≠ i ∧ x ^ 3 ≠ -i ∧
    (x ^ 3 + i) / (x ^ 3 - i) = ((x + i) / (x - i)) ^ (-3 : ℤ) := by
  have hi3 : i ^ 3 = -i := by rw [pow_succ, hi]; ring
  have h1 : x ^ 3 + i = (x - i) ^ 3 := by
    rw [sub_eq_add_neg, add_pow_char, Odd.neg_pow (by decide : Odd 3), hi3, neg_neg]
  have h2 : x ^ 3 - i = (x + i) ^ 3 := by
    rw [add_pow_char, hi3, sub_eq_add_neg]
  have hsub_ne : x - i ≠ 0 := sub_ne_zero.mpr hxi
  have hadd_ne : x + i ≠ 0 := by
    intro h0
    apply hxni
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have : x ^ 3 - i = 0 := sub_eq_zero.mpr h0
    rw [h2] at this
    exact hadd_ne (eq_zero_of_pow_eq_zero this)
  · intro h0
    have : x ^ 3 + i = 0 := by rw [h0, neg_add_cancel]
    rw [h1] at this
    exact hsub_ne (eq_zero_of_pow_eq_zero this)
  · rw [h1, h2, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, div_pow, inv_div]

private lemma cayley_frob_iter {K : Type*} [Field K] [CharP K 3]
    (i : K) (hi : i ^ 2 = -1) (x : K) (hxi : x ≠ i) (hxni : x ≠ -i) :
    ∀ k : ℕ, x ^ (3 ^ k) ≠ i ∧ x ^ (3 ^ k) ≠ -i ∧
      (x ^ (3 ^ k) + i) / (x ^ (3 ^ k) - i) = ((x + i) / (x - i)) ^ ((-3 : ℤ) ^ k) := by
  intro k
  induction k with
  | zero => simp [hxi, hxni]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨s1, s2, s3⟩ := cayley_frob_step i hi (x ^ (3 ^ k)) h1 h2
    rw [pow_succ, pow_mul]
    refine ⟨s1, s2, ?_⟩
    rw [s3, h3, ← zpow_mul, pow_succ]

private lemma zpow_eq_of_pow_eq_one {K : Type*} [Field K] {ζ : K} {W : ℕ}
    (hζW : ζ ^ W = 1) (hζ0 : ζ ≠ 0) (a b : ℤ) (hmod : (a : ZMod W) = (b : ZMod W)) :
    ζ ^ a = ζ ^ b := by
  have hdvd : (W : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  obtain ⟨c, hc⟩ := hdvd
  have hab : a = b + (W : ℤ) * c := by linarith
  rw [hab, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζW, one_zpow, mul_one]

private lemma irreducible_Gpoly {K : Type*} [Field K] [CharP K 3] [IsAlgClosed K]
    (f : ZMod 3 →+* K) (i : K) (hi : i ^ 2 = -1)
    {W : ℕ} (hW : W.Prime) (hW11 : 11 ≤ W) (hWodd : Odd W)
    (hord : orderOf (-3 : ZMod W) = W - 1) :
    Irreducible (Gpoly W) := by
  classical
  set G : (ZMod 3)[X] := Gpoly W
  have hrel : Polynomial.C (2 * i) * G.map f = (Polynomial.X + Polynomial.C i) ^ W -
      (Polynomial.X - Polynomial.C i) ^ W :=
    cayley_ident f i hi W hWodd
  have hdegG : G.natDegree = W - 1 := Gpoly_natDegree hW (by omega)
  have hGne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegG; omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro A B hAB
    have hAne : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hGne)
    have hBne : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hGne)
    have hdeg_add : A.natDegree + B.natDegree = W - 1 := by
      rw [← Polynomial.natDegree_mul hAne hBne, ← hAB, hdegG]
    by_cases hA0 : A.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hAne, hA0]; rfl)
    · right
      have hAmap_ne : A.map f ≠ 0 := by
        intro h0
        exact hAne ((Polynomial.map_eq_zero_iff f.injective).mp h0)
      have hAmap_deg : (A.map f).natDegree = A.natDegree :=
        Polynomial.natDegree_map_eq_of_injective f.injective A
      have hAdeg_ne0 : (A.map f).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hAmap_ne, hAmap_deg]
        exact_mod_cast hA0
      obtain ⟨x, hxA⟩ := IsAlgClosed.exists_root (A.map f) hAdeg_ne0
      have hxG : (G.map f).eval x = 0 := by
        rw [hAB, Polynomial.map_mul, Polynomial.eval_mul, hxA, zero_mul]
      have hxpow : (x + i) ^ W = (x - i) ^ W := by
        have hev := congrArg (Polynomial.eval x) hrel
        simp only [Polynomial.eval_mul, Polynomial.eval_C, hxG, mul_zero,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X] at hev
        exact sub_eq_zero.mp hev.symm
      have hi_ne : i ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hi; exact one_ne_zero (neg_eq_zero.mp hi.symm)
      have h2_ne : (2 : K) ≠ 0 := by
        intro h0
        exact (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp h0)
      have hxi : x ≠ i := by
        intro h0
        rw [h0, sub_self, zero_pow (by omega : W ≠ 0)] at hxpow
        have : i + i = 0 := eq_zero_of_pow_eq_zero hxpow
        have : (2 : K) * i = 0 := by linear_combination this
        exact mul_ne_zero h2_ne hi_ne this
      have hxni : x ≠ -i := by
        intro h0
        rw [h0, neg_add_cancel, zero_pow (by omega : W ≠ 0)] at hxpow
        have : -i - i = 0 := eq_zero_of_pow_eq_zero hxpow.symm
        have : (2 : K) * i = 0 := by linear_combination -this
        exact mul_ne_zero h2_ne hi_ne this
      set ζ : K := (x + i) / (x - i)
      have hsub_ne : x - i ≠ 0 := sub_ne_zero.mpr hxi
      have hadd_ne : x + i ≠ 0 := by
        intro h0; apply hxni; exact eq_neg_of_add_eq_zero_left h0
      have hζ0 : ζ ≠ 0 := div_ne_zero hadd_ne hsub_ne
      have hζW : ζ ^ W = 1 := by
        rw [div_pow, hxpow, div_self (pow_ne_zero W hsub_ne)]
      have hζ1 : ζ ≠ 1 := by
        intro h1
        have : x + i = x - i := (div_eq_one_iff_eq hsub_ne).mp h1
        have : (2 : K) * i = 0 := by linear_combination this
        exact mul_ne_zero h2_ne hi_ne this
      have hordζ : orderOf ζ = W := by
        have hdvd : orderOf ζ ∣ W := orderOf_dvd_of_pow_eq_one hζW
        rcases hW.eq_one_or_self_of_dvd _ hdvd with h1 | hself
        · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
        · exact hself
      let orb : Finset K := (Finset.range (W - 1)).image (fun k => x ^ (3 ^ k))
      have hinj : Set.InjOn (fun k : ℕ => x ^ (3 ^ k)) (Finset.range (W - 1) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have hfa := (cayley_frob_iter i hi x hxi hxni a).2.2
        have hfb := (cayley_frob_iter i hi x hxi hxni b).2.2
        have hζeq : ζ ^ ((-3 : ℤ) ^ a) = ζ ^ ((-3 : ℤ) ^ b) := by
          rw [← hfa, ← hfb, hab]
        have hpow_zmod : ((-3 : ZMod W) ^ a) = ((-3 : ZMod W) ^ b) := by
          set e : ℤ := (-3 : ℤ) ^ a - (-3 : ℤ) ^ b
          have hsub : ζ ^ e = 1 := by
            show ζ ^ ((-3 : ℤ) ^ a - (-3 : ℤ) ^ b) = 1
            rw [zpow_sub₀ hζ0, hζeq, div_self (zpow_ne_zero _ hζ0)]
          have hnat : ζ ^ e.natAbs = 1 := by
            rcases Int.natAbs_eq e with hpos | hneg
            · have : ζ ^ (e.natAbs : ℤ) = 1 := by rw [← hpos]; exact hsub
              rwa [zpow_natCast] at this
            · have : (ζ ^ e.natAbs)⁻¹ = 1 := by
                rw [← zpow_natCast, ← zpow_neg, ← hneg]
                exact hsub
              exact inv_eq_one.mp this
          have hdvd_nat : W ∣ e.natAbs := by
            rw [← hordζ]
            exact orderOf_dvd_of_pow_eq_one hnat
          have hdvdW : (W : ℤ) ∣ e := Int.natCast_dvd.mpr hdvd_nat
          have h0 : (e : ZMod W) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd e W).mpr hdvdW
          dsimp only [e] at h0
          push_cast at h0
          exact sub_eq_zero.mp h0
        have hunit : IsUnit (-3 : ZMod W) := by
          have : Fact W.Prime := ⟨hW⟩
          rw [isUnit_iff_ne_zero]
          intro h0
          have : (3 : ZMod W) = 0 := neg_eq_zero.mp h0
          have hd : W ∣ 3 := (ZMod.natCast_eq_zero_iff 3 W).mp this
          have := Nat.le_of_dvd (by decide) hd
          omega
        have hlt_absurd : ∀ u v : ℕ, u < v → v < W - 1 →
            (-3 : ZMod W) ^ u = (-3 : ZMod W) ^ v → False := by
          intro u v huv hv heq
          have hpow_diff : (-3 : ZMod W) ^ (v - u) = 1 := by
            have h1 : (-3 : ZMod W) ^ u * (-3 : ZMod W) ^ (v - u) = (-3 : ZMod W) ^ u * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt huv), mul_one, heq]
            exact (hunit.pow u).mul_left_cancel h1
          have hdvd_ord : orderOf (-3 : ZMod W) ∣ v - u := orderOf_dvd_of_pow_eq_one hpow_diff
          rw [hord] at hdvd_ord
          have hle := Nat.le_of_dvd (by omega) hdvd_ord
          omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_absurd a b hlt hb hpow_zmod
        · exact hlt_absurd b a hgt ha hpow_zmod.symm
      have horb_card : orb.card = W - 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have horb_sub : orb.val ⊆ (A.map f).roots := by
        intro r hr
        rw [Finset.mem_val] at hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Polynomial.mem_roots hAmap_ne, Polynomial.IsRoot]
        exact eval_frob_iter f A x hxA k
      have hcard_le : orb.card ≤ (A.map f).roots.card := by
        exact Multiset.card_le_card ((Multiset.le_iff_subset orb.nodup).mpr horb_sub)
      have hroots_le : (A.map f).roots.card ≤ A.natDegree := by
        rw [← hAmap_deg]
        exact Polynomial.card_roots' (A.map f)
      have hB0 : B.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hBne, hB0]; rfl)

end Mo503833R3H1

open Polynomial in
theorem OMA.solution : OMA.R_mo_503833_R3.H1 := by
  intro p hp h3 W hW hord
  let K := AlgebraicClosure (ZMod 3)
  let f : ZMod 3 →+* K := algebraMap (ZMod 3) K
  have hW11 : 11 ≤ W := Mo503833R3H1.W_ge_11 hp h3
  have hWodd : Odd W := Mo503833R3H1.W_odd hp h3
  have hdeg_sq : (Polynomial.X ^ 2 + 1 : K[X]).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · simp
  obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : K[X]) hdeg_sq
  have hi : i ^ 2 = -1 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hi_root
    exact eq_neg_of_add_eq_zero_left hi_root
  exact ⟨i, Mo503833R3H1.Gpoly W, hi,
    Mo503833R3H1.irreducible_Gpoly f i hi hW hW11 hWodd hord,
    Mo503833R3H1.cayley_ident f i hi W hWodd⟩
