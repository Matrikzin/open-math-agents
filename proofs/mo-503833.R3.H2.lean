import OMAReductions.R_mo_503833_R3

-- Step mo-503833.R3.H2: precision-9 lifting proof that F is not in (3, G)^2
-- Credit: @Matrikzin

namespace Mo503833R3H2

open Polynomial Finset

-- Part 1: Gaussian integers mod 9 (Z/9Z[i])

private structure Z9i where
  re : ZMod 9
  im : ZMod 9
  deriving DecidableEq

private lemma Z9i.ext {a b : Z9i} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2⟩

private instance : Zero Z9i := ⟨⟨0, 0⟩⟩
private instance : One Z9i := ⟨⟨1, 0⟩⟩
private instance : Add Z9i := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg Z9i := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub Z9i := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul Z9i := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
private instance : NatCast Z9i := ⟨fun n => ⟨(n : ZMod 9), 0⟩⟩
private instance : IntCast Z9i := ⟨fun n => ⟨(n : ZMod 9), 0⟩⟩

private instance : CommRing Z9i where
  add_assoc a b c := by
    apply Z9i.ext
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero_add a := by apply Z9i.ext <;> change 0 + _ = _ <;> ring
  add_zero a := by apply Z9i.ext <;> change _ + 0 = _ <;> ring
  nsmul := nsmulRec
  add_comm a b := by apply Z9i.ext <;> change _ + _ = _ + _ <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Z9i.ext <;> change -_ + _ = 0 <;> ring
  sub_eq_add_neg a b := by
    apply Z9i.ext
    · change a.re - b.re = a.re + -b.re; ring
    · change a.im - b.im = a.im + -b.im; ring
  mul_assoc a b c := by
    apply Z9i.ext
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring
  one_mul a := by
    apply Z9i.ext
    · change 1 * a.re - 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re = a.im; ring
  mul_one a := by
    apply Z9i.ext
    · change a.re * 1 - a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 = a.im; ring
  left_distrib a b c := by
    apply Z9i.ext
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring
  right_distrib a b c := by
    apply Z9i.ext
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring
  zero_mul a := by
    apply Z9i.ext
    · change 0 * a.re - 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re = 0; ring
  mul_zero a := by
    apply Z9i.ext
    · change a.re * 0 - a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 = 0; ring
  mul_comm a b := by
    apply Z9i.ext
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring
  natCast_zero := by apply Z9i.ext <;> rfl
  natCast_succ n := by
    apply Z9i.ext
    · change ((n + 1 : ℕ) : ZMod 9) = (n : ZMod 9) + 1; push_cast; rfl
    · change (0 : ZMod 9) = 0 + 0; rfl
  intCast_ofNat n := by apply Z9i.ext <;> rfl
  intCast_negSucc n := by
    apply Z9i.ext
    · change ((Int.negSucc n : ℤ) : ZMod 9) = -((n + 1 : ℕ) : ZMod 9); simp
    · change (0 : ZMod 9) = -0; simp

private instance : Nontrivial Z9i :=
  ⟨⟨0, 1, fun h => (by decide : (0 : ZMod 9) ≠ 1) (congrArg Z9i.re h)⟩⟩

private def I9 : Z9i := ⟨0, 1⟩

private lemma I9_sq : I9 ^ 2 = -1 := by
  rw [sq]
  apply Z9i.ext
  · decide
  · decide

private lemma nine_eq_zero_Z9i : (9 : Z9i) = 0 := by
  apply Z9i.ext <;> decide

private lemma three_ne_zero_Z9i : (3 : Z9i) ≠ 0 := by
  intro h
  have : (3 : Z9i).re = (0 : Z9i).re := congrArg Z9i.re h
  exact (by decide : (3 : ZMod 9) ≠ 0) this

private lemma two_isUnit_Z9i : IsUnit (2 : Z9i) := by
  refine ⟨⟨2, 5, ?_, ?_⟩, rfl⟩ <;> (apply Z9i.ext <;> decide)

private lemma I9_isUnit : IsUnit I9 := by
  refine ⟨⟨I9, -I9, ?_, ?_⟩, rfl⟩ <;> (apply Z9i.ext <;> decide)

private lemma natCast_isUnit_Z9i {n : ℕ} (h3 : ¬ 3 ∣ n) : IsUnit (n : Z9i) := by
  have hcop : Nat.Coprime n 9 := by
    have h1 : Nat.Coprime n 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    have : Nat.Coprime n (3 ^ 2) := h1.pow_right 2
    simpa using this
  have hu : IsUnit (n : ZMod 9) := (ZMod.isUnit_iff_coprime n 9).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨⟨⟨u.val, 0⟩, ⟨u.inv, 0⟩, ?_, ?_⟩, ?_⟩
  · apply Z9i.ext
    · change u.val * u.inv - 0 * 0 = 1; simp
    · change u.val * 0 + 0 * u.inv = 0; ring
  · apply Z9i.ext
    · change u.inv * u.val - 0 * 0 = 1; simp
    · change u.inv * 0 + 0 * u.val = 0; ring
  · apply Z9i.ext
    · exact hu_eq
    · rfl

-- Part 2: Cyclotomic quotient R = Z9i[X] / (1 + X + ... + X^(W-1))

private noncomputable def phiW (W : ℕ) : Z9i[X] :=
  ∑ k ∈ Finset.range W, X ^ k

private lemma phiW_natDegree {W : ℕ} (hW : 1 ≤ W) : (phiW W).natDegree = W - 1 := by
  by_cases hW1 : W = 1
  · subst hW1; simp [phiW]
  have hsplit : Finset.range W = insert (W - 1) (Finset.range (W - 1)) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.range_add_one]
  unfold phiW
  rw [hsplit, Finset.sum_insert (Finset.notMem_range_self)]
  have hlt : (∑ k ∈ Finset.range (W - 1), (X : Z9i[X]) ^ k).natDegree < (X ^ (W - 1) : Z9i[X]).natDegree := by
    rw [natDegree_X_pow]
    have hle : (∑ k ∈ Finset.range (W - 1), (X : Z9i[X]) ^ k).natDegree ≤ W - 2 := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [natDegree_X_pow]
      omega
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma phiW_monic {W : ℕ} (hW : 1 ≤ W) : (phiW W).Monic := by
  rw [Monic, leadingCoeff, phiW_natDegree hW]
  unfold phiW
  rw [Polynomial.finsetSum_coeff]
  have hmem : W - 1 ∈ Finset.range W := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (W - 1)]
  · simp
  · intro k hk hne
    rw [coeff_X_pow, if_neg hne.symm]
  · intro h; exact absurd hmem h

private lemma X_sub_one_mul_phiW (W : ℕ) : (X - 1 : Z9i[X]) * phiW W = X ^ W - 1 := by
  unfold phiW
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma not_phiW_dvd_of_coeff_ne {W : ℕ} (hW : 2 ≤ W) (P : Z9i[X])
    (hdeg : P.natDegree < W) (hne : P.coeff 0 ≠ P.coeff 1) :
    ¬ phiW W ∣ P := by
  rintro ⟨Q, hQ⟩
  have hmon : (phiW W).Monic := phiW_monic (by omega)
  have hdeg_phi : (phiW W).natDegree = W - 1 := phiW_natDegree (by omega)
  by_cases hQ0 : Q = 0
  · subst hQ0; simp at hQ; rw [hQ] at hne; simp at hne
  · have hmul_deg : P.natDegree = (phiW W).natDegree + Q.natDegree := by
      rw [hQ, hmon.natDegree_mul' hQ0]
    have hQdeg : Q.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hQdeg
    obtain ⟨c, rfl⟩ := hQdeg
    have hcoeff : ∀ k < W, P.coeff k = c := by
      intro k hk
      rw [hQ, mul_comm, coeff_C_mul]
      unfold phiW
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [coeff_X_pow, if_neg hjk.symm]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    exact hne (by rw [hcoeff 0 (by omega), hcoeff 1 (by omega)])

-- Part 3: Helper lemmas on W = (2^p + 1) / 3 and orderOf (2 : ZMod W)

private lemma W_props {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    let W := (2 ^ p + 1) / 3
    11 ≤ W ∧ Odd W ∧ 2 ^ p + 1 = 3 * W := by
  have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have h5 : 5 ≤ p := by omega
  have hpow32 : 32 ≤ 2 ^ p := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h5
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
  have h3W : 2 ^ p + 1 = 3 * ((2 ^ p + 1) / 3) := (Nat.mul_div_cancel' hdiv3).symm
  have h4dvd : 4 ∣ 2 ^ p := by
    have : 2 ^ 2 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  obtain ⟨m, hm⟩ := h4dvd
  refine ⟨by omega, ?_, h3W⟩
  rw [Nat.odd_iff]
  omega

private lemma orderOf_two_mod_W {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hW : ((2 ^ p + 1) / 3).Prime) :
    orderOf (2 : ZMod ((2 ^ p + 1) / 3)) = 2 * p := by
  set W := (2 ^ p + 1) / 3
  obtain ⟨hW11, _, h3W⟩ := W_props hp h3
  have h2p : (2 : ZMod W) ^ p = -1 := by
    have h0 : ((2 ^ p + 1 : ℕ) : ZMod W) = 0 := by
      rw [h3W]
      push_cast
      simp
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_2p : (2 : ZMod W) ^ (2 * p) = 1 := by
    rw [mul_comm, pow_mul, h2p, neg_one_sq]
  have hdvd : orderOf (2 : ZMod W) ∣ 2 * p := orderOf_dvd_of_pow_eq_one h2_2p
  have hne1 : orderOf (2 : ZMod W) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod W) = 1 := orderOf_eq_one_iff.mp h1
    have h10 : (1 : ZMod W) = 0 := by
      have : (2 : ZMod W) - 1 = 0 := sub_eq_zero.mpr h21
      simpa [show (2 : ZMod W) - 1 = 1 by ring] using this
    have : W ∣ 1 := (ZMod.natCast_eq_zero_iff 1 W).mp (by simpa using h10)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hne2 : orderOf (2 : ZMod W) ≠ 2 := by
    intro h2
    have h22 : (2 : ZMod W) ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one _
    have h30 : ((3 : ℕ) : ZMod W) = 0 := by
      have : (2 : ZMod W) ^ 2 - 1 = 0 := sub_eq_zero.mpr h22
      simpa [show (2 : ZMod W) ^ 2 - 1 = (3 : ZMod W) by ring] using this
    have : W ∣ 3 := (ZMod.natCast_eq_zero_iff 3 W).mp h30
    have := Nat.le_of_dvd (by decide) this
    omega
  have hnep : orderOf (2 : ZMod W) ≠ p := by
    intro hp_eq
    have h2p1 : (2 : ZMod W) ^ p = 1 := hp_eq ▸ pow_orderOf_eq_one _
    rw [h2p] at h2p1
    have h20 : ((2 : ℕ) : ZMod W) = 0 := by
      have : (1 : ZMod W) - (-1 : ZMod W) = 0 := sub_eq_zero.mpr h2p1.symm
      simpa [show (1 : ZMod W) - (-1 : ZMod W) = (2 : ZMod W) by ring] using this
    have : W ∣ 2 := (ZMod.natCast_eq_zero_iff 2 W).mp h20
    have := Nat.le_of_dvd (by decide) this
    omega
  -- Divisors of 2 * p for prime p are 1, 2, p, 2 * p
  have hcases : orderOf (2 : ZMod W) ∣ p ∨ ∃ k, orderOf (2 : ZMod W) = 2 * k ∧ k ∣ p := by
    by_cases hev : 2 ∣ orderOf (2 : ZMod W)
    · right
      obtain ⟨k, hk⟩ := hev
      refine ⟨k, hk, ?_⟩
      rw [hk] at hdvd
      exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
    · left
      have hcop : Nat.Coprime (orderOf (2 : ZMod W)) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hev).symm
      exact hcop.dvd_of_dvd_mul_left hdvd
  rcases hcases with hd1 | ⟨k, hk, hkp⟩
  · rcases hp.eq_one_or_self_of_dvd _ hd1 with h1 | hp'
    · exact absurd h1 hne1
    · exact absurd hp' hnep
  · rcases hp.eq_one_or_self_of_dvd _ hkp with h1 | hp'
    · subst h1; exact absurd (by omega) hne2
    · subst hp'; exact hk

private lemma two_pow_mod_W_ne {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hW : ((2 ^ p + 1) / 3).Prime) {j : ℕ} (hj : j < p) :
    let W := (2 ^ p + 1) / 3
    2 ^ j % W ≠ 0 ∧ (j ≠ 0 → 2 ^ j % W ≠ 1 ∧ 2 ^ j % W ≠ W - 1) := by
  set W := (2 ^ p + 1) / 3
  obtain ⟨hW11, _, _⟩ := W_props hp h3
  have hord : orderOf (2 : ZMod W) = 2 * p := orderOf_two_mod_W hp h3 hW
  refine ⟨?_, fun hj0 => ⟨?_, ?_⟩⟩
  · intro h0
    have hdvd : W ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h0
    have hW2 : W ∣ 2 := hW.dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by decide) hW2
    omega
  · intro h1
    have hpow : (2 : ZMod W) ^ j = 1 := by
      have : ((2 ^ j : ℕ) : ZMod W) = ((2 ^ j % W : ℕ) : ZMod W) := by
        rw [ZMod.natCast_mod]
      rw [h1] at this
      simpa using this
    have hd : 2 * p ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    have := Nat.le_of_dvd (by omega) hd
    omega
  · intro hm1
    have hpow : (2 : ZMod W) ^ j = -1 := by
      have hmod : ((2 ^ j : ℕ) : ZMod W) = ((W - 1 : ℕ) : ZMod W) := by
        rw [← hm1, ZMod.natCast_mod]
      have hWm1 : ((W - 1 : ℕ) : ZMod W) = -1 := by
        have : ((W - 1 + 1 : ℕ) : ZMod W) = 0 := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ W)]; simp
        push_cast at this
        exact eq_neg_of_add_eq_zero_left this
      simpa [hWm1] using hmod
    have hpow2 : (2 : ZMod W) ^ (2 * j) = 1 := by
      rw [mul_comm, pow_mul, hpow, neg_one_sq]
    have hd : 2 * p ∣ 2 * j := hord ▸ orderOf_dvd_of_pow_eq_one hpow2
    have hdp : p ∣ j := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd
    have := Nat.le_of_dvd (by omega) hdp
    omega

-- Part 4: Exact recurrence mod 9 in R = Z9i[X] / (phiW W)

private lemma uv_recurrence {R : Type*} [CommRing R] (h9 : (9 : R) = 0)
    (i : R) (hi : i ^ 2 = -1) (a b : R) :
    let u := a + i * b
    let v := a - i * b
    (a ^ 2 - b ^ 2) + i * (a * b) = v ^ 2 + 3 * (u ^ 2 - v ^ 2) ∧
    (a ^ 2 - b ^ 2) - i * (a * b) = u ^ 2 - 3 * (u ^ 2 - v ^ 2) := by
  dsimp only
  constructor
  · calc (a ^ 2 - b ^ 2) + i * (a * b)
      _ = (a - i * b) ^ 2 + 3 * ((a + i * b) ^ 2 - (a - i * b) ^ 2) -
          b ^ 2 * (i ^ 2 + 1) - 9 * (i * (a * b)) := by ring
      _ = (a - i * b) ^ 2 + 3 * ((a + i * b) ^ 2 - (a - i * b) ^ 2) := by
        rw [hi, h9]; ring
  · calc (a ^ 2 - b ^ 2) - i * (a * b)
      _ = (a + i * b) ^ 2 - 3 * ((a + i * b) ^ 2 - (a - i * b) ^ 2) -
          b ^ 2 * (i ^ 2 + 1) + 9 * (i * (a * b)) := by ring
      _ = (a + i * b) ^ 2 - 3 * ((a + i * b) ^ 2 - (a - i * b) ^ 2) := by
        rw [hi, h9]; ring

private def baseU {R : Type*} [CommRing R] (z : R) (n : ℕ) : R :=
  if Even n then z ^ (2 ^ n) else 1

private def baseV {R : Type*} [CommRing R] (z : R) (n : ℕ) : R :=
  if Even n then 1 else z ^ (2 ^ n)

private lemma baseUV_step {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    baseU z (n + 1) = (baseV z n) ^ 2 ∧ baseV z (n + 1) = (baseU z n) ^ 2 := by
  unfold baseU baseV
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
    simp only [hn, hn1, ↓reduceIte, one_pow, ← pow_mul, ← pow_succ, and_self]
  · have hn1 : Even (n + 1) := by rw [Nat.even_add_one]; exact hn
    simp only [hn, hn1, ↓reduceIte, one_pow, ← pow_mul, ← pow_succ, and_self]

private lemma uv_closed_form {R : Type*} [CommRing R] (h9 : (9 : R) = 0)
    (i z zinv : R) (hi : i ^ 2 = -1) (hz : z * zinv = 1) (x : R)
    (hx : x + i = z * (x - i)) :
    ∀ n : ℕ, ∃ α β : R,
      let q := (fun q : R × R => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (x, 1)
      q.1 + i * q.2 = (x - i) ^ (2 ^ n) * baseU z n * (1 + 3 * α) ∧
      q.1 - i * q.2 = (x - i) ^ (2 ^ n) * baseV z n * (1 + 3 * β) ∧
      β - α = ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ j * (z ^ (2 ^ j) - zinv ^ (2 ^ j)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp [baseU, hx, mul_comm]
    · simp [baseV]
    · simp
  | succ n ih =>
    obtain ⟨α, β, hu, hv, hdiff⟩ := ih
    set T := fun q : R × R => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
    set q := T^[n] (x, 1)
    have hstep : T^[n + 1] (x, 1) = (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2) :=
      Function.iterate_succ_apply' T n (x, 1)
    have hrec := uv_recurrence h9 i hi q.1 q.2
    -- Define the step increments
    set rU : R := if Even (n + 1) then zinv ^ (2 ^ (n + 1)) else z ^ (2 ^ (n + 1))
    set rV : R := if Even (n + 1) then z ^ (2 ^ (n + 1)) else zinv ^ (2 ^ (n + 1))
    have hbu_inv : baseU z (n + 1) * rU = baseV z (n + 1) := by
      unfold baseU baseV
      dsimp only [rU]
      by_cases he : Even (n + 1)
      · simp only [he, ↓reduceIte, ← mul_pow, hz, one_pow]
      · simp only [he, ↓reduceIte, one_mul]
    have hbv_inv : baseV z (n + 1) * rV = baseU z (n + 1) := by
      unfold baseU baseV
      dsimp only [rV]
      by_cases he : Even (n + 1)
      · simp only [he, ↓reduceIte, one_mul]
      · simp only [he, ↓reduceIte, ← mul_pow, hz, one_pow]
    have hbase := baseUV_step z n
    refine ⟨-β + (rU - 1), -α + (rV - 1), ?_, ?_, ?_⟩
    · rw [hstep, hrec.1, hu, hv]
      have hpow2 : ((x - i) ^ (2 ^ n)) ^ 2 = (x - i) ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, ← pow_succ]
      calc ((x - i) ^ (2 ^ n) * baseV z n * (1 + 3 * β)) ^ 2 +
            3 * (((x - i) ^ (2 ^ n) * baseU z n * (1 + 3 * α)) ^ 2 -
              ((x - i) ^ (2 ^ n) * baseV z n * (1 + 3 * β)) ^ 2)
        _ = (x - i) ^ (2 ^ (n + 1)) *
            (baseU z (n + 1) * (1 - 3 * β) + 3 * (baseV z (n + 1) - baseU z (n + 1))) +
            9 * ((x - i) ^ (2 ^ (n + 1)) * (baseU z (n + 1) * β + baseU z (n + 1) * β ^ 2 +
              baseV z (n + 1) * (2 * α + 3 * α ^ 2) - baseU z (n + 1) * (2 * β + 3 * β ^ 2))) := by
          rw [← hpow2, hbase.1, hbase.2]; ring
        _ = (x - i) ^ (2 ^ (n + 1)) *
            (baseU z (n + 1) * (1 - 3 * β) + 3 * (baseU z (n + 1) * rU - baseU z (n + 1))) := by
          rw [h9, hbu_inv]; ring
        _ = (x - i) ^ (2 ^ (n + 1)) * baseU z (n + 1) * (1 + 3 * (-β + (rU - 1))) := by ring
    · rw [hstep, hrec.2, hu, hv]
      have hpow2 : ((x - i) ^ (2 ^ n)) ^ 2 = (x - i) ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, ← pow_succ]
      calc ((x - i) ^ (2 ^ n) * baseU z n * (1 + 3 * α)) ^ 2 -
            3 * (((x - i) ^ (2 ^ n) * baseU z n * (1 + 3 * α)) ^ 2 -
              ((x - i) ^ (2 ^ n) * baseV z n * (1 + 3 * β)) ^ 2)
        _ = (x - i) ^ (2 ^ (n + 1)) *
            (baseV z (n + 1) * (1 - 3 * α) + 3 * (baseU z (n + 1) - baseV z (n + 1))) +
            9 * ((x - i) ^ (2 ^ (n + 1)) * (baseV z (n + 1) * α + baseV z (n + 1) * α ^ 2 -
              baseV z (n + 1) * (2 * α + 3 * α ^ 2) + baseU z (n + 1) * (2 * β + 3 * β ^ 2))) := by
          rw [← hpow2, hbase.1, hbase.2]; ring
        _ = (x - i) ^ (2 ^ (n + 1)) *
            (baseV z (n + 1) * (1 - 3 * α) + 3 * (baseV z (n + 1) * rV - baseV z (n + 1))) := by
          rw [h9, hbv_inv]; ring
        _ = (x - i) ^ (2 ^ (n + 1)) * baseV z (n + 1) * (1 + 3 * (-α + (rV - 1))) := by ring
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hr : rV - rU = (-1 : R) ^ (n + 1) * (z ^ (2 ^ (n + 1)) - zinv ^ (2 ^ (n + 1))) := by
        dsimp only [rV, rU]
        by_cases he : Even (n + 1)
        · rw [if_pos he, if_pos he, he.neg_one_pow, one_mul]
        · have ho : Odd (n + 1) := Nat.not_even_iff_odd.mp he
          rw [if_neg he, if_neg he, ho.neg_one_pow]; ring
      calc (-α + (rV - 1)) - (-β + (rU - 1))
        _ = (rV - rU) + (β - α) := by ring
        _ = (-1 : R) ^ (n + 1) * (z ^ (2 ^ (n + 1)) - zinv ^ (2 ^ (n + 1))) +
            ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ j * (z ^ (2 ^ j) - zinv ^ (2 ^ j)) := by
          rw [hr, hdiff]

-- Part 5: Explicit Gpoly and Cayley identity mod 3 (for linking G with Gpoly W)

private noncomputable def Gpoly (W : ℕ) : (ZMod 3)[X] :=
  ∑ m ∈ Finset.range ((W + 1) / 2),
    C (((-1 : ZMod 3) ^ m) * ((Nat.choose W (2 * m + 1) : ℕ) : ZMod 3)) * X ^ (W - (2 * m + 1))

private lemma cayley_ident_Z9i {R : Type*} [CommRing R] (_h3_mul : ∀ a : R, 3 * (3 * a) = 0)
    (i : R) (hi : i ^ 2 = -1) (W : ℕ) (hWodd : Odd W) :
    let GZ : ℤ[X] := ∑ m ∈ Finset.range ((W + 1) / 2),
      C (((-1 : ℤ) ^ m) * (Nat.choose W (2 * m + 1) : ℤ)) * X ^ (W - (2 * m + 1))
    C (2 * i) * GZ.map (Int.castRingHom R) = (X + C i) ^ W - (X - C i) ^ W := by
  intro GZ
  rw [add_pow, sub_eq_add_neg X (C i), add_pow, ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ k ∈ Finset.range (W + 1),
        (X ^ k * C i ^ (W - k) * (W.choose k : R[X]) - X ^ k * (-C i) ^ (W - k) * (W.choose k : R[X])) =
      ∑ k ∈ Finset.range (W + 1),
        (X ^ (W - k) * (C i ^ k - (-C i) ^ k) * (W.choose k : R[X])) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkW : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : W + 1 - 1 - k = W - k := by omega
    have h2 : W - (W - k) = k := Nat.sub_sub_self hkW
    rw [h1, h2, Nat.choose_symm hkW]
    ring
  rw [hsum_eq]
  have h2m : ∀ k ∈ Finset.range (W + 1),
      (X ^ (W - k) * (C i ^ k - (-C i) ^ k) * (W.choose k : R[X]) : R[X]) =
      if Odd k then C (2 * i) * (C (((-1 : R) ^ (k / 2)) * (W.choose k : R)) * X ^ (W - k)) else 0 := by
    intro k _
    by_cases hk : Odd k
    · rw [if_pos hk]
      obtain ⟨m, rfl⟩ := hk
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hci : (C i : R[X]) ^ (2 * m + 1) = C ((-1 : R) ^ m * i) := by
        rw [← map_pow, pow_succ, pow_mul, hi, mul_comm]
      have hnci : (-C i : R[X]) ^ (2 * m + 1) = -C ((-1 : R) ^ m * i) := by
        rw [Odd.neg_pow ⟨m, rfl⟩, hci]
      rw [hci, hnci, sub_neg_eq_add, ← two_mul]
      have hnat : ((W.choose (2 * m + 1) : ℕ) : R[X]) = C (W.choose (2 * m + 1) : R) := by
        rw [map_natCast]
      rw [hnat]
      have hconst : (2 : R) * ((-1 : R) ^ m * i) * (W.choose (2 * m + 1) : R) =
          (2 * i) * ((-1 : R) ^ m * (W.choose (2 * m + 1) : R)) := by ring
      calc X ^ (W - (2 * m + 1)) * (2 * C ((-1 : R) ^ m * i)) * C (W.choose (2 * m + 1) : R)
        _ = C (2 * ((-1 : R) ^ m * i) * (W.choose (2 * m + 1) : R)) * X ^ (W - (2 * m + 1)) := by
          simp only [map_mul, map_ofNat]; ring
        _ = C ((2 * i) * ((-1 : R) ^ m * (W.choose (2 * m + 1) : R))) * X ^ (W - (2 * m + 1)) := by
          rw [hconst]
        _ = C (2 * i) * (C ((-1 : R) ^ m * (W.choose (2 * m + 1) : R)) * X ^ (W - (2 * m + 1))) := by
          rw [map_mul, mul_assoc]
    · rw [if_neg hk]
      have heven : Even k := Nat.not_odd_iff_even.mp hk
      rw [Even.neg_pow heven, sub_self, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h2m, ← Finset.sum_filter]
  have hbij : ∑ k ∈ (Finset.range (W + 1)).filter Odd,
        C (2 * i) * (C ((-1 : R) ^ (k / 2) * (W.choose k : R)) * X ^ (W - k)) =
      ∑ m ∈ Finset.range ((W + 1) / 2),
        C (2 * i) * (C ((-1 : R) ^ m * (W.choose (2 * m + 1) : R)) * X ^ (W - (2 * m + 1))) := by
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
  dsimp only [GZ]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

private lemma Gpoly_natDegree {W : ℕ} (hW : W.Prime) (hW3 : 3 < W) :
    (Gpoly W).natDegree = W - 1 := by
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
      rw [← map_pow]; congr 1; exact ZMod.pow_card a
    rw [mul_pow, ha3, ← pow_mul, mul_comm 3 n, pow_mul]

private lemma eval_frob_iter {K : Type*} [Field K] [CharP K 3]
    (f : ZMod 3 →+* K) (A : (ZMod 3)[X]) (x : K) (hx : (A.map f).eval x = 0) :
    ∀ k : ℕ, (A.map f).eval (x ^ (3 ^ k)) = 0 := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, pow_mul, eval_pow_three, ih, zero_pow (by decide)]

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
  have hadd_ne : x + i ≠ 0 := fun h0 => hxni (eq_neg_of_add_eq_zero_left h0)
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

private lemma irreducible_Gpoly {K : Type*} [Field K] [CharP K 3] [IsAlgClosed K]
    (f : ZMod 3 →+* K) (i : K) (hi : i ^ 2 = -1)
    {W : ℕ} (hW : W.Prime) (hW11 : 11 ≤ W) (hWodd : Odd W)
    (hord : orderOf (-3 : ZMod W) = W - 1) :
    Irreducible (Gpoly W) := by
  classical
  set G : (ZMod 3)[X] := Gpoly W
  have hrel : Polynomial.C (2 * i) * G.map f = (Polynomial.X + Polynomial.C i) ^ W -
      (Polynomial.X - Polynomial.C i) ^ W := by
    have hc := cayley_ident_Z9i (R := K) (fun a => by
      have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      rw [h3, zero_mul]) i hi W hWodd
    dsimp only at hc
    rw [← hc]
    congr 1
    rw [Polynomial.map_sum]
    dsimp only [G, Gpoly]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.map_neg, Polynomial.map_one, Polynomial.map_natCast]
  have hdegG : G.natDegree = W - 1 := Gpoly_natDegree hW (by omega)
  have hGne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegG; omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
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
      have hAmap_ne : A.map f ≠ 0 := fun h0 => hAne ((Polynomial.map_eq_zero_iff f.injective).mp h0)
      have hAmap_deg : (A.map f).natDegree = A.natDegree :=
        Polynomial.natDegree_map_eq_of_injective f.injective A
      have hAdeg_ne0 : (A.map f).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hAmap_ne, hAmap_deg]; exact_mod_cast hA0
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
      have h2_ne : (2 : K) ≠ 0 := fun h0 =>
        (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp h0)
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
      have hadd_ne : x + i ≠ 0 := fun h0 => hxni (eq_neg_of_add_eq_zero_left h0)
      have hζ0 : ζ ≠ 0 := div_ne_zero hadd_ne hsub_ne
      have hζW : ζ ^ W = 1 := by rw [div_pow, hxpow, div_self (pow_ne_zero W hsub_ne)]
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
                rw [← zpow_natCast, ← zpow_neg, ← hneg]; exact hsub
              exact inv_eq_one.mp this
          have hdvd_nat : W ∣ e.natAbs := hordζ ▸ orderOf_dvd_of_pow_eq_one hnat
          have hdvdW : (W : ℤ) ∣ e := Int.natCast_dvd.mpr hdvd_nat
          have h0 : (e : ZMod W) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd e W).mpr hdvdW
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
          have := Nat.le_of_dvd (by omega) hdvd_ord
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
      have hcard_le : orb.card ≤ (A.map f).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset orb.nodup).mpr horb_sub)
      have hroots_le : (A.map f).roots.card ≤ A.natDegree := by
        rw [← hAmap_deg]; exact Polynomial.card_roots' (A.map f)
      have hB0 : B.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hBne, hB0]; rfl)

private lemma F_mod3_eq_neg_Gpoly_cube {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    let W := (2 ^ p + 1) / 3
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[p] (X, 1)
    (q.1 - X * q.2).map (Int.castRingHom (ZMod 3)) = -(Gpoly W) ^ 3 := by
  set W := (2 ^ p + 1) / 3
  obtain ⟨hW11, hWodd, h3W⟩ := W_props hp h3
  let K := AlgebraicClosure (ZMod 3)
  let f : ZMod 3 →+* K := algebraMap (ZMod 3) K
  have hdeg_sq : (Polynomial.X ^ 2 + 1 : K[X]).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : K[X]) hdeg_sq
  have hi : i ^ 2 = -1 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hi_root
    exact eq_neg_of_add_eq_zero_left hi_root
  have hrel : C (2 * i) * (Gpoly W).map f = (X + C i) ^ W - (X - C i) ^ W := by
    have hc := cayley_ident_Z9i (R := K) (fun a => by
      have h3K : (3 : K) = 0 := CharP.cast_eq_zero K 3
      rw [h3K, zero_mul]) i hi W hWodd
    dsimp only at hc
    rw [← hc]; congr 1
    rw [Polynomial.map_sum]; unfold Gpoly; rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.map_neg, Polynomial.map_one, Polynomial.map_natCast]
  -- Base change T^[p](X, 1) from ℤ[X] to K[X]
  have hbc : ∀ n : ℕ,
      let qi := (fun q : ℤ[X] × ℤ[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (X, 1)
      let qK := (fun q : K[X] × K[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (X, 1)
      qi.1.map (Int.castRingHom K) = qK.1 ∧ qi.2.map (Int.castRingHom K) = qK.2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_mul, ih.1, ih.2, and_self]
  -- Evaluate cayley_cube in K[X]
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd_p
  have hcube :
      let qK := (fun q : K[X] × K[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[p] (X, 1)
      C (2 * i) * (qK.1 - X * qK.2) = ((X + C i) ^ W - (X - C i) ^ W) ^ 3 := by
    let T := fun q : K[X] × K[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
    let Q := fun t : ℕ => T^[t] (X, 1)
    have h3K : (3 : K[X]) = 0 := CharP.cast_eq_zero _ 3
    have hI : (C i : K[X]) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hstep (n : ℕ) : (Q (n + 1)).1 + C i * (Q (n + 1)).2 = ((Q n).1 - C i * (Q n).2) ^ 2 ∧
        (Q (n + 1)).1 - C i * (Q (n + 1)).2 = ((Q n).1 + C i * (Q n).2) ^ 2 := by
      have hs : Q (n + 1) = T (Q n) := Function.iterate_succ_apply' T n _
      rw [hs]; dsimp only [T]
      constructor
      · calc (Q n).1 ^ 2 - (Q n).2 ^ 2 + C i * ((Q n).1 * (Q n).2)
          _ = ((Q n).1 - C i * (Q n).2) ^ 2 - (Q n).2 ^ 2 * ((C i) ^ 2 + 1) +
              3 * (C i * ((Q n).1 * (Q n).2)) := by ring
          _ = ((Q n).1 - C i * (Q n).2) ^ 2 := by rw [hI, h3K]; ring
      · calc (Q n).1 ^ 2 - (Q n).2 ^ 2 - C i * ((Q n).1 * (Q n).2)
          _ = ((Q n).1 + C i * (Q n).2) ^ 2 - (Q n).2 ^ 2 * ((C i) ^ 2 + 1) -
              3 * (C i * ((Q n).1 * (Q n).2)) := by ring
          _ = ((Q n).1 + C i * (Q n).2) ^ 2 := by rw [hI, h3K]; ring
    have hodd_iter (t : ℕ) :
        (Q (2 * t + 1)).1 + C i * (Q (2 * t + 1)).2 = (X - C i) ^ (2 ^ (2 * t + 1)) ∧
        (Q (2 * t + 1)).1 - C i * (Q (2 * t + 1)).2 = (X + C i) ^ (2 ^ (2 * t + 1)) := by
      induction t with
      | zero =>
        change (Q (0 + 1)).1 + C i * (Q (0 + 1)).2 = _ ∧ (Q (0 + 1)).1 - C i * (Q (0 + 1)).2 = _
        rw [(hstep 0).1, (hstep 0).2]; simp [Q]
      | succ t ih =>
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
          (hstep (2 * t + 1 + 1)).1, (hstep (2 * t + 1)).2,
          (hstep (2 * t + 1 + 1)).2, (hstep (2 * t + 1)).1, ih.1, ih.2]
        simp only [pow_succ (2 : ℕ) (2 * t + 1 + 1), pow_succ (2 : ℕ) (2 * t + 1), pow_mul, and_self]
    change C (2 * i) * ((Q p).1 - X * (Q p).2) = _
    have c2 : C (2 * i) = (2 : K[X]) * C i := by
      rw [map_mul, show (2 : K) = 1 + 1 by ring, map_add, map_one]; ring
    calc C (2 * i) * ((Q p).1 - X * (Q p).2)
      _ = (X + C i) * ((Q p).1 - C i * (Q p).2) - (X - C i) * ((Q p).1 + C i * (Q p).2) := by
        rw [c2]; ring
      _ = (X + C i) ^ (2 ^ p + 1) - (X - C i) ^ (2 ^ p + 1) := by
        rw [hk, (hodd_iter k).1, (hodd_iter k).2]; ring
      _ = ((X + C i) ^ W) ^ 3 - ((X - C i) ^ W) ^ 3 := by
        rw [h3W, mul_comm 3 W, pow_mul, pow_mul]
      _ = ((X + C i) ^ W - (X - C i) ^ W) ^ 3 := by
        set a := (X + C i) ^ W
        set b := (X - C i) ^ W
        calc a ^ 3 - b ^ 3 = (a - b) ^ 3 + 3 * a * b * (a - b) := by ring
          _ = (a - b) ^ 3 := by rw [h3K]; ring
  -- Cancel C (2 * i) and pull back along injective f : ZMod 3 →+* K
  apply Polynomial.map_injective f f.injective
  have hcomp : f.comp (Int.castRingHom (ZMod 3)) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [Polynomial.map_map, hcomp, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    (hbc p).1, (hbc p).2, Polynomial.map_neg, Polynomial.map_pow]
  have hi_ne : i ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hi; exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have h2_ne : (2 : K) ≠ 0 := fun h0 =>
    (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp h0)
  have hcn : (C (2 * i) : K[X]) ≠ 0 := C_ne_zero.mpr (mul_ne_zero h2_ne hi_ne)
  have hsq : (C (2 * i) : K[X]) ^ 2 = -1 := by
    have h3K : (3 : K) = 0 := CharP.cast_eq_zero _ 3
    have h4 : (2 : K) ^ 2 = 1 := by calc (2 : K) ^ 2 = (3 : K) + 1 := by ring
      _ = 1 := by rw [h3K]; simp
    rw [← map_pow, mul_pow, h4, hi, one_mul, map_neg, map_one]
  apply mul_left_cancel₀ hcn
  dsimp only at hcube
  rw [hcube, ← hrel, mul_pow, show (C (2 * i) : K[X]) ^ 3 = C (2 * i) * (C (2 * i) : K[X]) ^ 2 by ring, hsq]
  ring

private lemma lift_poly_not_dvd {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hW : ((2 ^ p + 1) / 3).Prime) :
    let W := (2 ^ p + 1) / 3
    let P : Z9i[X] :=
      ∑ j ∈ Finset.range p,
        C (3 * (-1 : Z9i) ^ j) *
          (X ^ (2 ^ j % W) - X ^ (W - 2 ^ j % W))
    ¬ phiW W ∣ P := by
  intro W P
  obtain ⟨hW11, _, _⟩ := W_props hp h3
  change 11 ≤ W at hW11
  have hP_deg : P.natDegree < W := by
    dsimp only [P]
    have hle : (∑ j ∈ Finset.range p,
        C (3 * (-1 : Z9i) ^ j) * (X ^ (2 ^ j % W) - X ^ (W - 2 ^ j % W))).natDegree ≤ W - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range p) _ fun j hj => ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      have hmod_ne0 : 2 ^ j % W ≠ 0 := (two_pow_mod_W_ne hp h3 hW hj_lt).1
      have hmod_lt : 2 ^ j % W < W := Nat.mod_lt _ (by omega)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
      omega
    omega
  have hP_c0 : P.coeff 0 = 0 := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hmod_ne0 : 2 ^ j % W ≠ 0 := (two_pow_mod_W_ne hp h3 hW hj_lt).1
    have hmod_lt : 2 ^ j % W < W := Nat.mod_lt _ (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      if_neg hmod_ne0.symm, if_neg (by omega), sub_self, mul_zero]
  have hP_c1 : P.coeff 1 = 3 := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · have h1mod : 2 ^ 0 % W = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
        h1mod, if_pos rfl, if_neg (by omega), pow_zero, mul_one, sub_zero, mul_one]
    · intro j hj hj0
      have hj_lt : j < p := Finset.mem_range.mp hj
      have hne := (two_pow_mod_W_ne hp h3 hW hj_lt).2 hj0
      have hne1 : 2 ^ j % W ≠ 1 := hne.1
      have hneWm1 : 2 ^ j % W ≠ W - 1 := hne.2
      have hmod_lt : 2 ^ j % W < W := Nat.mod_lt _ (by omega)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
        if_neg hne1.symm, if_neg (by omega), sub_self, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  exact not_phiW_dvd_of_coeff_ne (by omega) P hP_deg
    (by rw [hP_c0, hP_c1]; exact three_ne_zero_Z9i.symm)

end Mo503833R3H2

open Polynomial Finset in
theorem OMA.solution : OMA.R_mo_503833_R3.H2 := by
  intro p hp h3 W hW hord q F G hGirr hFdvd hFmem
  obtain ⟨hW11, hWodd, h3W⟩ := Mo503833R3H2.W_props hp h3
  -- Step 1: Identify Ideal.span {G} = Ideal.span {Gpoly W}
  have hFmod3 : F.map (Int.castRingHom (ZMod 3)) = -(Mo503833R3H2.Gpoly W) ^ 3 :=
    Mo503833R3H2.F_mod3_eq_neg_Gpoly_cube hp h3
  have hGpoly_irr : Irreducible (Mo503833R3H2.Gpoly W) := by
    let K := AlgebraicClosure (ZMod 3)
    have hdeg_sq : (Polynomial.X ^ 2 + 1 : K[X]).degree ≠ 0 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
    obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : K[X]) hdeg_sq
    have hi : i ^ 2 = -1 := by
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hi_root
      exact eq_neg_of_add_eq_zero_left hi_root
    exact Mo503833R3H2.irreducible_Gpoly (algebraMap (ZMod 3) K) i hi hW hW11 hWodd hord
  have hGpoly_dvd : Mo503833R3H2.Gpoly W ∣ G := by
    have h1 : (Mo503833R3H2.Gpoly W) ^ 3 ∣ G ^ 3 := by
      rw [hFmod3] at hFdvd
      exact neg_dvd.mp hFdvd
    have h2 : Mo503833R3H2.Gpoly W ∣ G ^ 3 := dvd_trans (dvd_pow_self _ (by decide)) h1
    exact hGpoly_irr.prime.dvd_of_dvd_pow h2
  have hassoc : Associated (Mo503833R3H2.Gpoly W) G := by
    obtain ⟨u, hu⟩ := hGpoly_dvd
    rcases hGirr.isUnit_or_isUnit hu with h1 | h2
    · exact absurd h1 hGpoly_irr.not_isUnit
    · exact ⟨h2.unit, hu.symm⟩
  have hspan_eq : Ideal.span {G} = Ideal.span {Mo503833R3H2.Gpoly W} := by
    rw [Ideal.span_singleton_eq_span_singleton]
    exact hassoc.symm
  rw [hspan_eq] at hFmem
  -- Step 2: Construct R = Z9i[X] / Ideal.span {phiW W} and evaluation homomorphism φ : ℤ[X] →+* R
  let J : Ideal Mo503833R3H2.Z9i[X] := Ideal.span {Mo503833R3H2.phiW W}
  let R := Mo503833R3H2.Z9i[X] ⧸ J
  let mk : Mo503833R3H2.Z9i[X] →+* R := Ideal.Quotient.mk J
  let cR : Mo503833R3H2.Z9i →+* R := mk.comp C
  let iR : R := cR Mo503833R3H2.I9
  let z : R := mk X
  let zinv : R := z ^ (W - 1)
  have h9R : (9 : R) = 0 := by
    have : cR 9 = 0 := by rw [Mo503833R3H2.nine_eq_zero_Z9i, map_zero]
    rwa [map_ofNat] at this
  have hiR_sq : iR ^ 2 = -1 := by
    change (cR Mo503833R3H2.I9) ^ 2 = -1
    rw [← map_pow, Mo503833R3H2.I9_sq, map_neg, map_one]
  have hphi_zero : mk (Mo503833R3H2.phiW W) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hzW : z ^ W = 1 := by
    have h1 : mk ((X - 1 : Mo503833R3H2.Z9i[X]) * Mo503833R3H2.phiW W) = 0 := by
      rw [map_mul, hphi_zero, mul_zero]
    rw [Mo503833R3H2.X_sub_one_mul_phiW, map_sub, map_pow, map_one] at h1
    exact sub_eq_zero.mp h1
  have hz_inv : z * zinv = 1 := by
    dsimp only [zinv]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ W), hzW]
  -- Show z - 1 is a unit in R
  have hW_not_dvd3 : ¬ 3 ∣ W := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hW).mp hd
    omega
  have hW_unit : IsUnit (W : R) := by
    have hu := Mo503833R3H2.natCast_isUnit_Z9i hW_not_dvd3
    simpa using hu.map cR
  have hzm1_mul : (z - 1) * (∑ k ∈ Finset.range W, (k : R) * z ^ k) = (W : R) := by
    have htele : ∀ N : ℕ, (z - 1) * (∑ k ∈ Finset.range N, (k : R) * z ^ k) =
        (N : R) * z ^ N - ∑ k ∈ Finset.range N, z ^ (k + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ,
          Nat.cast_add, Nat.cast_one]
        ring
    have hsum0 : ∑ k ∈ Finset.range W, z ^ (k + 1) = 0 := by
      have h1 : ∑ k ∈ Finset.range W, z ^ (k + 1) = z * ∑ k ∈ Finset.range W, z ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
      have h2 : mk (Mo503833R3H2.phiW W) = ∑ k ∈ Finset.range W, z ^ k := by
        unfold Mo503833R3H2.phiW
        simp [map_sum, map_pow, z]
      rw [h1, ← h2, hphi_zero, mul_zero]
    rw [htele W, hzW, mul_one, hsum0, sub_zero]
  obtain ⟨uW, huW⟩ := hW_unit
  let inv_zm1 : R := (∑ k ∈ Finset.range W, (k : R) * z ^ k) * uW.inv
  have hzm1_inv : (z - 1) * inv_zm1 = 1 := by
    dsimp only [inv_zm1]
    rw [← mul_assoc, hzm1_mul, ← huW, uW.val_inv]
  have hzm1_unit : IsUnit (z - 1) :=
    ⟨⟨z - 1, inv_zm1, hzm1_inv, by rw [mul_comm, hzm1_inv]⟩, rfl⟩
  have h2R_unit : IsUnit (2 : R) := by
    have := Mo503833R3H2.two_isUnit_Z9i.map cR
    rwa [map_ofNat] at this
  have hiR_unit : IsUnit iR := Mo503833R3H2.I9_isUnit.map cR
  -- Define x = iR * (z + 1) * inv_zm1 in R
  let x : R := iR * (z + 1) * inv_zm1
  have hx_mul : (z - 1) * x = iR * (z + 1) := by
    dsimp only [x]
    calc (z - 1) * (iR * (z + 1) * inv_zm1)
      _ = iR * (z + 1) * ((z - 1) * inv_zm1) := by ring
      _ = iR * (z + 1) := by rw [hzm1_inv, mul_one]
  have hx_sub_i : (z - 1) * (x - iR) = 2 * iR := by
    calc (z - 1) * (x - iR) = (z - 1) * x - (z - 1) * iR := by ring
      _ = iR * (z + 1) - (z - 1) * iR := by rw [hx_mul]
      _ = 2 * iR := by ring
  have hx_add_i : (z - 1) * (x + iR) = 2 * iR * z := by
    calc (z - 1) * (x + iR) = (z - 1) * x + (z - 1) * iR := by ring
      _ = iR * (z + 1) + (z - 1) * iR := by rw [hx_mul]
      _ = 2 * iR * z := by ring
  have hx_rel : x + iR = z * (x - iR) := by
    apply hzm1_unit.mul_left_cancel
    calc (z - 1) * (x + iR) = 2 * iR * z := hx_add_i
      _ = z * (2 * iR) := by ring
      _ = z * ((z - 1) * (x - iR)) := by rw [hx_sub_i]
      _ = (z - 1) * (z * (x - iR)) := by ring
  have hx_sub_i_unit : IsUnit (x - iR) := by
    have h2i : IsUnit (2 * iR) := h2R_unit.mul hiR_unit
    rw [← hx_sub_i] at h2i
    exact isUnit_of_mul_isUnit_right h2i
  -- Step 3: Show evaluation φ : ℤ[X] →+* R vanishes on P^2, where P = comap (map red) (span {Gpoly W})
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  let GZ : ℤ[X] := ∑ m ∈ Finset.range ((W + 1) / 2),
    C (((-1 : ℤ) ^ m) * (Nat.choose W (2 * m + 1) : ℤ)) * X ^ (W - (2 * m + 1))
  have hGZ_mod3 : GZ.map (Int.castRingHom (ZMod 3)) = Mo503833R3H2.Gpoly W := by
    dsimp only [GZ, Mo503833R3H2.Gpoly]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.map_neg, Polynomial.map_one]
  have hφ_GZ : φ GZ = 0 := by
    have hc := Mo503833R3H2.cayley_ident_Z9i (R := R) (fun a => by
      calc (3 : R) * (3 * a) = (9 : R) * a := by ring
        _ = 0 := by rw [h9R, zero_mul]) iR hiR_sq W hWodd
    have hev := congrArg (Polynomial.eval x) hc
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X] at hev
    have hrhs : (x + iR) ^ W - (x - iR) ^ W = 0 := by
      rw [hx_rel, mul_pow, hzW, one_mul, sub_self]
    rw [hrhs] at hev
    have hφeq : φ GZ = (GZ.map (Int.castRingHom R)).eval x := by
      rw [Polynomial.eval_map]; rfl
    rw [← hφeq] at hev
    exact (h2R_unit.mul hiR_unit).mul_left_cancel (by rw [mul_zero]; exact hev)
  have hφ_P : ∀ h ∈ Ideal.comap (Polynomial.mapRingHom (Int.castRingHom (ZMod 3)))
      (Ideal.span {Mo503833R3H2.Gpoly W}), ∃ t : R, φ h = 3 * t := by
    intro h hh
    rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, Ideal.mem_span_singleton] at hh
    obtain ⟨Q3, hQ3⟩ := hh
    -- Lift Q3 from (ZMod 3)[X] to ℤ[X]
    let QZ : ℤ[X] := ∑ k ∈ Finset.range (Q3.natDegree + 1), C ((Q3.coeff k).val : ℤ) * X ^ k
    have hQZ_mod3 : QZ.map (Int.castRingHom (ZMod 3)) = Q3 := by
      ext k
      dsimp only [QZ]
      rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      by_cases hk : k < Q3.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
          simp
        · intro j _ hjk; rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [Finset.sum_eq_zero, map_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    have hdiff_mod3 : (h - GZ * QZ).map (Int.castRingHom (ZMod 3)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hGZ_mod3, hQZ_mod3, hQ3, sub_self]
    have hdiv3 : ∃ S : ℤ[X], h - GZ * QZ = C 3 * S := by
      refine ⟨∑ k ∈ Finset.range ((h - GZ * QZ).natDegree + 1),
        C ((h - GZ * QZ).coeff k / 3) * X ^ k, ?_⟩
      ext k
      rw [coeff_C_mul, Polynomial.finsetSum_coeff]
      have hk0 : ((h - GZ * QZ).coeff k : ZMod 3) = 0 := by
        have := congrArg (fun P => P.coeff k) hdiff_mod3
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact this
      have hdvd : (3 : ℤ) ∣ (h - GZ * QZ).coeff k :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hk0
      by_cases hk : k < (h - GZ * QZ).natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
          exact (Int.mul_ediv_cancel' hdvd).symm
        · intro j _ hjk; rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    obtain ⟨S, hS⟩ := hdiv3
    refine ⟨φ S, ?_⟩
    have hh_eq : h = GZ * QZ + C 3 * S := by linear_combination hS
    rw [hh_eq, map_add, map_mul, map_mul, hφ_GZ, zero_mul, zero_add]
    have hC3 : φ (C 3) = 3 := by simp [φ]
    rw [hC3]
  have hφ_P2 : ∀ h ∈ (Ideal.comap (Polynomial.mapRingHom (Int.castRingHom (ZMod 3)))
      (Ideal.span {Mo503833R3H2.Gpoly W})) ^ 2, φ h = 0 := by
    intro h hh
    rw [sq] at hh
    refine Submodule.mul_induction_on hh ?_ ?_
    · intro a ha b hb
      obtain ⟨ta, hta⟩ := hφ_P a ha
      obtain ⟨tb, htb⟩ := hφ_P b hb
      rw [map_mul, hta, htb]
      calc (3 * ta) * (3 * tb) = (9 : R) * (ta * tb) := by ring
        _ = 0 := by rw [h9R, zero_mul]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  have hφF_zero : φ F = 0 := hφ_P2 F hFmem
  -- Step 4: Compute 2 * iR * φ F = (x - iR)^(2^p + 1) * (z * V_p - U_p) ≠ 0 in R
  have hbcR : ∀ n : ℕ,
      let qi := (fun q : ℤ[X] × ℤ[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (X, 1)
      let qR := (fun q : R × R => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (x, 1)
      φ qi.1 = qR.1 ∧ φ qi.2 = qR.2 := by
    intro n
    induction n with
    | zero => simp [φ]
    | succ n ih =>
      simp only [Function.iterate_succ_apply', map_sub, map_pow, map_mul, ih.1, ih.2, and_self]
  obtain ⟨α, β, hu, hv, hdiff⟩ :=
    Mo503833R3H2.uv_closed_form h9R iR z zinv hiR_sq hz_inv x hx_rel p
  set qR := (fun q : R × R => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[p] (x, 1)
  have hφF_eq : φ F = qR.1 - x * qR.2 := by
    dsimp only [F, q]
    rw [map_sub, map_mul, (hbcR p).1, (hbcR p).2]
    have hφX : φ X = x := by simp [φ]
    rw [hφX]
  have h2iF : 2 * iR * φ F = (x - iR) ^ (2 ^ p + 1) * (3 * (β - α)) := by
    rw [hφF_eq]
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    have hne_even : ¬ Even p := Nat.not_even_iff_odd.mpr hodd_p
    have hbaseU_p : Mo503833R3H2.baseU z p = 1 := by simp [Mo503833R3H2.baseU, hne_even]
    have hbaseV_p : Mo503833R3H2.baseV z p = z ^ (2 ^ p) := by simp [Mo503833R3H2.baseV, hne_even]
    have hz2p1 : z * z ^ (2 ^ p) = 1 := by
      rw [← pow_succ', h3W, mul_comm 3 W, pow_mul, hzW, one_pow]
    calc 2 * iR * (qR.1 - x * qR.2)
      _ = (x + iR) * (qR.1 - iR * qR.2) - (x - iR) * (qR.1 + iR * qR.2) := by ring
      _ = (z * (x - iR)) * ((x - iR) ^ (2 ^ p) * z ^ (2 ^ p) * (1 + 3 * β)) -
          (x - iR) * ((x - iR) ^ (2 ^ p) * 1 * (1 + 3 * α)) := by
        rw [hx_rel, hu, hv, hbaseU_p, hbaseV_p]
      _ = (x - iR) ^ (2 ^ p + 1) * ((z * z ^ (2 ^ p)) * (1 + 3 * β) - (1 + 3 * α)) := by
        rw [pow_succ']; ring
      _ = (x - iR) ^ (2 ^ p + 1) * (3 * (β - α)) := by
        rw [hz2p1]; ring
  have h3diff_zero : 3 * (β - α) = 0 := by
    rw [hφF_zero, mul_zero] at h2iF
    exact (hx_sub_i_unit.pow (2 ^ p + 1)).mul_left_cancel (by rw [mul_zero]; exact h2iF.symm)
  -- Rewrite β - α as sum over j ∈ range p
  have hdiff_range : β - α = ∑ j ∈ Finset.range p, (-1 : R) ^ j * (z ^ (2 ^ j) - zinv ^ (2 ^ j)) := by
    rw [hdiff]
    have hIcc_split : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hrange_split : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc_split, Finset.sum_insert (by simp), hrange_split, Finset.sum_insert (by simp)]
    congr 1
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    have hz2p : z ^ (2 ^ p) = zinv := by
      have h1 : z * z ^ (2 ^ p) = z * zinv := by
        rw [← pow_succ', h3W, mul_comm 3 W, pow_mul, hzW, one_pow, hz_inv]
      have hz_u : IsUnit z := ⟨⟨z, zinv, hz_inv, by rw [mul_comm, hz_inv]⟩, rfl⟩
      exact hz_u.mul_left_cancel h1
    have hzinv2p : zinv ^ (2 ^ p) = z := by
      have h1 : zinv * zinv ^ (2 ^ p) = zinv * z := by
        rw [← pow_succ', h3W, mul_comm 3 W, pow_mul]
        have hzinvW : zinv ^ W = 1 := by
          dsimp only [zinv]; rw [← pow_mul, mul_comm, pow_mul, hzW, one_pow]
        rw [hzinvW, one_pow, mul_comm zinv z, hz_inv]
      have hzinv_u : IsUnit zinv := ⟨⟨zinv, z, by rw [mul_comm, hz_inv], hz_inv⟩, rfl⟩
      exact hzinv_u.mul_left_cancel h1
    have hm1p : (-1 : R) ^ p = -1 := by
      obtain ⟨m, hm⟩ := hodd_p
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [hm, pow_succ, pow_mul, hsq, one_pow, one_mul]
    rw [hm1p, hz2p, hzinv2p]
    simp only [pow_zero, pow_one, one_mul]
    ring
  -- Lift 3 * (β - α) to a polynomial P of degree < W in Z9i[X]
  let P : Mo503833R3H2.Z9i[X] :=
    ∑ j ∈ Finset.range p,
      C (3 * (-1 : Mo503833R3H2.Z9i) ^ j) *
        (X ^ (2 ^ j % W) - X ^ (W - 2 ^ j % W))
  have hmkP : mk P = 3 * (β - α) := by
    rw [hdiff_range, Finset.mul_sum]
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hmod_lt : 2 ^ j % W < W := Nat.mod_lt _ (by omega)
    have hz_mod : z ^ (2 ^ j) = z ^ (2 ^ j % W) := by
      conv_lhs => rw [← Nat.div_add_mod (2 ^ j) W, pow_add, pow_mul, hzW, one_pow, one_mul]
    have hzinv_mod : zinv ^ (2 ^ j) = z ^ (W - 2 ^ j % W) := by
      have hmul : z ^ (2 ^ j % W) * z ^ (W - 2 ^ j % W) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmod_lt), hzW]
      have hmul2 : z ^ (2 ^ j % W) * zinv ^ (2 ^ j) = 1 := by
        rw [← hz_mod, ← mul_pow, hz_inv, one_pow]
      have hz_u : IsUnit z := ⟨⟨z, zinv, hz_inv, by rw [mul_comm, hz_inv]⟩, rfl⟩
      have hzu : IsUnit (z ^ (2 ^ j % W)) := hz_u.pow (2 ^ j % W)
      exact hzu.mul_left_cancel (hmul2.trans hmul.symm)
    have hmkC : mk (C (3 * (-1 : Mo503833R3H2.Z9i) ^ j)) = 3 * (-1 : R) ^ j := by
      rw [map_mul, map_pow, map_neg, map_one, map_ofNat]
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
    rw [map_mul, map_sub, map_pow, map_pow, hmkC, hz_mod, hzinv_mod]
    ring
  have hphi_dvd_P : Mo503833R3H2.phiW W ∣ P := by
    have h0 : mk P = 0 := hmkP.trans h3diff_zero
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact Mo503833R3H2.lift_poly_not_dvd hp h3 hW hphi_dvd_P
