import OMAReductions.R_oeis_a065382_R2

-- Step oeis-a065382.R2.H1: hypothesis H1 of reduction oeis-a065382.R2
-- Credit: @Matrikzin

namespace OeisA065382H1

private def noDivUpTo (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 1 => (decide (n < (d + 1) * (d + 1)) || decide (n % (d + 1) ≠ 0)) && noDivUpTo n d

private lemma noDivUpTo_sound (n k : ℕ) (h : noDivUpTo n k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k → d * d ≤ n → n % d ≠ 0 := by
  induction k with
  | zero => intro d hd hdk; omega
  | succ k ih =>
    cases k with
    | zero => intro d hd hdk; omega
    | succ k' =>
      simp only [noDivUpTo, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      intro d hd hdk hsq
      by_cases hEq : d = k' + 2
      · subst hEq
        rcases h.1 with hlt | hne
        · exact absurd hsq (Nat.not_le.mpr hlt)
        · exact hne
      · exact ih h.2 d hd (by omega) hsq

private lemma prime_of_check (n : ℕ) (h2 : 2 ≤ n) (hlt : n < 12100)
    (hc : noDivUpTo n 109 = true) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
  have h1 : m ≤ n / m ∨ n / m ≤ m := le_total m (n / m)
  rcases h1 with hle | hle
  · have hsq : m * m ≤ n := by
      calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle
        _ = n := Nat.mul_div_cancel' hdvd
    have hm109 : m ≤ 109 := by
      by_contra! hgt
      have : 110 * 110 ≤ m * m := Nat.mul_le_mul hgt hgt
      omega
    exact noDivUpTo_sound n 109 hc m hm2 hm109 hsq (Nat.mod_eq_zero_of_dvd hdvd)
  · have hd2 : 2 ≤ n / m := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      by_contra hlt2
      have : n / m ≤ 1 := by omega
      have : m * (n / m) ≤ m * 1 := Nat.mul_le_mul_left m this
      omega
    have hsq : (n / m) * (n / m) ≤ n := by
      calc (n / m) * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right (n / m) hle
        _ = n := Nat.mul_div_cancel' hdvd
    have hq109 : n / m ≤ 109 := by
      by_contra! hgt
      have : 110 * 110 ≤ (n / m) * (n / m) := Nat.mul_le_mul hgt hgt
      omega
    have hqdvd : n / m ∣ n := Nat.div_dvd_of_dvd hdvd
    exact noDivUpTo_sound n 109 hc (n / m) hd2 hq109 hsq (Nat.mod_eq_zero_of_dvd hqdvd)

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 12100) && noDivUpTo n 109

private lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_check n h.1.1 h.1.2 h.2

private def chainStep (a b : ℕ) : Bool :=
  decide (a < b) && decide ((b - a) * (b - a - 1) ≤ 2 * a)

private def chainOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => chainStep a b && chainOk (b :: t)

private def primeChain : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 23, 29, 37, 43, 47,
  53, 61, 71, 83, 89, 101, 113, 127, 139, 151, 167, 181,
  199, 211, 229, 241, 263, 283, 307, 331, 353, 379, 401, 421,
  449, 479, 509, 541, 571, 601, 631, 661, 691, 727, 761, 797,
  829, 863, 887, 929, 971, 1013, 1051, 1097, 1129, 1171, 1217, 1259,
  1307, 1327, 1373, 1423, 1471, 1523, 1571, 1627, 1669, 1723, 1777, 1831,
  1889, 1949, 2011, 2069, 2131, 2179, 2243, 2309, 2377, 2441, 2503, 2557,
  2621, 2693, 2753, 2819, 2887, 2963, 3037, 3109, 3187, 3259, 3331, 3413,
  3491, 3571, 3643, 3727, 3803, 3889, 3967, 4051, 4139, 4229, 4297, 4373,
  4463, 4549, 4643, 4733, 4817, 4909, 5003, 5101, 5197, 5297, 5399, 5503,
  5591, 5693, 5791, 5897, 5987, 6091, 6199, 6301, 6397, 6491, 6599, 6709,
  6823, 6917, 7027, 7129, 7247, 7351, 7459, 7577, 7699, 7823, 7937, 8059,
  8179, 8297, 8423, 8543, 8669, 8783, 8893, 9013, 9137, 9257, 9391, 9521,
  9649, 9787, 9923, 10061, 10193, 10333, 10477, 10613, 10753, 10891, 11027, 11173,
  11321, 11471, 11621, 11743, 11887
]

private theorem primeChain_primes : primeChain.all isPrimeB = true := by
  decide +kernel

private theorem primeChain_ok : chainOk primeChain = true := by
  decide +kernel

private lemma exists_next_in_chain : ∀ (a : ℕ) (t : List ℕ),
    (a :: t).all isPrimeB = true →
    chainOk (a :: t) = true →
    ∀ p : ℕ, a ≤ p → p < (a :: t).getLast (List.cons_ne_nil a t) →
    ∃ b : ℕ, b.Prime ∧ p < b ∧ (b - p) * (b - p - 1) ≤ 2 * p
  | a, [], _, _, p, hap, hlt => by
      simp at hlt
      omega
  | a, c :: t, hpr, hok, p, hap, hlt => by
      simp only [List.all_cons, Bool.and_eq_true] at hpr
      simp only [chainOk, chainStep, Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases hpc : p < c
      · refine ⟨c, isPrimeB_sound c hpr.2.1, hpc, ?_⟩
        have hd : c - p ≤ c - a := by omega
        have hd1 : c - p - 1 ≤ c - a - 1 := by omega
        calc (c - p) * (c - p - 1) ≤ (c - a) * (c - a - 1) := Nat.mul_le_mul hd hd1
          _ ≤ 2 * a := hok.1.2
          _ ≤ 2 * p := by omega
      · have hcp : c ≤ p := by omega
        have hlast : (a :: c :: t).getLast (List.cons_ne_nil a (c :: t)) =
            (c :: t).getLast (List.cons_ne_nil c t) := rfl
        rw [hlast] at hlt
        exact exists_next_in_chain c t (by simp only [List.all_cons, Bool.and_eq_true]; exact hpr.2)
          hok.2 p hcp hlt

theorem exists_next_prime (p : ℕ) (hp2 : 2 ≤ p) (hplt : p < 11887) :
    ∃ b : ℕ, b.Prime ∧ p < b ∧ (b - p) * (b - p - 1) ≤ 2 * p := by
  have hlast : (2 :: primeChain.tail).getLast (List.cons_ne_nil 2 primeChain.tail) = 11887 := by
    decide +kernel
  exact exists_next_in_chain 2 primeChain.tail primeChain_primes primeChain_ok p hp2 (hlast ▸ hplt)

end OeisA065382H1

theorem OMA.solution : OMA.R_oeis_a065382_R2.H1 := by
  intro p q hp hq hpq hno _ hle
  by_contra! hgt
  have hp_bound : p < 11887 := by
    have h1 : (q - p) * (q - p - 1) ≤ 154 * 153 :=
      Nat.mul_le_mul hle (by omega)
    omega
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨b, hb, hpb, hbg⟩ := OeisA065382H1.exists_next_prime p hp2 hp_bound
  have hqb : q ≤ b := by
    by_contra! hlt
    exact hno b hpb hlt hb
  have hd : q - p ≤ b - p := by omega
  have hd1 : q - p - 1 ≤ b - p - 1 := by omega
  have hmul : (q - p) * (q - p - 1) ≤ (b - p) * (b - p - 1) := Nat.mul_le_mul hd hd1
  omega
