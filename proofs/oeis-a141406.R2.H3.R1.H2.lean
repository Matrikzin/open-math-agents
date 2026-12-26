import OMAReductions.R_oeis_a141406_R2_H3_R1

-- Step oeis-a141406.R2.H3.R1.H2: base-range primorial and divisor-count certification for 111 <= m < 500
-- Credit: @Matrikzin

namespace OeisA141406H2

open Finset

private def primes89 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89
]

private def pChunk0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997
]

private def pChunk1 : List ℕ := [
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123,
  1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
  1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
  1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
  1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999
]

private def pChunk2 : List ℕ := [
  2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
  2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
  2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
  2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767,
  2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999
]

private def pChunk3 : List ℕ := [
  3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331,
  3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643,
  3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
  3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989
]

private def pChunk4 : List ℕ := [
  4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
  4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
  4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493,
  4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
  4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999
]

private def pChunk5 : List ℕ := [
  5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
  5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381,
  5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519,
  5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689,
  5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851,
  5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987
]

private def pChunk6 : List ℕ := [
  6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163,
  6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323,
  6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521,
  6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691,
  6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863,
  6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997
]

private def pChunk7 : List ℕ := [
  7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207,
  7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411,
  7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
  7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919
]

private def primes1000 : List ℕ :=
  pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7

private def isPrime89 (n : ℕ) : Bool :=
  decide (2 ≤ n) && primes89.all (fun p => decide (n ≤ p) || decide (n % p ≠ 0))

private lemma primes89_ge_two : ∀ p ∈ primes89, 2 ≤ p := by
  decide +kernel

private lemma prime_lt_90_mem_primes89 : ∀ q : ℕ, q < 90 → Nat.Prime q → q ∈ primes89 := by
  have hcheck : (List.range 90).all (fun q =>
      decide (q ∈ primes89) || decide (q < 2) ||
      ([2, 3, 5, 7] : List ℕ).any (fun d => decide (d < q) && decide (q % d = 0))) = true := by
    decide +kernel
  intro q hq hqp
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with (hmem | hlt2) | ⟨d, hd, hlt, hmod⟩
  · exact hmem
  · have := hqp.two_le; omega
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hqp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma isPrime89_iff {n : ℕ} (hn : n < 7920) : isPrime89 n = true ↔ Nat.Prime n := by
  unfold isPrime89
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hne
    have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
    have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac ^ 2 ≤ n :=
      Nat.minFac_sq_le_self (by omega) (fun hnp => hne hnp.minFac_eq)
    have hq90 : n.minFac < 90 := by nlinarith
    have hmem : n.minFac ∈ primes89 := prime_lt_90_mem_primes89 n.minFac hq90 hqp
    have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall n.minFac hmem with hle | hmod
    · omega
    · exact hmod hdvd
  · intro hp
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    by_cases hle : n ≤ p
    · exact Or.inl hle
    · right
      intro hmod
      have hp2 : 2 ≤ p := primes89_ge_two p hpmem
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private def matchPrimes : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => l.isEmpty
  | k + 1, n, l =>
    if isPrime89 n then
      match l with
      | p :: ps => decide (p = n) && matchPrimes k (n + 1) ps
      | [] => false
    else
      matchPrimes k (n + 1) l

private lemma matchPrimes_sound : ∀ (k n : ℕ) (l : List ℕ),
    matchPrimes k n l = true → l = (List.range' n k).filter isPrime89 := by
  intro k
  induction k with
  | zero =>
    intro n l h
    simp only [matchPrimes, List.isEmpty_iff] at h
    simp [h]
  | succ k ih =>
    intro n l h
    simp only [matchPrimes] at h
    rw [List.range'_succ, List.filter_cons]
    split_ifs at h with hpr
    · simp only [hpr, ↓reduceIte]
      cases l with
      | nil => simp at h
      | cons p ps =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, ih (n + 1) ps h.2]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
      exact ih (n + 1) l h

private lemma matchPrimes_c0 : matchPrimes 1000 0 pChunk0 = true := by
  decide +kernel

private lemma matchPrimes_c1 : matchPrimes 1000 1000 pChunk1 = true := by
  decide +kernel

private lemma matchPrimes_c2 : matchPrimes 1000 2000 pChunk2 = true := by
  decide +kernel

private lemma matchPrimes_c3 : matchPrimes 1000 3000 pChunk3 = true := by
  decide +kernel

private lemma matchPrimes_c4 : matchPrimes 1000 4000 pChunk4 = true := by
  decide +kernel

private lemma matchPrimes_c5 : matchPrimes 1000 5000 pChunk5 = true := by
  decide +kernel

private lemma matchPrimes_c6 : matchPrimes 1000 6000 pChunk6 = true := by
  decide +kernel

private lemma matchPrimes_c7 : matchPrimes 920 7000 pChunk7 = true := by
  decide +kernel

private lemma primes1000_eq_filter :
    primes1000 = (List.range 7920).filter isPrime89 := by
  have h0 := matchPrimes_sound 1000 0 pChunk0 matchPrimes_c0
  have h1 := matchPrimes_sound 1000 1000 pChunk1 matchPrimes_c1
  have h2 := matchPrimes_sound 1000 2000 pChunk2 matchPrimes_c2
  have h3 := matchPrimes_sound 1000 3000 pChunk3 matchPrimes_c3
  have h4 := matchPrimes_sound 1000 4000 pChunk4 matchPrimes_c4
  have h5 := matchPrimes_sound 1000 5000 pChunk5 matchPrimes_c5
  have h6 := matchPrimes_sound 1000 6000 pChunk6 matchPrimes_c6
  have h7 := matchPrimes_sound 920 7000 pChunk7 matchPrimes_c7
  rw [primes1000, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [← List.filter_append]
  have hr : ∀ a b c : ℕ, List.range' a b ++ List.range' (a + b) c = List.range' a (b + c) := by
    intro a b c; simpa using (List.range'_append (s := a) (n := b) (m := c) (step := 1))
  have hcat : List.range' 0 1000 ++ List.range' 1000 1000 ++ List.range' 2000 1000 ++
      List.range' 3000 1000 ++ List.range' 4000 1000 ++ List.range' 5000 1000 ++
      List.range' 6000 1000 ++ List.range' 7000 920 = List.range 7920 := by
    rw [hr 0 1000 1000, hr 0 2000 1000, hr 0 3000 1000, hr 0 4000 1000,
        hr 0 5000 1000, hr 0 6000 1000, hr 0 7000 920, List.range_eq_range']
  rw [hcat]

private lemma primes1000_len : primes1000.length = 1000 := by
  decide +kernel

private lemma primes1000_pairwise_lt : primes1000.Pairwise (· < ·) := by
  rw [primes1000_eq_filter]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma primes1000_mem_iff (n : ℕ) :
    n ∈ primes1000 ↔ n < 7920 ∧ Nat.Prime n := by
  rw [primes1000_eq_filter, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hpr⟩
    exact ⟨hlt, (isPrime89_iff hlt).mp hpr⟩
  · rintro ⟨hlt, hpr⟩
    exact ⟨hlt, (isPrime89_iff hlt).mpr hpr⟩

private lemma primes1000_getElem_eq_nthP (j : ℕ) (hj : j < 1000) :
    Nat.nth Nat.Prime j = primes1000[j]'(by rw [primes1000_len]; exact hj) := by
  have hj' : j < primes1000.length := by rw [primes1000_len]; exact hj
  set p := primes1000[j]'hj'
  have hpmem : p ∈ primes1000 := List.getElem_mem hj'
  obtain ⟨hp7920, hpprime⟩ := (primes1000_mem_iff p).mp hpmem
  have hcount : Nat.count Nat.Prime p = j := by
    rw [Nat.count_eq_card_filter_range]
    have hfin : (Finset.range p).filter Nat.Prime =
        (Finset.range j).image (fun i => primes1000.getD i 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxp, hxpr⟩
        have hxmem : x ∈ primes1000 := (primes1000_mem_iff x).mpr ⟨lt_trans hxp hp7920, hxpr⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxmem
        have hij : i < j := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl _ hxp
          · have := List.pairwise_iff_getElem.mp primes1000_pairwise_lt j i hj' hi hlt
            omega
        exact ⟨i, hij, by simp [List.getD_eq_getElem?_getD, hi]⟩
      · rintro ⟨i, hij, rfl⟩
        have hi : i < primes1000.length := lt_trans hij hj'
        have hget : primes1000.getD i 0 = primes1000[i]'hi := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [hget]
        refine ⟨List.pairwise_iff_getElem.mp primes1000_pairwise_lt i j hi hj' hij, ?_⟩
        exact ((primes1000_mem_iff _).mp (List.getElem_mem hi)).2
    rw [hfin, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have ha' : a < primes1000.length := lt_trans ha hj'
      have hb' : b < primes1000.length := lt_trans hb hj'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
        List.getElem?_eq_getElem hb', Option.getD_some] at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := List.pairwise_iff_getElem.mp primes1000_pairwise_lt a b ha' hb' hlt; omega
      · have := List.pairwise_iff_getElem.mp primes1000_pairwise_lt b a hb' ha' hgt; omega
  rw [← hcount]
  exact Nat.nth_count hpprime

-- Part 2: Ramanujan multiplicative divisor bound tau(k^2)^12 <= 13733708 * 2^470 * k^2

private def smallPrimes : List ℕ := primes1000.take 129

private def eMax (p : ℕ) : ℕ :=
  if p = 2 then 8
  else if p = 3 then 5
  else if p = 5 || p = 7 then 3
  else if p = 11 || p = 13 || p = 17 || p = 19 then 2
  else 1

private def numP (p : ℕ) : ℕ := (2 * eMax p + 1) ^ 12
private def denP (p : ℕ) : ℕ := p ^ (2 * eMax p)

private lemma smallPrimes_local_check :
    smallPrimes.all (fun p =>
      (List.range (eMax p)).all (fun e =>
        decide ((2 * e + 1) ^ 12 * denP p ≤ numP p * p ^ (2 * e))) &&
      decide ((2 * eMax p + 3) ^ 12 ≤ (2 * eMax p + 1) ^ 12 * p ^ 2)) = true := by
  decide +kernel

private lemma local_prime_bound (p : ℕ) (hp : p ∈ smallPrimes) (e : ℕ) :
    (2 * e + 1) ^ 12 * denP p ≤ numP p * p ^ (2 * e) := by
  have h := (List.all_eq_true.mp smallPrimes_local_check) p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hsmall, hstep⟩
  by_cases hlt : e < eMax p
  · exact hsmall e (List.mem_range.mpr hlt)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    clear hlt
    induction t with
    | zero =>
      simp only [Nat.add_zero, numP, denP]
      exact le_refl _
    | succ t ih =>
      set e0 := eMax p
      set x := e0 + t
      have hrat : (2 * x + 3) * (2 * e0 + 1) ≤ (2 * x + 1) * (2 * e0 + 3) := by
        have : e0 ≤ x := Nat.le_add_right e0 t
        nlinarith
      have hpow12 : (2 * x + 3) ^ 12 * (2 * e0 + 1) ^ 12 ≤
          (2 * x + 1) ^ 12 * (2 * e0 + 3) ^ 12 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hrat 12
      have hmul : (2 * x + 3) ^ 12 * (2 * e0 + 1) ^ 12 ≤
          (2 * x + 1) ^ 12 * p ^ 2 * (2 * e0 + 1) ^ 12 := by
        calc (2 * x + 3) ^ 12 * (2 * e0 + 1) ^ 12
          _ ≤ (2 * x + 1) ^ 12 * (2 * e0 + 3) ^ 12 := hpow12
          _ ≤ (2 * x + 1) ^ 12 * ((2 * e0 + 1) ^ 12 * p ^ 2) := Nat.mul_le_mul_left _ hstep
          _ = (2 * x + 1) ^ 12 * p ^ 2 * (2 * e0 + 1) ^ 12 := by
            rw [mul_comm ((2 * e0 + 1) ^ 12) (p ^ 2), ← mul_assoc]
      have hpos : 0 < (2 * e0 + 1) ^ 12 := pow_pos (by omega) 12
      have hinc : (2 * x + 3) ^ 12 ≤ (2 * x + 1) ^ 12 * p ^ 2 :=
        Nat.le_of_mul_le_mul_right hmul hpos
      have h1 : 2 * (e0 + (t + 1)) + 1 = 2 * x + 3 := by omega
      have h2 : 2 * (e0 + (t + 1)) = 2 * x + 2 := by omega
      rw [h1, h2, pow_add]
      calc (2 * x + 3) ^ 12 * denP p
        _ ≤ (2 * x + 1) ^ 12 * p ^ 2 * denP p := Nat.mul_le_mul_right _ hinc
        _ = ((2 * x + 1) ^ 12 * denP p) * p ^ 2 := mul_right_comm _ _ _
        _ ≤ (numP p * p ^ (2 * x)) * p ^ 2 := Nat.mul_le_mul_right _ ih
        _ = numP p * (p ^ (2 * x) * p ^ 2) := mul_assoc _ _ _

private lemma two_mul_add_one_le_three_pow (e : ℕ) : 2 * e + 1 ≤ 3 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    omega

private lemma large_prime_bound (p : ℕ) (hp : 729 ≤ p) (e : ℕ) :
    (2 * e + 1) ^ 12 ≤ p ^ (2 * e) := by
  calc (2 * e + 1) ^ 12
    _ ≤ (3 ^ e) ^ 12 := Nat.pow_le_pow_left (two_mul_add_one_le_three_pow e) 12
    _ = 729 ^ (2 * e) := by
      rw [← pow_mul, show 729 = 3 ^ 6 by decide, ← pow_mul]
      congr 1; ring
    _ ≤ p ^ (2 * e) := Nat.pow_le_pow_left hp (2 * e)

private lemma primes1000_getD_129 : primes1000.getD 129 0 = 733 := by
  decide +kernel

private lemma prime_ge_729_of_not_mem_smallPrimes (p : ℕ) (hp : p.Prime)
    (hnot : p ∉ smallPrimes) : 729 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hmem : p ∈ primes1000 := (primes1000_mem_iff p).mpr ⟨by omega, hp⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  by_cases hi129 : i < 129
  · apply hnot
    have : primes1000[i]'hi ∈ primes1000.take 129 := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [primes1000_len]; omega, ?_⟩
      simp
    exact this
  · have h129 : 129 < primes1000.length := by rw [primes1000_len]; omega
    have h733 : primes1000[129]'h129 = 733 := by
      have hg := primes1000_getD_129
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h129, Option.getD_some] at hg
      exact hg
    have hge : primes1000[129]'h129 ≤ primes1000[i]'hi := by
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hi129) with rfl | hlti
      · exact le_refl _
      · exact le_of_lt (List.pairwise_iff_getElem.mp primes1000_pairwise_lt 129 i h129 hi hlti)
    omega

private def shiftAmt (bits v : ℕ) : ℕ :=
  let b := Nat.log2 v + 1
  if b > bits then b - bits else 0

private def checkM12 : List ℕ → ℕ → ℕ → Bool
  | [], r_hi, r_sh => decide (r_hi = 13733708) && decide (r_sh = 470)
  | p :: ps, r_hi, r_sh =>
    let q := (r_hi * numP p + denP p - 1) / denP p
    let s := shiftAmt 24 q
    let r_hi' := (q + 2 ^ s - 1) / 2 ^ s
    checkM12 ps r_hi' (r_sh + s)

private lemma ceil_div_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  rw [mul_comm]
  omega

private lemma denP_pos (p : ℕ) (hp : 0 < p) : 0 < denP p := by
  unfold denP
  exact pow_pos hp _

private lemma smallPrimes_pos : ∀ p ∈ smallPrimes, 0 < p := by
  decide +kernel

private def M12_const : ℕ := 13733708 * 2 ^ 470

private lemma checkM12_sound : ∀ (ps : List ℕ) (r_hi r_sh : ℕ),
    (∀ p ∈ ps, 0 < p) →
    checkM12 ps r_hi r_sh = true →
    r_hi * 2 ^ r_sh * (ps.map numP).prod ≤ M12_const * (ps.map denP).prod := by
  intro ps
  induction ps with
  | nil =>
    intro r_hi r_sh _ h
    simp only [checkM12, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [M12_const, h.1, h.2]
  | cons p ps ih =>
    intro r_hi r_sh hpos h
    simp only [checkM12] at h
    set q := (r_hi * numP p + denP p - 1) / denP p
    set s := shiftAmt 24 q
    set r_hi' := (q + 2 ^ s - 1) / 2 ^ s
    have hden_pos : 0 < denP p := denP_pos p (hpos p List.mem_cons_self)
    have hstep1 : r_hi * numP p ≤ q * denP p := ceil_div_mul_ge _ _ hden_pos
    have hstep2 : q ≤ r_hi' * 2 ^ s := ceil_div_mul_ge q (2 ^ s) (pow_pos (by decide) s)
    have hrec := ih r_hi' (r_sh + s) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) h
    simp only [List.map_cons, List.prod_cons]
    calc r_hi * 2 ^ r_sh * (numP p * (ps.map numP).prod)
      _ = (r_hi * numP p) * 2 ^ r_sh * (ps.map numP).prod := by ring
      _ ≤ (q * denP p) * 2 ^ r_sh * (ps.map numP).prod := by gcongr
      _ ≤ ((r_hi' * 2 ^ s) * denP p) * 2 ^ r_sh * (ps.map numP).prod := by gcongr
      _ = (r_hi' * 2 ^ (r_sh + s) * (ps.map numP).prod) * denP p := by rw [pow_add]; ring
      _ ≤ (M12_const * (ps.map denP).prod) * denP p := Nat.mul_le_mul_right _ hrec
      _ = M12_const * (denP p * (ps.map denP).prod) := by ring

private lemma checkM12_true : checkM12 smallPrimes 1 0 = true := by
  decide +kernel

private lemma smallPrimes_nodup : smallPrimes.Nodup :=
  (primes1000_pairwise_lt.take).imp (fun h => ne_of_lt h)

private lemma list_prod_toFinset_map {l : List ℕ} (h : l.Nodup) (f : ℕ → ℕ) :
    ∏ p ∈ l.toFinset, f p = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using h.1), List.map_cons, List.prod_cons, ih h.2]

private lemma M12_finset_bound :
    ∏ p ∈ smallPrimes.toFinset, numP p ≤
      M12_const * ∏ p ∈ smallPrimes.toFinset, denP p := by
  have h := checkM12_sound smallPrimes 1 0 smallPrimes_pos checkM12_true
  simp only [pow_zero, mul_one, one_mul] at h
  rw [list_prod_toFinset_map smallPrimes_nodup numP, list_prod_toFinset_map smallPrimes_nodup denP]
  exact h

private lemma tau_sq_bound_aux (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hS_loc : ∀ p ∈ S, ∀ e : ℕ, (2 * e + 1) ^ 12 * denP p ≤ numP p * p ^ (2 * e))
    (hS_out : ∀ p : ℕ, p.Prime → p ∉ S → ∀ e : ℕ, (2 * e + 1) ^ 12 ≤ p ^ (2 * e))
    (hS_pos : ∀ p ∈ S, 0 < denP p)
    (hS_M : ∏ p ∈ S, numP p ≤ M12_const * ∏ p ∈ S, denP p) :
    ((k * k).divisors.card) ^ 12 ≤ M12_const * (k * k) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hkk0 : k * k ≠ 0 := mul_ne_zero hk0 hk0
  have hcard : (k * k).divisors.card = ∏ p ∈ k.primeFactors, (2 * k.factorization p + 1) := by
    rw [Nat.card_divisors hkk0]
    have hsupp : (k * k).primeFactors = k.primeFactors := by
      rw [Nat.primeFactors_mul hk0 hk0, Finset.union_idempotent]
    rw [hsupp]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply, two_mul]
  have hkk_eq : k * k = ∏ p ∈ k.primeFactors, p ^ (2 * k.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hk0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [← h1]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [two_mul, pow_add]
  set T : Finset ℕ := k.primeFactors \ S
  have hdisj : Disjoint S T := Finset.disjoint_sdiff
  have hsub : k.primeFactors ⊆ S ∪ T := by
    intro p hp
    by_cases hps : p ∈ S
    · exact Finset.mem_union_left _ hps
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hps⟩)
  have htau_le : ((k * k).divisors.card) ^ 12 =
      (∏ p ∈ S, (2 * k.factorization p + 1) ^ 12) *
      (∏ p ∈ T, (2 * k.factorization p + 1) ^ 12) := by
    rw [hcard, ← Finset.prod_pow, ← Finset.prod_union hdisj]
    refine Finset.prod_subset hsub fun p _ hpnot => ?_
    have h0 : k.factorization p = 0 := by
      rw [← Nat.support_factorization] at hpnot
      exact Finsupp.notMem_support_iff.mp hpnot
    simp [h0]
  have hkk_split : k * k =
      (∏ p ∈ S, p ^ (2 * k.factorization p)) *
      (∏ p ∈ T, p ^ (2 * k.factorization p)) := by
    rw [hkk_eq, ← Finset.prod_union hdisj]
    refine Finset.prod_subset hsub fun p _ hpnot => ?_
    have h0 : k.factorization p = 0 := by
      rw [← Nat.support_factorization] at hpnot
      exact Finsupp.notMem_support_iff.mp hpnot
    simp [h0]
  have hS_bound : (∏ p ∈ S, (2 * k.factorization p + 1) ^ 12) * (∏ p ∈ S, denP p) ≤
      (∏ p ∈ S, numP p) * (∏ p ∈ S, p ^ (2 * k.factorization p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun p hp => hS_loc p hp (k.factorization p)
  have hT_bound : (∏ p ∈ T, (2 * k.factorization p + 1) ^ 12) ≤
      (∏ p ∈ T, p ^ (2 * k.factorization p)) := by
    refine Finset.prod_le_prod' fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    exact hS_out p (Nat.prime_of_mem_primeFactors hp.1) hp.2 (k.factorization p)
  have hden_pos : 0 < ∏ p ∈ S, denP p := Finset.prod_pos hS_pos
  have hcomb : ((k * k).divisors.card) ^ 12 * (∏ p ∈ S, denP p) ≤
      (M12_const * (k * k)) * (∏ p ∈ S, denP p) := by
    rw [htau_le, hkk_split]
    calc ((∏ p ∈ S, (2 * k.factorization p + 1) ^ 12) * (∏ p ∈ T, (2 * k.factorization p + 1) ^ 12)) *
          (∏ p ∈ S, denP p)
      _ = ((∏ p ∈ S, (2 * k.factorization p + 1) ^ 12) * (∏ p ∈ S, denP p)) *
          (∏ p ∈ T, (2 * k.factorization p + 1) ^ 12) := by ring
      _ ≤ ((∏ p ∈ S, numP p) * (∏ p ∈ S, p ^ (2 * k.factorization p))) *
          (∏ p ∈ T, p ^ (2 * k.factorization p)) := Nat.mul_le_mul hS_bound hT_bound
      _ = (∏ p ∈ S, numP p) *
          ((∏ p ∈ S, p ^ (2 * k.factorization p)) * (∏ p ∈ T, p ^ (2 * k.factorization p))) := by ring
      _ ≤ (M12_const * (∏ p ∈ S, denP p)) *
          ((∏ p ∈ S, p ^ (2 * k.factorization p)) * (∏ p ∈ T, p ^ (2 * k.factorization p))) :=
        Nat.mul_le_mul_right _ hS_M
      _ = (M12_const *
          ((∏ p ∈ S, p ^ (2 * k.factorization p)) * (∏ p ∈ T, p ^ (2 * k.factorization p)))) *
          (∏ p ∈ S, denP p) := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hden_pos

private lemma tau_sq_bound (k : ℕ) (hk : 0 < k) :
    ((k * k).divisors.card) ^ 12 ≤ M12_const * (k * k) :=
  tau_sq_bound_aux smallPrimes.toFinset k hk
    (fun p hp e => local_prime_bound p (List.mem_toFinset.mp hp) e)
    (fun p hpr hnot e => large_prime_bound p
      (prime_ge_729_of_not_mem_smallPrimes p hpr (fun hm => hnot (List.mem_toFinset.mpr hm))) e)
    (fun p hp => denP_pos p (smallPrimes_pos p (List.mem_toFinset.mp hp)))
    M12_finset_bound

-- Part 3: Dyadic running bounds for A_m, C_m, P_{2m+2} for 0 <= m < 500

private def normLo (val sh : ℕ) : ℕ × ℕ :=
  let s := shiftAmt 20 val
  (val / 2 ^ s, sh + s)

private def normHi (val sh : ℕ) : ℕ × ℕ :=
  let s := shiftAmt 20 val
  ((val + 2 ^ s - 1) / 2 ^ s, sh + s)

private lemma normLo_le (val sh : ℕ) :
    (normLo val sh).1 * 2 ^ (normLo val sh).2 ≤ val * 2 ^ sh := by
  simp only [normLo]
  set s := shiftAmt 20 val
  rw [pow_add, mul_comm (2 ^ sh) (2 ^ s), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self val (2 ^ s))

private lemma normHi_ge (val sh : ℕ) :
    val * 2 ^ sh ≤ (normHi val sh).1 * 2 ^ (normHi val sh).2 := by
  simp only [normHi]
  set s := shiftAmt 20 val
  rw [pow_add, mul_comm (2 ^ sh) (2 ^ s), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (ceil_div_mul_ge val (2 ^ s) (pow_pos (by decide) s))

private def checkStep (m a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh : ℕ) : Bool :=
  let ok222 := if m = 110 then decide (p_sh ≤ 1944) && decide (p_hi < 2 ^ (1944 - p_sh)) else true
  let okM :=
    if 111 ≤ m then
      let logA_ub := 20 + a_hsh
      let lhs_m := (16 * (logA_ub + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 13733708 * p_hi
      let lhs_e := 6 * c_sh + 470 + p_sh
      let rhs_m := (a_lo * 1000 ^ 2) ^ 6
      let rhs_e := 6 * (a_sh + 4 * m)
      decide (a_hi ≤ 2 ^ 20) &&
      (if lhs_e ≤ rhs_e then
        decide (lhs_m ≤ rhs_m * 2 ^ (rhs_e - lhs_e))
      else
        decide (lhs_m * 2 ^ (lhs_e - rhs_e) ≤ rhs_m))
    else true
  ok222 && okM

private def checkLoop : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, [], _, _, _, _, _, _, _, _ => true
  | m, pe :: po :: rest, a_lo, a_sh, a_hi, a_hsh, c_hi, c_sh, p_hi, p_sh =>
    if !checkStep m a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh then false
    else
      match rest with
      | [] => true
      | pe2 :: po2 :: _ =>
        let (a_lo', a_sh') := normLo (a_lo * pe) a_sh
        let (a_hi', a_hsh') := normHi (a_hi * pe) a_hsh
        let (c_hi', c_sh') := normHi (c_hi * po) c_sh
        let (p_hi', p_sh') := normHi (p_hi * (pe2 * po2)) p_sh
        checkLoop (m + 1) rest a_lo' a_sh' a_hi' a_hsh' c_hi' c_sh' p_hi' p_sh'
      | _ => false
  | _, _, _, _, _, _, _, _, _, _ => false

private lemma checkLoop_true :
    checkLoop 0 primes1000 1 0 1 0 1 0 6 0 = true := by
  decide +kernel

private lemma checkStep_p222 {a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh : ℕ}
    (h : checkStep 110 a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh = true) :
    p_hi * 2 ^ p_sh < 2 ^ 1944 := by
  simp only [checkStep, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h.1 with ⟨hle, hlt⟩
  calc p_hi * 2 ^ p_sh
    _ < 2 ^ (1944 - p_sh) * 2 ^ p_sh := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by decide) p_sh)
    _ = 2 ^ 1944 := by rw [← pow_add, Nat.sub_add_cancel hle]

private lemma checkStep_m {m a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh : ℕ}
    (hm : 111 ≤ m)
    (h : checkStep m a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh = true) :
    a_hi ≤ 2 ^ 20 ∧
    (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 13733708 * p_hi *
      2 ^ (6 * c_sh + 470 + p_sh) ≤
    (a_lo * 1000 ^ 2) ^ 6 * 2 ^ (6 * (a_sh + 4 * m)) := by
  simp only [checkStep, hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2.1, ?_⟩
  have hcmp := h.2.2
  split_ifs at hcmp with hle
  · simp only [decide_eq_true_eq] at hcmp
    calc _ ≤ (a_lo * 1000 ^ 2) ^ 6 * 2 ^ (6 * (a_sh + 4 * m) - (6 * c_sh + 470 + p_sh)) *
            2 ^ (6 * c_sh + 470 + p_sh) := Nat.mul_le_mul_right _ hcmp
      _ = (a_lo * 1000 ^ 2) ^ 6 * 2 ^ (6 * (a_sh + 4 * m)) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  · simp only [decide_eq_true_eq] at hcmp
    have hge : 6 * (a_sh + 4 * m) ≤ 6 * c_sh + 470 + p_sh := Nat.le_of_not_ge hle
    have hpow : 2 ^ (6 * c_sh + 470 + p_sh) =
        2 ^ ((6 * c_sh + 470 + p_sh) - 6 * (a_sh + 4 * m)) * 2 ^ (6 * (a_sh + 4 * m)) := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    calc _ = (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 13733708 * p_hi *
            2 ^ ((6 * c_sh + 470 + p_sh) - 6 * (a_sh + 4 * m)) * 2 ^ (6 * (a_sh + 4 * m)) := by
          rw [hpow]; ring
      _ ≤ (a_lo * 1000 ^ 2) ^ 6 * 2 ^ (6 * (a_sh + 4 * m)) := Nat.mul_le_mul_right _ hcmp

private noncomputable def A_seq (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i)
private noncomputable def C_seq (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i + 1)
private noncomputable def P_seq (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, Nat.nth Nat.Prime j

private lemma checkLoop_sound :
    ∀ (r : ℕ) (m : ℕ) (l : List ℕ) (a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh : ℕ),
      l = primes1000.drop (2 * m) →
      m + r = 500 →
      0 < r →
      a_lo * 2 ^ a_sh ≤ A_seq m →
      A_seq m ≤ a_hi * 2 ^ a_hsh →
      C_seq m ≤ c_hi * 2 ^ c_sh →
      P_seq (2 * m + 2) ≤ p_hi * 2 ^ p_sh →
      checkLoop m l a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh = true →
      (m ≤ 110 → P_seq 222 < 2 ^ 1944) ∧
      (∀ t : ℕ, m ≤ t → t < 500 → 111 ≤ t →
        ∃ a_lo' a_sh' a_hi' a_hsh' c_hi' c_sh' p_hi' p_sh' : ℕ,
          a_lo' * 2 ^ a_sh' ≤ A_seq t ∧
          A_seq t ≤ a_hi' * 2 ^ a_hsh' ∧
          C_seq t ≤ c_hi' * 2 ^ c_sh' ∧
          P_seq (2 * t + 2) ≤ p_hi' * 2 ^ p_sh' ∧
          checkStep t a_lo' a_sh' a_hi' a_hsh' c_hi' c_sh' p_hi' p_sh' = true) := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hr; omega
  | succ r ih =>
    intro m l a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh hl hmr _ halo hahi hchi hphi hloop
    have hm500 : m < 500 := by omega
    have h2m : 2 * m < primes1000.length := by rw [primes1000_len]; omega
    have h2m1 : 2 * m + 1 < primes1000.length := by rw [primes1000_len]; omega
    have hdrop : l = primes1000[2 * m]'h2m :: primes1000[2 * m + 1]'h2m1 ::
        primes1000.drop (2 * m + 2) := by
      rw [hl, List.drop_eq_getElem_cons h2m, List.drop_eq_getElem_cons h2m1]
    rw [hdrop] at hloop
    simp only [checkLoop] at hloop
    have hstep : checkStep m a_lo a_sh a_hi a_hsh c_hi c_sh p_hi p_sh = true := by
      by_contra hf
      simp [hf] at hloop
    simp only [hstep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
    by_cases hr0 : r = 0
    · subst hr0
      have hm499 : m = 499 := by omega
      subst hm499
      refine ⟨fun h => by omega, fun t ht1 ht2 ht111 => ?_⟩
      have htm : t = 499 := by omega
      subst htm
      exact ⟨a_lo, a_sh, a_hi, a_hsh, c_hi, c_sh, p_hi, p_sh, halo, hahi, hchi, hphi, hstep⟩
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have h2m2 : 2 * m + 2 < primes1000.length := by rw [primes1000_len]; omega
      have h2m3 : 2 * m + 3 < primes1000.length := by rw [primes1000_len]; omega
      have hdrop2 : primes1000.drop (2 * m + 2) =
          primes1000[2 * m + 2]'h2m2 :: primes1000[2 * m + 3]'h2m3 ::
          primes1000.drop (2 * m + 4) := by
        rw [List.drop_eq_getElem_cons h2m2, List.drop_eq_getElem_cons h2m3]
      rw [hdrop2] at hloop
      dsimp only at hloop
      set pe := primes1000[2 * m]'h2m
      set po := primes1000[2 * m + 1]'h2m1
      set pe2 := primes1000[2 * m + 2]'h2m2
      set po2 := primes1000[2 * m + 3]'h2m3
      have hpe : Nat.nth Nat.Prime (2 * m) = pe := primes1000_getElem_eq_nthP (2 * m) (by omega)
      have hpo : Nat.nth Nat.Prime (2 * m + 1) = po := primes1000_getElem_eq_nthP (2 * m + 1) (by omega)
      have hpe2 : Nat.nth Nat.Prime (2 * m + 2) = pe2 := primes1000_getElem_eq_nthP (2 * m + 2) (by omega)
      have hpo2 : Nat.nth Nat.Prime (2 * m + 3) = po2 := primes1000_getElem_eq_nthP (2 * m + 3) (by omega)
      have hA_succ : A_seq (m + 1) = A_seq m * pe := by
        simp only [A_seq, Finset.prod_range_succ, hpe]
      have hC_succ : C_seq (m + 1) = C_seq m * po := by
        simp only [C_seq, Finset.prod_range_succ, hpo]
      have hP_succ : P_seq (2 * (m + 1) + 2) = P_seq (2 * m + 2) * (pe2 * po2) := by
        have h1 : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
        rw [h1]
        simp only [P_seq, Finset.prod_range_succ, hpe2, hpo2]
        ring
      have halo' : (normLo (a_lo * pe) a_sh).1 * 2 ^ (normLo (a_lo * pe) a_sh).2 ≤ A_seq (m + 1) := by
        calc _ ≤ (a_lo * pe) * 2 ^ a_sh := normLo_le _ _
          _ = (a_lo * 2 ^ a_sh) * pe := by ring
          _ ≤ A_seq m * pe := Nat.mul_le_mul_right pe halo
          _ = A_seq (m + 1) := hA_succ.symm
      have hahi' : A_seq (m + 1) ≤ (normHi (a_hi * pe) a_hsh).1 * 2 ^ (normHi (a_hi * pe) a_hsh).2 := by
        calc A_seq (m + 1) = A_seq m * pe := hA_succ
          _ ≤ (a_hi * 2 ^ a_hsh) * pe := Nat.mul_le_mul_right pe hahi
          _ = (a_hi * pe) * 2 ^ a_hsh := by ring
          _ ≤ _ := normHi_ge _ _
      have hchi' : C_seq (m + 1) ≤ (normHi (c_hi * po) c_sh).1 * 2 ^ (normHi (c_hi * po) c_sh).2 := by
        calc C_seq (m + 1) = C_seq m * po := hC_succ
          _ ≤ (c_hi * 2 ^ c_sh) * po := Nat.mul_le_mul_right po hchi
          _ = (c_hi * po) * 2 ^ c_sh := by ring
          _ ≤ _ := normHi_ge _ _
      have hphi' : P_seq (2 * (m + 1) + 2) ≤
          (normHi (p_hi * (pe2 * po2)) p_sh).1 * 2 ^ (normHi (p_hi * (pe2 * po2)) p_sh).2 := by
        calc P_seq (2 * (m + 1) + 2) = P_seq (2 * m + 2) * (pe2 * po2) := hP_succ
          _ ≤ (p_hi * 2 ^ p_sh) * (pe2 * po2) := Nat.mul_le_mul_right _ hphi
          _ = (p_hi * (pe2 * po2)) * 2 ^ p_sh := by ring
          _ ≤ _ := normHi_ge _ _
      have hrec := ih (m + 1) (primes1000.drop (2 * (m + 1)))
        (normLo (a_lo * pe) a_sh).1 (normLo (a_lo * pe) a_sh).2
        (normHi (a_hi * pe) a_hsh).1 (normHi (a_hi * pe) a_hsh).2
        (normHi (c_hi * po) c_sh).1 (normHi (c_hi * po) c_sh).2
        (normHi (p_hi * (pe2 * po2)) p_sh).1 (normHi (p_hi * (pe2 * po2)) p_sh).2
        rfl (by omega) hrpos halo' hahi' hchi' hphi'
        (by
          have h2eq : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2eq, hdrop2]
          exact hloop)
      refine ⟨fun hm110 => ?_, fun t ht1 ht2 ht111 => ?_⟩
      · rcases eq_or_lt_of_le hm110 with rfl | hlt
        · exact lt_of_le_of_lt hphi (checkStep_p222 hstep)
        · exact hrec.1 (by omega)
      · rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact ⟨a_lo, a_sh, a_hi, a_hsh, c_hi, c_sh, p_hi, p_sh, halo, hahi, hchi, hphi, hstep⟩
        · exact hrec.2 t (by omega) ht2 ht111

private lemma P_seq_2 : P_seq 2 = 6 := by
  simp only [P_seq, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  norm_num

end OeisA141406H2

theorem OMA.solution : OMA.R_oeis_a141406_R2_H3_R1.H2 := by
  have hall := OeisA141406H2.checkLoop_sound 500 0 OeisA141406H2.primes1000
    1 0 1 0 1 0 6 0
    (by simp) (by omega) (by omega)
    (by simp [OeisA141406H2.A_seq])
    (by simp [OeisA141406H2.A_seq])
    (by simp [OeisA141406H2.C_seq])
    (by simp [OeisA141406H2.P_seq_2])
    OeisA141406H2.checkLoop_true
  refine ⟨hall.1 (by omega), ?_⟩
  intro k m hk hm111 hm500 hkk htau
  obtain ⟨a_lo, a_sh, a_hi, a_hsh, c_hi, c_sh, p_hi, p_sh, halo, hahi, hchi, hphi, hstep⟩ :=
    hall.2 m (by omega) hm500 hm111
  obtain ⟨hahi20, hmain⟩ := OeisA141406H2.checkStep_m hm111 hstep
  set A := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i)
  set C := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i + 1)
  set τ := (k * k).divisors.card
  change a_lo * 2 ^ a_sh ≤ A at halo
  change A ≤ a_hi * 2 ^ a_hsh at hahi
  change C ≤ c_hi * 2 ^ c_sh at hchi
  have hlogA : Nat.log 2 A ≤ 20 + a_hsh := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hA_le : A ≤ 2 ^ (20 + a_hsh) := by
        calc A ≤ a_hi * 2 ^ a_hsh := hahi
          _ ≤ 2 ^ 20 * 2 ^ a_hsh := Nat.mul_le_mul_right _ hahi20
          _ = 2 ^ (20 + a_hsh) := (pow_add 2 20 a_hsh).symm
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (le_trans (Nat.pow_log_le_self 2 hA0) hA_le)
  have htau_plus : 1000 * (τ + 1) ≤ 1001 * τ := by omega
  have htau12 : τ ^ 12 ≤ OeisA141406H2.M12_const * (p_hi * 2 ^ p_sh) := by
    calc τ ^ 12 ≤ OeisA141406H2.M12_const * (k * k) := OeisA141406H2.tau_sq_bound k hk
      _ ≤ OeisA141406H2.M12_const * OeisA141406H2.P_seq (2 * m + 2) := Nat.mul_le_mul_left _ hkk
      _ ≤ OeisA141406H2.M12_const * (p_hi * 2 ^ p_sh) := Nat.mul_le_mul_left _ hphi
  have hpow6 : (16 * (Nat.log 2 A + 1) ^ 2 * C * (τ + 1) ^ 2 * 1000 ^ 2) ^ 6 ≤
      (A * 16 ^ m * 1000 ^ 2) ^ 6 := by
    have hstep1 : 16 * (Nat.log 2 A + 1) ^ 2 * C * (τ + 1) ^ 2 * 1000 ^ 2 ≤
        16 * (20 + a_hsh + 1) ^ 2 * (c_hi * 2 ^ c_sh) * (1001 * τ) ^ 2 := by
      have h1 : (τ + 1) ^ 2 * 1000 ^ 2 ≤ (1001 * τ) ^ 2 := by
        rw [← mul_pow, mul_comm (τ + 1) 1000]
        exact Nat.pow_le_pow_left htau_plus 2
      have h2 : (Nat.log 2 A + 1) ^ 2 ≤ (20 + a_hsh + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hlogA 1) 2
      calc 16 * (Nat.log 2 A + 1) ^ 2 * C * (τ + 1) ^ 2 * 1000 ^ 2
        _ = (16 * (Nat.log 2 A + 1) ^ 2 * C) * ((τ + 1) ^ 2 * 1000 ^ 2) := by ring
        _ ≤ (16 * (20 + a_hsh + 1) ^ 2 * (c_hi * 2 ^ c_sh)) * (1001 * τ) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h2) hchi) h1
        _ = 16 * (20 + a_hsh + 1) ^ 2 * (c_hi * 2 ^ c_sh) * (1001 * τ) ^ 2 := by ring
    set E470 : ℕ := 2 ^ 470
    have hM12_eq : OeisA141406H2.M12_const = 13733708 * E470 := rfl
    have hpow_comb : 2 ^ (6 * c_sh) * E470 * 2 ^ p_sh = 2 ^ (6 * c_sh + 470 + p_sh) := by
      simp only [E470, ← pow_add]
    calc (16 * (Nat.log 2 A + 1) ^ 2 * C * (τ + 1) ^ 2 * 1000 ^ 2) ^ 6
      _ ≤ (16 * (20 + a_hsh + 1) ^ 2 * (c_hi * 2 ^ c_sh) * (1001 * τ) ^ 2) ^ 6 :=
        Nat.pow_le_pow_left hstep1 6
      _ = (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 2 ^ (6 * c_sh) * τ ^ 12 := by
        rw [show 6 * c_sh = c_sh * 6 by ring, pow_mul]; ring
      _ ≤ (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 2 ^ (6 * c_sh) *
          (OeisA141406H2.M12_const * (p_hi * 2 ^ p_sh)) := Nat.mul_le_mul_left _ htau12
      _ = (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 13733708 * p_hi *
          (2 ^ (6 * c_sh) * E470 * 2 ^ p_sh) := by rw [hM12_eq]; ring
      _ = (16 * (20 + a_hsh + 1) ^ 2 * c_hi * 1001 ^ 2) ^ 6 * 13733708 * p_hi *
          2 ^ (6 * c_sh + 470 + p_sh) := by rw [hpow_comb]
      _ ≤ (a_lo * 1000 ^ 2) ^ 6 * 2 ^ (6 * (a_sh + 4 * m)) := hmain
      _ = (a_lo * 2 ^ a_sh * 16 ^ m * 1000 ^ 2) ^ 6 := by
        have h16 : (16 : ℕ) ^ m = 2 ^ (4 * m) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
        rw [h16, show 6 * (a_sh + 4 * m) = (a_sh + 4 * m) * 6 by ring, pow_mul, pow_add]
        ring
      _ ≤ (A * 16 ^ m * 1000 ^ 2) ^ 6 := by
        refine Nat.pow_le_pow_left ?_ 6
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ halo)
  have hmul : 16 * (Nat.log 2 A + 1) ^ 2 * C * (τ + 1) ^ 2 * 1000 ^ 2 ≤ A * 16 ^ m * 1000 ^ 2 :=
    (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp hpow6
  exact Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 1000 ^ 2)
