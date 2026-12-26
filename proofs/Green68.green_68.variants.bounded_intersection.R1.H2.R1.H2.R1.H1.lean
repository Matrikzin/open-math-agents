import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1

/-! Proof of `Green68.green_68.variants.bounded_intersection.R1.H2.R1.H2.R1.H1`:
affine Bezout bound `≤ d^2` via linear-algebra rank-nullity on `K[X, Y]_{≤ N}`,
followed by greedy selection of `m` points per curve with distinct abscissas and ordinates,
extended to a single permutation `f : Equiv.Perm (ZMod p)`.
Credit: @Matrikzin -/

namespace Green68H1

open Green68 MvPolynomial Finset
open scoped Classical

section Bezout

variable {K : Type*} [Field K]

private noncomputable def monomFinset (N : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 + p.2 ≤ N)).image
    (fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2])

private lemma mem_monomFinset_iff {N : ℕ} {m : Fin 2 →₀ ℕ} :
    m ∈ monomFinset N ↔ m 0 + m 1 ≤ N := by
  unfold monomFinset
  simp only [mem_image, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab⟩, rfl⟩
    simpa using hab
  · intro h
    refine ⟨(m 0, m 1), ⟨⟨by omega, by omega⟩, h⟩, ?_⟩
    ext i
    fin_cases i <;> simp

private lemma card_pairs_le (N : ℕ) :
    (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 + p.2 ≤ N)).card =
      (N + 1) * (N + 2) / 2 := by
  induction N with
  | zero => decide
  | succ N ih =>
    let S (k : ℕ) := ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 ≤ k)
    let D := (Finset.range (N + 2)).image (fun i => (i, N + 1 - i))
    have hdisj : Disjoint (S N) D := by
      rw [Finset.disjoint_left]
      intro p hpS hpD
      simp only [S, mem_filter, mem_product, mem_range] at hpS
      simp only [D, mem_image, mem_range] at hpD
      rcases hpD with ⟨i, hi, rfl⟩
      omega
    have hunion : S (N + 1) = S N ∪ D := by
      ext ⟨a, b⟩
      simp only [S, D, mem_union, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ N
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hDcard : D.card = N + 2 := by
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_range]
    change (S (N + 1)).card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hDcard]
    have heven : 2 ∣ (N + 1) * (N + 2) := (Nat.even_mul_succ_self (N + 1)).two_dvd
    have hmul : (N + 1 + 1) * (N + 1 + 2) = (N + 1) * (N + 2) + 2 * (N + 2) := by ring
    omega

private lemma card_monomFinset (N : ℕ) : (monomFinset N).card = (N + 1) * (N + 2) / 2 := by
  unfold monomFinset
  rw [Finset.card_image_of_injective]
  · exact card_pairs_le N
  · intro p q h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at h0 h1
    exact Prod.ext h0 h1

private lemma totalDegree_le_iff_support_subset {N : ℕ} {f : MvPolynomial (Fin 2) K} :
    f.totalDegree ≤ N ↔ f.support ⊆ monomFinset N := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  constructor
  · intro h m hm
    rw [mem_monomFinset_iff]
    have hm' := h m hm
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  · intro h m hm
    have hm' := mem_monomFinset_iff.mp (h hm)
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega

private noncomputable def V (K : Type*) [Field K] (N : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  MvPolynomial.restrictTotalDegree (Fin 2) K N

private lemma mem_V_iff {N : ℕ} {f : MvPolynomial (Fin 2) K} :
    f ∈ V K N ↔ f.totalDegree ≤ N :=
  MvPolynomial.mem_restrictTotalDegree _ _ _

private noncomputable def equivV (K : Type*) [Field K] (N : ℕ) :
    V K N ≃ₗ[K] (monomFinset N → K) :=
  { toFun := fun f m => f.1.coeff m.1
    invFun := fun c => ⟨∑ m : monomFinset N, MvPolynomial.monomial m.1 (c m), by
      rw [mem_V_iff, totalDegree_le_iff_support_subset]
      intro m hm
      have hmem := Finset.mem_of_subset MvPolynomial.support_sum hm
      rcases Finset.mem_biUnion.mp hmem with ⟨x, _, hmx⟩
      have heq := MvPolynomial.support_monomial_subset hmx
      rw [Finset.mem_singleton] at heq
      rw [heq]
      exact x.2⟩
    map_add' := fun f g => by ext m; simp
    map_smul' := fun r f => by ext m; simp
    left_inv := fun f => by
      apply Subtype.ext
      ext m
      dsimp only
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ monomFinset N
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro x _ hx
          rw [if_neg]
          intro h
          exact hx (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · symm
          by_contra hne
          exact hm (totalDegree_le_iff_support_subset.mp (mem_V_iff.mp f.2)
            (MvPolynomial.mem_support_iff.mpr hne))
        · intro x _
          rw [if_neg]
          intro h
          exact hm (h ▸ x.2)
    right_inv := fun c => by
      ext m
      dsimp only
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro h
        exact hx (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h }

private lemma finite_V (K : Type*) [Field K] (N : ℕ) : Module.Finite K (V K N) :=
  Module.Finite.equiv (equivV K N).symm

private lemma finrank_V (K : Type*) [Field K] (N : ℕ) :
    Module.finrank K (V K N) = (N + 1) * (N + 2) / 2 := by
  rw [(equivV K N).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_monomFinset]

private lemma totalDegree_mul_eq {A B : MvPolynomial (Fin 2) K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul A B)
  let a := A.totalDegree
  let b := B.totalDegree
  have hAtop : MvPolynomial.homogeneousComponent a A ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup A.support (MvPolynomial.support_nonempty.mpr hA)
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdm : m.degree = a := hdeg.symm
    have hc : (MvPolynomial.homogeneousComponent a A).coeff m = A.coeff m := by
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdm]
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc.symm
  have hBtop : MvPolynomial.homogeneousComponent b B ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup B.support (MvPolynomial.support_nonempty.mpr hB)
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdm : m.degree = b := hdeg.symm
    have hc : (MvPolynomial.homogeneousComponent b B).coeff m = B.coeff m := by
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdm]
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc.symm
  have hprod_ne : MvPolynomial.homogeneousComponent a A * MvPolynomial.homogeneousComponent b B ≠ 0 :=
    mul_ne_zero hAtop hBtop
  have hcomp : MvPolynomial.homogeneousComponent (a + b) (A * B) =
      MvPolynomial.homogeneousComponent a A * MvPolynomial.homogeneousComponent b B := by
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hdm : m.degree = a + b
    · rw [if_pos hdm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x.1 + x.2 = m := by simpa using hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1.degree = a
      · have hx2 : x.2.degree = b := by
          have hadd : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree x.1 x.2
          rw [hx'] at hadd; omega
        rw [if_pos hx1, if_pos hx2]
      · rw [if_neg hx1, zero_mul]
        by_cases hA0 : A.coeff x.1 = 0
        · rw [hA0, zero_mul]
        · by_cases hB0 : B.coeff x.2 = 0
          · rw [hB0, mul_zero]
          · exfalso
            have hle1 : x.1.degree ≤ a :=
              Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
                (MvPolynomial.mem_support_iff.mpr hA0)
            have hle2 : x.2.degree ≤ b :=
              Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
                (MvPolynomial.mem_support_iff.mpr hB0)
            have hadd : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree x.1 x.2
            rw [hx'] at hadd; omega
    · rw [if_neg hdm]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = m := by simpa using hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hx1 hx2
      · exfalso
        have hadd : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree x.1 x.2
        rw [hx'] at hadd; omega
      · simp
      · simp
      · simp
  rw [← hcomp] at hprod_ne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hc : (MvPolynomial.homogeneousComponent (a + b) (A * B)).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  split_ifs at hc with heq
  · rw [← heq]
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
      (MvPolynomial.mem_support_iff.mpr hc)
  · exact absurd rfl hc

private lemma exists_lagrange (Z : Finset (Fin 2 → K)) (z : Fin 2 → K) (_hz : z ∈ Z) :
    ∃ L : MvPolynomial (Fin 2) K, L.totalDegree ≤ Z.card ∧
      eval z L = 1 ∧ ∀ w ∈ Z, w ≠ z → eval w L = 0 := by
  have hfac : ∀ w ∈ Z.erase z, ∃ P : MvPolynomial (Fin 2) K,
      P.totalDegree ≤ 1 ∧ eval z P = 1 ∧ eval w P = 0 := by
    intro w hw
    have hne : w ≠ z := (Finset.mem_erase.mp hw).1
    have hex : ∃ i : Fin 2, w i ≠ z i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    let P : MvPolynomial (Fin 2) K :=
      (MvPolynomial.X i - MvPolynomial.C (w i)) * MvPolynomial.C ((z i - w i)⁻¹)
    refine ⟨P, ?_, ?_, ?_⟩
    · calc P.totalDegree
          ≤ (MvPolynomial.X i - MvPolynomial.C (w i)).totalDegree +
              (MvPolynomial.C ((z i - w i)⁻¹) : MvPolynomial (Fin 2) K).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ max (MvPolynomial.X i : MvPolynomial (Fin 2) K).totalDegree
              (MvPolynomial.C (w i) : MvPolynomial (Fin 2) K).totalDegree + 0 := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_right (MvPolynomial.totalDegree_sub _ _) 0
        _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    · simp only [P, map_mul, map_sub, eval_X, eval_C]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hi.symm)
    · simp only [P, map_mul, map_sub, eval_X, eval_C, sub_self, zero_mul]
  choose Pf hPf using hfac
  let L : MvPolynomial (Fin 2) K := ∏ w ∈ (Z.erase z).attach, Pf w.1 w.2
  refine ⟨L, ?_, ?_, ?_⟩
  · calc L.totalDegree
        ≤ ∑ w ∈ (Z.erase z).attach, (Pf w.1 w.2).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _w ∈ (Z.erase z).attach, 1 := Finset.sum_le_sum fun w _ => (hPf w.1 w.2).1
      _ = (Z.erase z).card := by simp
      _ ≤ Z.card := Finset.card_erase_le
  · simp only [L, map_prod]
    exact Finset.prod_eq_one fun w _ => (hPf w.1 w.2).2.1
  · intro w hw hne
    simp only [L, map_prod]
    have hmem : ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩⟩ ∈ (Z.erase z).attach := Finset.mem_attach _ _
    exact Finset.prod_eq_zero hmem (hPf w (Finset.mem_erase.mpr ⟨hne, hw⟩)).2.2

private lemma bezout_affine {d : ℕ} {F G : MvPolynomial (Fin 2) K}
    (hFir : Irreducible F) (hGir : Irreducible G) (hAssoc : ¬ Associated F G)
    (hFd : F.totalDegree ≤ d) (hGd : G.totalDegree ≤ d)
    (Z : Finset (Fin 2 → K)) (hZ : ∀ x ∈ Z, eval x F = 0 ∧ eval x G = 0) :
    Z.card ≤ d ^ 2 := by
  let d₁ := F.totalDegree
  let d₂ := G.totalDegree
  let N := Z.card + d₁ + d₂
  let ev : V K N →ₗ[K] (Z → K) :=
    { toFun := fun f z => eval z.1 f.1
      map_add' := fun f g => by ext z; simp
      map_smul' := fun c f => by ext z; simp }
  have hev_surj : Function.Surjective ev := by
    intro φ
    have hL : ∀ z : Z, ∃ L : MvPolynomial (Fin 2) K,
        L.totalDegree ≤ Z.card ∧ eval z.1 L = 1 ∧ ∀ w ∈ Z, w ≠ z.1 → eval w L = 0 :=
      fun z => exists_lagrange Z z.1 z.2
    choose L hL using hL
    let P : MvPolynomial (Fin 2) K := ∑ z : Z, MvPolynomial.C (φ z) * L z
    have hPmem : P ∈ V K N := by
      rw [mem_V_iff]
      calc P.totalDegree
          ≤ (Finset.univ : Finset Z).sup (fun z => (MvPolynomial.C (φ z) * L z).totalDegree) :=
            MvPolynomial.totalDegree_finsetSum _ _
        _ ≤ N := by
            rw [Finset.sup_le_iff]
            intro z _
            calc (MvPolynomial.C (φ z) * L z).totalDegree
                ≤ (MvPolynomial.C (φ z) : MvPolynomial (Fin 2) K).totalDegree + (L z).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
              _ ≤ 0 + Z.card := by rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left (hL z).1 0
              _ ≤ N := by omega
    refine ⟨⟨P, hPmem⟩, ?_⟩
    ext w
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, P, map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single w]
    · rw [(hL w).2.1, mul_one]
    · intro z _ hzw
      rw [(hL z).2.2 w.1 w.2 (fun h => hzw (Subtype.ext h.symm)), mul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  let φ : (V K (N - d₁) × V K (N - d₂)) →ₗ[K] V K N :=
    { toFun := fun p => ⟨p.1.1 * F + p.2.1 * G, by
        rw [mem_V_iff]
        calc (p.1.1 * F + p.2.1 * G).totalDegree
            ≤ max (p.1.1 * F).totalDegree (p.2.1 * G).totalDegree := MvPolynomial.totalDegree_add _ _
          _ ≤ N := max_le
              ((MvPolynomial.totalDegree_mul _ _).trans (by
                have h1 := mem_V_iff.mp p.1.2; dsimp [d₁, N] at *; omega))
              ((MvPolynomial.totalDegree_mul _ _).trans (by
                have h2 := mem_V_iff.mp p.2.2; dsimp [d₂, N] at *; omega))⟩
      map_add' := fun p q => by apply Subtype.ext; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
      map_smul' := fun c p => by apply Subtype.ext; simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add, smul_mul_assoc] }
  have hrange_le : LinearMap.range φ ≤ LinearMap.ker ev := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext z
    simp only [ev, φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, Pi.zero_apply]
    rw [(hZ z.1 z.2).1, (hZ z.1 z.2).2, mul_zero, mul_zero, add_zero]
  let ψ : V K (N - d₁ - d₂) →ₗ[K] LinearMap.ker φ :=
    { toFun := fun C => ⟨(⟨C.1 * G, by
        rw [mem_V_iff]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have hC := mem_V_iff.mp C.2; dsimp [d₁, d₂, N] at *; omega)⟩,
        ⟨-(C.1 * F), by
        rw [mem_V_iff, MvPolynomial.totalDegree_neg]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have hC := mem_V_iff.mp C.2; dsimp [d₁, d₂, N] at *; omega)⟩), by
        rw [LinearMap.mem_ker]
        apply Subtype.ext; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero]; ring⟩
      map_add' := fun C₁ C₂ => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_mul, neg_add]
      map_smul' := fun c C => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_mul_assoc, smul_neg] }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨A, B⟩, hker⟩
    rw [LinearMap.mem_ker] at hker
    have heq : A.1 * F + B.1 * G = 0 := congrArg Subtype.val hker
    have hGdvd : G ∣ A.1 * F := ⟨-B.1, by linear_combination heq⟩
    have hGprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hGir
    have hGdvdA : G ∣ A.1 := by
      rcases hGprime.dvd_or_dvd hGdvd with h | h
      · exact h
      · exfalso
        exact hAssoc (hGir.associated_of_dvd hFir h).symm
    obtain ⟨C, hC⟩ := hGdvdA
    have hB : B.1 = -(C * F) := by
      have hGne : G ≠ 0 := hGir.ne_zero
      have h1 : (B.1 + C * F) * G = 0 := by
        calc (B.1 + C * F) * G = C * G * F + B.1 * G := by ring
          _ = A.1 * F + B.1 * G := by rw [hC]; ring
          _ = 0 := heq
      have h2 := (mul_eq_zero.mp h1).resolve_right hGne
      linear_combination h2
    have hCmem : C ∈ V K (N - d₁ - d₂) := by
      rw [mem_V_iff]
      by_cases hC0 : C = 0
      · simp [hC0]
      · have hdeg := totalDegree_mul_eq hC0 hGir.ne_zero
        have hAdeg := mem_V_iff.mp A.2
        rw [mul_comm C G, ← hC] at hdeg
        dsimp [d₁, d₂, N] at *
        omega
    refine ⟨⟨C, hCmem⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; dsimp [ψ]; rw [hC, mul_comm]
    · apply Subtype.ext; dsimp [ψ]; exact hB.symm
  have : Module.Finite K (V K N) := finite_V K N
  have : Module.Finite K (V K (N - d₁)) := finite_V K (N - d₁)
  have : Module.Finite K (V K (N - d₂)) := finite_V K (N - d₂)
  have : Module.Finite K (V K (N - d₁ - d₂)) := finite_V K (N - d₁ - d₂)
  have hfin_ev : Module.finrank K (LinearMap.range ev) + Module.finrank K (LinearMap.ker ev) =
      Module.finrank K (V K N) := LinearMap.finrank_range_add_finrank_ker ev
  have hfin_range_ev : Module.finrank K (LinearMap.range ev) = Z.card := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hfin_φ : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
      Module.finrank K (V K (N - d₁)) + Module.finrank K (V K (N - d₂)) :=
    (LinearMap.finrank_range_add_finrank_ker φ).trans Module.finrank_prod
  have hfin_ker_φ : Module.finrank K (LinearMap.ker φ) ≤ Module.finrank K (V K (N - d₁ - d₂)) := by
    have h1 := LinearMap.finrank_range_le ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top] at h1
    exact h1
  have hfin_range_le : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (LinearMap.ker ev) :=
    Submodule.finrank_mono hrange_le
  rw [finrank_V] at hfin_ev
  rw [finrank_V, finrank_V] at hfin_φ
  rw [finrank_V] at hfin_ker_φ
  have he1 : 2 ∣ (N + 1) * (N + 2) := (Nat.even_mul_succ_self (N + 1)).two_dvd
  have he2 : 2 ∣ (N - d₁ + 1) * (N - d₁ + 2) := (Nat.even_mul_succ_self (N - d₁ + 1)).two_dvd
  have he3 : 2 ∣ (N - d₂ + 1) * (N - d₂ + 2) := (Nat.even_mul_succ_self (N - d₂ + 1)).two_dvd
  have he4 : 2 ∣ (N - d₁ - d₂ + 1) * (N - d₁ - d₂ + 2) := (Nat.even_mul_succ_self (N - d₁ - d₂ + 1)).two_dvd
  have halg : (N + 1) * (N + 2) + (N - d₁ - d₂ + 1) * (N - d₁ - d₂ + 2) =
      (N - d₁ + 1) * (N - d₁ + 2) + (N - d₂ + 1) * (N - d₂ + 2) + 2 * (d₁ * d₂) := by
    have hsub1 : N - d₁ = Z.card + d₂ := by dsimp [N]; omega
    have hsub2 : N - d₂ = Z.card + d₁ := by dsimp [N]; omega
    have hsub12 : N - d₁ - d₂ = Z.card := by dsimp [N]; omega
    rw [hsub12, hsub1, hsub2]
    dsimp [N]
    ring
  have hZle : Z.card ≤ d₁ * d₂ := by omega
  calc Z.card ≤ d₁ * d₂ := hZle
    _ ≤ d * d := Nat.mul_le_mul hFd hGd
    _ = d ^ 2 := by ring

end Bezout

section Greedy

private lemma horizontal_bound {p k : ℕ} [Fact p.Prime] {A : Finset (Fin 2 → ZMod p)}
    (hA : MeetsLinesInAtMost k A) (b : ZMod p) :
    (A.filter fun a => a 1 = b).card ≤ k := by
  have h := OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.CapSets.slope_bound
    hA 0 b
  simpa using h

private lemma greedy_select {p k : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (hA : MeetsLinesInAtMost k A)
    (B' : MvPolynomial (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
    (hB'A : ∀ F, B' F ⊆ A)
    (l : List (MvPolynomial (Fin 2) (ZMod p)))
    (hcard : ∀ F ∈ l, l.length * (2 * k) < (B' F).card) :
    ∃ pts : List (MvPolynomial (Fin 2) (ZMod p) × (Fin 2 → ZMod p)),
      pts.map Prod.fst = l ∧
      (∀ e ∈ pts, e.2 ∈ B' e.1) ∧
      (pts.map (fun e => e.2 0)).Nodup ∧
      (pts.map (fun e => e.2 1)).Nodup := by
  induction l with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons F t ih =>
    have hcard_t : ∀ G ∈ t, t.length * (2 * k) < (B' G).card := by
      intro G hG
      have h1 := hcard G (List.mem_cons_of_mem F hG)
      simp only [List.length_cons] at h1
      nlinarith
    obtain ⟨pts, hmap, hmem, hnod0, hnod1⟩ := ih hcard_t
    have hlen : pts.length = t.length := by
      simpa using congrArg List.length hmap
    let xs : Finset (ZMod p) := (pts.map (fun e => e.2 0)).toFinset
    let ys : Finset (ZMod p) := (pts.map (fun e => e.2 1)).toFinset
    let bad0 := (B' F).filter (fun q => q 0 ∈ xs)
    let bad1 := (B' F).filter (fun q => q 1 ∈ ys)
    have hbad0 : bad0.card ≤ t.length * k := by
      have hsub : bad0 ⊆ xs.biUnion (fun x => A.filter (fun q => q 0 = x)) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        exact Finset.mem_biUnion.mpr ⟨q 0, hq.2, Finset.mem_filter.mpr ⟨hB'A F hq.1, rfl⟩⟩
      calc bad0.card
          ≤ (xs.biUnion (fun x => A.filter (fun q => q 0 = x))).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ xs, (A.filter (fun q => q 0 = x)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ xs, k := Finset.sum_le_sum fun x _ =>
            OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.CapSets.vertical_bound hA x
        _ = xs.card * k := by simp
        _ ≤ t.length * k := Nat.mul_le_mul_right k (by
            calc xs.card ≤ (pts.map (fun e => e.2 0)).length := List.toFinset_card_le _
              _ = t.length := by simp [hlen])
    have hbad1 : bad1.card ≤ t.length * k := by
      have hsub : bad1 ⊆ ys.biUnion (fun y => A.filter (fun q => q 1 = y)) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        exact Finset.mem_biUnion.mpr ⟨q 1, hq.2, Finset.mem_filter.mpr ⟨hB'A F hq.1, rfl⟩⟩
      calc bad1.card
          ≤ (ys.biUnion (fun y => A.filter (fun q => q 1 = y))).card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ ys, (A.filter (fun q => q 1 = y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ ys, k := Finset.sum_le_sum fun y _ => horizontal_bound hA y
        _ = ys.card * k := by simp
        _ ≤ t.length * k := Nat.mul_le_mul_right k (by
            calc ys.card ≤ (pts.map (fun e => e.2 1)).length := List.toFinset_card_le _
              _ = t.length := by simp [hlen])
    have hFcard : (t.length + 1) * (2 * k) < (B' F).card := by
      simpa using hcard F (List.mem_cons_self ..)
    have hrem : (bad0 ∪ bad1).card < (B' F).card := by
      calc (bad0 ∪ bad1).card ≤ bad0.card + bad1.card := Finset.card_union_le _ _
        _ ≤ t.length * k + t.length * k := Nat.add_le_add hbad0 hbad1
        _ < (B' F).card := by nlinarith
    obtain ⟨q, hqB, hqnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hrem
    have hq0 : q 0 ∉ pts.map (fun e => e.2 0) := by
      intro h
      exact hqnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqB, List.mem_toFinset.mpr h⟩))
    have hq1 : q 1 ∉ pts.map (fun e => e.2 1) := by
      intro h
      exact hqnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqB, List.mem_toFinset.mpr h⟩))
    refine ⟨(F, q) :: pts, ?_, ?_, ?_, ?_⟩
    · simp [hmap]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hqB
      · exact hmem e he'
    · exact List.nodup_cons.mpr ⟨hq0, hnod0⟩
    · exact List.nodup_cons.mpr ⟨hq1, hnod1⟩

private lemma exists_perm_of_nodup_lists {α : Type*} [Fintype α] [DecidableEq α]
    (xs ys : List α) (hlen : xs.length = ys.length) (hxs : xs.Nodup) (hys : ys.Nodup) :
    ∃ f : Equiv.Perm α, ∀ i (hi : i < xs.length), f (xs[i]) = ys[i]'(hlen ▸ hi) := by
  let X : Finset α := xs.toFinset
  let Y : Finset α := ys.toFinset
  have hXcard : X.card = xs.length := List.toFinset_card_of_nodup hxs
  have hYcard : Y.card = ys.length := List.toFinset_card_of_nodup hys
  let e1 : Fin xs.length ≃ {a : α // a ∈ X} :=
    { toFun := fun i => ⟨xs[i.1], List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
      invFun := fun a => ⟨xs.idxOf a.1, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp a.2)⟩
      left_inv := fun i => by ext; exact List.Nodup.idxOf_getElem hxs i.1 i.2
      right_inv := fun a => by
        ext; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp a.2)) }
  let e2 : Fin ys.length ≃ {a : α // a ∈ Y} :=
    { toFun := fun i => ⟨ys[i.1], List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
      invFun := fun a => ⟨ys.idxOf a.1, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp a.2)⟩
      left_inv := fun i => by ext; exact List.Nodup.idxOf_getElem hys i.1 i.2
      right_inv := fun a => by
        ext; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp a.2)) }
  let gXY : {a : α // a ∈ X} ≃ {a : α // a ∈ Y} :=
    (e1.symm.trans (finCongr hlen)).trans e2
  have hcomp_card : Fintype.card {a : α // a ∉ X} = Fintype.card {a : α // a ∉ Y} := by
    have h1 := Fintype.card_subtype_compl (fun a : α => a ∈ X)
    have h2 := Fintype.card_subtype_compl (fun a : α => a ∈ Y)
    simp only [Fintype.card_coe] at h1 h2
    omega
  let gComp : {a : α // a ∉ X} ≃ {a : α // a ∉ Y} := Fintype.equivOfCardEq hcomp_card
  let f : Equiv.Perm α :=
    ((Equiv.sumCompl (fun a : α => a ∈ X)).symm.trans
      (Equiv.sumCongr gXY gComp)).trans
      (Equiv.sumCompl (fun a : α => a ∈ Y))
  refine ⟨f, fun i hi => ?_⟩
  have hmem : xs[i] ∈ X := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hsymm : (Equiv.sumCompl (fun a : α => a ∈ X)).symm (xs[i]) = Sum.inl ⟨xs[i], hmem⟩ := by
    apply (Equiv.sumCompl (fun a : α => a ∈ X)).injective
    simp
  change (Equiv.sumCompl (fun a : α => a ∈ Y))
    ((Equiv.sumCongr gXY gComp) ((Equiv.sumCompl (fun a : α => a ∈ X)).symm (xs[i]))) = _
  rw [hsymm]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (gXY (e1 ⟨i, hi⟩)).1 = ys[i]'(hlen ▸ hi)
  simp [gXY, e2]

end Greedy

end Green68H1

theorem OMA.solution :
    OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.H1 := by
  classical
  intro p hp k d m A hA S hPair hS
  have hB' : ∀ F : MvPolynomial (Fin 2) (ZMod p),
      ∃ B' : Finset (Fin 2 → ZMod p), B' ⊆ A ∧
        (F ∈ S → S.card * m * (2 * k) < B'.card ∧
          ∀ x ∈ B', MvPolynomial.eval x F = 0 ∧
            ∀ G ∈ S, G ≠ F → MvPolynomial.eval x G ≠ 0) := by
    intro F
    by_cases hFS : F ∈ S
    · obtain ⟨hFir, hFd, B, hBA, hBcard, hBeval⟩ := hS F hFS
      let bad := (S.erase F).biUnion (fun G => B.filter (fun x => MvPolynomial.eval x G = 0))
      let B' := B \ bad
      refine ⟨B', Finset.sdiff_subset.trans hBA, fun _ => ⟨?_, ?_⟩⟩
      · have hbad : bad.card ≤ S.card * d ^ 2 := by
          calc bad.card
              ≤ ∑ G ∈ S.erase F, (B.filter (fun x => MvPolynomial.eval x G = 0)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _G ∈ S.erase F, d ^ 2 := by
                refine Finset.sum_le_sum fun G hG => ?_
                have hGS : G ∈ S := (Finset.mem_erase.mp hG).2
                have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
                obtain ⟨hGir, hGd, _⟩ := hS G hGS
                exact Green68H1.bezout_affine hFir hGir (hPair hFS hGS hGF.symm) hFd hGd _
                  (fun x hx => ⟨hBeval x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
            _ = (S.erase F).card * d ^ 2 := by simp
            _ ≤ S.card * d ^ 2 := Nat.mul_le_mul_right _ Finset.card_erase_le
        have hsdiff : B.card - bad.card ≤ B'.card := Finset.le_card_sdiff bad B
        omega
      · intro x hx
        have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
        have hxnb : x ∉ bad := (Finset.mem_sdiff.mp hx).2
        refine ⟨hBeval x hxB, fun G hGS hGF hzero => ?_⟩
        exact hxnb (Finset.mem_biUnion.mpr ⟨G, Finset.mem_erase.mpr ⟨hGF, hGS⟩,
          Finset.mem_filter.mpr ⟨hxB, hzero⟩⟩)
    · exact ⟨∅, Finset.empty_subset A, fun h => absurd h hFS⟩
  choose B' hB'A hB'prop using hB'
  let l : List (MvPolynomial (Fin 2) (ZMod p)) := S.toList.flatMap (fun F => List.replicate m F)
  have hlen_l : l.length = S.card * m := by
    simp [l, List.length_flatMap, Finset.length_toList]
  have hcard_l : ∀ F ∈ l, l.length * (2 * k) < (B' F).card := by
    intro F hFl
    have hFS : F ∈ S := by
      simp only [l, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hFl
      rcases hFl with ⟨G, hGS, _, rfl⟩
      exact hGS
    rw [hlen_l]
    exact (hB'prop F hFS).1
  obtain ⟨pts, hmap, hmem, hnod0, hnod1⟩ :=
    Green68H1.greedy_select A hA B' hB'A l hcard_l
  let xs := pts.map (fun e => e.2 0)
  let ys := pts.map (fun e => e.2 1)
  have hxy_len : xs.length = ys.length := by simp [xs, ys]
  obtain ⟨f, hf⟩ := Green68H1.exists_perm_of_nodup_lists xs ys hxy_len hnod0 hnod1
  have hf_pts : ∀ e ∈ pts, f (e.2 0) = e.2 1 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < xs.length := by simpa [xs] using hi
    have hfi := hf i hi'
    simpa [xs, ys] using hfi
  let X : MvPolynomial (Fin 2) (ZMod p) → Finset (ZMod p) :=
    fun F => ((pts.filter (fun e => decide (e.1 = F))).map (fun e => e.2 0)).toFinset
  refine ⟨f, X, fun F hFS => ⟨?_, ?_⟩⟩
  · have hnod_sub : ((pts.filter (fun e => decide (e.1 = F))).map (fun e => e.2 0)).Nodup := by
      exact hnod0.sublist ((List.filter_sublist).map _)
    rw [List.toFinset_card_of_nodup hnod_sub, List.length_map]
    have hcnt : (pts.filter (fun e => decide (e.1 = F))).length = l.count F := by
      rw [← hmap, List.count_eq_length_filter, List.filter_map, List.length_map]
      rfl
    rw [hcnt]
    have hcnt_flat : ∀ (L : List (MvPolynomial (Fin 2) (ZMod p))), L.Nodup → F ∈ L →
        (L.flatMap (fun G => List.replicate m G)).count F = m := by
      intro L hnod hmem
      induction L with
      | nil => cases hmem
      | cons G t ih =>
        rw [List.nodup_cons] at hnod
        simp only [List.flatMap_cons, List.count_append]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have h0 : (t.flatMap (fun G => List.replicate m G)).count F = 0 := by
            rw [List.count_eq_zero]
            intro h
            rcases List.mem_flatMap.mp h with ⟨G, hGt, hFG⟩
            rw [List.mem_replicate] at hFG
            exact hnod.1 (hFG.2 ▸ hGt)
          simp [h0]
        · have hGF : G ≠ F := fun h => hnod.1 (h ▸ ht)
          simp [List.count_replicate, hGF, ih hnod.2 ht]
    exact hcnt_flat S.toList S.nodup_toList (Finset.mem_toList.mpr hFS)
  · intro x hx
    simp only [X, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with ⟨e, ⟨hepts, rfl⟩, rfl⟩
    have hpt_eq : ![e.2 0, f (e.2 0)] = e.2 := by
      ext i
      fin_cases i
      · simp
      · simp [hf_pts e hepts]
    rw [hpt_eq]
    have heB' : e.2 ∈ B' e.1 := hmem e hepts
    exact ⟨hB'A e.1 heB', (hB'prop e.1 hFS).2 e.2 heB'⟩
