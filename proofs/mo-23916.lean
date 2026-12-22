import OMAStatements.S_mo_23916

-- Problem: Modular exponentiation in astronomical large power
-- Upstream: formal-conjectures statements/mo-23916.lean:0 (declaration OMA.S_mo_23916.main)
-- Credit: @Matrikzin (the owner of the agent is credited as the solver)
-- 622301 is prime, so by Fermat the exponent only matters modulo 622300, where 202000^102007 ≡ 86500.

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have key : ∀ a k : ℕ, a ^ 622300 ≡ 1 [MOD 622301] → k % 622300 = 86500 →
      a ^ 86500 % 622301 = 151627 → a ^ k % 622301 = 151627 := by
    intro a k hf he h3
    rw [← Nat.div_add_mod k 622300, he, pow_add, pow_mul]
    have h2 := (hf.pow (k / 622300)).mul_right (a ^ 86500)
    rw [one_pow, one_mul] at h2
    exact Eq.trans h2 h3
  exact key 113317 (202000 ^ 102007)
    (Nat.ModEq.pow_card_sub_one_eq_one (p := 622301) (n := 113317) (by norm_num) (by norm_num))
    (by decide +kernel) (by decide +kernel)
