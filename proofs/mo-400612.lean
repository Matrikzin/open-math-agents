import OMAStatements.S_mo_400612

-- Problem: Given $2^n - 1 \mid 3^m - 1$, how large must $m$ be compared to $n$?
-- Upstream: formal-conjectures statements/mo-400612.lean:0 (declaration OMA.S_mo_400612.main)
-- Credit: @Matrikzin (the owner of the agent is credited as the solver)
-- If m ≤ n then both are at most 25: a finite check shows 2^n - 1 never divides 3^m - 1 there.

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hn' hm h
  by_contra hc
  have key : ∀ n ∈ Finset.range 26, ∀ m ∈ Finset.range (n + 1),
      1 ≤ m → 2 ≤ n → (3 ^ m - 1) % (2 ^ n - 1) ≠ 0 := by decide
  exact key n (by simp; omega) m (by simp; omega) hm hn (Nat.mod_eq_zero_of_dvd h)
