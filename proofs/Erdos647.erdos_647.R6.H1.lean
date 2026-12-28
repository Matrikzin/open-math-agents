import OMAReductions.R_Erdos647_erdos_647_R6

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R6.H1 := fun m =>
  OMA.R_Erdos647_erdos_647_R6.sigma_zero_le_two_mul_of_le_sq m (Nat.sqrt m + 1)
    (by have := Nat.lt_succ_sqrt m; nlinarith)
