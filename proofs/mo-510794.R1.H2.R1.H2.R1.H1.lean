import OMAReductions.R_mo_510794_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_510794_R1_H2_R1_H2_R1.H1 := by
  intro H hle _ _ hgt
  exact (not_lt.mpr hle hgt).elim
