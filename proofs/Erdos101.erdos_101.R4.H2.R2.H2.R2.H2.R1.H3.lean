import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1.H3 := by
  unfold H3
  intro F P Q hF hFdeg hP hQ hPdeg hQdeg hPF hQF
  refine ⟨le_trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hPF hF) hFdeg, ?_⟩
  obtain ⟨R, rfl⟩ := hQF
  rcases hP.prime.dvd_or_dvd hPF with hPQ | hPR
  · exact hPQ
  · exfalso
    have hR : R ≠ 0 := by
      intro h
      exact hF (by simp [h])
    have hPRdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hPR hR
    rw [MvPolynomial.totalDegree_mul_of_isDomain hQ.ne_zero hR] at hFdeg
    omega
