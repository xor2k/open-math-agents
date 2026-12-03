import OMAStatements.S_mo_239731

open OMA.S_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  let d := Nat.gcd (Nat.gcd a (2 * b)) c
  have hdg : d ∣ Nat.gcd a (2 * b) := Nat.gcd_dvd_left _ _
  have hdc : d ∣ c := Nat.gcd_dvd_right _ _
  have hdm : d ∣ 2 * b := dvd_trans hdg (Nat.gcd_dvd_right _ _)
  have hcb : Nat.Coprime c b := hbc.symm
  have hdb : Nat.Coprime d b := by
    first
    | exact Nat.Coprime.coprime_dvd_left hdc hcb
    | exact hcb.coprime_dvd_left hdc
    | exact?
  have hd2 : d ∣ 2 := by
    first
    | exact hdb.dvd_of_dvd_mul_right hdm
    | exact hdb.dvd_of_dvd_mul_left hdm
    | have hdm' : d ∣ b * 2 := by simpa [Nat.mul_comm] using hdm
      exact hdb.dvd_of_dvd_mul_left hdm'
    | have hdm' : d ∣ b * 2 := by simpa [Nat.mul_comm] using hdm
      exact hdb.dvd_of_dvd_mul_right hdm'
    | exact?
  have heq : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans hdg (Nat.gcd_dvd_left _ _)) (Nat.dvd_gcd hd2 hdc)
    · have hag : Nat.gcd a (Nat.gcd 2 c) ∣ Nat.gcd 2 c := Nat.gcd_dvd_right _ _
      have h2m : 2 ∣ 2 * b := ⟨b, rfl⟩
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (dvd_trans hag (Nat.gcd_dvd_left _ _)) h2m))
        (dvd_trans hag (Nat.gcd_dvd_right _ _))
  refine ⟨heq, ?_⟩
  intro htwo
  have hg : Nat.gcd 2 c = 1 := htwo
  simp [heq, hg]
