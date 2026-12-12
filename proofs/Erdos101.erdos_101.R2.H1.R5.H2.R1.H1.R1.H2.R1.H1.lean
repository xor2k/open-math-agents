import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1.H1 := by
  have hcol_iff : ∀ G : Finset ℝ²,
      Collinear ℝ (G : Set ℝ²) ↔
        ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
    intro G
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    constructor
    · rintro ⟨p, v, hpv⟩ a ha b hb c hc
      obtain ⟨ta, hta⟩ := hpv a ha
      obtain ⟨tb, htb⟩ := hpv b hb
      obtain ⟨tc, htc⟩ := hpv c hc
      have ha0 : a 0 = ta * v 0 + p 0 := by simpa using congrArg (fun x : ℝ² => x 0) hta
      have ha1 : a 1 = ta * v 1 + p 1 := by simpa using congrArg (fun x : ℝ² => x 1) hta
      have hb0 : b 0 = tb * v 0 + p 0 := by simpa using congrArg (fun x : ℝ² => x 0) htb
      have hb1 : b 1 = tb * v 1 + p 1 := by simpa using congrArg (fun x : ℝ² => x 1) htb
      have hc0 : c 0 = tc * v 0 + p 0 := by simpa using congrArg (fun x : ℝ² => x 0) htc
      have hc1 : c 1 = tc * v 1 + p 1 := by simpa using congrArg (fun x : ℝ² => x 1) htc
      rw [ha0, ha1, hb0, hb1, hc0, hc1]
      ring
    · intro hdet
      by_cases hsub : (G : Set ℝ²).Subsingleton
      · rcases G.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
        · exact ⟨0, 0, fun x hx => False.elim (by simpa using hx)⟩
        · refine ⟨a, 0, fun c hc => ⟨0, ?_⟩⟩
          have hca : c = a := hsub hc ha
          simp [hca]
      · rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨a, ha, b, hb, hab⟩ := hsub
        have haG : a ∈ G := Finset.mem_coe.mp ha
        have hbG : b ∈ G := Finset.mem_coe.mp hb
        refine ⟨a, b - a, fun c hc => ?_⟩
        have hcG : c ∈ G := Finset.mem_coe.mp hc
        have hba_ne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hab
          ext i
          match i with
          | 0 => linarith [hboth.1]
          | 1 => linarith [hboth.2]
        have hd := hdet a haG b hbG c hcG
        rcases hba_ne with h0 | h1
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
          ext i
          match i with
          | 0 =>
            simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]
            ring
          | 1 =>
            simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]
            nlinarith [hd]
        · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
          ext i
          match i with
          | 0 =>
            simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h1]
            nlinarith [hd]
          | 1 =>
            simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h1]
            ring
  intro S
  unfold NonCollinearFor
  constructor
  · intro h G hGS hGcard hdet
    exact h (G : Set ℝ²) (Finset.coe_subset.mpr hGS) (Finset.finite_toSet G)
      (by rw [Set.ncard_coe_finset, hGcard]) ((hcol_iff G).mpr hdet)
  · intro h A hAS hAfin hAcard hAcol
    set G : Finset ℝ² := hAfin.toFinset
    have hGeq : (G : Set ℝ²) = A := Set.Finite.coe_toFinset hAfin
    have hGS : G ⊆ S := by
      intro x hx
      exact Finset.mem_coe.mp (hAS (hGeq ▸ Finset.mem_coe.mpr hx))
    have hGcard : G.card = 5 := by
      rw [← Set.ncard_coe_finset, hGeq, hAcard]
    rw [← hGeq] at hAcol
    exact h G hGS hGcard ((hcol_iff G).mp hAcol)
