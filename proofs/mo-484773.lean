import OMAStatements.S_mo_484773

open OMA.S_mo_484773

namespace OMA.P484773

theorem cH (w : ℤ →₀ ℂ) (k : ℤ) : opH w k = 2 * (k : ℂ) * w k := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single n b =>
    rw [opH, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : n = k
    · subst h; simp; ring
    · rw [if_neg h, if_neg h]; simp

theorem cE (s : ℂ) (w : ℤ →₀ ℂ) (k : ℤ) :
    opE s w k = ((s + 1) / 2 + ((k : ℂ) - 1)) * w (k - 1) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single n b =>
    rw [opE, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : n + 1 = k
    · subst h; simp; push_cast; ring
    · rw [if_neg h, if_neg (by omega)]; simp

theorem cF (s : ℂ) (w : ℤ →₀ ℂ) (k : ℤ) :
    opF s w k = ((s + 1) / 2 - ((k : ℂ) + 1)) * w (k + 1) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single n b =>
    rw [opF, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : n - 1 = k
    · subst h; simp; push_cast; ring
    · rw [if_neg h, if_neg (by omega)]; simp

end OMA.P484773

open OMA.P484773 in
theorem OMA.solution : type_of% @OMA.S_mo_484773.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine LinearMap.ext (fun w => Finsupp.ext (fun k => ?_))
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Finsupp.sub_apply, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, cH, cE, cF, sub_add_cancel, add_sub_cancel_right]
      push_cast
      ring
  · have hall : ∀ v, opH v ∈ Ndisc ∧ opE 1 v ∈ Ndisc ∧ opF 1 v ∈ Ndisc := by
      intro v
      simp only [Ndisc, LinearMap.mem_ker, Finsupp.lapply_apply, cH, cE, cF]
      norm_num
    refine ⟨fun v _ => hall v, hall, ?_⟩
    rintro ⟨W, hW, hc⟩
    have hmem : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ Ndisc ⊔ W := by rw [hc.sup_eq_top]; trivial
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hmem
    have hy0 : y 0 = 0 := by
      simpa [Ndisc, LinearMap.mem_ker, Finsupp.lapply_apply] using hy
    have hw0 : w 0 = 1 := by
      have := congrArg (fun f : ℤ →₀ ℂ => f 0) hyw
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hy0, zero_add] at this
      exact this
    have hEw : opE 1 w ∈ Ndisc ⊓ W := ⟨(hall w).2.1, (hW w hw).2.1⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hEw
    have := congrArg (fun f : ℤ →₀ ℂ => f 1) hEw
    simp only [cE, Finsupp.coe_zero, Pi.zero_apply, sub_self, hw0] at this
    norm_num at this
  · have kH : opH (Finsupp.single 0 1) = 0 := by simp [opH, Finsupp.linearCombination_single]
    have kE : opE (-1) (Finsupp.single 0 1) = 0 := by simp [opE, Finsupp.linearCombination_single]
    have kF : opF (-1) (Finsupp.single 0 1) = 0 := by simp [opF, Finsupp.linearCombination_single]
    refine ⟨?_, ⟨kH, kE, kF⟩, ?_⟩
    · intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      simp only [map_smul, kH, kE, kF, smul_zero]
      exact ⟨Ntriv.zero_mem, Ntriv.zero_mem, Ntriv.zero_mem⟩
    · rintro ⟨W, hW, hc⟩
      have hmem : Finsupp.single (-1 : ℤ) (1 : ℂ) ∈ Ntriv ⊔ W := by rw [hc.sup_eq_top]; trivial
      obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.1 hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
      have hwe : w = Finsupp.single (-1 : ℤ) (1 : ℂ) - c • Finsupp.single 0 1 := by
        rw [← htw]; abel
      have hH : opH w = (-2 : ℂ) • Finsupp.single (-1 : ℤ) (1 : ℂ) := by
        refine Finsupp.ext (fun k => ?_)
        rw [cH, hwe]
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases h1 : (-1 : ℤ) = k
        · subst h1; norm_num
        · by_cases h0 : (0 : ℤ) = k
          · subst h0; norm_num
          · simp [h1, h0]
      have hv : Finsupp.single (-1 : ℤ) (1 : ℂ) ∈ W := by
        have h1 := W.smul_mem (-1 / 2 : ℂ) (hH ▸ (hW w hw).1)
        rw [smul_smul] at h1
        norm_num at h1
        exact h1
      have hE : opE (-1) (Finsupp.single (-1 : ℤ) (1 : ℂ)) = -(Finsupp.single 0 1) := by
        simp [opE, Finsupp.linearCombination_single]
      have h0 : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ W := by
        have h2 := (hW _ hv).2.1
        rw [hE] at h2
        exact W.neg_mem_iff.1 h2
      have h3 : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ Ntriv ⊓ W :=
        ⟨Submodule.mem_span_singleton_self _, h0⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at h3
      exact one_ne_zero (Finsupp.single_eq_zero.1 h3)
