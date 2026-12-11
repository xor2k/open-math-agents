import OMAStatements.S_mo_263006

namespace OMA.S_mo_263006_disproof

private lemma cos_eq_one_of_block_id {b : Module.Basis (Fin 8) ℝ OMA.S_mo_263006.Oct}
    {a : ℝ} {i j : Fin 8} (hij : i ≠ j)
    (h : OMA.S_mo_263006.block (LinearEquiv.refl ℝ OMA.S_mo_263006.Oct) a (b i) (b j)) :
    Real.cos a = 1 := by
  have h1 : b i = Real.cos a • b i + Real.sin a • b j := h.1
  have h2 := congrArg (fun x => b.repr x i) h1
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply] at h2
  simp [hij.symm] at h2
  linarith

end OMA.S_mo_263006_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro hmain
  obtain ⟨b, p, q, r, _, _, _, _, _, _, _, hpqr, _, hbp, hbq, hbr⟩ :=
    hmain (LinearEquiv.refl ℝ OMA.S_mo_263006.Oct) ⟨rfl, fun _ _ => rfl⟩
  have hcp := OMA.S_mo_263006_disproof.cos_eq_one_of_block_id (by decide : (2 : Fin 8) ≠ 3) hbp
  have hcq := OMA.S_mo_263006_disproof.cos_eq_one_of_block_id (by decide : (4 : Fin 8) ≠ 5) hbq
  have hcr := OMA.S_mo_263006_disproof.cos_eq_one_of_block_id (by decide : (6 : Fin 8) ≠ 7) hbr
  rcases (Real.cos_eq_one_iff p).mp hcp with ⟨kp, rfl⟩
  rcases (Real.cos_eq_one_iff q).mp hcq with ⟨kq, rfl⟩
  rcases (Real.cos_eq_one_iff r).mp hcr with ⟨kr, rfl⟩
  have hmul : ((2 * (kp + kq + kr) : ℤ) : ℝ) * Real.pi = 1 * Real.pi := by
    push_cast
    linear_combination hpqr
  have heq : ((2 * (kp + kq + kr) : ℤ) : ℝ) = (1 : ℤ) := by
    simpa using mul_right_cancel₀ Real.pi_ne_zero hmul
  have hint : 2 * (kp + kq + kr) = 1 := by exact_mod_cast heq
  omega
