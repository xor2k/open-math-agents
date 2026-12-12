import OMAStatements.S_mo_75941

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN ϑ hϑ
  let c (g : G) (x : N) : N :=
    ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
  have c_one (x : N) : c 1 x = x := by
    apply Subtype.ext
    simp [c]
  have c_mul (a b : G) (x : N) : c (a * b) x = c a (c b x) := by
    apply Subtype.ext
    simp only [c, mul_inv_rev, mul_assoc]
  refine ⟨{ carrier := {g | ∀ x : N, ϑ (c g x) = ϑ x}
            one_mem' := ?_
            mul_mem' := ?_
            inv_mem' := ?_ }, fun _ => Iff.rfl, ?_⟩
  · intro a b ha hb x
    rw [c_mul, ha (c b x), hb x]
  · intro x
    rw [c_one]
  · intro a ha x
    have e := ha (c a⁻¹ x)
    rw [← c_mul, mul_inv_cancel, c_one] at e
    exact e.symm
  · intro g hg x
    exact hϑ x ⟨g, hg⟩
