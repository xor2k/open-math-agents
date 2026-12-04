import OMAStatements.S_mo_107820

open OMA.S_mo_107820
open scoped TensorProduct

lemma mo107820_tensor_zero_left {V : Type} [AddCommGroup V] [Module ℚ V]
    (x : Z ⊗[ℚ] V) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rw [Subsingleton.elim z (0 : Z), TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

lemma mo107820_tensor_zero_right {V : Type} [AddCommGroup V] [Module ℚ V]
    (x : V ⊗[ℚ] Z) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul v z => rw [Subsingleton.elim z (0 : Z), TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_107820.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    apply Prod.ext
    · simpa [fiberDifferential] using h
    · exact Subsingleton.elim _ _
  · intro c
    exact ⟨(c, 0), by simp [fiberDifferential]⟩
  · intro x y h
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · have h' : -x.2 = -y.2 := by simpa [fiberDifferential] using h
      simpa using h'
  · intro c
    exact ⟨(0, -c), by simp [fiberDifferential]⟩
  · intro hs
    obtain ⟨x, hx⟩ := hs ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    have hz : (0 : ℚ ⊗[ℚ] ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
      simpa [fiberDifferential, mo107820_tensor_zero_right x.1,
        mo107820_tensor_zero_left x.2] using hx
    have hq : (0 : ℚ) = 1 := by
      simpa using congrArg (TensorProduct.lid ℚ ℚ) hz
    exact zero_ne_one hq
  · intro x y _
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intro c
    exact ⟨0, Subsingleton.elim _ _⟩
  · haveI : Subsingleton (Z ⊗[ℚ] Z) :=
      ⟨fun x y => (mo107820_tensor_zero_left x).trans (mo107820_tensor_zero_left y).symm⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
