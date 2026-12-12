import OMAStatements.S_mo_302006

namespace OMAHelper302006

open OMA.S_mo_302006

lemma half {M : Type*} [AddCommGroup M] [Module ℂ M] (x : M) (h : x + x = 0) : x = 0 := by
  have : x = (2:ℂ)⁻¹ • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]; norm_num
  rw [this, h, smul_zero]

lemma trace_sq {H I : Type*} [AddCommGroup H] [Module ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = ∑ i, ∑ j, X i j * X j i := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma sum_two {H I : Type*} [AddCommGroup H] [Module ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = Matrix.trace (X * X) + Matrix.trace (X * X) := by
  rw [trace_sq]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma part2 {H I : Type*} [AddCommGroup H] [Module ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔ ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  rw [sum_two]; constructor
  · intro h; rw [h, add_zero]
  · exact half _

lemma part3a {H : Type*} [AddCommGroup H] [Module ℂ H] (S : Submodule ℂ (Module.End ℂ H)) :
    (∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0 := by
  constructor
  · intro h A hA; exact half _ (h A hA A hA)
  · intro h A hA B hB
    have := h (A+B) (S.add_mem hA hB)
    have e : (A+B)*(A+B) = A*A + (A*B+B*A) + B*B := by noncomm_ring
    rw [e, h A hA, h B hB, zero_add, add_zero] at this
    exact this

lemma anti_aux {A : Type*} [Ring A] [Algebra ℂ A] (s : Set A) (x : A)
    (h : ∀ y ∈ s, x*y+y*x = 0) : ∀ y ∈ Submodule.span ℂ s, x*y+y*x = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz =>
    have e : x*(y+z)+(y+z)*x = (x*y+y*x) + (x*z+z*x) := by noncomm_ring
    rw [e, hy, hz, add_zero]
  | smul a y _ hy =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hy, smul_zero]

lemma anti_span {A : Type*} [Ring A] [Algebra ℂ A] (s : Set A)
    (h : ∀ x ∈ s, ∀ y ∈ s, x*y+y*x = 0) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, x*y+y*x = 0 := by
  intro x hx
  apply anti_aux
  intro y hy
  have := anti_aux s y (h y hy) x hx
  rw [add_comm]; exact this

end OMAHelper302006

open OMAHelper302006 in
theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  refine ⟨?_, fun X => part2 X, fun S => ⟨part3a S, ?_⟩, fun a hanti => ⟨?_, ?_⟩, ?_⟩
  · intro B hB f x y hf hy
    rcases hB with hc | hfin
    · exact (hf.map B hc).unique hy
    · have := Fintype.ofFinite P
      rw [hf.unique (hasSum_fintype f), hy.unique (hasSum_fintype _), map_sum]
  · constructor
    · intro hsq X hX
      have hanti := (part3a S).2 hsq
      rw [part2]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      exact hanti _ (hX i j) _ (hX j i)
    · intro h A hA
      have := h (Matrix.of fun _ _ => A) (fun _ _ => hA)
      rw [trace_sq] at this
      simp at this
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul] at this
      have hn : ((Fintype.card I : ℂ) * (Fintype.card I : ℂ)) ≠ 0 := by
        have := Fintype.card_ne_zero (α := I)
        exact mul_ne_zero (Nat.cast_ne_zero.mpr this) (Nat.cast_ne_zero.mpr this)
      have e := congrArg (fun z => ((Fintype.card I : ℂ) * (Fintype.card I : ℂ))⁻¹ • z) this
      simpa [smul_smul, hn] using e
  · exact anti_span _ (by
      rintro _ ⟨⟨p,i,j⟩, rfl⟩ _ ⟨⟨q,k,l⟩, rfl⟩
      exact hanti p i j q k l)
  · intro X hcA hcX hs
    have step1 : ∀ p i j k l v, a p k l (X i j v) = -(X i j (a p k l v)) := by
      intro p i j k l v
      apply hcA p k l (fun q => a q i j v) (X i j v) _ (hs i j v)
      have h2 := (hs i j (a p k l v)).neg
      convert h2 using 1
      funext q
      have := LinearMap.congr_fun (hanti q i j p k l) v
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
    have key : ∀ i j k l, X i j * X k l + X k l * X i j = 0 := by
      intro i j k l
      ext v
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
      have h3 := hs k l (X i j v)
      simp only [step1] at h3
      have h4 := h3.neg
      simp only [neg_neg] at h4
      have := hcX i j (fun p => a p k l v) (X k l v) _ (hs k l v) h4
      rw [this, neg_add_cancel]
    refine ⟨key, ?_⟩
    rw [part2]
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    exact key i j j i
  · refine ⟨LinearMap.inr ℂ H H ∘ₗ LinearMap.fst ℂ H H, LinearMap.inl ℂ H H ∘ₗ LinearMap.snd ℂ H H,
      ?_, ?_, ?_, fun T => ⟨LinearMap.prodMap T T, fun x y => rfl, ?_, ?_⟩⟩ <;>
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp
