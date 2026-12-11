import OMAStatements.S_mo_324683

open scoped BigOperators

namespace OMA.FourierProof

open OMA.S_mo_324683

private noncomputable def transform {G : Type} [Fintype G]
    (χ : Fin 4 → G → ℂ) : (G → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun f i := ∑ x, f x * χ i x
  map_add' f g := by
    funext i
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem model {G : Type} [AddCommGroup G] [Fintype G]
    (card : Fintype.card G = 4) (χ : Fin 4 → G → ℂ)
    (hadd : ∀ i x y, χ i (x + y) = χ i x * χ i y)
    (hneg : ∀ i x, χ i (-x) = star (χ i x))
    [DecidableEq G]
    (horth : ∀ x y, (∑ i, χ i x * star (χ i y)) = if x = y then 4 else 0) :
    FourierModel G := by
  have recover (f : G → ℂ) (y : G) :
      (∑ i, transform χ f i * star (χ i y)) = 4 * f y := by
    change (∑ i, (∑ x, f x * χ i x) * star (χ i y)) = _
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, horth, mul_ite, mul_zero]
    rw [Fintype.sum_eq_single y]
    · simp [mul_comm]
    · intro x hx
      simp [hx]
  have hinj : Function.Injective (transform χ) := by
    intro f g h
    funext y
    have hy := (recover f y).symm.trans ((congrArg
      (fun a : Fin 4 → ℂ => ∑ i, a i * star (χ i y)) h).trans (recover g y))
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hy
  let e := LinearEquiv.ofInjectiveOfFinrankEq (transform χ) hinj (by
    simp [card])
  refine ⟨e, ?_, ?_⟩
  · intro f g
    funext i
    change (∑ x, (∑ y, f y * g (x - y)) * χ i x) =
      (∑ y, f y * χ i y) * (∑ z, g z * χ i z)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    calc
      (∑ x, f y * g (x - y) * χ i x) =
          ∑ z, f y * g z * χ i (y + z) := by
            symm
            exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (by
              intro z
              simp [add_comm y z])
      _ = (f y * χ i y) * ∑ z, g z * χ i z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [hadd]
        ring
  · intro f
    funext i
    change (∑ x, star (f (-x)) * χ i x) = starRingEnd ℂ (∑ x, f x * χ i x)
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.neg G) _ _ (by
      intro x
      simp [hneg, map_mul, mul_comm])

private noncomputable def cyclicChar : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, Complex.I, -1, -Complex.I],
    ![1, -1, 1, -1], ![1, -Complex.I, -1, Complex.I]]

private noncomputable def kleinChar : Fin 4 → Fin 2 × Fin 2 → ℂ :=
  ![fun _ => 1, fun x => ![1, -1] x.1, fun x => ![1, -1] x.2,
    fun x => ![1, -1] x.1 * ![1, -1] x.2]

private theorem cyclicModel : FourierModel (Fin 4) := by
  apply model rfl cyclicChar
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      norm_num [cyclicChar, Complex.I_mul_I] <;> rfl
  · intro i x
    fin_cases i <;> fin_cases x <;>
      norm_num [cyclicChar, Complex.star_def] <;> rfl
  · intro x y
    fin_cases x <;> fin_cases y <;>
      norm_num [cyclicChar, Fin.sum_univ_succ, Complex.star_def, Complex.I_mul_I]

private theorem kleinModel : FourierModel (Fin 2 × Fin 2) := by
  apply model rfl kleinChar
  · rintro i ⟨a, b⟩ ⟨c, d⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [kleinChar, show (1 + 1 : Fin 2) = 0 from rfl]
  · rintro i ⟨a, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [kleinChar, Complex.star_def] <;>
      first
      | rfl
      | change (-1 : ℂ) * -1 = 1
        norm_num
  · rintro ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [kleinChar, Fin.sum_univ_succ, Complex.star_def]

private theorem noMorita : ¬ MoritaPoint (Fin 4) (Fin 2 × Fin 2) := by
  rintro ⟨P, ⟨p⟩, l, r, hl₀, hr₀, hl, hr, hc, hL, hR⟩
  obtain ⟨h, hh⟩ := (hR p).surjective (l 1 p)
  have h₂ : h + h = 0 := by
    rcases h with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  have hp : l (1 + 1) p = l 0 p := by
    rw [hl, ← hh, hc, ← hh, ← hr, h₂, hr₀, hl₀]
  exact (by decide : (1 + 1 : Fin 4) ≠ 0) ((hL p).injective hp)

end OMA.FourierProof

theorem OMA.solution : type_of% @OMA.S_mo_324683.main :=
  ⟨OMA.FourierProof.cyclicModel, OMA.FourierProof.kleinModel, OMA.FourierProof.noMorita⟩
