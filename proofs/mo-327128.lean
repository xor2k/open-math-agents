import OMAStatements.S_mo_327128
import Mathlib

namespace OMA.P_mo_327128

/-- the standard symplectic form on the plane -/
def om : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

lemma om_apply (x y : Fin 2 → ℂ) : om x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- the Lagrangian line spanned by the first basis vector -/
def L : Submodule ℂ (Fin 2 → ℂ) :=
  LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)

lemma mem_L (v : Fin 2 → ℂ) : v ∈ L ↔ v 1 = 0 := by simp [L]

/-- the flag: everything, the line, zero -/
def F (i : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if i ≤ -1 then ⊤ else if i = 0 then L else ⊥

lemma F_neg : F (-1) = ⊤ := by simp [F]
lemma F_zero : F 0 = L := by simp [F]
lemma F_one : F 1 = ⊥ := by simp [F]

end OMA.P_mo_327128

open OMA.P_mo_327128 in
theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have key := h (Fin 2 → ℂ) om 1 0 0 1 F
    (by intro x y; simp only [om_apply]; ring)
    (by
      intro x hx
      have a := hx ![1, 0]
      have b := hx ![0, 1]
      simp [om_apply] at a b
      ext i
      fin_cases i
      · simpa using b
      · simpa using a)
    (by intro g x y; simp)
    (by
      intro v l
      exact ⟨MvPolynomial.C (l v), fun g => by simp⟩)
    (by
      intro v l
      constructor <;> simpa using hasDerivAt_const (0 : ℂ) (l v))
    (by simpa using F_neg)
    (by simpa using F_one)
    (by
      intro i h1 h2
      have hi : i = -1 ∨ i = 0 := by push_cast at h1 h2; omega
      rcases hi with rfl | rfl
      · simp [F_neg]
      · simp [F_zero, F_one])
    (by
      intro i h1 h2 v
      have hi : i = -1 ∨ i = 0 ∨ i = 1 := by push_cast at h1 h2; omega
      rcases hi with rfl | rfl | rfl
      · simp only [neg_neg, F_one, F_neg, Submodule.mem_bot, Submodule.mem_top, true_implies]
        constructor
        · rintro rfl w; simp
        · intro hv
          have a := hv ![1, 0]
          have b := hv ![0, 1]
          simp [om_apply] at a b
          ext j
          fin_cases j
          · simpa using b
          · simpa using a
      · simp only [neg_zero, F_zero, mem_L, om_apply]
        constructor
        · intro hv w hw; rw [hv, hw]; ring
        · intro hv
          have a := hv ![1, 0] (by simp)
          simpa using a
      · simp [F_one, F_neg])
    (by intro i h1 h2 v hv; simp)
    (by intro i h1 h2 v hv; simp)
    (-1) (by simp) (by simp)
  have hz : (![1, 0] : Fin 2 → ℂ) ∈
      F (-1) ⊓ (F (-(-1) - 1)).map
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)))
          OMA.S_mo_327128.reflection).toLinearMap := by
    refine ⟨by simp [F_neg], ?_⟩
    refine ⟨![1, 0], ?_, by simp⟩
    have : (-(-1) - 1 : ℤ) = 0 := by norm_num
    rw [this, F_zero]
    simp [mem_L]
  have hinj := key.1
  have h0 := @hinj ⟨![1, 0], hz⟩ 0 (by
    simp only [ZeroMemClass.coe_zero]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub,
      ZeroMemClass.coe_zero, sub_zero]
    have : (-1 + 1 : ℤ) = 0 := by norm_num
    rw [this, F_zero]
    simp [mem_L])
  have h1 := congrArg (fun z => (z.1 : Fin 2 → ℂ) 0) h0
  simp at h1
