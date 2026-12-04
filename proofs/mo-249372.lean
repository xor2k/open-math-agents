import OMAStatements.S_mo_249372
open OMA.S_mo_249372

def mo249372P {K : Type*} [Field K] (g : ℕ) (f : Fin (2*g+2) → K)
    (s t : K) : K :=
  ∑ i : Fin (2*g+2), f i * s^i.val * t^(2*g+1-i.val)

def mo249372C₁ {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (s t w : K) : Prop :=
  w^2 = (s+a*t) * mo249372P g f s t

def mo249372C₂ {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (S T W : K) : Prop :=
  W^2 = T * mo249372P g f (T-a*S) S

lemma mo249372P_scale {K : Type*} [Field K] (g : ℕ) (f : Fin (2*g+2) → K)
    (c s t : K) :
    mo249372P g f (c*s) (c*t) = c^(2*g+1) * mo249372P g f s t := by
  unfold mo249372P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, mul_pow]
  calc
    f i * (c^i.val * s^i.val) * (c^(2*g+1-i.val) * t^(2*g+1-i.val)) =
        (c^i.val * c^(2*g+1-i.val)) * (f i * s^i.val * t^(2*g+1-i.val)) := by ring
    _ = _ := by
      have hi : i.val ≤ 2*g+1 := Nat.le_of_lt_succ i.isLt
      rw [← pow_add, Nat.add_sub_of_le hi]

lemma mo249372_forward {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (s t w : K) :
    mo249372C₁ g a f s t w ↔ mo249372C₂ g a f t (s+a*t) w := by
  unfold mo249372C₁ mo249372C₂
  rw [add_sub_cancel_right]

lemma mo249372_backward {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (S T W : K) :
    mo249372C₂ g a f S T W ↔ mo249372C₁ g a f (T-a*S) S W := by
  unfold mo249372C₁ mo249372C₂
  rw [sub_add_cancel]

lemma mo249372C₂_scale {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (S T W c : K) (h : mo249372C₂ g a f S T W) :
    mo249372C₂ g a f (c*S) (c*T) (c^(g+1)*W) := by
  unfold mo249372C₂ at h ⊢
  rw [show c*T-a*(c*S) = c*(T-a*S) by ring, mo249372P_scale, mul_pow,
    ← pow_mul, h, show (g+1)*2 = 2*g+1+1 by omega, pow_succ]
  ring

lemma mo249372C₂_normalize {K : Type*} [Field K] (g : ℕ) (a : K)
    (f : Fin (2*g+2) → K) (S T W : K) (h : mo249372C₂ g a f S T W)
    (hT : T ≠ 0) : mo249372C₂ g a f (S/T) 1 (W/T^(g+1)) := by
  have hs := mo249372C₂_scale g a f S T W T⁻¹ h
  rw [inv_mul_cancel₀ hT] at hs
  simpa only [inv_pow, div_eq_mul_inv, mul_comm] using hs

lemma mo249372P_infty {K : Type*} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) :
    mo249372P g f 1 0 = f (Fin.last (2*g+1)) := by
  unfold mo249372P
  rw [Finset.sum_eq_single (Fin.last (2*g+1))]
  · simp
  · intro i _ hi
    have hv : i.val ≠ 2*g+1 := fun h => hi (Fin.ext h)
    have hlt := i.isLt
    have hp : 2*g+1-i.val ≠ 0 := by omega
    simp [zero_pow hp]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_249372.main := by
  intro K _ g a f _
  dsimp only
  refine ⟨mo249372_forward g a f, mo249372_backward g a f, ?_, ?_, ?_⟩
  · intro x y h hx
    have h₂ := (mo249372_forward g a f x 1 y).mp h
    rw [mul_one] at h₂
    exact mo249372C₂_normalize g a f 1 (x+a) y h₂ hx
  · intro u v h hu
    exact mo249372C₂_normalize g a f u (1+a*u) v
      ((mo249372_forward g a f 1 u v).mp h) hu
  · intro r hr
    have h₁ : mo249372C₁ g a f 1 0 r := by
      simpa [mo249372C₁, mo249372P_infty] using hr
    have h₂ : mo249372C₁ g a f 1 0 (-r) := by
      simpa [mo249372C₁, mo249372P_infty, neg_sq] using hr
    have h₃ : mo249372C₂ g a f 0 1 r := by
      simpa [mo249372C₂, mo249372P_infty] using hr
    have h₄ : mo249372C₂ g a f 0 1 (-r) := by
      simpa [mo249372C₂, mo249372P_infty, neg_sq] using hr
    refine ⟨h₁, h₂, ?_, by simp, by simp, h₃, h₄⟩
    change mo249372C₂ g a f (0/(1+a*0)) 1 (r/(1+a*0)^(g+1))
    simpa only [mul_zero, add_zero, one_pow, div_one] using h₃
