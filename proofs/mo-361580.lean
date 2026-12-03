import OMAStatements.S_mo_361580
import Mathlib

open OMA.S_mo_361580

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  have hon : ∀ g (f : X → H) x, onFunctions G X H g f x = f (g⁻¹ • x) :=
    fun _ _ _ => rfl
  constructor
  · intro hφ
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have h := hφ 1 1 x
      rw [one_mul, one_smul] at h
      exact (mul_left_cancel ((mul_one (φ 1 x)).trans h)).symm
    refine ⟨{
      toFun := fun g => ⟨fun x => φ g (g⁻¹ • x), g⟩
      map_one' := by
        apply SemidirectProduct.ext
        · funext x
          simp [h1]
        · simp
      map_mul' := by
        intro g k
        apply SemidirectProduct.ext
        · funext x
          simp [hon, hφ, mul_smul]
        · simp
    }, ?_, ?_⟩
    · intro g
      rfl
    · intro g x
      simp
  · rintro ⟨s, hright, hleft⟩ g k x
    calc
      φ (g * k) x = (s (g * k)).left ((g * k) • x) := (hleft (g * k) x).symm
      _ = (s g * s k).left ((g * k) • x) := by rw [map_mul]
      _ = (s g).left (g • (k • x)) * (s k).left (k • x) := by
        simp [hon, hright, mul_smul]
      _ = φ g (k • x) * φ k x := by
        rw [hleft, hleft]
