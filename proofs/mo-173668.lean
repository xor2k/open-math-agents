import OMAStatements.S_mo_173668
import Mathlib

open NumberField IsDedekindDomain Matrix.GeneralLinearGroup OMA.S_mo_173668.HilbertS

theorem OMA.solution : type_of% @OMA.S_mo_173668.main := by
  intro F _ _ _ k hk k₀ hmax hpar d K ψ ω m hm finiteOrder compatible f hf level central q a ha
  set x : G F := scalar (Fin 2) a with hx
  have comm : ∀ g : G F, g * x = x * g := by
    intro g
    have hc : x ∈ Subgroup.center (G F) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mp hc g
  have hKx : ∀ y, (∃ u ∈ K, ∃ v ∈ K, y = u * x * v) ↔ ∃ u ∈ K, y = u * x := by
    intro y; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u * v, K.mul_mem hu hv, by rw [mul_assoc, ← comm v, mul_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, 1, K.one_mem, by simp⟩
  set N : ℂ := (Ideal.absNorm q.asIdeal : ℂ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact q.ne_bot
  have hmod : modulus a = N ^ (-1 : ℤ) := by
    unfold modulus
    rw [finprod_eq_single _ q]
    · rw [ha.1]; simp [hN]
    · intro v hv
      rw [ha.2 v hv]; simp
  have hωa : (ω a : ℂ) * N ^ (k₀ + 2*d - 2) = (ψ a : ℂ) := by
    rw [← compatible a, hmod, ← zpow_mul, mul_assoc, ← zpow_add₀ hN0]
    simp
  have hfeq : ∀ g, f (g * x⁻¹) = (ψ a : ℂ) * f g := by
    intro g
    have : g * x⁻¹ = scalar (Fin 2) a⁻¹ * g := by
      rw [map_inv, ← hx]; exact (Commute.inv_right (comm g)).eq
    rw [this, central]; simp
  refine ⟨⟨fun y => by rw [hKx]; simp, ?_⟩, ?_⟩
  · intro r hr s hs u hu h; simp at hr hs; rw [hr, hs]
  intro D hD θ
  obtain ⟨r, hrD, u0, hu0, hr⟩ : ∃ r ∈ D, ∃ u ∈ K, x = u * r :=
    (hD.1 x).mp ⟨1, K.one_mem, 1, K.one_mem, by simp⟩
  have hDs : D = {r} := by
    ext s; simp only [Finset.mem_singleton]; constructor
    · intro hs
      obtain ⟨v, hv, w, hw, hs'⟩ : ∃ u ∈ K, ∃ v ∈ K, s = u * x * v :=
        (hD.1 s).mpr ⟨s, hs, 1, K.one_mem, by simp⟩
      apply hD.2 s hs r hrD (v * w * u0) (K.mul_mem (K.mul_mem hv hw) hu0)
      rw [hs', mul_assoc v, ← comm w, ← mul_assoc, hr]; simp [mul_assoc]
    · rintro rfl; exact hrD
  have hheck : ∀ g, hecke D f g = (ψ a : ℂ) * f g := by
    intro g
    rw [hDs]; simp only [hecke, Finset.sum_singleton]
    have : r = u0⁻¹ * x := by rw [hr]; group
    rw [this, mul_inv_rev, inv_inv, ← mul_assoc, level _ _ hu0, hfeq]
  simp only [hheck]
  obtain ⟨g0, hg0⟩ : ∃ g, f g ≠ 0 := by
    by_contra h; push_neg at h; exact hf (funext h)
  constructor
  · intro h
    have h1 := h g0
    have hθ : θ = (ψ a : ℂ) := (mul_right_cancel₀ hg0 h1).symm
    refine ⟨by rw [hθ, hωa], ?_⟩
    rw [hθ, ← hωa, mul_div_cancel_right₀ _ (zpow_ne_zero _ hN0)]
    exact finiteOrder a
  · rintro ⟨h, -⟩ g
    rw [h, hωa]
