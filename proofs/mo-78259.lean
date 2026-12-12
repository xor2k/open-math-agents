import OMAStatements.S_mo_78259
import Mathlib.Tactic.Ring

open OMA.S_mo_78259

theorem OMA.solution : type_of% @OMA.S_mo_78259.main := by
  intro L _ _ _ _
  have extChar (φ : L →ₙₐ[ℂ] ℂ) : IsUnitalChar (fun a : L × ℂ => φ a.1 + a.2) := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro a b
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    · intro z a
      simp [map_smul, smul_eq_mul, mul_add]
    · intro a b
      simp only [mulU, map_add, map_mul, map_smul, smul_eq_mul]
      ring
  refine ⟨by simp [normU], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [normU, Prod.fst_add, Prod.snd_add]
    exact (add_le_add (norm_add_le a.1 b.1) (norm_add_le a.2 b.2)).trans_eq (by ring)
  · intro z a
    simp [normU, norm_smul, mul_add]
  · intro a b
    simp only [normU, mulU, norm_mul]
    calc
      _ ≤ ‖a.1 * b.1 + a.2 • b.1‖ + ‖b.2 • a.1‖ + ‖a.2‖ * ‖b.2‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖a.1‖ * ‖b.1‖ + ‖a.2 • b.1‖ + ‖b.2 • a.1‖ + ‖a.2‖ * ‖b.2‖ :=
        add_le_add_left (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_mul_le _ _) _)) _) _
      _ = _ := by rw [norm_smul, norm_smul]; ring
  · intro φ
    refine ⟨fun a => φ a.1 + a.2, ⟨extChar φ, by simp⟩, ?_⟩
    rintro ψ ⟨⟨hone, hadd, hsmul, _⟩, hφ⟩
    funext ⟨f, c⟩
    have eq : (f, c) = (f, 0) + c • ((0, 1) : L × ℂ) := by
      ext <;> simp
    change ψ (f, c) = φ f + c
    rw [eq, hadd, hφ, hsmul, hone, mul_one]
  · rintro ⟨f, c⟩
    constructor
    · intro h
      have hc : c = 0 := h Prod.snd (by refine ⟨rfl, ?_, ?_, ?_⟩ <;> intros <;> rfl)
      exact ⟨hc, fun φ => by simpa [hc] using h _ (extChar φ)⟩
    · rintro ⟨hc, hf⟩ ψ ⟨_, hadd, hsmul, hmul⟩
      change c = 0 at hc
      subst c
      let φ : L →ₙₐ[ℂ] ℂ :=
        { toFun := fun x => ψ (x, 0)
          map_zero' := by change ψ 0 = 0; simpa using hsmul 0 (0, 0)
          map_add' := fun x y => by simpa using hadd (x, 0) (y, 0)
          map_smul' := fun z x => by simpa [smul_eq_mul] using hsmul z (x, 0)
          map_mul' := fun x y => by simpa [mulU] using hmul (x, 0) (y, 0) }
      exact hf φ
