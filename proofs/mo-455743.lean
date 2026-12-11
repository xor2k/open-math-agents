import OMAStatements.S_mo_455743
import Mathlib.Tactic
import Mathlib.Data.Int.Cast.Prod

namespace OMA.S_mo_455743_Proof

open OMA.S_mo_455743

private def bundle {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) : R →+* A where
  toFun := f
  map_one' := hf.1
  map_mul' := hf.2.2
  map_add' := hf.2.1
  map_zero' := by
    have h := hf.2.1 0 0
    rw [zero_add] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [add_zero, ← h])

private theorem preimage {R A : Type} [CommRing R] [CommRing A]
    (k : Int) (f : R → A) (hf : IsRingHom f) (hs : ∀ a : A, ∃ r : R, f r = a) :
    IsSqZeroMod k f ↔
      ∀ a b : R, (∃ x : A, f a = (k : A) * x) → (∃ y : A, f b = (k : A) * y) →
        ∃ r : R, a * b = (k : R) * r := by
  let F := bundle hf
  constructor
  · intro h a b ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨u, hu⟩ := hs x
    obtain ⟨v, hv⟩ := hs y
    change F a = _ at hx
    change F b = _ at hy
    change F u = _ at hu
    change F v = _ at hv
    have ha : F (a - (k : R) * u) = 0 := by
      rw [map_sub, map_mul, map_intCast, hu, hx, sub_self]
    have hb : F (b - (k : R) * v) = 0 := by
      rw [map_sub, map_mul, map_intCast, hv, hy, sub_self]
    obtain ⟨r, hr⟩ := h _ _ ha hb
    refine ⟨r + u * b + a * v - (k : R) * u * v, ?_⟩
    linear_combination hr
  · intro h a b ha hb
    exact h a b ⟨0, by simp [ha]⟩ ⟨0, by simp [hb]⟩

private theorem fromEndomorphism {A : Type} [CommRing A] (k : Int)
    (htf : ∀ x : A, (k : A) * x = 0 → x = 0)
    (φ b : A → A) (hφ : IsRingHom φ) (hb : ∀ a : A, φ a - a = (k : A) * b a) :
    IsKDeriv k b ∧ ∀ d : A → A, (∀ a : A, φ a = a + (k : A) * d a) → d = b := by
  have cancel : Function.Injective (fun x : A => (k : A) * x) := by
    intro x y h
    apply sub_eq_zero.mp
    apply htf
    change (k : A) * x = (k : A) * y at h
    rw [mul_sub, h, sub_self]
  have hφ_eq (a : A) : φ a = a + (k : A) * b a := by
    rw [← hb a]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply htf
    rw [← hb 1, hφ.1, sub_self]
  · intro x y
    apply cancel
    change (k : A) * b (x + y) = (k : A) * (b x + b y)
    rw [mul_add, ← hb, ← hb, ← hb, hφ.2.1]
    ring
  · intro x y
    apply cancel
    change (k : A) * b (x * y) = (k : A) * (x * b y + y * b x + (k : A) * (b x * b y))
    rw [← hb, hφ.2.2, hφ_eq x, hφ_eq y]
    ring
  · intro d hd
    funext a
    apply cancel
    exact add_left_cancel ((hd a).symm.trans (hφ_eq a))

private theorem nonlinear (k : Int) (hk : k ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (d : A → A),
      IsKDeriv k d ∧ ¬ IsKDeriv k (fun a => d a + d a) := by
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  let φ : ℚ × ℚ → ℚ × ℚ := fun p => (p.1, p.1)
  let d : ℚ × ℚ → ℚ × ℚ := fun p => (0, (p.1 - p.2) / (k : ℚ))
  have htf (p : ℚ × ℚ) (hp : (k : ℚ × ℚ) * p = 0) : p = 0 := by
    apply Prod.ext
    · exact (mul_eq_zero.mp (show (k : ℚ) * p.1 = 0 from congrArg Prod.fst hp)).resolve_left hq
    · exact (mul_eq_zero.mp (show (k : ℚ) * p.2 = 0 from congrArg Prod.snd hp)).resolve_left hq
  have hφ : IsRingHom φ := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hdiff (p : ℚ × ℚ) : φ p - p = (k : ℚ × ℚ) * d p := by
    apply Prod.ext
    · change p.1 - p.1 = (k : ℚ) * 0
      simp
    · change p.1 - p.2 = (k : ℚ) * ((p.1 - p.2) / (k : ℚ))
      exact (mul_div_cancel₀ _ hq).symm
  have hd := (fromEndomorphism k htf φ d hφ hdiff).1
  refine ⟨ℚ × ℚ, inferInstance, d, hd, ?_⟩
  intro hd₂
  let x : ℚ × ℚ := ((k : ℚ), 0)
  have hx : (d x).2 = 1 := by
    change ((k : ℚ) - 0) / (k : ℚ) = 1
    rw [sub_zero, div_self hq]
  have hx0 : x.2 = 0 := rfl
  have h := congrArg Prod.snd (hd.2.2 x x)
  have h₂ := congrArg Prod.snd (hd₂.2.2 x x)
  dsimp only at h₂
  simp only [Prod.snd_mul, Prod.snd_add, Prod.snd_intCast, hx, hx0, zero_mul,
    zero_add, mul_one] at h h₂
  apply hq
  linear_combination h - h₂ / 2

end OMA.S_mo_455743_Proof

open OMA.S_mo_455743 OMA.S_mo_455743_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_455743.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R A _ _ k f hf hs
    exact preimage k f hf hs
  · intro R A _ _ k f hf h r₁ r₂ a hr ha
    let F := bundle hf
    change F r₁ = F r₂ at hr
    have hz : F (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
    simpa only [sub_mul] using h (r₁ - r₂) a hz ha
  · intro k hk
    refine ⟨?_, Int.emod_self, by omega, ?_⟩
    · intro a b ha _
      obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero ha
      exact ⟨r * b, by rw [← mul_assoc, ← hr]⟩
    · intro a _ ha
      exact mul_self_eq_zero.mp ha
  · intro A _ k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r
      apply Prod.ext <;> dsimp [sqModMul] <;> ring
    · intro p q
      apply Prod.ext <;> dsimp [sqModMul] <;> ring
    · intro p
      apply Prod.ext <;> dsimp [sqModMul] <;> ring
    · intro p q r
      apply Prod.ext <;> dsimp [sqModMul, sqModAdd] <;> ring
    · intro p q
      rfl
    · intro p q hp hq
      refine ⟨(0, p.2 * q.2), ?_⟩
      apply Prod.ext <;> simp [sqModMul, hp, hq]
  · intro A _ k d
    constructor
    · rintro ⟨h₁, ha, hm⟩
      refine ⟨h₁, fun a b => congrArg Prod.snd (ha a b), ?_⟩
      intro a b
      have h := congrArg Prod.snd (hm a b)
      change d (a * b) = a * d b + d a * b + (k : A) * (d a * d b) at h
      simpa only [mul_comm (d a) b] using h
    · intro hd
      refine ⟨hd.1, ?_, ?_⟩
      · intro a b
        exact Prod.ext rfl (hd.2.1 a b)
      · intro a b
        apply Prod.ext
        · rfl
        · change d (a * b) = a * d b + d a * b + (k : A) * (d a * d b)
          rw [mul_comm (d a) b]
          exact hd.2.2 a b
  · intro A _ k d hd
    refine ⟨⟨?_, ?_, ?_⟩, fun a => ⟨d a, by ring⟩⟩
    · simp [hd.1]
    · intro a b
      dsimp only
      rw [hd.2.1]
      ring
    · intro a b
      dsimp only
      rw [hd.2.2]
      ring
  · intro A _ k htf φ b hφ hb
    exact fromEndomorphism k htf φ b hφ hb
  · intro A _ d₁ d₂ c h₁ h₂
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp [h₁.1, h₂.1]
    · intro a b
      dsimp only
      rw [h₁.2.1, h₂.2.1]
      ring
    · intro a b
      dsimp only
      rw [h₁.2.2, h₂.2.2]
      simp only [Int.cast_zero, zero_mul, add_zero]
      ring
    · simp [h₁.1]
    · intro a b
      dsimp only
      rw [h₁.2.1]
      ring
    · intro a b
      dsimp only
      rw [h₁.2.2]
      simp only [Int.cast_zero, zero_mul, add_zero]
      ring
  · exact nonlinear
