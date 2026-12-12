import OMAStatements.S_mo_185707
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h x
        apply hnd
        intro w
        rw [← h1, ← h1]
        exact h w x
      · intro h w x
        rw [h1, h1, h x, map_zero]
    · constructor
      · intro h x y
        apply hnd
        intro w
        have hw := h w x y
        rwa [h2, h1, h2, h2, ← map_sub, ← map_sub] at hw
      · intro h w x y
        rw [h2, h1, h2, h2, ← map_sub, ← map_sub, h x y, map_zero]
    · constructor
      · intro h x y z
        apply hnd
        intro w
        have hw := h w x y z
        rwa [h2, h2, h3, h1, h3, h3, h3, ← map_sub, ← map_add, ← map_add,
          ← map_add, ← map_add] at hw
      · intro h w x y z
        rw [h2, h2, h3, h1, h3, h3, h3, ← map_sub, ← map_add, ← map_add,
          ← map_add, ← map_add, h x y z, map_zero]
  · intro R V _ _ _ v0 α1 α2 α3 h1 h21 h22 h31 h32 h33
    dsimp only
    have hα1s (c : R) : α1 (c • v0) = 0 := by simp [h1]
    have hα2l (c : R) (y : V) : α2 (c • v0) y = 0 := by simp [h21]
    have hα2r (x : V) (c : R) : α2 x (c • v0) = 0 := by simp [h22]
    have hα31 (c : R) (y z : V) : α3 (c • v0) y z = 0 := by simp [h31]
    have hα32 (x : V) (c : R) (z : V) : α3 x (c • v0) z = 0 := by simp [h32]
    have hα33 (x y : V) (c : R) : α3 x y (c • v0) = 0 := by simp [h33]
    have hshift2 (x y : V) (a b : R) :
        α2 (x + a • v0) (y + b • v0) = α2 x y := by
      simp only [map_add, LinearMap.add_apply, hα2l, hα2r, add_zero]
    have hshift3 (x y z : V) (a b c : R) :
        α3 (x + a • v0) (y + b • v0) (z + c • v0) = α3 x y z := by
      simp only [map_add, LinearMap.add_apply, hα31, hα32, hα33, add_zero]
    have hneg (x : V) : x - α1 x • v0 = x + (-α1 x) • v0 := by
      rw [sub_eq_add_neg, neg_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [hα1s]
    · intro x y
      simp only [hshift2, hα1s, zero_smul, sub_zero, add_neg_cancel]
    · intro x y z
      simp only [hshift3, hα1s, hα2l, hα2r, zero_smul, sub_zero, neg_zero,
        add_zero, add_neg_cancel]
    · intro x
      simp [map_sub, hα1s]
    · intro x y
      simp only [hneg, hshift2, map_neg, hα1s, neg_zero, zero_smul, add_zero,
        neg_add_cancel]
    · intro x y z
      simp only [hneg, hshift3, map_neg, LinearMap.neg_apply, hα1s, hα2l, hα2r,
        neg_zero, zero_smul, add_zero, neg_add_cancel]
  · intro R V _ _ ε m1 m2 m3 hm1 hm2 hm3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intros; simp [hm1, hm2, hm3])
  · intro V _ ε m1 m2 f2 hε hm1 hmε hleib
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [map_add, hleib, hm1, hmε, hε, map_zero, AddMonoidHom.zero_apply,
        zero_add, add_zero, map_neg, AddMonoidHom.neg_apply]
      abel
    · intro x y
      abel
    · intro x y
      simp only [map_neg]
      abel
