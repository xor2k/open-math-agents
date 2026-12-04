import OMAStatements.S_mo_327534
open OMA.S_mo_327534

theorem OMA.solution : type_of% @OMA.S_mo_327534.main := by
  intro x y hx hx₁ hy hxy
  let s : ℝ := x^2 + y^2
  let t : ℝ := (x - 1)^2 + y^2
  let d : ℝ := x^2 - x + y^2
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hd : 0 < d := by
    dsimp [d]
    linarith only [hxy]
  have h₁x : 0 < 1 - x := sub_pos.mpr hx₁
  have hb : 0 < x / s := div_pos hx hs
  have hb₁ : x / s < 1 := (div_lt_one hs).mpr hxy
  have hc : 0 < (1 - x) / t := div_pos h₁x ht
  have hc₁ : (1 - x) / t < 1 := by
    apply (div_lt_one ht).mpr
    dsimp [t]
    nlinarith only [hxy]
  refine ⟨x, x / s, (1 - x) / t, hx, hx₁, hb, hb₁, hc, hc₁, ?_⟩
  refine ⟨(-d, -y), (-d, y), (y^2 + x*(1 - x), (1 - 2*x)*y),
    (1 - x) / t, x / s, d / (s*t), hc, hb, div_pos hd (mul_pos hs ht),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [travel, Prod.fst, Prod.snd]
    constructor <;> field_simp [ht.ne'] <;> dsimp [d, t] <;> ring
  · simp only [travel, Prod.fst, Prod.snd]
    constructor <;> field_simp [hs.ne'] <;> dsimp [d, s] <;> ring
  · simp only [travel, Prod.fst, Prod.snd]
    constructor <;> field_simp [hs.ne', ht.ne'] <;> dsimp [d, s, t] <;> ring
  · simp only [bounce, Prod.fst, Prod.snd]
    constructor <;> ring
  · simp only [bounce, Prod.fst, Prod.snd]
    constructor <;> dsimp [d] <;> ring
  · simp only [bounce, Prod.fst, Prod.snd]
    constructor <;> dsimp [d] <;> ring
