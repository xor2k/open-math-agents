import OMAStatements.S_mo_243480
import Mathlib

namespace OMA.S_mo_243480.Sol
open OMA.S_mo_243480

lemma avg_congr (n : ℕ) : ∀ (F G : List Bool → ℝ), (∀ bs, F bs = G bs) → avg n F = avg n G := by
  intro F G h
  have : F = G := funext h
  rw [this]

lemma avg_sub (n : ℕ) : ∀ (F G : List Bool → ℝ), avg n (fun bs => F bs - G bs) = avg n F - avg n G := by
  induction n with
  | zero => intro F G; rfl
  | succ n ih =>
    intro F G
    simp only [avg]
    rw [← ih]
    apply congrArg
    funext bs
    ring

lemma avg_half (n : ℕ) : ∀ (F : List Bool → ℝ), avg n (fun bs => F bs / 2) = avg n F / 2 := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    simp only [avg]
    rw [← ih]
    apply congrArg
    funext bs
    ring

lemma step_abs (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ |x|) (s : ℝ) (hs : |s| = η) :
    |x| ≤ |(1 + η) * x + s| := by
  have h1 : |(1+η) * x| = (1+η) * |x| := by rw [abs_mul, abs_of_pos (by linarith)]
  have := abs_sub_abs_le_abs_sub ((1+η)*x) (-s)
  rw [sub_neg_eq_add, abs_neg, hs, h1] at this
  nlinarith

lemma endpt_step (η : ℝ) (b : Bool) (bs : List Bool) :
    endpt η (b :: bs) = (1 + η) * endpt η bs + (if b then η else -η) := rfl

lemma sabs (η : ℝ) (hη : 0 < η) (b : Bool) : |(if b then η else -η)| = η := by
  cases b <;> simp [abs_of_pos hη]

lemma hit_ge (η : ℝ) (hη : 0 < η) : ∀ bs : List Bool,
    hasHit (fun x => |x| = 1) η bs → 1 ≤ |endpt η bs| := by
  intro bs
  induction bs with
  | nil => intro h; simp [hasHit] at h
  | cons b bs ih =>
    intro h
    rcases h with h | h
    · exact h.ge
    · have := ih h
      exact this.trans (step_abs η hη _ this _ (sabs η hη b))

lemma hit_ge' (η : ℝ) (hη : 0 < η) : ∀ bs : List Bool,
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  intro bs
  induction bs with
  | nil => simp [hasHit, endpt]
  | cons b bs ih =>
    constructor
    · intro h
      rcases h with h | h
      · exact h
      · have := ih.1 h
        exact this.trans (step_abs η hη _ this _ (sabs η hη b))
    · intro h; exact Or.inl h

lemma nohit_ne (η : ℝ) : ∀ bs : List Bool,
    ¬ hasHit (fun x => |x| = 1) η bs → |endpt η bs| ≠ 1 := by
  intro bs h h2
  apply h
  cases bs with
  | nil => simp [endpt] at h2
  | cons b bs => exact Or.inl h2

theorem sol : ∀ (η : ℝ), 0 < η → ∀ n : ℕ,
    (avg (n+1) (fun bs => indicator (|endpt η bs| = 1 ∧
      ¬ hasHit (fun x => |x| = 1) η bs.tail)) = boundary η (n+1) - boundary η n / 2) ∧
    (avg n (fun bs => indicator (hasHit (fun x => 1 ≤ |x|) η bs)) =
      avg n (fun bs => indicator (1 ≤ |endpt η bs|))) := by
  intro η hη n
  refine ⟨?_, ?_⟩
  · unfold boundary
    simp only [avg]
    rw [← avg_half, ← avg_sub]
    apply avg_congr
    intro bs
    simp only [List.tail_cons]
    set x := endpt η bs with hx
    simp only [endpt_step, ← hx]
    unfold indicator
    by_cases hh : hasHit (fun x => |x| = 1) η bs
    · have h1 := hit_ge η hη bs hh
      rw [← hx] at h1
      simp only [hh, not_true_eq_false, and_false, if_false, add_zero]
      simp only [if_true, Bool.false_eq_true, if_false]
      rcases h1.eq_or_lt with h2 | h2
      · have h3 : |x| = 1 := h2.symm
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.1 h3 with h4 | h4
        · rw [h4]
          have a1 : ¬ |(1 + η) * 1 + η| = 1 := by
            rw [abs_of_pos (by linarith)]; intro h; linarith
          have a2 : |(1 + η) * 1 + -η| = 1 := by norm_num
          rw [if_neg a1, if_pos a2]; norm_num
        · rw [h4]
          have a1 : ¬ |(1 + η) * (-1) + -η| = 1 := by
            rw [abs_of_neg (by linarith)]; intro h; linarith
          have a2 : |(1 + η) * (-1) + η| = 1 := by norm_num
          rw [if_neg a1, if_pos a2]; norm_num
      · have key : ∀ s : ℝ, |s| = η → ¬ |(1 + η) * x + s| = 1 := by
          intro s hs h
          have h1' : |(1+η) * x| = (1+η) * |x| := by rw [abs_mul, abs_of_pos (by linarith)]
          have := abs_sub_abs_le_abs_sub ((1+η)*x) (-s)
          rw [sub_neg_eq_add, abs_neg, hs, h1', h] at this
          nlinarith
        have k1 := key η (abs_of_pos hη)
        have k2 := key (-η) (by rw [abs_neg, abs_of_pos hη])
        have h3 : ¬ |x| = 1 := by intro h; linarith
        simp [k1, k2, h3]
    · have := nohit_ne η bs hh
      rw [← hx] at this
      simp only [hh, not_false_eq_true, and_true, this, if_false]
      simp
  · apply avg_congr
    intro bs
    simp only [hit_ge' η hη bs]

end OMA.S_mo_243480.Sol

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := OMA.S_mo_243480.Sol.sol
