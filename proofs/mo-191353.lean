import OMAStatements.S_mo_191353
open OMA.S_mo_191353
open Filter

def cylinderLaw {R : Type} [Field R] (p : ℕ → R) : List Bool → R
  | [] => 1
  | [_] => 1 / 2
  | b :: a :: w =>
    cylinderLaw p (a :: w) * (if b = a then 1 - p w.length else p w.length)

lemma cylinderLaw_nonneg (p : ℕ → ℝ) (hp : ∀ n, 1 / 2 ≤ p n ∧ p n ≤ 1)
    (w : List Bool) : 0 ≤ cylinderLaw p w := by
  induction w with
  | nil => norm_num [cylinderLaw]
  | cons b t ih =>
    cases t with
    | nil => norm_num [cylinderLaw]
    | cons a w =>
      rw [cylinderLaw]
      apply mul_nonneg ih
      split
      · exact sub_nonneg.mpr (hp _).2
      · linarith [(hp w.length).1]

lemma cylinderLaw_sum (p : ℕ → ℝ) (w : List Bool) :
    cylinderLaw p (true :: w) + cylinderLaw p (false :: w) = cylinderLaw p w := by
  cases w with
  | nil => norm_num [cylinderLaw]
  | cons a w =>
    cases a <;> simp [cylinderLaw] <;> ring

lemma cylinderLaw_one (w : List Bool) :
    cylinderLaw (fun _ => (1 : ℝ)) w ≠ 0 ↔ w.IsChain (· ≠ ·) := by
  induction w with
  | nil => simp [cylinderLaw]
  | cons b t ih =>
    cases t with
    | nil => norm_num [cylinderLaw]
    | cons a w =>
      by_cases h : b = a
      · simp [cylinderLaw, h, List.isChain_cons_cons]
      · simpa [cylinderLaw, h, List.isChain_cons_cons] using ih

lemma cylinderLaw_half (w : List Bool) :
    cylinderLaw (fun _ => (1 / 2 : ℝ)) w = (1 / 2) ^ w.length := by
  induction w with
  | nil => norm_num [cylinderLaw]
  | cons b t ih =>
    cases t with
    | nil => norm_num [cylinderLaw]
    | cons a w =>
      have h : (if b = a then (1 : ℝ) - 1 / 2 else 1 / 2) = 1 / 2 := by
        split <;> norm_num
      rw [cylinderLaw, h, ih]
      exact (pow_succ (1 / 2 : ℝ) (a :: w).length).symm

lemma cylinderLaw_weights :
    ∃ p : ℕ → ℝ, p 0 = 1 ∧ (∀ n, 1 / 2 ≤ p n ∧ p n ≤ 1) ∧
      StrictAnti p ∧ Tendsto p atTop (nhds (1 / 2)) := by
  let p : ℕ → ℝ := fun n => 1 / 2 + (1 / 2) * ((n : ℝ) + 1)⁻¹
  have hpos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · norm_num [p]
  · intro n
    have hi : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [← one_div, div_le_iff₀ (hpos n)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : 0 ≤ ((n : ℝ) + 1)⁻¹ := inv_nonneg.mpr (hpos n).le
    dsimp [p]
    constructor <;> linarith
  · intro m n h
    have hmn : (m : ℝ) + 1 < (n : ℝ) + 1 := by
      have hcast : (m : ℝ) < (n : ℝ) := by exact_mod_cast h
      linarith
    have hi : ((n : ℝ) + 1)⁻¹ < ((m : ℝ) + 1)⁻¹ := by
      simpa only [one_div] using one_div_lt_one_div_of_lt (hpos m) hmn
    dsimp [p]
    linarith
  · have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hdenom : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro b
      filter_upwards [tendsto_atTop.1 hcast b] with n hn
      linarith
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hdenom
    simpa [p] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hinv)

theorem OMA.solution : type_of% @OMA.S_mo_191353.main := by
  refine ⟨cylinderLaw, ?_, ?_, ?_, cylinderLaw_one, cylinderLaw_half, cylinderLaw_weights⟩
  · intro p
    exact ⟨rfl, fun b => rfl⟩
  · intro p b a w
    rw [cylinderLaw]
  · intro p w hp
    exact ⟨cylinderLaw_nonneg p hp w, cylinderLaw_sum p w⟩
