import OMAStatements.S_oeis_a401355

open OMA.S_oeis_a401355
open GenContFract

lemma a401355_stream_add_three (x : ℝ) (n : ℕ) :
    IntFractPair.stream (x + 3) (n + 1) = IntFractPair.stream x (n + 1) := by
  induction n with
  | zero =>
      have h : Int.fract (x + 3) = Int.fract x := Int.fract_add_intCast x 3
      simp [IntFractPair.stream, IntFractPair.of, h]
  | succ n ih =>
      exact congrArg (fun o => o.bind fun p =>
        if p.fr = 0 then none else some (IntFractPair.of p.fr⁻¹)) ih

lemma a401355_of_add_three (x : ℝ) :
    (GenContFract.of (x + 3)).s = (GenContFract.of x).s ∧
      (GenContFract.of (x + 3)).h = (GenContFract.of x).h + 3 := by
  constructor
  · have h : Stream'.Seq.tail (⟨IntFractPair.stream (x + 3), IntFractPair.stream_isSeq (x + 3)⟩ :
        Stream'.Seq (IntFractPair ℝ)) =
        Stream'.Seq.tail ⟨IntFractPair.stream x, IntFractPair.stream_isSeq x⟩ := by
      apply Subtype.ext
      funext n
      exact a401355_stream_add_three x n
    unfold GenContFract.of IntFractPair.seq1
    rw [h]
  · change (↑⌊x + (3 : ℤ)⌋ : ℝ) = (↑⌊x⌋ : ℝ) + 3
    rw [Int.floor_add_intCast, Int.cast_add]
    norm_num

lemma a401355_contsAux_add (f g : GenContFract ℝ) (c : ℝ)
    (hs : g.s = f.s) (hh : g.h = f.h + c) (n : ℕ) :
    g.contsAux n = ⟨(f.contsAux n).a + c * (f.contsAux n).b, (f.contsAux n).b⟩ := by
  let R (k : ℕ) : Prop :=
    g.contsAux k = ⟨(f.contsAux k).a + c * (f.contsAux k).b, (f.contsAux k).b⟩
  have step (k : ℕ) (hk : R k) (hk1 : R (k + 1)) : R (k + 2) := by
    dsimp only [R] at hk hk1 ⊢
    simp only [GenContFract.contsAux, hs]
    cases he : f.s.get? k with
    | none => exact hk1
    | some p =>
        rw [hk, hk1]
        simp only [nextConts, nextNum, nextDen]
        congr 1
        ring
  have both (k : ℕ) : R k ∧ R (k + 1) := by
    induction k with
    | zero =>
        constructor
        · simp [R, GenContFract.contsAux]
        · simp [R, GenContFract.contsAux, hh]
    | succ k ih => exact ⟨ih.2, step k ih.1 ih.2⟩
  exact (both n).1

theorem OMA.solution : type_of% @OMA.S_oeis_a401355.main := by
  have h8 : Real.logb 2 8 = 3 := by
    calc
      Real.logb 2 8 = Real.logb 2 ((2 : ℝ) ^ 3) := by norm_num
      _ = 3 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
  have hlog : Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) := by
    rw [Real.logb_div (by norm_num) (by norm_num), h8]
  have hx : Real.logb 2 9 = Real.logb 2 (9 / 8) + 3 := by linarith
  have hcf : cf9.s = cf98.s ∧ cf9.h = cf98.h + 3 := by
    simpa only [cf9, cf98, hx] using a401355_of_add_three (Real.logb 2 (9 / 8))
  have hpair (n : ℕ) :
      cf9.conts n = ⟨cf98.nums n + 3 * cf98.dens n, cf98.dens n⟩ :=
    a401355_contsAux_add cf98 cf9 3 hcf.1 hcf.2 (n + 1)
  have hdens (n : ℕ) : a n = cf98.dens n := by
    have h := congrArg Pair.b (hpair n)
    exact h
  have hnums (n : ℕ) : N n = cf98.nums n + 3 * cf98.dens n := by
    have h := congrArg Pair.a (hpair n)
    exact h
  refine ⟨hlog, hcf, fun n => (hdens n).symm, ?_⟩
  intro n
  change (N n - 3 * a n) / a n = cf98.nums n / cf98.dens n
  rw [hnums n, hdens n, add_sub_cancel_right]
