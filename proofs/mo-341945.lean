import OMAStatements.S_mo_341945
import Mathlib

open OMA.S_mo_341945
namespace Rays

private lemma den (z : ℤ) (h : 0 < z) :
    ((z.toNat - 1 : ℕ) : ℤ) + 1 = z := by omega

private lemma braid (x : LiftedRay) :
    rayEq (twistGammaPow 1 (stab 1 x)) (twistC (twistGammaPow 1 (twistC x))) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · exact ⟨rfl, rfl⟩
  simp [stab, twistGammaPow, twistC]
  split_ifs <;> simp [twistGammaPow, twistC, rayEq] <;>
    (try split_ifs) <;> simp_all [rayEq] <;> try omega

private lemma one (k a : ℤ) (b : ℕ) :
    stab 1 ⟨k, .slope a b⟩ =
      if a < 0 then ⟨k, .slope (a + (b + 1 : ℤ)) ((-a).toNat - 1)⟩
      else if a = 0 then ⟨k+1, .horiz⟩
      else ⟨k+1, .slope (-(a + (b + 1 : ℤ))) (a.toNat - 1)⟩ := by
  simp [stab, twistGammaPow, twistC]
  split_ifs <;> simp <;> omega

private lemma hor (q k : ℤ) : stab q ⟨k, .horiz⟩ = ⟨k, .slope (-1) 0⟩ := rfl

private lemma cube (x : LiftedRay) :
    rayEq (iterRay (stab 1) 3 x) (shift1 1 x) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · exact ⟨rfl, trivial⟩
  simp only [iterRay, one]
  split_ifs <;> simp only [one, hor] <;>
    (try split_ifs) <;> (try simp only [one, hor]) <;>
    (try split_ifs) <;> simp [rayEq, shift1] <;> try omega
  all_goals try (congr 1 <;> omega)

private lemma gammaMono (q : ℤ) (x y : LiftedRay) (h : rayLt x y) :
    rayLt (twistGammaPow q x) (twistGammaPow q y) := by
  rcases x with ⟨i, _ | ⟨a,b⟩⟩ <;> rcases y with ⟨j, _ | ⟨c,d⟩⟩ <;>
    simp [rayLt, twistGammaPow] at * <;> try assumption
  refine h.imp id ?_
  exact fun ⟨e,l⟩ => ⟨e, by linarith⟩

private lemma cMono (x y : LiftedRay) (h : rayLt x y) : rayLt (twistC x) (twistC y) := by
  rcases x with ⟨i, _ | ⟨a,b⟩⟩ <;> rcases y with ⟨j, _ | ⟨c,d⟩⟩ <;>
    simp [rayLt, twistC] at * <;> try assumption
  all_goals split_ifs <;>
    simp (disch := omega) [den] <;> try omega
  all_goals rcases h with h | ⟨e,h⟩ <;> try omega
  all_goals
    try have hb : (0 : ℤ) ≤ b := by omega
    try have hd : (0 : ℤ) ≤ d := by omega
    try
      by_cases eq : i + 1 = j
      · right
        refine ⟨eq, ?_⟩
        have ha : a > (b : ℤ) + 1 := by omega
        nlinarith
      · omega
  all_goals first | (right; constructor <;> [omega; nlinarith]) | (exfalso; nlinarith)

private lemma six (x : LiftedRay) : rayEq (iterRay (stab 1) 6 x) (shiftFull x) := by
  have h := cube (iterRay (stab 1) 3 x)
  have g := cube x
  change rayEq (iterRay (stab 1) 3 (iterRay (stab 1) 3 x)) (shiftFull x)
  generalize iterRay (stab 1) 3 x = y at *
  generalize iterRay (stab 1) 3 y = z at *
  rcases x with ⟨i, _ | ⟨a,b⟩⟩ <;> rcases y with ⟨j, _ | ⟨c,d⟩⟩ <;>
    rcases z with ⟨k, _ | ⟨u,v⟩⟩ <;> simp [rayEq, shiftFull, shift1] at * <;> try omega
  refine ⟨by omega, ?_⟩
  apply mul_right_cancel₀ (show (d : ℤ) + 1 ≠ 0 by omega)
  linear_combination (b + 1 : ℤ) * h.2 + (v + 1 : ℤ) * g.2

private lemma deck (q d : ℤ) (x : LiftedRay) :
    stab q (shift1 d x) = shift1 d (stab q x) := by
  rcases x with ⟨i, _ | ⟨a,b⟩⟩
  · rfl
  simp [stab, shift1, twistGammaPow, twistC]
  split_ifs <;> simp <;> omega

private lemma uniqueLe (f : LiftedRay → LiftedRay) (p r : ℤ) (d e : ℕ)
    (h : HasFDTC f p d) (g : HasFDTC f r e) : p * e ≤ r * d := by
  let m := 2*d*e+1
  let x : LiftedRay := ⟨0,.horiz⟩
  have a := mul_le_mul_of_nonneg_right (h.2 x m (by unfold m; omega)).1
    (Int.natCast_nonneg e)
  have b := mul_le_mul_of_nonneg_right (g.2 x m (by unfold m; omega)).2
    (Int.natCast_nonneg d)
  by_contra! l
  have c := mul_le_mul_of_nonneg_left (show r*d + 1 ≤ p*e by omega) (Int.natCast_nonneg m)
  have eq : (m : ℤ) = 2*d*e+1 := by unfold m; push_cast; rfl
  linarith

private lemma bounds (q p : ℤ) (d : ℕ) (hd : 0 < d) (r : RayCoord)
    (h : ∀ (m : ℕ) (k : ℤ),
      -(d : ℤ) ≤ d * ((iterRay (stab q) m ⟨k,r⟩).sheet - k) - 2 * m * p ∧
      d * ((iterRay (stab q) m ⟨k,r⟩).sheet - k) - 2 * m * p ≤ (d : ℤ)) :
    HasFDTC (stab q) p d := by
  refine ⟨hd, ?_⟩
  intro x m hm
  clear hm
  have mono : ∀ y z : LiftedRay, y.sheet < z.sheet →
      (iterRay (stab q) m y).sheet ≤ (iterRay (stab q) m z).sheet := by
    intro y z l
    have t : rayLt (iterRay (stab q) m y) (iterRay (stab q) m z) := by
      induction m with
      | zero => exact Or.inl l
      | succ m ih => exact cMono _ _ (gammaMono q _ _ ih)
    exact t.elim le_of_lt fun w => w.1.le
  have a := mul_le_mul_of_nonneg_left (mono ⟨x.sheet-1,r⟩ x (by simp)) (Int.natCast_nonneg d)
  have b := mul_le_mul_of_nonneg_left (mono x ⟨x.sheet+1,r⟩ (by simp)) (Int.natCast_nonneg d)
  constructor
  · linarith [(h m (x.sheet-1)).1]
  · linarith [(h m (x.sheet+1)).2]

private lemma low (q : ℤ) (hq : q ≤ 0) : HasFDTC (stab q) 0 1 := by
  apply bounds q 0 1 (by decide) (.slope (-1) 0)
  intro m k
  have aux : ∃ a b, a ≤ 0 ∧ iterRay (stab q) m ⟨k,.slope (-1) 0⟩ =
      ⟨k,.slope a b⟩ := by
    induction m with
    | zero => exact ⟨-1,0,by decide,rfl⟩
    | succ m ih =>
      obtain ⟨a,b,ha,e⟩ := ih
      have l := mul_nonpos_of_nonpos_of_nonneg hq (show 0 ≤ (b : ℤ)+1 by omega)
      rw [iterRay,e]
      simp only [stab,twistGammaPow,twistC,if_pos (show a+q*(b+1 : ℤ) < b+1 by omega)]
      exact ⟨_,_,by omega,rfl⟩
  obtain ⟨_,_,_,e⟩ := aux
  simp [e]

private lemma high (q : ℤ) (hq : 4 ≤ q) : HasFDTC (stab q) 1 2 := by
  apply bounds q 1 2 (by decide) (.slope (-1) 0)
  intro m k
  have aux : ∃ (a : ℤ) (b : ℕ), -2 * (b+1 : ℤ) ≤ a ∧ iterRay (stab q) m ⟨k,.slope (-1) 0⟩ =
      ⟨k+m,.slope a b⟩ := by
    induction m with
    | zero => exact ⟨-1,0,by decide,by simp [iterRay]⟩
    | succ m ih =>
      obtain ⟨a,b,ha,e⟩ := ih
      have l := mul_le_mul_of_nonneg_right hq (show 0 ≤ (b : ℤ)+1 by omega)
      rw [iterRay,e]
      simp only [stab,twistGammaPow,twistC,if_neg (show ¬ a+q*(b+1 : ℤ) < b+1 by omega),
        if_neg (show a+q*(b+1 : ℤ) ≠ b+1 by omega), Nat.cast_succ, ← add_assoc]
      exact ⟨_,_,by omega,rfl⟩
  obtain ⟨_,_,_,e⟩ := aux
  simp [e]

private lemma tailIter (f : LiftedRay → LiftedRay) (m n : ℕ) (x : LiftedRay) :
    iterRay f (m+n) x = iterRay f m (iterRay f n x) := by
  induction m with
  | zero => simp [iterRay]
  | succ m ih => rw [Nat.succ_add, iterRay, ih, iterRay]

private lemma small (q : ℤ) (d : ℕ)
    (casesQ : q = 1 ∧ d = 6 ∨ q = 2 ∧ d = 4 ∨ q = 3 ∧ d = 3) :
    HasFDTC (stab q) 1 d := by
  apply bounds q 1 d (by omega) .horiz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k
    rcases casesQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · by_cases hm : m < 3
      · interval_cases m <;> norm_num [iterRay,stab,twistC,twistGammaPow]
      rw [show m = m-3+3 by omega, tailIter, show iterRay (stab 1) 3 ⟨k,.horiz⟩ =
        ⟨k+1,.horiz⟩ by rfl]
      have := ih (m-3) (by omega) (k+1)
      omega
    · by_cases hm : m < 2
      · interval_cases m <;> norm_num [iterRay,stab,twistC,twistGammaPow]
      rw [show m = m-2+2 by omega, tailIter, show iterRay (stab 2) 2 ⟨k,.horiz⟩ =
        ⟨k+1,.horiz⟩ by rfl]
      have := ih (m-2) (by omega) (k+1)
      omega
    · by_cases hm : m < 3
      · interval_cases m <;> norm_num [iterRay,stab,twistC,twistGammaPow]
      rw [show m = m-3+3 by omega, tailIter, show iterRay (stab 3) 3 ⟨k,.horiz⟩ =
        ⟨k+1+1,.horiz⟩ by rfl]
      have := ih (m-3) (by omega) (k+1+1)
      omega

private lemma forward (q : ℤ) (hq : 0 ≤ q) (x : LiftedRay) :
    rayLt x (stab q x) ∨ (q = 0 ∧ rayEq x (stab q x)) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · exact Or.inl (Or.inr ⟨rfl,trivial⟩)
  let D := (b : ℤ)+1
  let w := a + q*D
  have hd : 0 < D := by unfold D; omega
  change rayLt _ (twistC ⟨k,.slope w b⟩) ∨ _ ∧ rayEq _ (twistC ⟨k,.slope w b⟩)
  unfold twistC
  dsimp only
  split_ifs
  · simp only [rayLt,rayEq]
    rw [den _ (by omega)]
    by_cases hz : q = 0
    · by_cases hw : w = 0
      · right
        have ha : a = 0 := by simp [w,hz] at hw; exact hw
        simp [hz,ha,hw]
      left
      right
      refine ⟨trivial, ?_⟩
      have ha : w = a := by simp [w,hz]
      nlinarith [sq_pos_of_ne_zero hw]
    left
    right
    refine ⟨trivial, ?_⟩
    have hw : a < w := by unfold w; have := mul_pos (show 0 < q by omega) hd; omega
    nlinarith [mul_lt_mul_of_pos_right hw (show 0 < (b : ℤ)+1-w by omega), sq_nonneg w]
  · exact Or.inl (Or.inl (by simp))
  · exact Or.inl (Or.inl (by simp))

private lemma rightIff (q : ℤ) : IsRightVeering (stab q) ↔ 0 ≤ q := by
  constructor
  · intro h
    have t := h ⟨0,.slope 0 0⟩
    by_contra! hq
    simp [rayLe, rayLt, rayEq, stab, twistC, twistGammaPow, show q < 1 by omega] at t
    omega
  · intro h x
    exact (forward q h x).imp id And.right

private lemma strictIff (q : ℤ) : IsStrictlyRightVeering (stab q) ↔ 0 < q := by
  constructor
  · intro h
    have t := h ⟨0,.slope 0 0⟩
    by_contra! hq
    simp [rayLt, stab, twistC, twistGammaPow, show q < 1 by omega] at t
    omega
  · intro h x
    exact (forward q h.le x).resolve_right fun e => h.ne' e.1

end Rays

open Rays

theorem OMA.solution : type_of% @OMA.S_mo_341945.main := by
  have h1 := small 1 6 (by decide)
  have h2 := small 2 4 (by decide)
  have h3 := small 3 3 (by decide)
  refine ⟨⟨braid, six, deck, fun q x y h => cMono _ _ (gammaMono q x y h)⟩,
    fun f p r d e h g => le_antisymm (uniqueLe f p r d e h g) (uniqueLe f r p e d g h),
    ⟨low,h1,h2,h3,high,?_⟩, ⟨rightIff,strictIff⟩,
    low (-5) (by decide), fun h => (by decide : ¬ (0 : ℤ) ≤ -5) ((rightIff _).mp h)⟩
  intro q
  by_cases l : q ≤ 0
  · exact ⟨0,1,low q l,by decide,by decide⟩
  by_cases u : 4 ≤ q
  · exact ⟨1,2,high q u,by decide,by decide⟩
  have lo : 1 ≤ q := by omega
  have hi : q ≤ 3 := by omega
  interval_cases q
  · exact ⟨1,6,h1,by decide,by decide⟩
  · exact ⟨1,4,h2,by decide,by decide⟩
  · exact ⟨1,3,h3,by decide,by decide⟩
