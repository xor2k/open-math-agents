import OMAStatements.S_mo_30588
import Mathlib

open OMA.S_mo_30588

namespace TwistProof

variable {g : ℕ}

lemma combine (f h : Fin g → ℤ) (a : ℤ) :
    sumFin (fun i => f i + a * h i) = sumFin f + a * sumFin h := by
  induction g with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => h i.succ)]
    ring

lemma skew (u v : Vec2 g) : sympForm g u v = -sympForm g v u := by
  induction g with
  | zero => simp [sympForm, sumFin]
  | succ n ih =>
    have e := ih (fun i => u i.succ) (fun i => v i.succ)
    unfold sympForm at *
    simp only [sumFin]
    rw [e]
    ring

lemma selfPair (u : Vec2 g) : sympForm g u u = 0 := by
  have := skew u u
  omega

lemma left (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) v =
    sympForm g u v + sympForm g u c * sympForm g c v := by
  unfold dehnTwist sympForm
  rw [← combine]
  congr 1
  funext i
  dsimp
  ring

lemma right (c u v : Vec2 g) :
    sympForm g u (dehnTwist g c v) =
    sympForm g u v + sympForm g v c * sympForm g u c := by
  rw [skew, left, skew v u, skew c u]
  ring

lemma invariant (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v := by
  rw [left, right, right, selfPair, skew c v]
  ring

lemma invPair (c v : Vec2 g) :
    sympForm g (dehnTwistInv g c v) c = sympForm g v c := by
  unfold dehnTwistInv sympForm
  apply congrArg sumFin
  funext i
  dsimp
  ring

lemma first (c v : Vec2 g) (i : Fin g) :
    (dehnTwist g c v i).1 = (v i).1 + sympForm g v c * (c i).1 := rfl

lemma second (c v : Vec2 g) (i : Fin g) :
    (dehnTwist g c v i).2 = (v i).2 + sympForm g v c * (c i).2 := rfl

def mix (u v : Vec2 g) (a : ℤ) : Vec2 g :=
  fun i => ((u i).1 + a * (v i).1, (u i).2 + a * (v i).2)

lemma twistMix (c u v : Vec2 g) (a : ℤ) :
    dehnTwist g c (mix u v a) = mix (dehnTwist g c u) (dehnTwist g c v) a := by
  have e : sympForm g (mix u v a) c = sympForm g u c + a * sympForm g v c := by
    unfold sympForm
    rw [← combine]
    apply congrArg sumFin
    funext i
    simp only [mix]
    ring
  funext i
  unfold dehnTwist
  rw [e]
  simp only [mix, Prod.mk.injEq]
  constructor <;> ring

lemma iterMix (w : List (Vec2 g)) (n : ℕ) (u v : Vec2 g) (a : ℤ) :
    iterWord g w n (mix u v a) = mix (iterWord g w n u) (iterWord g w n v) a := by
  have word (x y : Vec2 g) :
      applyWord g w (mix x y a) = mix (applyWord g w x) (applyWord g w y) a := by
    induction w with
    | nil => rfl
    | cons c w ih => simp only [applyWord, ih, twistMix]
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterWord, ih, word]

def sign (b : Bool) (v : Vec2 g) := if b then vecNeg v else v

lemma basis1 (w : List (Vec2 1)) (n : ℕ) (b : Bool)
    (h : iterWord 1 w n g1A = sign b g1A ∧ iterWord 1 w n g1B = sign b g1B)
    (v : Vec2 1) : iterWord 1 w n v = sign b v := by
  have e : v = mix (mix g1A g1A ((v 0).1 - 1)) g1B (v 0).2 := by
    funext i
    fin_cases i
    simp [mix, g1A, g1B]
  rw [e, iterMix, iterMix, h.1, h.2]
  cases b
  · rfl
  · funext i
    simp [sign, vecNeg, mix]
    constructor <;> ring

lemma basis2 (w : List (Vec2 2)) (n : ℕ) (b : Bool)
    (h : iterWord 2 w n g2C1 = sign b g2C1 ∧ iterWord 2 w n g2C2 = sign b g2C2 ∧
         iterWord 2 w n g2C3 = sign b g2C3 ∧ iterWord 2 w n g2C4 = sign b g2C4)
    (v : Vec2 2) : iterWord 2 w n v = sign b v := by
  have e : v = mix (mix (mix (mix g2C1 g2C1 ((v 0).1 + (v 1).1 - 1))
      g2C2 (v 0).2) g2C3 (v 1).1) g2C4 (v 1).2 := by
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [mix, g2C1, g2C2, g2C3, g2C4] <;> ring
  rw [e, iterMix, iterMix, iterMix, iterMix, h.1, h.2.1, h.2.2.1, h.2.2.2]
  cases b
  · rfl
  · funext i
    simp [sign, vecNeg, mix]
    constructor <;> ring

lemma exactOrder (w : List (Vec2 g)) (d : ℕ) (v : Vec2 g)
    (hd : 0 < d) (period : ∀ u, iterWord g w d u = u)
    (small : ∀ k : Fin d, 0 < k.val → iterWord g w k.val v ≠ v) :
    HasExactWordOrder g w d :=
  ⟨hd, period, fun k hk lt h => small ⟨k, lt⟩ hk (h v)⟩

end TwistProof

open TwistProof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g c u v
    refine ⟨invariant c u v, ?_, ?_⟩
    · funext i
      unfold dehnTwistInv
      rw [left, selfPair]
      simp [first, second]
    · funext i
      unfold dehnTwist
      rw [invPair]
      simp [dehnTwistInv]
  · intro g a b v
    have e := skew b a
    constructor
    · intro h
      funext i
      apply Prod.ext <;> simp only [first, second, left, e, h] <;> ring
    · intro h
      funext i
      rcases mul_self_eq_one_iff.mp h with h | h <;>
        apply Prod.ext <;> simp only [first, second, left, selfPair, e, h] <;> ring
  · intro g w u v
    induction w with
    | nil => rfl
    | cons c w ih => simp only [applyWord, invariant, ih]
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact exactOrder _ _ g1A (by decide) (basis1 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g1A (by decide) (basis1 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g1A (by decide) (basis1 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g1A (by decide) (basis1 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact basis1 _ _ true (by decide +kernel)
    · exact basis1 _ _ true (by decide +kernel)
  · refine ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact exactOrder _ _ g2C1 (by decide) (basis2 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g2C1 (by decide) (basis2 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g2C1 (by decide) (basis2 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g2C1 (by decide) (basis2 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact exactOrder _ _ g2C1 (by decide) (basis2 _ _ false (by decide +kernel)) (by decide +kernel)
    · exact basis2 _ _ true (by decide +kernel)
    · decide +kernel
    · exact basis2 [g2C1,g2C2,g2C3,g2C4,g2C5,g2C5,g2C4,g2C3,g2C2,g2C1] 1 true (by decide +kernel)
