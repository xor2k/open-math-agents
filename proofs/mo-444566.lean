import OMAStatements.S_mo_444566
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace OMA.S_mo_444566_proof

open OMA.S_mo_444566

private lemma r_zero (S : CorrespondenceRing) : S.r 0 = 0 := by
  have h := S.r_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma r_sub (S : CorrespondenceRing) (a b : S.Corr) :
    S.r (a - b) = S.r a - S.r b := by
  have h : S.r (-b) = -S.r b := by
    apply eq_neg_of_add_eq_zero_left
    rw [← S.r_add, neg_add_cancel, r_zero]
  rw [sub_eq_add_neg, S.r_add, h, sub_eq_add_neg]

private lemma deg_sub (S : CorrespondenceRing) (x y : S.CH0) :
    S.deg (x - y) = S.deg x - S.deg y := by
  have h := S.deg_add (x - y) y
  rw [sub_add_cancel] at h
  omega

private lemma r_mul (S : CorrespondenceRing) (a b : S.Corr) :
    S.r (a * b) = S.act a (S.r b) := by
  rw [S.r_eq_act_eta (a * b), S.act_mul, ← S.r_eq_act_eta]

private lemma r_mul_left_zero (S : CorrespondenceRing) (a b : S.Corr)
    (h : S.r a = 0) : S.r (a * b) = 0 := by
  rw [r_mul, S.moving_lemma a _ h]

private lemma r_mul_right_zero (S : CorrespondenceRing) (a b : S.Corr)
    (h : S.r b = 0) : S.r (a * b) = 0 := by
  rw [r_mul, h]
  have hz := S.act_add_right a 0 0
  rw [add_zero] at hz
  exact add_left_cancel (hz.symm.trans (add_zero _).symm)

private noncomputable def descendedStar (S : CorrespondenceRing) (x y : S.CH0) : S.CH0 :=
  S.act (Classical.choose (S.r_surj x)) y

private lemma descendedStar_r (S : CorrespondenceRing) (a b : S.Corr) :
    descendedStar S (S.r a) (S.r b) = S.r (a * b) := by
  let c := Classical.choose (S.r_surj (S.r a))
  have hc : S.r (c - a) = 0 := by
    rw [r_sub, Classical.choose_spec (S.r_surj (S.r a)), sub_self]
  have h := r_mul_left_zero S (c - a) b hc
  rw [sub_mul, r_sub, sub_eq_zero] at h
  change S.act c (S.r b) = S.r (a * b)
  rwa [← r_mul]

private lemma descendedStar_spec (S : CorrespondenceRing) :
    IsDescendedMul S (descendedStar S) := by
  refine ⟨descendedStar_r S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, rfl⟩ := S.r_surj x
    obtain ⟨b, rfl⟩ := S.r_surj y
    obtain ⟨c, rfl⟩ := S.r_surj z
    simp only [descendedStar_r, mul_assoc]
  · intro x
    obtain ⟨a, rfl⟩ := S.r_surj x
    simp only [descendedStar_r, one_mul]
  · intro x
    obtain ⟨a, rfl⟩ := S.r_surj x
    simp only [descendedStar_r, mul_one]
  · intro x y z
    obtain ⟨a, rfl⟩ := S.r_surj x
    obtain ⟨b, rfl⟩ := S.r_surj y
    obtain ⟨c, rfl⟩ := S.r_surj z
    rw [← S.r_add, descendedStar_r, descendedStar_r, descendedStar_r, add_mul, S.r_add]
  · intro x y z
    exact S.act_add_right _ y z
  · intro x y
    change S.deg (S.act (Classical.choose (S.r_surj x)) y) = _
    rw [S.deg_act, Classical.choose_spec (S.r_surj x)]

private def cremonaCorr : CorrespondenceRing where
  Corr := Int × Int
  CH0 := Int
  instRing := inferInstance
  instAddCommGroup := inferInstance
  r p := p.1
  r_add _ _ := rfl
  r_surj z := ⟨(z, 0), rfl⟩
  act p z := p.1 * z
  act_one := one_mul
  act_mul p q z := mul_assoc p.1 q.1 z
  act_add_left p q z := add_mul p.1 q.1 z
  act_add_right p z w := mul_add p.1 z w
  r_eq_act_eta p := (mul_one p.1).symm
  moving_lemma p z h := by simp [h]
  deg z := z
  deg_add _ _ := rfl
  deg_eta := rfl
  deg_act _ _ := rfl

private def cremonaValue (f : Intˣ) : Int × Int := (1, if f = 1 then 1 else 2)

private def cremonaGraph : BirGraph cremonaCorr Intˣ where
  graph := cremonaValue
  graph_one := by
    change (1, if (1 : Intˣ) = 1 then 1 else 2) = ((1, 1) : Int × Int)
    simp
  deg_graph _ := rfl
  r_graph_mul _ _ := rfl

private def torsionCorr : CorrespondenceRing where
  Corr := Int × ZMod 3
  CH0 := Int × ZMod 3
  instRing := inferInstance
  instAddCommGroup := inferInstance
  r x := x
  r_add _ _ := rfl
  r_surj z := ⟨z, rfl⟩
  act a z := a * z
  act_one := one_mul
  act_mul := mul_assoc
  act_add_left := add_mul
  act_add_right := mul_add
  r_eq_act_eta a := (mul_one a).symm
  moving_lemma a z h := by rw [h, zero_mul]
  deg x := x.1
  deg_add _ _ := rfl
  deg_eta := rfl
  deg_act _ _ := rfl

private def torsionStar (x y : Int × ZMod 3) : Int × ZMod 3 := x * y

private lemma torsionStar_spec : IsDescendedMul torsionCorr torsionStar :=
  ⟨fun _ _ => rfl, @mul_assoc (Int × ZMod 3) _,
    @one_mul (Int × ZMod 3) _, @mul_one (Int × ZMod 3) _,
    @add_mul (Int × ZMod 3) _ _ _, @mul_add (Int × ZMod 3) _ _ _, fun _ _ => rfl⟩

private def torsionValue (f : Intˣ) : Int × ZMod 3 := (1, ((f : Int) : ZMod 3))

private def torsionGraph : BirGraph torsionCorr Intˣ where
  graph := torsionValue
  graph_one := by
    change ((1 : Int), (((1 : Intˣ) : Int) : ZMod 3)) = (1, 1)
    simp
  deg_graph _ := rfl
  r_graph_mul f g := by
    change ((1 : Int), (((f * g : Intˣ) : Int) : ZMod 3)) =
      (1 * 1, ((f : Int) : ZMod 3) * ((g : Int) : ZMod 3))
    simp [Int.cast_mul]

end OMA.S_mo_444566_proof

open OMA.S_mo_444566 OMA.S_mo_444566_proof in
theorem OMA.solution : type_of% @OMA.S_mo_444566.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    refine ⟨r_mul_left_zero S, r_mul_right_zero S,
      ⟨descendedStar S, descendedStar_spec S, ?_⟩⟩
    intro star' hstar' x y
    obtain ⟨a, rfl⟩ := S.r_surj x
    obtain ⟨b, rfl⟩ := S.r_surj y
    rw [hstar'.1, descendedStar_r]
  · intro S star hstar
    obtain ⟨hmul, _, hleft, hright, haddl, haddr, hdeg⟩ := hstar
    have hzleft (y : S.CH0) : star 0 y = 0 := by
      have h := haddl 0 0 y
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hzright (x : S.CH0) : star x 0 = 0 := by
      have h := haddr x 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hx
      rw [hdeg, hx, zero_mul]
    · intro x y hy
      rw [hdeg, hy, mul_zero]
    · intro m n x y hm hn
      have hl (k : Nat) : natMul k (star x y) = star (natMul k x) y := by
        induction k with
        | zero => simp only [natMul, hzleft]
        | succ k ih => simp only [natMul, ih, haddl]
      have hr (k : Nat) : natMul k (star x y) = star x (natMul k y) := by
        induction k with
        | zero => simp only [natMul, hzright]
        | succ k ih => simp only [natMul, ih, haddr]
      exact ⟨by rw [hl, hm, hzleft], by rw [hr, hn, hzright]⟩
    · intro G _ B
      let t := torsionClass S B
      have hgraph (f g : G) : S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g) := by
        rw [B.r_graph_mul, r_mul]
      have hstargraph (f g : G) :
          star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g)) := by
        rw [hmul, hgraph]
      have htone : t 1 = 0 := by
        change S.r (B.graph 1) - S.r 1 = 0
        rw [B.graph_one, sub_self]
      have htdeg (f : G) : S.deg (t f) = 0 := by
        change S.deg (S.r (B.graph f) - S.r 1) = 0
        rw [deg_sub, B.deg_graph, S.deg_eta, sub_self]
      have hdecomp (f : G) : S.r (B.graph f) = S.r 1 + t f := by
        change S.r (B.graph f) = S.r 1 + (S.r (B.graph f) - S.r 1)
        abel
      have hlaw (f g : G) : t (f * g) = t f + t g + star (t f) (t g) := by
        calc
          t (f * g) = star (S.r (B.graph f)) (S.r (B.graph g)) - S.r 1 := by
            rw [hstargraph]
            rfl
          _ = t f + t g + star (t f) (t g) := by
            rw [hdecomp f, hdecomp g]
            simp only [haddl, haddr, hleft, hright]
            abel
      refine ⟨hgraph, hstargraph, htone, htdeg, hlaw, ?_, ?_, ?_⟩
      · intro f
        change t f + t f⁻¹ + star (t f) (t f⁻¹) = 0
        rw [← hlaw, mul_inv_cancel, htone]
      · intro f hf
        change star (t f) (t f) = -(t f + t f)
        calc
          star (t f) (t f) = (t f + t f + star (t f) (t f)) - (t f + t f) := by abel
          _ = -(t f + t f) := by rw [← hlaw, hf, htone, zero_sub]
      · intro hsq f g
        change t (f * g) = t f + t g
        rw [hlaw, hsq _ _ (htdeg f) (htdeg g), add_zero]
  · let ell : Int × Int := (0, 1)
    refine ⟨cremonaCorr, ell, Intˣ, inferInstance, cremonaGraph, (-1 : Intˣ),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · change cremonaValue (-1) = (1 : Int × Int) + ell
      decide
    · change cremonaValue (-1) * cremonaValue (-1) =
        (1 : Int × Int) + (ell + ell + ell)
      decide
    · change cremonaValue (-1) * cremonaValue (-1) ≠ cremonaValue (-1 * -1)
      decide
    · rfl
    · rfl
  · let t (u : Intˣ) := torsionValue u - 1
    refine ⟨torsionCorr, torsionStar, Intˣ, inferInstance, torsionGraph, (-1 : Intˣ),
      torsionStar_spec, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · rintro ⟨d, t⟩ hd
      change d = 0 at hd
      subst d
      have h : ∀ t : ZMod 3, 0 + t + t + t = 0 := by decide
      change ((0 : Int), 0 + t + t + t) = (0, 0)
      rw [h t]
    · change t (-1) ≠ 0
      decide
    · change torsionStar (t (-1)) (t (-1)) ≠ 0
      decide
    · change t (-1 * -1) ≠ t (-1) + t (-1)
      decide
