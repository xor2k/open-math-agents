import OMAStatements.S_mo_282027
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_282027

instance instZ (K : CharZeroDomain) : Zero K.carrier := ⟨K.zero⟩
instance instO (K : CharZeroDomain) : One K.carrier := ⟨K.one⟩
instance instA (K : CharZeroDomain) : Add K.carrier := ⟨K.add⟩
instance instN (K : CharZeroDomain) : Neg K.carrier := ⟨K.neg⟩
instance instM (K : CharZeroDomain) : Mul K.carrier := ⟨K.mul⟩

instance instCR (K : CharZeroDomain) : CommRing K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K.add_zero
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := K.mul_one
  mul_comm := K.mul_comm
  left_distrib := K.left_distrib
  right_distrib := K.right_distrib
  zero_mul := fun a => by
    have h := K.right_distrib K.zero K.zero a
    rw [K.zero_add] at h
    have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
    exact h2.symm
  mul_zero := fun a => by
    have h := K.left_distrib a K.zero K.zero
    rw [K.zero_add] at h
    have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
    exact h2.symm
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instNZ (K : CharZeroDomain) : Nontrivial K.carrier := ⟨⟨1, 0, K.one_ne_zero⟩⟩
instance instNZD (K : CharZeroDomain) : NoZeroDivisors K.carrier :=
  ⟨fun {a b} h => K.mul_eq_zero a b h⟩

variable {K : CharZeroDomain} {d : Nat}

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → K.carrier), finSum K f = ∑ i, f i
  | 0, _ => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq]; rfl

theorem eval_sum (x : Fin d → K.carrier) : ∀ {n : Nat} (f : Fin n → PolyExpr K d),
    evalPoly K (finPolySum K f) x = ∑ i, evalPoly K (f i) x
  | 0, _ => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← eval_sum]; rfl

theorem exists_prod : ∀ {n : Nat} (f : Fin n → PolyExpr K d),
    ∃ q : PolyExpr K d, ∀ x, evalPoly K q x = ∏ i, evalPoly K (f i) x
  | 0, _ => ⟨.const K.one, fun x => by rw [Fin.prod_univ_zero]; rfl⟩
  | n + 1, f => by
    obtain ⟨q, hq⟩ := exists_prod (fun i => f (Fin.castSucc i))
    refine ⟨.mul q (f (Fin.last n)), fun x => ?_⟩
    rw [Fin.prod_univ_castSucc, ← hq]; rfl

theorem eval_pullback (M : Fin d → Fin d → K.carrier) (x : Fin d → K.carrier)
    (p : PolyExpr K d) : evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x) := by
  induction p with
  | const c => rfl
  | coord i =>
    simp only [polyPullback, eval_sum]
    exact (finSum_eq _).symm
  | add p q hp hq => simp only [polyPullback, evalPoly, hp, hq]
  | neg p hp => simp only [polyPullback, evalPoly, hp]
  | mul p q hp hq => simp only [polyPullback, evalPoly, hp, hq]

/-- Right translation. -/
def rt (A : FinWeylAction K d) (w : Fin A.order) : Fin A.order ≃ Fin A.order where
  toFun u := A.mul u w
  invFun u := A.mul u (A.inv w)
  left_inv u := by simp only [A.mul_assoc, A.mul_inv, A.mul_one]
  right_inv u := by simp only [A.mul_assoc, A.inv_mul, A.mul_one]

theorem act_rt (A : FinWeylAction K d) (u w : Fin A.order) (x : Fin d → K.carrier) :
    weylAct A u (weylAct A w x) = weylAct A (rt A w u) x := (A.act_mul u w x).symm

theorem part1 (A : FinWeylAction K d) (p : PolyExpr K d) :
    IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  simp only [reynoldsPoly, eval_sum, eval_pullback]
  change ∑ u, evalPoly K p (weylAct A u (weylAct A w x)) = ∑ u, evalPoly K p (weylAct A u x)
  simp only [act_rt]
  exact Equiv.sum_comp (rt A w) (fun u => evalPoly K p (weylAct A u x))

theorem part2 (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  constructor
  · intro h
    by_contra hn
    have hne : ∀ w, ∃ i, x i ≠ weylAct A w y i := by
      intro w
      by_contra hc
      push Not at hc
      refine hn ⟨A.inv w, ?_⟩
      have hx : x = weylAct A w y := funext hc
      rw [hx]
      refine (A.act_mul _ _ _).symm.trans ?_
      rw [A.inv_mul]
      exact A.act_one y
    choose i hi using hne
    obtain ⟨g, hg⟩ := exists_prod (fun w => PolyExpr.add (.coord (i w))
      (.neg (.const (weylAct A w y (i w)))) : Fin A.order → PolyExpr K d)
    have hg' : ∀ z, evalPoly K g z = ∏ w, (z (i w) + -(weylAct A w y (i w))) := hg
    have hgx : evalPoly K g x ≠ 0 := by
      rw [hg', Finset.prod_ne_zero_iff]
      intro w _ h0
      exact hi w (add_neg_eq_zero.mp h0)
    have hgy : ∀ u, evalPoly K g (weylAct A u y) = 0 := by
      intro u
      rw [hg']
      exact Finset.prod_eq_zero (Finset.mem_univ u) (add_neg_cancel _)
    obtain ⟨P, hP⟩ := exists_prod (fun u => PolyExpr.add (.const (evalPoly K g x))
      (.neg (polyPullback K (A.mat u) g)) : Fin A.order → PolyExpr K d)
    have hP' : ∀ z, evalPoly K P z =
        ∏ u, (evalPoly K g x + -(evalPoly K g (weylAct A u z))) := by
      intro z
      rw [hP]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [evalPoly, eval_pullback]
      rfl
    have hinv : IsWeylInvariant A P := by
      intro w z
      rw [hP', hP']
      simp only [act_rt]
      exact Equiv.prod_comp (rt A w)
        (fun u => evalPoly K g x + -(evalPoly K g (weylAct A u z)))
    have hxy := h P hinv
    rw [hP', hP', Finset.prod_eq_zero (Finset.mem_univ A.one)] at hxy
    · refine Finset.prod_ne_zero_iff.mpr ?_ hxy.symm
      intro u _
      rw [hgy, neg_zero, add_zero]
      exact hgx
    · have : weylAct A A.one x = x := A.act_one x
      rw [this, add_neg_cancel]
  · rintro ⟨w, rfl⟩ p hp
    exact (hp w x).symm

theorem part3 (A : FinWeylAction K d) (S : SphericalSystem K d A) (x y : Fin d → K.carrier) :
    S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
  constructor
  · intro h
    rw [← part2]
    intro p hp
    obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
    rw [← hδ, ← hδ, ← S.hcChar_sphRep, ← S.hcChar_sphRep, h]
  · intro h
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, S.hcChar_sphRep]
    exact (part2 A x y).mpr h _ (S.hcImg_inv δ)

theorem cas (ρ : K.carrier) (x : Fin 1 → K.carrier) :
    evalPoly K (sl2CasimirPoly K ρ) x = x 0 * x 0 + -(ρ * ρ) := rfl

theorem act0 (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) x = x :=
  (sl2WeylAction K).act_one x

theorem act1 (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) x 0 = - x 0 := by
  change (0 : K.carrier) + (-1) * x 0 = - x 0
  ring

theorem part4 (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
  intro w x
  match w with
  | ⟨0, _⟩ => exact congrArg _ (act0 x)
  | ⟨1, _⟩ =>
    rw [cas, cas]
    have := act1 x
    erw [this]
    ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_282027 in
theorem OMA.solution : type_of% @OMA.S_mo_282027.main := by
  refine ⟨fun K d A p => part1 A p, fun K d A x y => part2 A x y,
    fun K d A S => ⟨⟨Quot.lift S.sphRep fun x y h => (part3 A S x y).mpr h, ⟨?_, ?_⟩,
      fun _ => rfl⟩, part3 A S⟩, fun K ρ => ⟨part4 ρ, fun x y => ⟨fun h => ?_, ?_⟩⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((part3 A S x y).mp h)
  · intro π
    obtain ⟨x, hx⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, S.hcChar_inj _ _ (funext fun δ => ?_)⟩
    exact (S.hcChar_sphRep x δ).trans (hx δ).symm
  · rw [cas, cas] at h
    rcases mul_self_eq_mul_self_iff.mp (add_right_cancel h) with h | h
    · refine ⟨(⟨0, Nat.zero_lt_succ 1⟩ : Fin 2), (act0 x).trans ?_⟩
      funext i
      rw [Subsingleton.elim i 0, h]
    · refine ⟨(⟨1, Nat.lt_succ_self 1⟩ : Fin 2), ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      exact (act1 x).trans (by rw [h, neg_neg])
  · rintro ⟨w, rfl⟩
    exact (part4 ρ w x).symm
