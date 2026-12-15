import OMAStatements.S_mo_479841
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_479841

namespace DrinfeldHelpers

private def asRing {K : Type} (R : FrobRing K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.neg_add_cancel
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

private lemma mapNeg {K : Type} (R : FrobRing K) (a : K) :
    R.F (R.neg a) = R.neg (R.F a) := by
  letI := asRing R
  have h : R.F (-a) + R.F a = 0 := by
    change R.add (R.F (R.neg a)) (R.F a) = R.zero
    rw [← R.F_add, R.neg_add_cancel, R.F_zero]
  exact eq_neg_of_add_eq_zero_left h

private lemma scalarDet {K : Type} (R : FrobRing K) (t : K) (p : K × K)
    (hp : OnDrinfeldCurve R p) :
    dlDet R (torusAct R t p) = R.mul t (R.F t) := by
  letI := asRing R
  have h : R.F p.1 * p.2 - p.1 * R.F p.2 = 1 := hp
  simp only [dlDet, frobSub, torusAct, R.F_mul]
  change R.F t * R.F p.1 * (t * p.2) - t * p.1 * (R.F t * R.F p.2) = t * R.F t
  calc
    _ = t * R.F t * (R.F p.1 * p.2 - p.1 * R.F p.2) := by ring
    _ = _ := by rw [h, mul_one]

private lemma fiber {K : Type} (R : FrobRing K) (p q : K × K)
    (hp : OnDrinfeldCurve R p) (hq : OnDrinfeldCurve R q) :
    R.mul p.1 q.2 = R.mul p.2 q.1 ↔
      ∃ t, IsCoxeterTorus R t ∧ torusAct R t p = q ∧
        ∀ s, torusAct R s p = q → s = t := by
  letI := asRing R
  have h : R.F p.1 * p.2 - p.1 * R.F p.2 = 1 := hp
  change p.1 * q.2 = p.2 * q.1 ↔ _
  constructor
  · intro he
    let t := R.F p.1 * q.2 - R.F p.2 * q.1
    have ht : torusAct R t p = q := by
      apply Prod.ext
      · change t * p.1 = q.1
        dsimp only [t]
        calc
          _ = (R.F p.1 * p.2 - p.1 * R.F p.2) * q.1 +
              R.F p.1 * (p.1 * q.2 - p.2 * q.1) := by ring
          _ = _ := by rw [h, he]; ring
      · change t * p.2 = q.2
        dsimp only [t]
        calc
          _ = (R.F p.1 * p.2 - p.1 * R.F p.2) * q.2 +
              R.F p.2 * (p.1 * q.2 - p.2 * q.1) := by ring
          _ = _ := by rw [h, he]; ring
    refine ⟨t, ?_, ht, ?_⟩
    · unfold IsCoxeterTorus
      rw [← scalarDet R t p hp, ht]
      exact hq
    · intro s hs
      have hx : s * p.1 = q.1 := congrArg Prod.fst hs
      have hy : s * p.2 = q.2 := congrArg Prod.snd hs
      calc
        s = s * (R.F p.1 * p.2 - p.1 * R.F p.2) := by rw [h, mul_one]
        _ = R.F p.1 * (s * p.2) - R.F p.2 * (s * p.1) := by ring
        _ = t := by rw [hx, hy]
  · rintro ⟨t, _, rfl, _⟩
    change p.1 * (t * p.2) = p.2 * (t * p.1)
    ring

private lemma total {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    <;> rfl

private lemma trivialIntersection {q : Nat} (f : Fin (q + 1) → Int)
    (hc : IsConst f) (hs : IsSteinberg f) (i : Fin (q + 1)) : f i = 0 := by
  have h : ((q + 1 : Nat) : Int) * f i = 0 := by
    calc
      _ = ∑ _j : Fin (q + 1), f i := by simp
      _ = ∑ j, f j := Finset.sum_congr rfl fun j _ => hc i j
      _ = 0 := (total f).symm.trans hs
  exact (mul_eq_zero.mp h).resolve_left (by omega)

private lemma uniqueParts {q : Nat} (a b c d : Fin (q + 1) → Int)
    (ha : IsConst a) (hb : IsSteinberg b) (hc : IsConst c) (hd : IsSteinberg d)
    (h : ∀ i, a i + b i = c i + d i) :
    (∀ i, a i = c i) ∧ (∀ i, b i = d i) := by
  have h₁ : IsConst (fun i => a i - c i) := by
    intro i j
    exact congrArg₂ (· - ·) (ha i j) (hc i j)
  have h₂ : IsSteinberg (fun i => a i - c i) := by
    have e : ∀ i, a i - c i = d i - b i := fun i => by have := h i; omega
    simp only [IsSteinberg, total] at hb hd ⊢
    simp_rw [e, Finset.sum_sub_distrib, hd, hb, sub_self]
  have he : ∀ i, a i = c i := fun i => sub_eq_zero.mp (trivialIntersection _ h₁ h₂ i)
  exact ⟨he, fun i => add_left_cancel ((congrArg (· + b i) (he i).symm).trans (h i))⟩

private lemma unitSquares {r : Nat} (a : Fin r → Nat) :
    (∑ i, (a i : Int) * a i) = 1 ↔ ∃ i, a i = 1 ∧ ∀ j, j ≠ i → a j = 0 := by
  let f : Fin r → Int := fun i => (a i : Int) * a i
  have hn : ∀ i, 0 ≤ f i := fun i => mul_self_nonneg _
  constructor
  · intro h
    change ∑ i, f i = 1 at h
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have hl := Finset.single_le_sum (f := f) (fun j _ => hn j) hi
    have hu : f i = 1 := by have := hn i; omega
    have hai : a i = 1 := by
      unfold f at hu
      nlinarith [Int.natCast_nonneg (a i)]
    refine ⟨i, hai, ?_⟩
    intro j hj
    have he := Finset.add_sum_erase Finset.univ f hi
    have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    have hl' := Finset.single_le_sum (f := f) (fun k _ => hn k) hj'
    have hz : f j = 0 := by have := hn j; omega
    simpa [f] using hz
  · rintro ⟨i, hi, ho⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hi]
    · intro j _ hj
      simp [ho j hj]

section
variable {N D r : Nat} (G : FinGroup N) (χ : Fin r → Fin N → Int)
    (m : Fin (D + 1) → Fin r → Nat)

private def coeff (ρ : Fin r) : Int :=
  ∑ i, altSign i.val * (m i ρ : Int)

private lemma expandChar :
    lefschetzChar χ m = fun g => ∑ ρ, coeff m ρ * χ ρ g := by
  funext g
  simp only [lefschetzChar, degChar, total, coeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma pairing (ho : IsOrthonormal G χ) (ρ : Fin r) :
    innerZ G (lefschetzChar χ m) (χ ρ) = (N : Int) * coeff m ρ := by
  rw [expandChar]
  calc
    _ = ∑ j, coeff m j * innerZ G (χ j) (χ ρ) := by
      simp only [innerZ, total, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ)]
      · rw [ho, if_pos rfl, mul_comm]
      · intro j _ hj
        rw [ho, if_neg hj, mul_zero]

private lemma normChar (ho : IsOrthonormal G χ) :
    innerZ G (lefschetzChar χ m) (lefschetzChar χ m) =
      (N : Int) * ∑ ρ, coeff m ρ * coeff m ρ := by
  calc
    _ = ∑ ρ, coeff m ρ * innerZ G (lefschetzChar χ m) (χ ρ) := by
      conv_lhs => arg 3; rw [expandChar]
      simp only [innerZ, total, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pairing G χ m ho, mul_left_comm]

private lemma singleCoeff (ρ : Fin r) (d : Fin (D + 1))
    (h : ∀ i, i ≠ d → m i ρ = 0) :
    coeff m ρ = altSign d.val * (m d ρ : Int) := by
  unfold coeff
  apply Finset.sum_eq_single_of_mem d (Finset.mem_univ _)
  intro i _ hi
  simp [h i hi]

private lemma cancellation (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ a b : Fin (D + 1) → Fin r → Nat,
      a ≠ b ∧ ∀ g, lefschetzChar χ a g = lefschetzChar χ b g := by
  cases D with
  | zero => omega
  | succ k =>
    let b : Fin (k + 1 + 1) → Fin r → Nat := fun i _ => if i.val < 2 then 1 else 0
    refine ⟨fun _ _ => 0, b, ?_, ?_⟩
    · intro h
      have e := congrFun (congrFun h 0) (⟨0, hr⟩ : Fin r)
      simp [b] at e
    · intro g
      have hb : ∀ ρ, coeff b ρ = 0 := by
        intro ρ
        unfold coeff
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp [b, altSign]
        apply Finset.sum_eq_zero
        intro i _
        exact if_neg (by omega)
      rw [expandChar, expandChar]
      simp [hb, show ∀ ρ : Fin r, coeff (D := k + 1) (fun _ _ => 0) ρ = 0 by
        intro ρ; simp [coeff]]

end

private def points : Fin 6 → F4 × F4
  | ⟨0, _⟩ => (.z1, .w)
  | ⟨1, _⟩ => (.z1, .w2)
  | ⟨2, _⟩ => (.w, .z1)
  | ⟨3, _⟩ => (.w, .w2)
  | ⟨4, _⟩ => (.w2, .z1)
  | ⟨5, _⟩ => (.w2, .w)

private instance : DecidableEq (SL2Mat F4) := fun g h =>
  decidable_of_iff (g.a = h.a ∧ g.b = h.b ∧ g.c = h.c ∧ g.d = h.d) (by
    cases g
    cases h
    simp)

private lemma fixed (x : F4) (hx : f4FrobRing.F x = x) : x = .z0 ∨ x = .z1 := by
  cases x <;> first | left; rfl | right; rfl | contradiction

end DrinfeldHelpers

open DrinfeldHelpers

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_479841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R
    letI := asRing R
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, fiber R⟩
    · refine ⟨R.F_one, R.F_zero, R.F_zero, R.F_one, ?_⟩
      change (1 : K) * 1 - 0 * 0 = 1
      ring
    · rintro g k ⟨ha, hb, hc, hd, hg⟩ ⟨ha', hb', hc', hd', hk⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [sl2MatMul, R.F_add, R.F_mul, ha, hb, ha', hc']
      · simp only [sl2MatMul, R.F_add, R.F_mul, ha, hb, hb', hd']
      · simp only [sl2MatMul, R.F_add, R.F_mul, hc, hd, ha', hc']
      · simp only [sl2MatMul, R.F_add, R.F_mul, hc, hd, hb', hd']
      · change g.a * g.d - g.b * g.c = 1 at hg
        change k.a * k.d - k.b * k.c = 1 at hk
        change (g.a * k.a + g.b * k.c) * (g.c * k.b + g.d * k.d) -
          (g.a * k.b + g.b * k.d) * (g.c * k.a + g.d * k.c) = 1
        calc
          _ = (g.a * g.d - g.b * g.c) * (k.a * k.d - k.b * k.c) := by ring
          _ = _ := by rw [hg, hk, one_mul]
    · rintro g ⟨ha, hb, hc, hd, hg⟩
      refine ⟨hd, ?_, ?_, ha, ?_⟩
      · simp only [sl2MatInv, mapNeg, hb]
      · simp only [sl2MatInv, mapNeg, hc]
      · change g.d * g.a - -g.b * -g.c = 1
        rw [neg_mul_neg, mul_comm g.d]
        exact hg
    · rintro g ⟨x, y⟩ ⟨ha, hb, hc, hd, hg⟩
      simp only [dlDet, sl2Act, frobSub, R.F_add, R.F_mul, ha, hb, hc, hd]
      change g.a * g.d - g.b * g.c = 1 at hg
      change (g.a * R.F x + g.b * R.F y) * (g.c * x + g.d * y) -
        (g.a * x + g.b * y) * (g.c * R.F x + g.d * R.F y) = R.F x * y - x * R.F y
      calc
        _ = (g.a * g.d - g.b * g.c) * (R.F x * y - x * R.F y) := by ring
        _ = _ := by rw [hg, one_mul]
    · simp only [IsCoxeterTorus, R.F_one, R.one_mul]
    · intro a b ha hb
      unfold IsCoxeterTorus
      rw [R.F_mul]
      change a * R.F a = 1 at ha
      change b * R.F b = 1 at hb
      change a * b * (R.F a * R.F b) = 1
      rw [mul_mul_mul_comm, ha, hb, one_mul]
    · intro t p ht hp
      exact (scalarDet R t p hp).trans ht
    · intro g t p
      apply Prod.ext
      · change g.a * (t * p.1) + g.b * (t * p.2) = t * (g.a * p.1 + g.b * p.2)
        ring
      · change g.c * (t * p.1) + g.d * (t * p.2) = t * (g.c * p.1 + g.d * p.2)
        ring
  · intro q σ hσ
    have hc : ∀ f, IsConst f → IsConst (fun i => f (σ i)) :=
      fun _ h i j => h (σ i) (σ j)
    have hs : ∀ f, IsSteinberg f → IsSteinberg (fun i => f (σ i)) := by
      intro f h
      simp only [IsSteinberg, total] at h ⊢
      exact (Equiv.sum_comp (Equiv.ofBijective σ ⟨fun _ _ => hσ.1 _ _, hσ.2⟩) f).trans h
    refine ⟨hc, hs, trivialIntersection, ?_⟩
    intro f
    let a : Fin (q + 1) → Int := fun _ => sumFin f
    let b : Fin (q + 1) → Int := fun i => ((q + 1 : Nat) : Int) * f i - sumFin f
    have ha : IsConst a := fun _ _ => rfl
    have hb : IsSteinberg b := by
      simp only [IsSteinberg, total, b, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have e : ∀ i, ((q + 1 : Nat) : Int) * f i = a i + b i := by
      intro i
      dsimp [a, b]
      ring
    refine ⟨a, b, ha, hb, e, ?_, ?_⟩
    · intro c d h₁ h₂ h
      exact uniqueParts c d a b h₁ h₂ ha hb fun i => (h i).symm.trans (e i)
    · intro c d h₁ h₂ h
      exact uniqueParts c d _ _ h₁ h₂ (hc a ha) (hs b hb)
        fun i => (h i).symm.trans (e (σ i))
  · intro N D r G χ hN ho
    have hn : (N : Int) ≠ 0 := by omega
    refine ⟨?_, ?_, ?_, cancellation χ⟩
    · intro m ρ
      rw [total]
      exact pairing G χ m ho ρ
    · intro m hd
      constructor
      · intro ρ i hi
        have h : ∀ j, j ≠ i → m j ρ = 0 := by
          intro j hj
          exact Nat.eq_zero_of_not_pos fun h => hj (hd ρ j i h hi)
        rw [pairing G χ m ho, singleCoeff m ρ i h, mul_left_comm, ← mul_assoc]
        have hs : altSign i.val ≠ 0 := by unfold altSign; split <;> decide
        exact ⟨rfl, mul_ne_zero (mul_ne_zero hs hn) (by omega)⟩
      · intro ρ h
        rw [pairing G χ m ho]
        simp [coeff, h]
    · intro m d h
      have he : ∀ ρ, coeff m ρ = altSign d.val * (m d ρ : Int) :=
        fun ρ => singleCoeff m ρ d fun i hi => h i hi ρ
      have hs : altSign d.val * altSign d.val = 1 := by
        unfold altSign
        split <;> decide
      have hsquare : ∀ ρ, coeff m ρ * coeff m ρ = (m d ρ : Int) * m d ρ := by
        intro ρ
        rw [he, mul_mul_mul_comm, hs, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · intro ρ
        rw [pairing G χ m ho, he, mul_left_comm, ← mul_assoc (altSign d.val), hs, one_mul]
      · simp only [normChar G χ m ho, hsquare, total]
      · simp only [normChar G χ m ho, hsquare, mul_eq_left₀ hn, unitSquares]
  · refine ⟨?_, ?_, ?_, ⟨points, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSL2Fixed
      decide
    · rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, h⟩
      rcases fixed a ha with rfl | rfl <;>
        rcases fixed b hb with rfl | rfl <;>
        rcases fixed c hc with rfl | rfl <;>
        rcases fixed d hd with rfl | rfl <;>
        revert h <;> decide
    · decide
    · decide
    · unfold OnDrinfeldCurve
      decide
    · rintro ⟨x, y⟩
      unfold OnDrinfeldCurve
      cases x <;> cases y <;> decide
    · intro t
      unfold IsCoxeterTorus
      cases t <;> decide
    · unfold IsOrthonormal
      decide
    all_goals decide
