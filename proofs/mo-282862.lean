import OMAStatements.S_mo_282862
import Mathlib

open OMA.S_mo_282862

namespace LocProof

variable {p : ℕ} (h : IsPrimeInt p)

include h

lemma primeZ : Prime (p : ℤ) := by
  have hp := h.1
  exact ⟨by omega, by rw [Int.isUnit_iff]; omega, h.2⟩

lemma nz : (p : ℚ) ≠ 0 := by
  have hp := h.1
  exact_mod_cast (show p ≠ 0 by omega)

def v (h : IsPrimeInt p) : ZLocP p → ℚ :=
  Quot.lift (fun x : ZLocRaw => (x.1 : ℚ) / p ^ x.2) (by
    intro x y e
    apply (div_eq_div_iff (pow_ne_zero _ (nz h)) (pow_ne_zero _ (nz h))).2
    unfold zlocEquiv at e
    exact_mod_cast e)

lemma inj : Function.Injective (v h) := by
  intro x y
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      change (x.1 : ℚ) / p ^ x.2 = (y.1 : ℚ) / p ^ y.2 → _
      intro e
      apply Quot.sound
      unfold zlocEquiv
      exact_mod_cast (div_eq_div_iff (pow_ne_zero _ (nz h)) (pow_ne_zero _ (nz h))).1 e

lemma vm (a : ℤ) (k : ℕ) : v h (mkZLoc p a k) = (a : ℚ) / p ^ k := rfl

lemma va (x y : ZLocP p) : v h (zlocAdd p x y) = v h x + v h y := by
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      change ((↑(x.1 * (p : ℤ)^y.2 + y.1 * (p : ℤ)^x.2) : ℚ) / p^(x.2+y.2)) =
        (x.1 : ℚ) / p^x.2 + (y.1 : ℚ) / p^y.2
      push_cast
      rw [pow_add]
      have := nz h
      field_simp

lemma vs (x y : ZLocP p) : v h (zlocSub p x y) = v h x - v h y := by
  rw [zlocSub, va, sub_eq_add_neg]
  induction y using Quot.ind with
  | _ y =>
    change _ + (↑(-y.1) : ℚ) / p^y.2 = _ + -((y.1 : ℚ) / p^y.2)
    simp [neg_div]

lemma vc (a : ℤ) (x : ZLocP p) :
    v h (zlocMul p (intToZLoc p a) x) = a * v h x := by
  induction x using Quot.ind with
  | _ x =>
    change (↑(a*x.1) : ℚ) / p^(0+x.2) = a * ((x.1 : ℚ) / p^x.2)
    simp [mul_div_assoc]

def integral (x : ℚ) := ∃ a : ℤ, x = a

lemma zero (x : ZLocP p) : HasPOrderGe p 0 x ↔ integral (v h x) := by
  change (∃ a : ℤ, x = mkZLoc p (a * (p : ℤ)^0) 0) ↔ _
  unfold integral
  apply exists_congr
  intro a
  rw [← (inj h).eq_iff, vm]
  simp

lemma neg (k : ℕ) (x : ZLocP p) :
    HasPOrderGe p (-(k : ℤ)) x ↔ integral ((p : ℚ)^k * v h x) := by
  cases k with
  | zero => simpa using zero h x
  | succ k =>
    change (∃ a : ℤ, x = mkZLoc p a (k+1)) ↔ _
    unfold integral
    apply exists_congr
    intro a
    rw [← (inj h).eq_iff, vm, eq_div_iff (pow_ne_zero _ (nz h)), mul_comm]

lemma one (x : ZLocP p) :
    HasPOrderGe p 1 x ↔ ∃ a : ℤ, v h x = (p : ℚ) * a := by
  change (∃ a : ℤ, x = mkZLoc p (a * (p : ℤ)^1) 0) ↔ _
  apply exists_congr
  intro a
  rw [← (inj h).eq_iff, vm]
  simp [mul_comm]

lemma cancel (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) (x : ZLocP p) :
    integral (w * v h x) → integral (v h x) := by
  induction x using Quot.ind with
  | _ x =>
    change integral (w * ((x.1 : ℚ) / p^x.2)) → integral ((x.1 : ℚ) / p^x.2)
    rintro ⟨a, ha⟩
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ (nz h)), mul_comm (a : ℚ)] at ha
    have d : (p : ℤ)^x.2 ∣ w * x.1 := ⟨a, by exact_mod_cast ha⟩
    obtain ⟨b,hb⟩ := (primeZ h).pow_dvd_of_dvd_mul_left x.2 hw d
    refine ⟨b, ?_⟩
    rw [div_eq_iff (pow_ne_zero _ (nz h)), mul_comm (b : ℚ)]
    exact_mod_cast hb

variable {I : Type} {T : (I → ZLocP p) → I → ZLocP p}
  {F G : I → ZLocP p} {a b : ℤ}

lemma delta (ht : IsPIntegralOp p T) (hf : T F = smulSeries p a F)
    (hg : T G = smulSeries p b G) (hs : SeriesPOrderGe p 0 (addSeries p F G)) :
    deltaOp p T b (addSeries p F G) = smulSeries p (a-b) F ∧
    SeriesPOrderGe p 0 (deltaOp p T b (addSeries p F G)) := by
  constructor
  · unfold deltaOp
    rw [ht.1, hf, hg]
    funext n
    apply inj h
    simp only [subSeries, addSeries, smulSeries, vs, va, vc, Int.cast_sub]
    ring
  · intro n
    obtain ⟨c,hc⟩ := (zero h _).1 (ht.2.2 _ hs n)
    obtain ⟨d,hd⟩ := (zero h _).1 (hs n)
    apply (zero h _).2
    refine ⟨c-b*d, ?_⟩
    simp only [deltaOp, subSeries, smulSeries, vs, vc, hc, hd, Int.cast_sub, Int.cast_mul]

lemma sharp (w : ℤ) (hw : ¬ (p : ℤ) ∣ w)
    (hi : SeriesPOrderGe p 0 (smulSeries p (w*p) F)) :
    SeriesPOrderGe p (-1) F ∧
    (SeriesPOrderGe p 1 (smulSeries p (w*p) F) ↔ SeriesPOrderGe p 0 F) := by
  constructor
  · intro n
    have e := (zero h _).1 (hi n)
    simp only [smulSeries, vc, Int.cast_mul, Int.cast_natCast, mul_assoc] at e
    have t := cancel h w hw (zlocMul p (intToZLoc p p) (F n))
    rw [vc, Int.cast_natCast] at t
    simpa using (neg h 1 (F n)).2 (by simpa using t e)
  constructor
  · intro he n
    obtain ⟨c,hc⟩ := (one h _).1 (he n)
    apply (zero h _).2
    apply cancel h w hw
    refine ⟨c, mul_left_cancel₀ (nz h) ?_⟩
    simp only [smulSeries, vc, Int.cast_mul, Int.cast_natCast] at hc
    rw [← hc]
    ring
  · intro he n
    obtain ⟨c,hc⟩ := (zero h _).1 (he n)
    apply (one h _).2
    refine ⟨w*c, ?_⟩
    simp only [smulSeries, vc, hc, Int.cast_mul, Int.cast_natCast]
    ring

lemma higher (k : ℕ) (hk : 1 ≤ k) (d : ℤ)
    (hi : SeriesPOrderGe p 0 (smulSeries p d F))
    (he : SeriesPOrderEq p (-(k : ℤ)) F) : (p : ℤ)^k ∣ d := by
  by_contra hn
  apply he.2
  intro n
  obtain ⟨c,hc⟩ := (neg h k _).1 (he.1 n)
  obtain ⟨b,hb⟩ := (zero h _).1 (hi n)
  simp only [smulSeries, vc] at hb
  have hd : (p : ℤ)^k ∣ c*d := by
    refine ⟨b, ?_⟩
    have e : (c : ℚ)*d = (p : ℚ)^k*b := by rw [← hc, ← hb]; ring
    exact_mod_cast e
  have hh : (p : ℤ) ∣ c := by
    by_contra hnc
    exact hn ((primeZ h).pow_dvd_of_dvd_mul_left k hnc hd)
  obtain ⟨z,rfl⟩ := hh
  rw [show -(k : ℤ)+1 = -((k-1 : ℕ) : ℤ) by omega, neg h]
  refine ⟨z, mul_left_cancel₀ (nz h) ?_⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, hc]
  simp

abbrev S (p : ℕ) := SiegelIdx → ZLocP p

def f (p : ℕ) : S p := fun n => if n = 0 then intToZLoc p 0 else mkZLoc p 1 1
def g (p : ℕ) : S p := fun n => if n = 0 then intToZLoc p 1 else mkZLoc p (-1) 1

def op (p : ℕ) (b w : ℤ) (H : S p) : S p := fun n =>
  if n = 0 then smulSeries p b H 0 else
    zlocAdd p (smulSeries p (b + p*w) H n) (smulSeries p w H 0)

lemma good (b w : ℤ) : IsPIntegralOp p (op p b w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H K
    funext n
    apply inj h
    by_cases hn : n = 0 <;>
      simp only [op, hn, if_true, if_false, addSeries, smulSeries, va, vc] <;> ring
  · intro c H
    funext n
    apply inj h
    by_cases hn : n = 0 <;>
      simp only [op, hn, if_true, if_false, smulSeries, va, vc] <;> ring
  · intro H hi n
    obtain ⟨c,hc⟩ := (zero h _).1 (hi 0)
    obtain ⟨d,hd⟩ := (zero h _).1 (hi n)
    apply (zero h _).2
    by_cases hn : n = 0
    · refine ⟨b*c, ?_⟩
      simp [op, hn, smulSeries, vc, hc]
    · refine ⟨(b+p*w)*d+w*c, ?_⟩
      simp [op, hn, smulSeries, va, vc, hc, hd]

lemma commuteOp (b w c u : ℤ) (H : S p) :
    op p b w (op p c u H) = op p c u (op p b w H) := by
  funext n
  apply inj h
  by_cases hn : n = 0 <;>
    simp [op, hn, smulSeries, va, vc] <;> ring

lemma vi (a : ℤ) : v h (intToZLoc p a) = (a : ℚ) := by
  simp [intToZLoc, vm]

lemma eigen (b w : ℤ) :
    op p b w (f p) = smulSeries p (b+p*w) (f p) ∧
    op p b w (g p) = smulSeries p b (g p) := by
  have hp := nz h
  constructor
  · funext n
    apply inj h
    by_cases hn : n = 0 <;> simp [op, hn, f, smulSeries, va, vc, vi, vm]
  · funext n
    apply inj h
    by_cases hn : n = 0 <;> simp [op, hn, g, smulSeries, va, vc, vi, vm]
    field_simp
    ring

lemma sumInt : SeriesPOrderGe p 0 (addSeries p (f p) (g p)) := by
  intro n
  apply (zero h _).2
  by_cases hn : n = 0
  · exact ⟨1, by simp [addSeries, va, f, g, hn, intToZLoc, vm]⟩
  · exact ⟨0, by simp [addSeries, va, f, g, hn, vm, neg_div]⟩

lemma exactF : SeriesPOrderEq p (-1) (f p) := by
  constructor
  · intro n
    change HasPOrderGe p (-((1 : ℕ) : ℤ)) _
    rw [neg h]
    by_cases hn : n = 0
    · exact ⟨0, by simp [f, hn, intToZLoc, vm]⟩
    · exact ⟨1, by simp [f, hn, vm, nz h]⟩
  · intro he
    have e : HasPOrderGe p 0 (f p (1,0,0)) := he _
    obtain ⟨a,ha⟩ := (zero h _).1 e
    have hn : (1,0,0) ≠ (0 : SiegelIdx) := by decide
    simp only [f, hn, if_false, vm, Int.cast_one, pow_one] at ha
    rw [div_eq_iff (nz h), mul_comm] at ha
    exact (primeZ h).not_dvd_one ⟨a, by exact_mod_cast ha⟩

end LocProof

open LocProof

theorem OMA.solution : type_of% @OMA.S_mo_282862.main := by
  constructor
  · intro p h
    refine ⟨?_, ?_, ?_⟩
    · intro I T F G a b w ht hf hg hw hs
      obtain ⟨e,hi⟩ := delta h ht hf hg hs
      rw [hw] at e
      refine ⟨e, hi, ?_⟩
      rw [e] at hi ⊢
      exact fun hn => sharp h w hn hi
    · intro I T F G a b k hk ht hf hg hs he
      obtain ⟨e,hi⟩ := delta h ht hf hg hs
      rw [e] at hi
      exact higher h k hk (a-b) hi he
    · intro I A B hd _
      choose w hw using hd
      have ha (i : I) : A i = B i + (p : ℤ)*w i := by
        have := hw i
        omega
      refine ⟨fun i => op p (B i) (w i), f p, g p, fun i => good h _ _,
        fun i j H => commuteOp h _ _ _ _ H, ?_, sumInt h, exactF h, ?_⟩
      · intro i
        rw [ha]
        exact eigen h _ _
      · intro i hn
        have hn' : ¬ (p : ℤ) ∣ w i := by
          rintro ⟨z,hz⟩
          apply hn
          refine ⟨z, ?_⟩
          rw [hw, hz, pow_two, mul_assoc]
        obtain ⟨hf,hg⟩ := eigen h (B i) (w i)
        rw [← ha i] at hf
        obtain ⟨e,hi⟩ := delta h (good h _ _) hf hg (sumInt h)
        rw [hw, mul_comm (p : ℤ)] at e
        refine ⟨hi, ?_⟩
        rw [e] at hi ⊢
        exact fun he => (exactF h).2 ((sharp h _ hn' hi).2.mp he)
  · constructor
    · have hp : Prime (3 : ℤ) := by norm_num
      exact ⟨by decide, fun a b => hp.dvd_or_dvd⟩
    · exact ⟨Unit, fun _ => 3, fun _ => 0, fun _ => by norm_num, (), by norm_num⟩
