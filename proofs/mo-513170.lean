import OMAStatements.S_mo_513170
import Mathlib

open OMA.S_mo_513170
namespace RayProof

lemma countSum {n : ℕ} (P : Fin n → Bool) :
    countFin P = ∑ i, if P i then 1 else 0 := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin, Fin.sum_univ_castSucc, ih]
    rfl

lemma countCard {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    countFin (fun i => decide (P i)) = Nat.card {i // P i} := by
  rw [countSum, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp

def C {n : ℕ} (_ : FinGroup n) := Fin n

variable {m n : ℕ} {G : FinGroup m} {H : FinGroup n}

instance (G : FinGroup m) : Group (C G) :=
  letI : Mul (C G) := ⟨G.mul⟩
  letI : One (C G) := ⟨G.one⟩
  letI : Inv (C G) := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

lemma size (G : FinGroup m) : Nat.card (C G) = m := Nat.card_fin m

def hom (f : FinHom G H) : C G →* C H where
  toFun := f.toFun
  map_mul' := f.map_mul
  map_one' := by
    have cancel (x y z : C H) (h : x * y = x * z) : y = z := mul_left_cancel h
    apply cancel (f.toFun G.one)
    exact (f.map_mul G.one G.one).symm.trans
      ((congrArg f.toFun (G.one_mul _)).trans (H.mul_one _).symm)

lemma imageSize (f : FinHom G H) : imCard f = Nat.card (hom f).range := by
  classical
  unfold imCard
  exact @countCard n (fun y => ∃ x, f.toFun x = y) (fun _ => Classical.propDecidable _)

lemma kernelSize (f : FinHom G H) : kerCard f = Nat.card (hom f).ker :=
  countCard (fun x => f.toFun x = H.one)

variable {w r c t : ℕ}

lemma bounds (S : RayClassSetup w r c t) :
    imCard (iotaMap S) * kerCard (iotaMap S) = t ∧
    kerCard (iotaMap S) ∣ w ∧ t ≤ w * imCard (iotaMap S) ∧
    imCard (iotaMap S) ≤ t ∧ imCard (iotaMap S) ∣ c ∧
    (c / imCard (iotaMap S)) * t = c * kerCard (iotaMap S) := by
  rw [imageSize, kernelSize]
  let f := hom (iotaMap S)
  let u := hom S.uMap
  have eq : Nat.card f.range * Nat.card f.ker = t := by
    rw [← Subgroup.index_ker, Subgroup.index_mul_card, size]
  have dk : Nat.card f.ker ∣ w := by
    let j := ((hom S.j).comp f.ker.subtype).codRestrict u.range
      (fun x => (S.exact_pi _).mp x.property)
    have hj : Function.Injective j := fun x y h =>
      Subtype.ext (S.j_inj _ _ (congrArg Subtype.val h))
    exact (Subgroup.card_dvd_of_injective j hj).trans
      ((Subgroup.card_range_dvd u).trans (size S.U).dvd)
  have di : Nat.card f.range ∣ c :=
    f.range.card_subgroup_dvd_card.trans (size S.Cl).dvd
  refine ⟨eq, dk, ?_, Nat.le_of_dvd (Nat.zero_lt_of_lt S.Z.one.isLt) ⟨_, eq.symm⟩, di, ?_⟩
  · apply eq.symm.le.trans
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.zero_lt_of_lt S.U.one.isLt) dk)
  · calc
      _ = c / Nat.card f.range * (Nat.card f.range * Nat.card f.ker) :=
        congrArg (fun x => c / Nat.card f.range * x) eq.symm
      _ = _ := by rw [← mul_assoc, Nat.div_mul_cancel di]

lemma totEq (n : ℕ) : totient n = n.totient := by
  rw [totient, countSum, Nat.totient_eq_card_coprime, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  simp [Nat.Coprime, Nat.gcd_comm]

lemma lower (n : ℕ) : n ≤ 2 * totient n * totient n := by
  rw [totEq, mul_assoc, ← sq]
  suffices n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) from this.1
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => decide
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain _ | k := k
    · omega
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _),
      Nat.totient_prime_pow_succ hp, mul_pow, mul_pow, pow_succ p k]
    have h : p ^ k ≤ (p ^ k) ^ 2 := Nat.le_self_pow (by decide) _
    by_cases he : p = 2
    · subst p
      constructor
      · have ha := ih.2 hpa
        simp only [Nat.reduceSub, one_pow, mul_one]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul h ha)
      · intro hn
        exact (hn (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).elim
    · have hp' := hp.two_le
      have hb : p ≤ (p - 1) ^ 2 := by
        have : 2 ≤ p - 1 := by omega
        nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.mul_le_mul_right (p - 1) this]
      have hc := Nat.mul_le_mul h hb
      constructor
      · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hc ih.1
      · exact fun hn => Nat.mul_le_mul hc (ih.2 fun hd => hn (dvd_mul_of_dvd_right hd _))

lemma primeNat {p : ℕ} (h : IsPrimeNat p) : p.Prime :=
  Nat.prime_def_lt.mpr ⟨h.1, fun d hd hdp => (h.2 d hdp).resolve_right hd.ne⟩

lemma normDvd {p a b : ℤ} (e : a * a + b * b = p) {z w : GaussInt}
    (h : gMod z w ⟨a,b⟩) :
    p ∣ (z.re - w.re)^2 + (z.im - w.im)^2 := by
  obtain ⟨⟨x,y⟩, h⟩ := h
  simp only [gSub, gMul, GaussInt.mk.injEq] at h
  exact ⟨x^2 + y^2, by rw [h.1, h.2, ← e]; ring⟩

lemma bez {p a b : ℤ} (hp : Prime p) (e : a * a + b * b = p) :
    ∃ u v : ℤ, a * u + b * v = 1 := by
  have ha : ¬ p ∣ a := by
    intro h
    have d : p ∣ b * b := by
      rw [← add_sub_cancel_left (a*a) (b*b), e]
      exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left h _)
    have hb := (hp.dvd_or_dvd d).elim id id
    have dd : p * p ∣ p := by
      exact e ▸ (dvd_add (mul_dvd_mul h h) (mul_dvd_mul hb hb) :
        p * p ∣ a * a + b * b)
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp
      (by simpa using dd : p * p ∣ p * 1)))
  obtain ⟨x,y,h⟩ := hp.coprime_iff_not_dvd.mpr ha
  exact ⟨x*a+y, x*b, by rw [← e] at h; linear_combination h⟩

lemma represent {p : ℕ} {a b : ℤ} (hp : Prime (p : ℤ)) (e : a*a+b*b = (p : ℤ))
    (z : GaussInt) : ∃ r : ℕ, r < p ∧ gMod z (gOfInt r) ⟨a,b⟩ := by
  obtain ⟨u,v,h⟩ := bez hp e
  let t := z.re - (a*v - b*u)*z.im
  have pos : 0 < (p : ℤ) := lt_of_le_of_ne (by simp) hp.ne_zero.symm
  have ht := Int.emod_nonneg t hp.ne_zero
  have hl := Int.emod_lt_of_pos t pos
  refine ⟨(t % p).toNat, by omega, ⟨v*z.im + a*(t/p), u*z.im - b*(t/p)⟩, ?_⟩
  have hm := Int.emod_add_mul_ediv t p
  simp only [gSub, gOfInt, gMul, GaussInt.mk.injEq, Int.toNat_of_nonneg ht]
  constructor
  · dsimp [t] at *
    linear_combination -hm - ( (z.re - (a*v - b*u)*z.im) / (p : ℤ)) * e
  · linear_combination -z.im * h

lemma inert {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (x y : ℤ) :
    (p : ℤ) ∣ x*x+y*y ↔ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_add, Int.cast_mul]
  constructor
  · intro h
    by_cases hy : (y : ZMod p) = 0
    · simp [hy] at h
      exact ⟨h,hy⟩
    exfalso
    have hs : IsSquare (-1 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
      linear_combination -h
    exact (FiniteField.isSquare_neg_one_iff.mp hs) (by rw [ZMod.card, hm])
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

lemma units {p : ℕ} (hp : p.Prime) (r : ℤ) :
    (∃ k : Fin 4, gMod (gOfInt r) (gUnit k) (gOfInt p)) ↔
      (p : ℤ) ∣ (r-1) ∨ (p : ℤ) ∣ (r+1) := by
  have hn := (Nat.prime_iff_prime_int.mp hp).not_isUnit
  constructor
  · rintro ⟨k,⟨x,y⟩,h⟩
    have h' : (p : ℤ) ∣ r - (gUnit k).re ∧ (p : ℤ) ∣ 0 - (gUnit k).im := by
      simp only [gSub, gOfInt, gMul, zero_mul, sub_zero, add_zero, GaussInt.mk.injEq] at h
      exact ⟨⟨x,h.1⟩, ⟨y,h.2⟩⟩
    fin_cases k <;> norm_num [gUnit] at h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (hn (isUnit_of_dvd_one h'.2)).elim
    · exact (hn (isUnit_of_dvd_one h'.2)).elim
  · rintro (⟨x,h⟩ | ⟨x,h⟩)
    · exact ⟨0,⟨x,0⟩, by norm_num [gSub,gOfInt,gMul,gUnit,h]⟩
    · exact ⟨1,⟨x,0⟩, by norm_num [gSub,gOfInt,gMul,gUnit,h]⟩

lemma distinct {p : ℕ} {a b : ℤ} (h : 5 ≤ p) (e : a*a+b*b = (p : ℤ))
    (i j : Fin 4) (hij : gMod (gUnit i) (gUnit j) ⟨a,b⟩) : i = j := by
  have small : ∀ i j : Fin 4, i ≠ j →
      0 < ( (gUnit i).re - (gUnit j).re)^2 + ((gUnit i).im - (gUnit j).im)^2 ∧
      ((gUnit i).re - (gUnit j).re)^2 + ((gUnit i).im - (gUnit j).im)^2 ≤ 4 := by decide
  by_contra hn
  obtain ⟨hl,hu⟩ := small i j hn
  have := Int.le_of_dvd hl (normDvd e hij)
  omega

end RayProof

open RayProof

theorem OMA.solution : type_of% @OMA.S_mo_513170.main := by
  refine ⟨?_, fun f _ => lower f, ?_, ?_, ?_⟩
  · intro w r c t S
    refine ⟨?_, bounds S⟩
    intro n A χ
    constructor
    · rintro h _ ⟨a,rfl⟩
      exact h a
    · exact fun h a => h _ ⟨a,rfl⟩
  · intro w r c f N S _ hn
    have h := (bounds S).2.2.1
    have hf : f ≤ 2 * (w * imCard (iotaMap S)) * (w * imCard (iotaMap S)) :=
      (lower f).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h)
    have bound : N ≤ 4 * w ^ 4 * imCard (iotaMap S) ^ 4 := by
      apply (hn.trans (Nat.mul_le_mul hf hf)).trans
      exact le_of_eq (by ring)
    refine ⟨bound, fun B hb => ?_⟩
    by_contra! hB
    exact hb.not_ge (bound.trans (by gcongr))
  · intro p a b hp h5 e
    have pr := Nat.prime_iff_prime_int.mp (primeNat hp)
    refine ⟨represent pr e, ?_, distinct h5 e⟩
    intro x y
    constructor
    · intro h
      have hd := normDvd e h
      simp only [gOfInt, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at hd
      exact pr.dvd_of_dvd_pow hd
    · rintro ⟨k,hk⟩
      refine ⟨⟨a*k,-b*k⟩, ?_⟩
      simp only [gSub,gOfInt,gMul,GaussInt.mk.injEq,hk,← e]
      constructor <;> ring
  · intro p hp hm
    refine ⟨inert (primeNat hp) hm, units (primeNat hp), ?_⟩
    obtain ⟨k,hk⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
    rw [show (p-1)/2 = k by omega, show (p+1)/2 = k+1 by omega,
      show p*p-1 = 4*(k*(k+1)) by rw [hk]; exact Nat.sub_eq_of_eq_add (by ring)]
    omega
