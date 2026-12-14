import OMAStatements.S_mo_321228
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_321228.Proof

private theorem comm_trivial {G : Type} {g : GrpStruct G} {P : Subgrp g}
    (hc : ∀ a b, P.mem a → P.mem b → g.mul a b = g.mul b a)
    {x : G} (h : InCommSubgrp g P x) : x = g.one := by
  induction h with
  | comm a b ha hb =>
    rw [hc a b ha hb, g.mul_assoc b a (g.inv a), g.mul_inv_cancel, g.mul_one,
      g.mul_inv_cancel]
  | one => rfl
  | mul _ _ ih jh => rw [ih, jh, g.mul_one]
  | inv _ ih => rw [ih, ← g.mul_one (g.inv g.one), g.inv_mul_cancel]

private theorem eckmann {G : Type} (g : GrpStruct G) (d : EckmannHiltonData g) :
    IsAbelian g ∧ IsHypoabelian g := by
  have he := d.interchange g.one d.e d.e g.one
  rw [g.one_mul, g.mul_one, d.op_e, d.op_e, d.e_op, g.one_mul] at he
  have hab : IsAbelian g := by
    intro a b
    have h := d.interchange a g.one g.one b
    have k := d.interchange g.one a b g.one
    rw [g.mul_one, g.one_mul, ← he, d.op_e, d.e_op] at h
    rw [g.one_mul, g.mul_one, ← he, d.e_op, d.op_e] at k
    exact h.symm.trans k
  exact ⟨hab, fun P hp x hx => comm_trivial (P := P) (fun a b _ _ => hab a b) (hp x hx)⟩

private theorem roundtrip {M : CommMon} {R L N : MMod M}
    {f : MModHom R L} {g : MModHom R N} (hf : IsHomologyLocalization f)
    (a : MModHom L N) (b : MModHom N L)
    (ha : ∀ x, a.toFun (f.toFun x) = g.toFun x)
    (hb : ∀ x, b.toFun (g.toFun x) = f.toFun x) (y : L.A) :
    b.toFun (a.toFun y) = y := by
  let c : MModHom L L := ⟨fun z => b.toFun (a.toFun z),
    fun m z => by rw [a.map_act, b.map_act]⟩
  obtain ⟨_, _, hu⟩ := hf.2 L hf.1 f
  exact (hu c (fun x => (congrArg b.toFun (ha x)).trans (hb x)) y).trans
    (hu ⟨id, fun _ _ => rfl⟩ (fun _ => rfl) y).symm

private theorem cast_pow (n : ℕ) : (pow2Int n : ℚ) = 2 ^ n := by
  induction n with
  | zero => simp [pow2Int]
  | succ n ih => simp [pow2Int, ih, pow_succ']

private def frac (p : ℤ × ℕ) : ℚ := p.1 / (2 : ℚ) ^ p.2

private theorem frac_eq (p q : ℤ × ℕ) : frac p = frac q ↔ DyadicRel p q := by
  unfold frac DyadicRel
  rw [div_eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
    (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)), ← cast_pow, ← cast_pow,
    ← Int.cast_mul, ← Int.cast_mul, Int.cast_inj]

private def val : Dyadic → ℚ := Quot.lift frac (fun p q => (frac_eq p q).mpr)

private theorem val_inj : Function.Injective val := by
  intro u v
  refine Quot.inductionOn u (fun p => Quot.inductionOn v (fun q => ?_))
  exact fun h => Quot.sound ((frac_eq p q).mp h)

private theorem val_zero : val dyadicZero = 0 := by
  change frac (0, 0) = 0
  simp [frac]

private theorem val_neg (u : Dyadic) : val (dyadicNeg u) = -val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change frac (-p.1, p.2) = -frac p
  simp [frac, neg_div]

private theorem val_add (u v : Dyadic) :
    val (dyadicAdd u v) = val u + val v := by
  refine Quot.inductionOn u (fun p => Quot.inductionOn v (fun q => ?_))
  change frac (p.1 * pow2Int q.2 + q.1 * pow2Int p.2, p.2 + q.2) = frac p + frac q
  simp only [frac, Int.cast_add, Int.cast_mul, cast_pow, pow_add]
  rw [div_add_div _ _ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
    (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))]
  ring

private theorem val_double (u : Dyadic) : val (dyadicDouble u) = 2 * val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change frac (2 * p.1, p.2) = 2 * frac p
  simp [frac, mul_div_assoc]

private theorem val_half (u : Dyadic) : val (dyadicHalf u) = (2 : ℚ)⁻¹ * val u := by
  refine Quot.inductionOn u (fun p => ?_)
  change frac (p.1, p.2 + 1) = (2 : ℚ)⁻¹ * frac p
  simp only [frac, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem val_iter (f : Dyadic → Dyadic) (r : ℚ)
    (hf : ∀ v, val (f v) = r * val v) (n : ℕ) (u : Dyadic) :
    val (iterFn f n u) = r ^ n * val u := by
  induction n with
  | zero => simp [iterFn]
  | succ n ih => rw [iterFn, hf, ih, pow_succ', mul_assoc]

private theorem val_scale (k : ℤ) (u : Dyadic) :
    val (dyadicScalePow2 k u) = (2 : ℚ) ^ k * val u := by
  cases k with
  | ofNat n =>
    change val (iterFn dyadicDouble n u) = (2 : ℚ) ^ (n : ℤ) * val u
    rw [val_iter _ _ val_double, zpow_natCast]
  | negSucc n =>
    change val (iterFn dyadicHalf (n + 1) u) = (2 : ℚ) ^ (Int.negSucc n) * val u
    rw [val_iter _ _ val_half, inv_pow, zpow_negSucc]

private theorem diff (u : Dyadic) : dyadicAdd (dyadicDouble u) (dyadicNeg u) = u := by
  apply val_inj
  rw [val_add, val_double, val_neg]
  ring

private theorem pair_eq {x y : Dyadic × ℤ} (h : val x.1 = val y.1) (k : x.2 = y.2) :
    x = y := Prod.ext (val_inj h) k

private def bs : GrpStruct (Dyadic × ℤ) where
  mul := bs12Mul
  one := bs12One
  inv := bs12Inv
  mul_assoc a b c := by
    apply pair_eq
    · simp only [bs12Mul, val_add, val_scale, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    · exact Int.add_assoc _ _ _
  one_mul a := by
    apply pair_eq
    · simp [bs12Mul, bs12One, val_add, val_zero, val_scale]
    · exact Int.zero_add _
  mul_one a := by
    apply pair_eq
    · simp [bs12Mul, bs12One, val_add, val_zero, val_scale]
    · exact Int.add_zero _
  inv_mul_cancel a := by
    apply pair_eq
    · simp [bs12Mul, bs12Inv, bs12One, val_add, val_neg, val_zero]
    · exact Int.add_left_neg _
  mul_inv_cancel a := by
    apply pair_eq
    · simp only [bs12Mul, bs12Inv, bs12One, val_add, val_neg, val_zero, val_scale]
      rw [mul_neg, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      simp
    · exact Int.add_right_neg _

private def incl : GrpHom intGrp bs where
  toFun n := (dyadicZero, n)
  map_mul a b := by
    change (dyadicZero, a + b) = bs12Mul (dyadicZero, a) (dyadicZero, b)
    refine pair_eq ?_ rfl
    simp [bs12Mul, val_add, val_scale, val_zero]

private def proj : GrpHom bs intGrp := ⟨Prod.snd, fun _ _ => rfl⟩

private theorem snd_zero {P : Subgrp bs} {x : Dyadic × ℤ}
    (h : InCommSubgrp bs P x) : x.2 = 0 := by
  induction h with
  | comm a b _ _ =>
    change a.2 + b.2 + -a.2 + -b.2 = 0
    omega
  | one => rfl
  | @mul a b _ _ ha hb =>
    change a.2 + b.2 = 0
    rw [ha, hb, Int.add_zero]
  | @inv a _ ha =>
    change -a.2 = 0
    rw [ha, Int.neg_zero]

private theorem comm_iff (x : Dyadic × ℤ) :
    InCommSubgrp bs (topSubgrp bs) x ↔ x.2 = 0 := by
  refine ⟨snd_zero, ?_⟩
  rintro h
  have hc := InCommSubgrp.comm (gG := bs) (P := topSubgrp bs)
    (dyadicZero, 1) (x.1, 0) trivial trivial
  have e : bs.mul (bs.mul (bs.mul (dyadicZero, 1) (x.1, 0))
      (bs.inv (dyadicZero, 1))) (bs.inv (x.1, 0)) = x := by
    apply pair_eq
    · simp [bs, bs12Mul, bs12Inv, val_add, val_neg, val_scale, val_zero]
      ring
    · exact h.symm
  exact e ▸ hc

private theorem nonabelian : ¬ IsAbelian bs := by
  intro hab
  let u : Dyadic := Quot.mk DyadicRel (1, 0)
  have hc := (comm_iff (u, 0)).mpr rfl
  have he := comm_trivial (P := topSubgrp bs) (fun a b _ _ => hab a b) hc
  have hv : frac (1, 0) = val dyadicZero := congrArg val (congrArg Prod.fst he)
  norm_num [frac, val_zero] at hv

private theorem hypo : IsHypoabelian bs := by
  intro P hp x hx
  refine comm_trivial (P := P) ?_ (hp x hx)
  intro a b ha hb
  have h := snd_zero (hp a ha)
  have k := snd_zero (hp b hb)
  apply pair_eq
  · simp [bs, bs12Mul, val_add, val_scale, h, k, add_comm]
  · exact Int.add_comm _ _

private theorem rel (x y : Dyadic × ℤ) : AbelianizationRel bs x y ↔ x.2 = y.2 := by
  unfold AbelianizationRel
  rw [comm_iff]
  change x.2 + -y.2 = 0 ↔ x.2 = y.2
  omega

private theorem no_iso : ¬ Nonempty (GrpIso intGrp bs) := by
  rintro ⟨i⟩
  apply nonabelian
  intro x y
  have h := congrArg i.toHom.toFun
    (show intGrp.mul (i.invHom.toFun x) (i.invHom.toFun y) =
      intGrp.mul (i.invHom.toFun y) (i.invHom.toFun x) from Int.add_comm _ _)
  rwa [i.toHom.map_mul, i.toHom.map_mul, i.right_inv, i.right_inv] at h

end OMA.S_mo_321228.Proof

open OMA.S_mo_321228 OMA.S_mo_321228.Proof

theorem OMA.solution : type_of% @OMA.S_mo_321228.main := by
  refine ⟨eckmann, ?_, ?_⟩
  · intro M R L₁ L₂ f g hf hg
    obtain ⟨a, ha, hu⟩ := hf.2 L₂ hg.1 g
    obtain ⟨b, hb, _⟩ := hg.2 L₁ hf.1 f
    exact ⟨a, b, ha, roundtrip hf a b ha hb, roundtrip hg b a hb ha, hu⟩
  · refine ⟨bs, incl, proj, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      nonabelian, ?_, comm_iff, ?_, ?_, hypo, no_iso⟩
    · rintro ⟨d⟩
      exact nonabelian (eckmann bs d).1
    · refine ⟨fun n => Quot.mk (AbelianizationRel bs) (incl.toFun n),
        Quot.lift Prod.snd (fun x y => (rel x y).mp), fun _ => rfl, fun _ => rfl, ?_⟩
      intro q
      refine Quot.inductionOn q (fun x => ?_)
      exact Quot.sound ((rel (incl.toFun x.2) x).mpr rfl)
    · exact ⟨fun u v h => (diff u).symm.trans (h.trans (diff v)), fun w => ⟨w, diff w⟩⟩
