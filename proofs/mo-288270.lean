import OMAStatements.S_mo_288270
import Mathlib
open OMA.S_mo_288270

namespace AtomicParts
open Polynomial Filter

instance {A : Type*} [Semiring A] [Countable A] : Countable A[X] :=
  (show Function.Injective (fun f : A[X] => f.toFinsupp.coeff) from
    fun _ _ h => Polynomial.toFinsupp_injective (AddMonoidAlgebra.ext h)).countable

def P := {p : ℕ // Nat.Prime p}
instance (p : P) : Fact (Nat.Prime p.val) := ⟨p.property⟩

noncomputable def code : {f : ℤ[X] // f ≠ 0} → ℕ :=
  (Countable.exists_injective_nat {f : ℤ[X] // f ≠ 0}).choose

lemma code_inj : Function.Injective code :=
  (Countable.exists_injective_nat {f : ℤ[X] // f ≠ 0}).choose_spec

def Good (p n : ℕ) : Prop :=
  ∃ t : ℕ, ∀ f, code f < n → ((f.val.eval (t : ℤ) : ℤ) : ZMod p) ≠ 0

lemma good_eventually (n : ℕ) : ∃ B, ∀ p : ℕ, B ≤ p → Good p n := by
  classical
  let S := {f | code f < n}
  have hS : S.Finite := (Set.finite_Iio n).preimage code_inj.injOn
  have hf (f : {f : ℤ[X] // f ≠ 0}) :
      {t : ℕ | f.val.eval (t : ℤ) = 0}.Finite :=
    f.val.finite_setOf_isRoot f.property |>.preimage (Nat.cast_injective (R := ℤ)).injOn
  obtain ⟨t, ht⟩ := (hS.biUnion (fun f _ => hf f)).exists_notMem
  obtain ⟨B, hB⟩ := (hS.image (fun f => (f.val.eval (t : ℤ)).natAbs)).bddAbove
  refine ⟨B + 1, fun p hp => ⟨t, fun f hfn hz => ?_⟩⟩
  have he : f.val.eval (t : ℤ) ≠ 0 := by
    intro he
    exact ht (Set.mem_iUnion₂.mpr ⟨f, hfn, he⟩)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hd' : p ∣ (f.val.eval (t : ℤ)).natAbs := by
    exact_mod_cast Int.dvd_natAbs.mpr hd
  have hb := hB (Set.mem_image_of_mem (fun f => (f.val.eval (t : ℤ)).natAbs) (show f ∈ S from hfn))
  have hpos : 0 < (f.val.eval (t : ℤ)).natAbs := Int.natAbs_pos.mpr he
  have := Nat.le_of_dvd hpos hd'
  omega

noncomputable def cutoff (p : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Good p) p

lemma good_cutoff (p : ℕ) : Good p (cutoff p) := by
  classical
  exact Nat.findGreatest_spec (P := Good p) (m := 0) (Nat.zero_le p) ⟨0, by simp⟩

noncomputable def residue (p : ℕ) : ℕ := (good_cutoff p).choose

lemma residue_eventually (f : {f : ℤ[X] // f ≠ 0}) :
    ∃ B, ∀ p : ℕ, B ≤ p → ((f.val.eval (residue p : ℤ) : ℤ) : ZMod p) ≠ 0 := by
  classical
  obtain ⟨B, hB⟩ := good_eventually (code f + 1)
  refine ⟨max B (code f + 1), fun p hp => (good_cutoff p).choose_spec f ?_⟩
  have h := Nat.le_findGreatest (P := Good p) (le_trans (le_max_right _ _) hp)
    (hB p (le_trans (le_max_left _ _) hp))
  exact lt_of_lt_of_le (Nat.lt_succ_self _) h

lemma finite_compl_dense (p : P) (s : Set ℤ_[p.val]) (hs : s.Finite) : Dense sᶜ := by
  rw [Metric.dense_iff]
  intro x r hr
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hp)
  let g : ℕ → ℤ_[p.val] := fun k => x + (p.val : ℤ_[p.val]) ^ n * (k : ℤ_[p.val])
  have hg : Function.Injective g := by
    intro a b hab
    exact Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero))
      (add_left_cancel hab))
  obtain ⟨k, hk⟩ := (hs.preimage hg.injOn).exists_notMem
  refine ⟨g k, ?_, hk⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖x + (p.val : ℤ_[p.val]) ^ n * (k : ℤ_[p.val]) - x‖ < r
  rw [add_sub_cancel_left]
  calc
    _ ≤ ‖(p.val : ℤ_[p.val]) ^ n‖ * ‖(k : ℤ_[p.val])‖ := norm_mul_le _ _
    _ ≤ ‖(p.val : ℤ_[p.val]) ^ n‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      exact (norm_pow_le _ _).trans (by rw [PadicInt.norm_p])
    _ < r := hn

lemma generic (p : P) : ∃ x : ℤ_[p.val],
    (PadicInt.toZMod x = (residue p.val : ZMod p.val)) ∧
    ∀ f : {f : ℤ[X] // f ≠ 0}, eval₂ (Int.castRingHom _) x f.val ≠ 0 := by
  classical
  let F (f : {f : ℤ[X] // f ≠ 0}) : ℤ_[p.val][X] := f.val.map (Int.castRingHom _)
  let S (f : {f : ℤ[X] // f ≠ 0}) : Set ℤ_[p.val] := {x | (F f).eval x = 0}ᶜ
  have hD : Dense (⋂ f, S f) := dense_iInter_of_isOpen
    (fun f => (isClosed_singleton.preimage (F f).continuous).isOpen_compl)
    (fun f => finite_compl_dense p _ ((F f).finite_setOf_isRoot
      (fun h => f.property ((Polynomial.map_injective _ Int.cast_injective) (h.trans (map_zero (Polynomial.mapRingHom (Int.castRingHom ℤ_[p.val]))).symm)))))
  obtain ⟨x, hx, hb⟩ := hD.exists_mem_open
    (U := Metric.ball (residue p.val : ℤ_[p.val]) 1) Metric.isOpen_ball
    ⟨_, Metric.mem_ball_self zero_lt_one⟩
  have hz : (p.val : ℤ_[p.val]) ∣ x - (residue p.val : ℤ_[p.val]) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hb)
  refine ⟨x, ?_, fun f => ?_⟩
  · obtain ⟨y, hy⟩ := hz
    have hh := congrArg (PadicInt.toZMod (p := p.val)) hy
    simpa [map_sub, map_mul, ZMod.natCast_self, sub_eq_zero] using hh
  · have hh := Set.mem_iInter.mp hx f
    simpa [S, F, Polynomial.eval₂_eq_eval_map] using hh

noncomputable def alpha (p : P) : ℤ_[p.val] := (generic p).choose

noncomputable def ep (p : P) : ℚ[X] →+* ℚ_[p.val] :=
  eval₂RingHom (Rat.castHom _) (alpha p : ℚ_[p.val])

noncomputable def im : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)

lemma ep_im (p : P) (f : ℤ[X]) :
    ep p (im f) = ((eval₂RingHom (Int.castRingHom ℤ_[p.val]) (alpha p) f : ℤ_[p.val]) : ℚ_[p.val]) := by
  let h := (PadicInt.subring p.val).subtype
  change ((ep p).comp im) f = (h.comp (eval₂RingHom _ (alpha p))) f
  congr 1
  apply Polynomial.ringHom_ext
  · intro z
    simp [ep, im, h]
  · change ep p (im X) = ((eval₂ (Int.castRingHom ℤ_[p.val]) (alpha p) X : ℤ_[p.val]) : ℚ_[p.val])
    simp [ep, im, eval₂RingHom]

lemma clear (f : ℚ[X]) : ∃ n : ℕ, n ≠ 0 ∧ ∃ g : ℤ[X], im g = (n : ℚ[X]) * f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨n, hn, u, hu⟩ := hf
    obtain ⟨m, hm, v, hv⟩ := hg
    refine ⟨m*n, mul_ne_zero hm hn, (m : ℤ[X]) * u + (n : ℤ[X]) * v, ?_⟩
    simp only [map_add, map_mul, map_natCast, hu, hv, Nat.cast_mul]
    ring
  | monomial i a =>
    refine ⟨a.den, a.den_nz, monomial i a.num, ?_⟩
    change Polynomial.map (Int.castRingHom ℚ) (monomial i a.num) = _
    rw [Polynomial.map_monomial, ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]
    congr 1
    have hh := Rat.num_div_den a
    have hn : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    exact (div_eq_iff hn).mp hh |>.trans (mul_comm _ _)
noncomputable def S : Subring ℚ[X] :=
  ⨅ p : P, (PadicInt.subring p.val).comap (ep p)

abbrev R := ↥S

lemma memS (f : ℚ[X]) : f ∈ S ↔ ∀ p : P, ep p f ∈ PadicInt.subring p.val := by
  simp [S]

noncomputable def ev (p : P) : R →+* ℤ_[p.val] :=
  ((ep p).comp S.subtype).codRestrict _ (fun x => (memS x.val).mp x.property p)

lemma ep_ne (p : P) {f : ℚ[X]} (hf : f ≠ 0) : ep p f ≠ 0 := by
  obtain ⟨n, hn, g, hg⟩ := clear f
  have hg' : g ≠ 0 := by
    intro h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hf) (by simpa [h] using hg.symm)
  intro h
  have hz : ep p (im g) = 0 := by simp [hg, h]
  rw [ep_im] at hz
  have hh : eval₂ (Int.castRingHom ℤ_[p.val]) (alpha p) g = 0 := by
    apply PadicInt.ext
    exact hz
  exact (generic p).choose_spec.2 ⟨g, hg'⟩ hh

lemma C_mem (a : ℚ) : C a ∈ S ↔ ∃ z : ℤ, (z : ℚ) = a := by
  constructor
  · intro h
    refine ⟨a.num, (Rat.den_eq_one_iff a).mp ?_⟩
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    let pp : P := ⟨p, hp⟩
    have hh := (memS _).mp h pp
    have he : ep pp (C a) = (a : ℚ_[p]) := by simp [ep, eval₂RingHom, Rat.castHom]
    let x : ℤ_[pp.val] := ⟨_, hh⟩
    have hnum : (a.num : ℤ_[pp.val]) = (a.den : ℤ_[pp.val]) * x := by
      apply PadicInt.ext
      change ((a.num : ℤ_[pp.val]) : ℚ_[p]) = (((a.den : ℤ_[pp.val]) * x : ℤ_[pp.val]) : ℚ_[p])
      rw [PadicInt.coe_intCast, PadicInt.coe_mul, PadicInt.coe_natCast]
      change (a.num : ℚ_[p]) = (a.den : ℚ_[p]) * ep pp (C a)
      rw [he, Rat.cast_def]
      have hden : (a.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
      field_simp
    have hz : (a.den : ZMod p) = 0 := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hnz : (a.num : ZMod p) = 0 := by
      simpa [hz] using congrArg (PadicInt.toZMod (p := p)) hnum
    have hdiv : p ∣ a.num.natAbs := by
      exact_mod_cast Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnz)
    have hg : p ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd hdiv hd
    rw [a.reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  · rintro ⟨z, rfl⟩
    exact intCast_mem S z

lemma X_mem : (X : ℚ[X]) ∈ S := by
  rw [memS]
  intro p
  have h := (alpha p).property
  simpa [ep, eval₂RingHom, eval₂AddMonoidHom] using h

lemma isUnit_nat (p : P) {m : ℕ} (hm : ¬p.val ∣ m) : IsUnit (m : ℤ_[p.val]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (p.property.coprime_iff_not_dvd.mpr hm))

lemma cast_dvd_sub (p : P) {n a b : ℕ} (h : a ≡ b [MOD n]) :
    (n : ℤ_[p.val]) ∣ (a : ℤ_[p.val]) - (b : ℤ_[p.val]) := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  refine ⟨-(k : ℤ_[p.val]), ?_⟩
  have hh := congrArg (Int.castRingHom ℤ_[p.val]) hk
  simp only [map_sub, map_mul, map_natCast] at hh
  change (b : ℤ_[p.val]) - (a : ℤ_[p.val]) = (n : ℤ_[p.val]) * (k : ℤ_[p.val]) at hh
  rw [mul_neg, ← hh, neg_sub]

lemma approx (z : ∀ p : P, ℤ_[p.val]) (n : ℕ) (hn : n ≠ 0) :
    ∃ k : ℕ, ∀ p : P, (n : ℤ_[p.val]) ∣ z p - (k : ℤ_[p.val]) := by
  induction n using Nat.recOnPrimePow with
  | zero => contradiction
  | one => exact ⟨0, fun p => one_dvd _⟩
  | prime_pow_mul m p e hp hm he ih =>
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    let pp : P := ⟨p, hp⟩
    have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
    obtain ⟨k, hk⟩ := ih hm0
    let v := PadicInt.toZModPow (p := p) e (z pp)
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let w := Nat.chineseRemainder ((hp.coprime_iff_not_dvd.mpr hm).pow_left e) v.val k
    refine ⟨w.val, fun q => ?_⟩
    by_cases hq : q = pp
    · subst q
      have hh : PadicInt.toZModPow (p := p) e (z pp - (w.val : ℤ_[p])) = 0 := by
        rw [map_sub, map_natCast, sub_eq_zero]
        have hv : (v.val : ZMod (p ^ e)) = v := by
          simpa using (ZMod.natCast_val (R := ZMod (p ^ e)) v)
        exact hv.symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr w.property.1).symm
      have hspan : z pp - (w.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ e} := by
        rw [← PadicInt.ker_toZModPow]
        exact hh
      have hd := Ideal.mem_span_singleton.mp hspan
      push_cast
      exact (isUnit_nat pp hm).mul_right_dvd.mpr hd
    · have hqp : ¬q.val ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with hh | hh
        · exact q.property.ne_one hh
        · exact hq (Subtype.ext hh)
      have hd : (m : ℤ_[q.val]) ∣ z q - (w.val : ℤ_[q.val]) := by
        rw [show z q - (w.val : ℤ_[q.val]) =
          (z q - (k : ℤ_[q.val])) + ((k : ℤ_[q.val]) - (w.val : ℤ_[q.val])) by ring]
        exact dvd_add (hk q) (cast_dvd_sub q w.property.2.symm)
      push_cast
      exact ((isUnit_nat q hqp).pow e).mul_left_dvd.mpr hd

lemma adjust (f : ℚ[X]) : ∃ c : ℚ, f - C c ∈ S := by
  obtain ⟨n, hn, g, hg⟩ := clear f
  let z (p : P) := eval₂RingHom (Int.castRingHom ℤ_[p.val]) (alpha p) g
  obtain ⟨k, hk⟩ := approx z n hn
  refine ⟨(k : ℚ) / n, (memS _).mpr fun p => ?_⟩
  obtain ⟨y, hy⟩ := hk p
  have hh := congrArg (fun u : ℤ_[p.val] => (u : ℚ_[p.val])) hy
  change ((z p - (k : ℤ_[p.val]) : ℤ_[p.val]) : ℚ_[p.val]) =
    (((n : ℤ_[p.val]) * y : ℤ_[p.val]) : ℚ_[p.val]) at hh
  push_cast at hh
  have he : (z p : ℚ_[p.val]) = (n : ℚ_[p.val]) * ep p f := by
    rw [← ep_im p g, hg, map_mul, map_natCast]
  rw [he] at hh
  have hcalc : ep p (f - C ((k : ℚ) / n)) = (y : ℚ_[p.val]) := by
    rw [map_sub]
    have hC : ep p (C ((k : ℚ) / n)) = (k : ℚ_[p.val]) / n := by
      simp [ep, eval₂RingHom, eval₂AddMonoidHom]
    rw [hC]
    have hn' : (n : ℚ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
    linear_combination hh
  rw [hcalc]
  exact y.property

lemma unit_zmod (p : P) (x : ℤ_[p.val]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  have hh : PadicInt.toZMod x = 0 ↔ ¬IsUnit x := by
    change x ∈ RingHom.ker (PadicInt.toZMod (p := p.val)) ↔ _
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    rfl
  tauto

lemma val_zero_unit (p : P) {x : ℤ_[p.val]} (hx : x ≠ 0) :
    x.valuation = 0 ↔ IsUnit x := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hx]
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  constructor
  · intro h
    simp [h]
  · intro h
    have hh := zpow_right_injective₀ (lt_trans zero_lt_one hp) hp.ne' (h.trans (zpow_zero _).symm)
    omega

lemma zmod_eval (p : P) (g : ℤ[X]) :
    PadicInt.toZMod (eval₂RingHom (Int.castRingHom ℤ_[p.val]) (alpha p) g) =
      ((g.eval (residue p.val : ℤ) : ℤ) : ZMod p.val) := by
  let h := (PadicInt.toZMod (p := p.val)).comp
    (eval₂RingHom (Int.castRingHom ℤ_[p.val]) (alpha p))
  let k := (Int.castRingHom (ZMod p.val)).comp (evalRingHom (residue p.val : ℤ))
  change h g = k g
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [h, k]
  · change PadicInt.toZMod (eval₂ (Int.castRingHom ℤ_[p.val]) (alpha p) X) =
      ((eval (residue p.val : ℤ) X : ℤ) : ZMod p.val)
    simpa [alpha] using (generic p).choose_spec.1

lemma ev_ne (p : P) {f : R} (hf : f ≠ 0) : ev p f ≠ 0 := by
  intro h
  exact ep_ne p (show f.val ≠ 0 from fun e => hf (Subtype.ext e))
    (congrArg (fun x : ℤ_[p.val] => (x : ℚ_[p.val])) h)

noncomputable def v (f : R) (p : P) : ℕ := (ev p f).valuation

lemma finite_v {f : R} (hf : f ≠ 0) : Function.HasFiniteSupport (v f) := by
  obtain ⟨n, hn, g, hg⟩ := clear f.val
  have hg' : g ≠ 0 := by
    intro h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn)
      (show f.val ≠ 0 from fun e => hf (Subtype.ext e))) (by simpa [h] using hg.symm)
  obtain ⟨B, hB⟩ := residue_eventually ⟨g, hg'⟩
  apply ((Set.finite_Iio B).preimage (show Function.Injective (fun p : P => p.val) from
    Subtype.val_injective).injOn).subset
  intro p hp
  change p.val < B
  by_contra! h
  let y := eval₂RingHom (Int.castRingHom ℤ_[p.val]) (alpha p) g
  have hy : y = (n : ℤ_[p.val]) * ev p f := by
    apply PadicInt.ext
    change (y : ℚ_[p.val]) = (((n : ℤ_[p.val]) * ev p f : ℤ_[p.val]) : ℚ_[p.val])
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, ← ep_im p g, hg, map_mul, map_natCast]
    rfl
  have hu : IsUnit y := (unit_zmod p y).mpr (by rw [zmod_eval]; exact hB p.val h)
  have he : IsUnit (ev p f) := isUnit_of_mul_isUnit_right (hy ▸ hu)
  exact hp ((val_zero_unit p (ev_ne p hf)).mpr he)

noncomputable def weight (f : R) : ℕ := f.val.natDegree + ∑ᶠ p, v f p

lemma weight_mul {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    weight (f * g) = weight f + weight g := by
  have h : v (f * g) = fun p => v f p + v g p := by
    funext p
    simp only [v, map_mul]
    exact PadicInt.valuation_mul (ev_ne p hf) (ev_ne p hg)
  have hd : (f * g).val.natDegree = f.val.natDegree + g.val.natDegree :=
    Polynomial.natDegree_mul (fun e => hf (Subtype.ext e)) (fun e => hg (Subtype.ext e))
  unfold weight
  rw [hd, h, finsum_add_distrib (finite_v hf) (finite_v hg)]
  omega

lemma weight_pos {f : R} (hf : f ≠ 0) (hu : ¬IsUnit f) : 0 < weight f := by
  classical
  by_contra! h
  have hd : f.val.natDegree = 0 := by unfold weight at h; omega
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hd
  obtain ⟨z, hz⟩ := (C_mem a).mp (ha ▸ f.property)
  have hcast : f = (z : R) := by
    apply Subtype.ext
    change f.val = (z : ℚ[X])
    rw [← ha, ← hz]
    simp
  have hne : z ≠ 0 := by intro e; exact hf (by simp [hcast, e])
  have hz1 : z.natAbs ≠ 1 := by
    intro hh
    have hh' : IsUnit z := Int.isUnit_iff.mpr (by omega)
    exact hu (hcast ▸ hh'.map (Int.castRingHom R))
  obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hz1
  let pp : P := ⟨p, hp⟩
  have hpu : ¬IsUnit (ev pp f) := by
    rw [unit_zmod pp]
    push_neg
    rw [hcast, map_intCast, map_intCast]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    apply Int.dvd_natAbs.mp
    exact_mod_cast hpz
  have hval : 0 < v f pp := by
    by_contra! hh
    exact hpu ((val_zero_unit pp (ev_ne pp hf)).mp (Nat.eq_zero_of_le_zero hh))
  let T := (finite_v hf).toFinset
  have hmem : pp ∈ T := by
    exact (Set.Finite.mem_toFinset _).mpr (Nat.ne_of_gt hval)
  have hsum : 0 < ∑ᶠ p, v f p := by
    rw [finsum_eq_sum_of_support_subset (s := T)]
    · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨pp, hmem, hval⟩
    · intro p hp
      exact (Set.Finite.mem_toFinset _).mpr hp
  unfold weight at h
  omega

lemma atomic : IsAtomicRing R := by
  intro f
  induction hn : weight f using Nat.strong_induction_on generalizing f with
  | h n ih =>
    intro hf hu
    by_cases hir : Irreducible f
    · exact ⟨[f], by simpa, by simp⟩
    · have hfac : ∃ a b : R, f = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
        rw [irreducible_iff] at hir
        push_neg at hir
        exact hir hu
      obtain ⟨a, b, hr, hau, hbu⟩ := hfac
      have ha : a ≠ 0 := by intro e; exact hf (by simp [hr, e])
      have hb : b ≠ 0 := by intro e; exact hf (by simp [hr, e])
      have hw : weight a + weight b = n := by rw [← weight_mul ha hb, ← hr, hn]
      have hpa := weight_pos ha hau
      have hpb := weight_pos hb hbu
      obtain ⟨l, hl, hla⟩ := ih (weight a) (by omega) a rfl ha hau
      obtain ⟨m, hm, hmb⟩ := ih (weight b) (by omega) b rfl hb hbu
      refine ⟨l ++ m, fun y hy => ?_, by rw [List.prod_append, hla, hmb, ← hr]⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hl y hy
      · exact hm y hy

noncomputable def U := Ultrafilter.of (atTop : Filter ℚ)

noncomputable def evalFun : ℚ[X] →+* (ℚ → ℚ) where
  toFun f x := f.eval x
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' f g := by ext x; simp
  map_mul' f g := by ext x; simp

noncomputable def ge : ℚ[X] →+* (↑U : Filter ℚ).Germ ℚ :=
  (Germ.coeRingHom _).comp evalFun

lemma pos_ge {f : ℚ[X]} (h : 0 < f.leadingCoeff) : 0 < ge f := by
  change (↑(fun _ : ℚ => (0 : ℚ)) : (↑U : Filter ℚ).Germ ℚ) <
    (↑(fun x : ℚ => f.eval x) : (↑U : Filter ℚ).Germ ℚ)
  apply Germ.coe_lt.mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  by_cases hd : f.natDegree = 0
  · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
    exact Eventually.of_forall (fun x => by simpa using h)
  · exact (f.tendsto_atTop_of_leadingCoeff_nonneg
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)) h.le).eventually_gt_atTop 0

lemma ge_ne {f : ℚ[X]} (hf : f ≠ 0) : ge f ≠ 0 := by
  rcases lt_or_gt_of_ne (show f.leadingCoeff ≠ 0 from fun e => hf (leadingCoeff_eq_zero.mp e)) with h | h
  · have hh : 0 < ge (-f) := pos_ge (by simpa using h)
    rw [map_neg] at hh
    exact (neg_pos.mp hh).ne
  · exact (pos_ge h).ne'

lemma ge_inj : Function.Injective ge := by
  intro f g h
  apply sub_eq_zero.mp
  by_contra hn
  exact ge_ne hn (by rw [map_sub, h, sub_self])

noncomputable instance : LinearOrder ℚ[X] := LinearOrder.lift' ge ge_inj

instance : IsStrictOrderedRing ℚ[X] :=
  Function.Injective.isStrictOrderedRing ge (map_zero _) (map_one _) (map_add _) (map_mul _) Iff.rfl Iff.rfl

lemma poly_pos {f : ℚ[X]} : 0 < f ↔ 0 < f.leadingCoeff := by
  constructor
  · intro h
    by_contra! hh
    rcases hh.lt_or_eq with hh | hh
    · have h' := pos_ge (f := -f) (by simpa using hh)
      rw [map_neg] at h'
      exact (not_lt_of_ge (show 0 ≤ ge f from (show ge 0 < ge f from h).le.trans' (map_zero ge).ge)) (neg_pos.mp h')
    · exact (ne_of_gt h) (leadingCoeff_eq_zero.mp hh)
  · intro h
    change ge 0 < ge f
    rw [map_zero]
    exact pos_ge h

lemma C_lt_C {a b : ℚ} : (C a : ℚ[X]) < C b ↔ a < b := by
  rw [← sub_pos, ← map_sub, poly_pos, leadingCoeff_C, sub_pos]

lemma C_le_C {a b : ℚ} : (C a : ℚ[X]) ≤ C b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, C_lt_C]

lemma dominates {b u : ℚ[X]} (hb : 0 < b) (h : u.degree < b.degree)
    {c : ℚ} (hc : 0 < c) : 0 < u + b * C c := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hdeg : (b * C c).degree = b.degree := by rw [degree_mul, degree_C hc.ne', add_zero]
  rw [poly_pos, leadingCoeff_add_of_degree_lt (hdeg ▸ h), leadingCoeff_mul, leadingCoeff_C]
  exact mul_pos (poly_pos.mp hb) hc

lemma discrete : IsDiscreteOrdered R := by
  intro f hf
  change (1 : ℚ[X]) ≤ f.val
  change (0 : ℚ[X]) < f.val at hf
  by_cases hd : f.val.natDegree = 0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hd
    obtain ⟨z, hz⟩ := (C_mem a).mp (ha ▸ f.property)
    rw [← ha, ← hz] at hf ⊢
    have hz0 : (0 : ℚ) < (z : ℚ) := by
      simpa only [map_zero] using (C_lt_C (a := 0)).mp (by simpa using hf)
    have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ z by exact_mod_cast hz0)
    simpa using (C_le_C (a := 1)).mpr hz1
  · have hdeg : 0 < f.val.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have hh : 0 < (-1 : ℚ[X]) + f.val * C 1 :=
      dominates hf (by simpa using hdeg) zero_lt_one
    simp only [map_one, mul_one] at hh
    exact (sub_pos.mp (by simpa [sub_eq_add_neg, add_comm] using hh : 0 < f.val - 1)).le

lemma divide_pos (a b : R) (hb : 0 < b) :
    ∃ q r : R, a = b * q + r ∧ 0 ≤ r ∧ r < b := by
  have hb' : (0 : ℚ[X]) < b.val := hb
  let Q := a.val / b.val
  let M := a.val % b.val
  have hM : M.degree < b.val.degree := degree_mod_lt _ (ne_of_gt hb')
  have hA : b.val * Q + M = a.val := EuclideanDomain.div_add_mod _ _
  obtain ⟨c, hc⟩ := adjust Q
  let q : R := ⟨Q - C c, hc⟩ + (⌊c⌋ : ℤ)
  let r : R := a - b * q
  let d : ℚ := c - (⌊c⌋ : ℤ)
  have hd0 : 0 ≤ d := sub_nonneg.mpr (Int.floor_le c)
  have hd1 : d < 1 := by exact Int.fract_lt_one c
  have hr : r.val = M + b.val * C d := by
    change a.val - b.val * (Q - C c + (⌊c⌋ : ℤ)) = _
    rw [← hA]
    have hC : C d = C c - (⌊c⌋ : ℤ) := by
      change C (c - (⌊c⌋ : ℤ)) = _
      rw [map_sub, C_eq_intCast]
    rw [hC]
    ring
  have hrl : -b < r := by
    change -b.val < r.val
    rw [← sub_pos, hr]
    have hh := dominates hb' hM (c := 1 + d) (by linarith)
    rw [map_add, map_one] at hh
    convert hh using 1 <;> ring
  have hru : r < b := by
    change r.val < b.val
    rw [← sub_pos, hr]
    have hh := dominates hb' (u := -M) (by simpa using hM) (c := 1 - d) (by linarith)
    rw [map_sub, map_one] at hh
    convert hh using 1 <;> ring
  by_cases h : 0 ≤ r
  · exact ⟨q, r, by dsimp [r]; ring, h, hru⟩
  · refine ⟨q - 1, r + b, ?_, ?_, ?_⟩
    · dsimp [r]; ring
    · exact (neg_le_iff_add_nonneg.mp hrl.le)
    · simpa using add_lt_add_right (lt_of_not_ge h) b

lemma divisions : HasEuclideanDivisions R := by
  intro a b hb
  rcases lt_or_gt_of_ne hb with h | h
  · obtain ⟨q, r, he, hr, hlt⟩ := divide_pos a (-b) (neg_pos.mpr h)
    exact ⟨-q, r, by simpa using he, hr, by simpa [abs_of_neg h] using hlt⟩
  · obtain ⟨q, r, he, hr, hlt⟩ := divide_pos a b h
    exact ⟨q, r, he, hr, by simpa [abs_of_pos h] using hlt⟩

lemma not_int : ¬Nonempty (R ≃+* ℤ) := by
  rintro ⟨e⟩
  let x : R := ⟨X, X_mem⟩
  have hx : x = (e x : R) := by
    apply e.injective
    simp
  have hh : (X : ℚ[X]) = (e x : ℚ[X]) := congrArg Subtype.val hx
  rw [← Polynomial.C_eq_intCast] at hh
  have h := congrArg (fun f : ℚ[X] => f.coeff 1) hh
  have hz : (1 : ℚ) = 0 := by
    simpa only [coeff_X_one, coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0),
      if_neg (by decide : (0 : ℕ) ≠ 1)] using h
  exact one_ne_zero hz

end AtomicParts

theorem OMA.solution : type_of% @OMA.S_mo_288270.main := by
  exact ⟨AtomicParts.R, inferInstance, inferInstance, inferInstance,
    AtomicParts.discrete, AtomicParts.divisions, AtomicParts.atomic, AtomicParts.not_int⟩
