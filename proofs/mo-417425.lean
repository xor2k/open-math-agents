import OMAStatements.S_mo_417425

open NumberField OMA.S_mo_417425
open scoped MatrixGroups NumberField

namespace Fiber
open Matrix.GeneralLinearGroup hiding scalar
variable {K : Type} [Field K] {d : ℕ}

lemma ri (w : RealPlace K) : Function.Injective (realInt w) :=
  (InfinitePlace.embedding_of_isReal w.2).injective.comp
    (IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K)

lemma ru (w : RealPlace K) : Function.Injective (realUnit w) :=
  fun _ _ h => Units.ext (ri w (congrArg Units.val h))

lemma de (g : GL (Fin (d+1)) (𝓞 K)) (w : RealPlace K) :
    det (embed g w) = realUnit w (det g) := by
  apply Units.ext
  exact ((realInt w).map_det g.val).symm

lemma ds (t : RealPlace K → ℝˣ) (w : RealPlace K) :
    det (scalar (d := d) t w) = t w ^ (d+1) := by
  simp [OMA.S_mo_417425.scalar, det_scalar]

lemma em (g h : GL (Fin (d+1)) (𝓞 K)) :
    embed (g * h) = embed g * embed h := by
  funext w
  exact map_mul (Matrix.GeneralLinearGroup.map (realInt w)) g h

lemma sc (t : RealPlace K → ℝˣ) (x : Arch K d) :
    scalar t * x = x * scalar t := by
  funext w
  exact scalar_commute _ _

lemma dl (d : ℕ) (u : (𝓞 K)ˣ) : det (detLift d u) = u :=
  (det_surjective u).choose_spec

lemma rootsExist (a : RealPlace K → ℝˣ) (ha : ∀ w, 0 < (a w : ℝ)) (d : ℕ) :
    ∃ t : RealPlace K → ℝˣ, ∀ w, t w ^ (d+1) = a w := by
  refine ⟨fun w => Units.mk0 ((a w : ℝ) ^ (((d+1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_pos_of_pos (ha w) _).ne', fun w => ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact Real.rpow_inv_natCast_pow (ha w).le (Nat.succ_ne_zero d)

lemma descend [Nonempty (RealPlace K)] (t : RealPlace K → ℝˣ)
    (g : GL (Fin (d+1)) (𝓞 K)) (h : embed g = scalar t) :
    ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v := by
  have entry (w : RealPlace K) : realInt w (g.val 0 0) = (t w : ℝ) := by
    have e := congrArg (fun A : GL (Fin (d+1)) ℝ => A.val 0 0) (congrFun h w)
    change realInt w (g.val 0 0) = Matrix.scalar _ (t w : ℝ) (0 : Fin (d+1)) 0 at e
    simpa using e
  obtain ⟨w⟩ := ‹Nonempty (RealPlace K)›
  have e : embed g⁻¹ w = Matrix.GeneralLinearGroup.scalar _ (t w)⁻¹ := by
    rw [map_inv]
    exact (map_inv _ g).trans (congrArg Inv.inv (congrFun h w))
  have b := congrArg (fun A : GL (Fin (d+1)) ℝ => A.val 0 0) e
  change realInt w ((g⁻¹).val 0 0) = Matrix.scalar _ (↑(t w)⁻¹ : ℝ) (0 : Fin (d+1)) 0 at b
  have c : g.val 0 0 * (g⁻¹).val 0 0 = 1 := by
    apply ri w
    rw [map_mul, entry, b, map_one]
    simp
  refine ⟨⟨_, _, c, (mul_comm _ _).trans c⟩, ?_⟩
  funext p
  exact Units.ext (entry p).symm

lemma obstruction [NumberField K] [Nontrivial (RealPlace K)] (hd : 2 < d+1) :
    ∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d+1) ≠ u := by
  classical
  let := AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ Units.torsion K))
  obtain ⟨p,q,hpq⟩ := exists_pair_ne (RealPlace K)
  have hc : 1 < Fintype.card (InfinitePlace K) :=
    Fintype.one_lt_card_iff.mpr ⟨p.val, q.val, fun e => hpq (Subtype.ext e)⟩
  let i : Fin (Units.rank K) := ⟨0, by unfold Units.rank; omega⟩
  let B := Units.basisModTorsion K
  let f := QuotientGroup.mk' (Units.torsion K)
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (Units.torsion K) (B i).toMul
  have he : Additive.ofMul (f a) = B i := congrArg Additive.ofMul ha
  refine ⟨a ^ 2, fun w => ?_, fun v hv => ?_⟩
  · rw [map_pow, Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero (realUnit w a).ne_zero
  · have e := congrArg (fun z => B.repr (Additive.ofMul (f z)) i) hv
    simp only [map_pow, ofMul_pow, he, map_nsmul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at e
    have hdiv : ((d+1 : ℕ) : ℤ) ∣ 2 := ⟨_, e.symm⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdiv
    omega

lemma rootEq {x y : Arch K d} (hx : special x) (hy : special y)
    {g : GL (Fin (d+1)) (𝓞 K)} {t : RealPlace K → ℝˣ}
    (e : y = scalar t * embed g * x) : Roots d (det g) t⁻¹ := by
  intro w
  have h := hy w
  rw [e, Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, ds, de, hx w, mul_one] at h
  rw [Pi.inv_apply, inv_pow]
  exact inv_eq_of_mul_eq_one_right h

lemma crit [Nonempty (RealPlace K)] :
    (∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y) ↔
    (∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
      ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v) := by
  constructor
  · intro H u t hu ht
    let g := detLift d u
    have hg : det g = u := dl d u
    have hs : special (scalar t⁻¹ * embed g) := by
      intro w
      rw [Pi.mul_apply, map_mul, ds, de, hg, Pi.inv_apply, inv_pow, ht w, inv_mul_cancel]
    obtain ⟨a, _, ha⟩ := H 1 _ (by intro w; simp) hs
      ⟨g, t⁻¹, hg.symm ▸ hu, (mul_one _).symm⟩
    rw [mul_one] at ha
    apply descend t (g * a⁻¹)
    have ei : embed a⁻¹ = (embed a)⁻¹ := by
      funext w
      exact map_inv (Matrix.GeneralLinearGroup.map (realInt w)) a
    have si : scalar (d := d) t⁻¹ = (scalar t)⁻¹ := by
      funext w
      exact map_inv (Matrix.GeneralLinearGroup.scalar _) (t w)
    rw [em, ei, ← ha, si, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rintro H x y hx hy ⟨g,t,hg,e⟩
    obtain ⟨v,hv⟩ := H _ _ hg (rootEq hx hy e)
    have ht : t = fun w => realUnit w v⁻¹ := by
      rw [← inv_inv t, hv]
      funext w
      exact (map_inv _ _).symm
    let a := Matrix.GeneralLinearGroup.scalar (Fin (d+1)) v⁻¹ * g
    have he : embed a = scalar t * embed g := by
      unfold a
      rw [em, ht]
      congr 1
      funext w
      apply Units.ext
      ext i j
      change realInt w (Matrix.scalar _ (↑v⁻¹ : 𝓞 K) i j) =
        Matrix.scalar _ (realInt w (↑v⁻¹ : 𝓞 K)) i j
      by_cases h : i = j <;> simp [h]
    have ey : y = embed a * x := by rw [he, e]
    refine ⟨a, ?_, ey⟩
    obtain ⟨w⟩ := ‹Nonempty (RealPlace K)›
    apply ru w
    have h := hy w
    rw [ey, Pi.mul_apply, map_mul, de, hx w, mul_one] at h
    rw [map_one, h]

lemma fail [Nonempty (RealPlace K)]
    (h : ¬ (∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
      ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v)) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  rw [← crit] at h
  push Not at h
  exact h

end Fiber

open Fiber
open Matrix.GeneralLinearGroup hiding scalar

theorem OMA.solution : type_of% @OMA.S_mo_417425.main := by
  intro K _ _ d
  refine ⟨?_, ?_, fun _ => crit, ?_, ?_⟩
  · intro y hy
    obtain ⟨t,ht⟩ := rootsExist (fun w => det (y w)) hy d
    have e : embed (K := K) (d := d) 1 = 1 := by
      funext w
      exact map_one (Matrix.GeneralLinearGroup.map (realInt w))
    refine ⟨scalar t⁻¹ * y, ?_, 1, t⁻¹, ?_, by rw [e, mul_one]⟩
    · intro w
      rw [Pi.mul_apply, map_mul, ds, Pi.inv_apply, inv_pow, ht w, inv_mul_cancel]
    · intro w
      simp
  · intro x y hx hy
    constructor
    · rintro ⟨g,t,hg,e⟩
      let a := detLift d (det g)
      have ha : det a = det g := dl _ _
      refine ⟨det g, t⁻¹, hg, rootEq hx hy e, g * a⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv, ha, mul_inv_cancel]
      · change y = embed (g * a⁻¹) * (scalar (t⁻¹)⁻¹ * embed a * x)
        have ei : embed a⁻¹ = (embed a)⁻¹ := by
          funext w
          exact map_inv (Matrix.GeneralLinearGroup.map (realInt w)) a
        rw [inv_inv, ← mul_assoc, ← mul_assoc, ← sc, mul_assoc (scalar t), Fiber.em, ei,
          mul_assoc (embed g), inv_mul_cancel, mul_one, ← e]
    · rintro ⟨u,t,hu,_,g,hg,e⟩
      refine ⟨g * detLift d u, t⁻¹, ?_, ?_⟩
      · rwa [map_mul, hg, one_mul, dl]
      · rw [e, ← mul_assoc, ← mul_assoc, ← sc, mul_assoc (scalar t⁻¹), Fiber.em]
  · intro hn he
    classical
    obtain ⟨p,q,hpq⟩ := exists_pair_ne (RealPlace K)
    apply Fiber.fail
    intro H
    let t : RealPlace K → ℝˣ := fun w => if w = p then -1 else 1
    have ht : Roots d 1 t := by
      intro w
      by_cases h : w = p <;> simp [t, h, he.neg_one_pow]
    obtain ⟨v,hv⟩ := H 1 t (by intro w; simp) ht
    have h1 : v = 1 := by
      apply ru q
      simpa [t, Ne.symm hpq] using (congrFun hv q).symm
    have h := congrArg Units.val (congrFun hv p)
    simp [t, h1] at h
    linarith
  · intro hn hd
    refine ⟨obstruction hd, ?_⟩
    obtain ⟨u,hu,hnp⟩ := obstruction (K := K) hd
    obtain ⟨t,ht⟩ := rootsExist (fun w => realUnit w u) hu d
    apply Fiber.fail
    intro H
    obtain ⟨v,hv⟩ := H u t hu ht
    obtain ⟨w⟩ := (inferInstance : Nonempty (RealPlace K))
    apply hnp v
    apply ru w
    rw [map_pow, ← ht w, hv]
