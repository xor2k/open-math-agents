import OMAStatements.S_mo_29258
import Mathlib

namespace OMA.Mo29258Helper

open OMA.S_mo_29258

private theorem eqE {x y : Eisenstein} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

private theorem mul_oneE (x : Eisenstein) : mulE x oneE = x := by
  apply eqE <;> simp [mulE, oneE]

private theorem one_mulE (x : Eisenstein) : mulE oneE x = x := by
  apply eqE <;> simp [mulE, oneE]

private theorem norm_mul (x y : Eisenstein) : normE (mulE x y) = normE x * normE y := by
  simp only [normE, mulE]
  ring

private theorem norm_conj (x : Eisenstein) : normE (conjE x) = normE x := by
  simp only [normE, conjE]
  ring

private theorem conj_conj (x : Eisenstein) : conjE (conjE x) = x := by
  apply eqE <;> simp [conjE]

private theorem conj_mul (x y : Eisenstein) : conjE (mulE x y) = mulE (conjE x) (conjE y) := by
  apply eqE <;> simp only [conjE, mulE] <;> ring

private theorem norm_bounds (x : Eisenstein) :
    x.a ^ 2 ≤ 2 * normE x ∧ x.b ^ 2 ≤ 2 * normE x := by
  unfold normE
  constructor <;> nlinarith [sq_nonneg (x.a - x.b), sq_nonneg x.a, sq_nonneg x.b]

private theorem norm_nonneg (x : Eisenstein) : 0 ≤ normE x := by
  nlinarith [(norm_bounds x).1, sq_nonneg x.a]

private theorem norm_zero (x : Eisenstein) : normE x = 0 ↔ x = zeroE := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := norm_bounds x
    apply eqE
    · change x.a = 0
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn]
    · change x.b = 0
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn]
  · rintro rfl
    decide

private theorem unit_norm (u : Eisenstein) : IsUnitE u ↔ normE u = 1 := by
  constructor
  · rintro ⟨v, h⟩
    have hm : normE u * normE v = 1 := by
      rw [← norm_mul, h]
      decide
    have hu : normE u ≠ 0 := by
      intro hz
      simp [hz] at hm
    have hv : normE v ≠ 0 := by
      intro hz
      simp [hz] at hm
    have hp : 0 ≤ normE u - 1 := by have := norm_nonneg u; omega
    have hq : 0 ≤ normE v - 1 := by have := norm_nonneg v; omega
    nlinarith [mul_nonneg hp hq]
  · intro h
    refine ⟨conjE u, ?_⟩
    calc
      mulE u (conjE u) = ⟨normE u, 0⟩ := by
        apply eqE <;> simp only [mulE, conjE, normE] <;> ring
      _ = oneE := by rw [h]; rfl

local instance : Fintype Unit6 where
  elems := {.u1, .uNeg1, .uW, .uNegW, .uW2, .uNegW2}
  complete u := by cases u <;> decide

private theorem int_unit_bounds (a : Int) (h : a ^ 2 ≤ 2) : -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_contra hn
    have h1 : 0 ≤ -a - 2 := by omega
    have h2 : 0 ≤ -a + 2 := by omega
    nlinarith [mul_nonneg h1 h2]
  · by_contra hn
    have h1 : 0 ≤ a - 2 := by omega
    have h2 : 0 ≤ a + 2 := by omega
    nlinarith [mul_nonneg h1 h2]

private theorem unit_enum (x : Eisenstein) : IsUnitE x ↔ ∃ u : Unit6, u.toE = x := by
  rw [unit_norm]
  constructor
  · intro h
    have ha := (norm_bounds x).1
    have hb := (norm_bounds x).2
    rw [h] at ha hb
    obtain ⟨ha₀, ha₁⟩ := int_unit_bounds x.a ha
    obtain ⟨hb₀, hb₁⟩ := int_unit_bounds x.b hb
    obtain ⟨a, b⟩ := x
    change -1 ≤ a at ha₀
    change a ≤ 1 at ha₁
    change -1 ≤ b at hb₀
    change b ≤ 1 at hb₁
    interval_cases a <;> interval_cases b <;> first | decide | norm_num [normE] at h
  · rintro ⟨u, rfl⟩
    cases u <;> decide

private theorem dvd_three (x : Eisenstein) :
    DividesE threeE x ↔ (3 : Int) ∣ x.a ∧ (3 : Int) ∣ x.b := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.a, by simp [mulE, threeE]⟩, ⟨z.b, by simp [mulE, threeE]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, eqE (by simpa [mulE, threeE] using ha.symm)
      (by simpa [mulE, threeE] using hb.symm)⟩

private theorem dvd_pi (x : Eisenstein) :
    DividesE piE x ↔ (3 : Int) ∣ x.a + x.b := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.b, ?_⟩
    simp only [mulE, piE]
    ring
  · rintro ⟨b, hb⟩
    refine ⟨⟨x.a - b, b⟩, eqE ?_ ?_⟩
    · simp [mulE, piE]
    · simp only [mulE, piE]
      linarith

private theorem dvd_pi_sq (x : Eisenstein) :
    DividesE threeE x ↔ DividesE (mulE piE piE) x := by
  have hs : mulE piE piE = ⟨0, -3⟩ := by decide
  rw [hs, dvd_three]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a - b, a⟩, eqE ?_ ?_⟩ <;> simp only [mulE] <;> linarith
  · rintro ⟨z, rfl⟩
    refine ⟨⟨z.b, ?_⟩, ⟨z.b - z.a, ?_⟩⟩ <;> simp only [mulE] <;> ring

private theorem cong_three (x y : Eisenstein) :
    CongMod threeE x y ↔ x.a % 3 = y.a % 3 ∧ x.b % 3 = y.b % 3 := by
  unfold CongMod
  rw [dvd_three]
  simp only [subE, Int.dvd_iff_emod_eq_zero]
  omega

private theorem primary_residues (a b : Int) (ha : 0 ≤ a) (ha' : a < 3)
    (hb : 0 ≤ b) (hb' : b < 3) (h : (a + b) % 3 ≠ 0) :
    ∃ u : Unit6, IsPrimary (mulE u.toE ⟨a, b⟩) ∧
      ∀ v : Unit6, IsPrimary (mulE v.toE ⟨a, b⟩) → v = u := by
  simp only [IsPrimary, cong_three]
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at h

private theorem primary_assoc (x : Eisenstein) (hx : CoprimeToPi x) :
    ∃ u : Unit6, IsPrimary (mulE u.toE x) ∧
      ∀ v : Unit6, IsPrimary (mulE v.toE x) → v = u := by
  let a := x.a % 3
  let b := x.b % 3
  have hn : (a + b) % 3 ≠ 0 := by
    intro hz
    apply hx
    rw [dvd_pi, Int.dvd_iff_emod_eq_zero]
    dsimp [a, b] at hz
    omega
  have hp (u : Unit6) : IsPrimary (mulE u.toE x) ↔ IsPrimary (mulE u.toE ⟨a, b⟩) := by
    cases u <;> simp [IsPrimary, cong_three, mulE, Unit6.toE, twoE, a, b] <;> omega
  obtain ⟨u, hu, huv⟩ := primary_residues a b (by dsimp [a]; omega)
    (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega) hn
  exact ⟨u, (hp u).2 hu, fun v hv => huv v ((hp v).1 hv)⟩

private theorem cube_three (z : Eisenstein) :
    DividesE piCubeE (mulE threeE z) ↔ (3 : Int) ∣ z.a + z.b := by
  rw [show piCubeE = ⟨-3, -6⟩ by decide]
  constructor
  · rintro ⟨w, hw⟩
    have ha := congrArg Eisenstein.a hw
    have hb := congrArg Eisenstein.b hw
    refine ⟨w.b - w.a, ?_⟩
    simp only [mulE, threeE] at ha hb
    linarith
  · rintro ⟨t, ht⟩
    refine ⟨⟨z.a - 2 * t, z.a - t⟩, eqE ?_ ?_⟩ <;>
      simp only [mulE, threeE] <;> linarith

private theorem lift_sub (x y z : Eisenstein) (k : Fin 3)
    (h : mulE threeE z = subE y x) :
    subE y (liftModPiCube x k) = mulE threeE ⟨z.a - (k.val : Int), z.b⟩ := by
  have ha := congrArg Eisenstein.a h
  have hb := congrArg Eisenstein.b h
  apply eqE <;> simp only [liftModPiCube, addE, subE, mulE, threeE] at * <;> linarith

private theorem lift_three (x : Eisenstein) (k : Fin 3) :
    CongMod threeE (liftModPiCube x k) x := by
  rw [cong_three]
  simp [liftModPiCube, mulE, addE, threeE]

private theorem lift_coprime (x : Eisenstein) (hx : CoprimeToPi x) (k : Fin 3) :
    CoprimeToPi (liftModPiCube x k) := by
  simp only [CoprimeToPi, dvd_pi, Int.dvd_iff_emod_eq_zero] at hx ⊢
  simp [liftModPiCube, mulE, addE, threeE]
  omega

private theorem lift_inj (x : Eisenstein) (k l : Fin 3)
    (h : CongMod piCubeE (liftModPiCube x k) (liftModPiCube x l)) : k = l := by
  have hh : subE (liftModPiCube x k) (liftModPiCube x l) =
      mulE threeE ⟨(k.val : Int) - (l.val : Int), 0⟩ := by
    apply eqE <;> simp only [subE, liftModPiCube, addE, mulE, threeE] <;> ring
  change DividesE piCubeE _ at h
  rw [hh, cube_three, Int.dvd_iff_emod_eq_zero] at h
  change ((k.val : Int) - (l.val : Int) + 0) % 3 = 0 at h
  apply Fin.ext
  have hk := k.isLt
  have hl := l.isLt
  omega

private theorem lift_surj (x y : Eisenstein) (h : CongMod threeE y x) :
    ∃ k : Fin 3, CongMod piCubeE y (liftModPiCube x k) := by
  obtain ⟨z, hz⟩ := h
  let k : Fin 3 := ⟨((z.a + z.b) % 3).toNat, by omega⟩
  refine ⟨k, ?_⟩
  change DividesE piCubeE _
  rw [lift_sub x y z k hz, cube_three, Int.dvd_iff_emod_eq_zero]
  dsimp [k]
  omega

private theorem cube_imp_three {x y : Eisenstein} (h : CongMod piCubeE x y) :
    CongMod threeE x y := by
  obtain ⟨z, hz⟩ := h
  have hh : piCubeE = ⟨-3, -6⟩ := by decide
  refine ⟨⟨-z.a + 2 * z.b, -2 * z.a + z.b⟩, ?_⟩
  rw [← hz, hh]
  apply eqE <;> simp only [mulE, threeE] <;> ring

private theorem cong_symm {m x y : Eisenstein} (h : CongMod m x y) : CongMod m y x := by
  obtain ⟨d, hd⟩ := h
  refine ⟨negE d, ?_⟩
  calc
    mulE m (negE d) = negE (mulE m d) := by
      apply eqE <;> simp only [mulE, negE] <;> ring
    _ = subE y x := by rw [hd]; apply eqE <;> simp [negE, subE]

private theorem cong_trans {m x y z : Eisenstein} (h : CongMod m x y)
    (h' : CongMod m y z) : CongMod m x z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := h'
  refine ⟨addE d e, ?_⟩
  calc
    mulE m (addE d e) = addE (mulE m d) (mulE m e) := by
      apply eqE <;> simp only [mulE, addE] <;> ring
    _ = subE x z := by rw [hd, he]; apply eqE <;> simp only [addE, subE] <;> ring

private theorem cong_difference {m x y z : Eisenstein} (h : CongMod m x z)
    (h' : CongMod m y z) : CongMod m x y :=
  cong_trans h (cong_symm h')

private theorem crt (q r beta gamma : Eisenstein) (h : CoprimeE q r) :
    ∃ alpha : Eisenstein, CongMod q alpha beta ∧ CongMod r alpha gamma ∧
      ∀ alpha', CongMod q alpha' beta → CongMod r alpha' gamma →
        CongMod (mulE q r) alpha' alpha := by
  obtain ⟨s, t, h⟩ := h
  let a := mulE s q
  let b := mulE t r
  change addE a b = oneE at h
  let alpha := addE (mulE a gamma) (mulE b beta)
  have he (z : Eisenstein) : mulE (addE a b) z = z := by rw [h, one_mulE]
  have hq : CongMod q alpha beta := by
    refine ⟨mulE s (subE gamma beta), ?_⟩
    calc
      mulE q (mulE s (subE gamma beta)) = subE alpha (mulE (addE a b) beta) := by
        apply eqE <;> simp only [alpha, a, b, subE, mulE, addE] <;> ring
      _ = subE alpha beta := by rw [he]
  have hr : CongMod r alpha gamma := by
    refine ⟨mulE t (subE beta gamma), ?_⟩
    calc
      mulE r (mulE t (subE beta gamma)) = subE alpha (mulE (addE a b) gamma) := by
        apply eqE <;> simp only [alpha, a, b, subE, mulE, addE] <;> ring
      _ = subE alpha gamma := by rw [he]
  refine ⟨alpha, hq, hr, ?_⟩
  intro alpha' hq' hr'
  obtain ⟨d, hd⟩ := cong_difference hq' hq
  obtain ⟨e, he'⟩ := cong_difference hr' hr
  refine ⟨addE (mulE s e) (mulE t d), ?_⟩
  calc
    mulE (mulE q r) (addE (mulE s e) (mulE t d)) =
        addE (mulE a (mulE r e)) (mulE b (mulE q d)) := by
      apply eqE <;> simp only [a, b, mulE, addE] <;> ring
    _ = mulE (addE a b) (subE alpha' alpha) := by
      rw [hd, he']
      apply eqE <;> simp only [mulE, addE] <;> ring
    _ = subE alpha' alpha := he _

private theorem coprime_cube (q : Eisenstein) (h : CoprimeE q threeE) :
    CoprimeE q piCubeE := by
  obtain ⟨s, t, h⟩ := h
  let a := mulE s q
  let b := mulE t threeE
  let w : Eisenstein := ⟨1, 2⟩
  change addE a b = oneE at h
  have hw : mulE piCubeE w = mulE threeE threeE := by decide
  refine ⟨mulE s (addE oneE b), mulE w (mulE t t), ?_⟩
  calc
    _ = addE (mulE a (addE oneE b)) (mulE (mulE t t) (mulE piCubeE w)) := by
      apply eqE <;> simp only [a, mulE, addE] <;> ring
    _ = addE a (mulE b (addE a b)) := by
      rw [hw]
      apply eqE <;> simp only [a, b, mulE, addE, oneE] <;> ring
    _ = oneE := by rw [h, mul_oneE, h]

private theorem density (L : PrimeDensityLaw) (q beta : Eisenstein)
    (hq : CoprimeE q threeE) (hb : CoprimeE beta q) :
    (∀ u : Unit6, ∃ alpha : Eisenstein,
      CongMod q alpha beta ∧ CongMod threeE alpha (mulE u.toE twoE) ∧
        6 * L.dens (mulE q threeE) alpha = L.dens q beta) ∧
    (∃ a0 a1 a2 : Eisenstein,
      CongMod q a0 beta ∧ IsPrimary a0 ∧
      CongMod q a1 beta ∧ IsPrimary a1 ∧
      CongMod q a2 beta ∧ IsPrimary a2 ∧
      ¬ CongMod piCubeE a0 a1 ∧ ¬ CongMod piCubeE a0 a2 ∧ ¬ CongMod piCubeE a1 a2 ∧
      6 * (L.dens (mulE q piCubeE) a0 + L.dens (mulE q piCubeE) a1 +
        L.dens (mulE q piCubeE) a2) = L.dens q beta) := by
  constructor
  · intro u
    let gamma := mulE u.toE twoE
    have hg : CoprimeToPi gamma := by
      rw [CoprimeToPi, dvd_pi, Int.dvd_iff_emod_eq_zero]
      cases u <;> decide
    obtain ⟨alpha, ha, ha', _⟩ := crt q threeE beta gamma hq
    exact ⟨alpha, ha, ha', L.refine_three q beta gamma hq hb hg alpha ha ha'⟩
  · have htwo : CoprimeToPi twoE := by
      rw [CoprimeToPi, dvd_pi, Int.dvd_iff_emod_eq_zero]
      decide
    have hcrt (k : Fin 3) : ∃ alpha, CongMod q alpha beta ∧
        CongMod piCubeE alpha (liftModPiCube twoE k) ∧ IsPrimary alpha ∧
          18 * L.dens (mulE q piCubeE) alpha = L.dens q beta := by
      obtain ⟨alpha, ha, ha', _⟩ := crt q piCubeE beta (liftModPiCube twoE k) (coprime_cube q hq)
      exact ⟨alpha, ha, ha', cong_trans (cube_imp_three ha') (lift_three twoE k),
        L.refine_piCube q beta _ hq hb (lift_coprime twoE htwo k) alpha ha ha'⟩
    have hdist {a b : Eisenstein} {k l : Fin 3}
        (ha : CongMod piCubeE a (liftModPiCube twoE k))
        (hb' : CongMod piCubeE b (liftModPiCube twoE l)) (hkl : k ≠ l) :
        ¬ CongMod piCubeE a b := by
      intro h
      exact hkl (lift_inj twoE k l (cong_trans (cong_symm ha) (cong_trans h hb')))
    obtain ⟨a0, h0, hc0, hp0, hd0⟩ := hcrt 0
    obtain ⟨a1, h1, hc1, hp1, hd1⟩ := hcrt 1
    obtain ⟨a2, h2, hc2, hp2, hd2⟩ := hcrt 2
    exact ⟨a0, a1, a2, h0, hp0, h1, hp1, h2, hp2, hdist hc0 hc1 (by decide),
      hdist hc0 hc2 (by decide), hdist hc1 hc2 (by decide), by omega⟩

private theorem unit_inj (u v : Unit6) : u.toE = v.toE → u = v := by
  cases u <;> cases v <;> decide

private theorem associate_inj (x : Eisenstein) (hx : x ≠ zeroE) (u v : Unit6)
    (h : mulE u.toE x = mulE v.toE x) : u = v := by
  have hz : mulE (subE u.toE v.toE) x = zeroE := by
    calc
      mulE (subE u.toE v.toE) x = subE (mulE u.toE x) (mulE v.toE x) := by
        apply eqE <;> simp only [mulE, subE] <;> ring
      _ = zeroE := by rw [h]; apply eqE <;> simp [subE, zeroE]
  have hprod : normE (subE u.toE v.toE) * normE x = 0 := by
    rw [← norm_mul, hz]
    decide
  have hsub := (norm_zero _).1 ((mul_eq_zero.mp hprod).resolve_right
    (fun hnx => hx ((norm_zero x).1 hnx)))
  have ha := congrArg Eisenstein.a hsub
  have hb := congrArg Eisenstein.b hsub
  exact unit_inj u v (eqE (by simp [subE, zeroE] at ha; omega)
    (by simp [subE, zeroE] at hb; omega))

private theorem unit_cong_inj (u v : Unit6) : CongMod threeE u.toE v.toE → u = v := by
  rw [cong_three]
  cases u <;> cases v <;> decide

private theorem half_planes (x : Eisenstein) (h : IsNonRealAssociate x) :
    ((InUpperHalfPlane (mulE Unit6.u1.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNeg1.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.u1.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNeg1.toE x))) ∧
    ((InUpperHalfPlane (mulE Unit6.uW.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.uW.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW.toE x))) ∧
    ((InUpperHalfPlane (mulE Unit6.uW2.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW2.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.uW2.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW2.toE x))) := by
  rcases h with ⟨ha, hb, hab⟩
  simp only [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE, zero_mul,
    one_mul, neg_one_mul, sub_zero, add_zero, zero_add]
  omega

private theorem conj_fixed (x : Eisenstein) (h : IsRealE x) : conjE x = x := by
  change x.b = 0 at h
  apply eqE <;> simp [conjE, h]

private theorem conj_sub (x y : Eisenstein) : conjE (subE x y) = subE (conjE x) (conjE y) := by
  apply eqE <;> simp only [conjE, subE] <;> ring

private theorem conj_cong_iff (m x y : Eisenstein) (hm : IsRealE m) (hy : IsRealE y) :
    CongMod m x y ↔ CongMod m (conjE x) y := by
  have step {z : Eisenstein} (h : CongMod m z y) : CongMod m (conjE z) y := by
    obtain ⟨d, hd⟩ := h
    refine ⟨conjE d, ?_⟩
    rw [← conj_fixed m hm, ← conj_mul, hd, conj_sub, conj_fixed y hy]
  exact ⟨step, fun h => by simpa only [conj_conj] using step h⟩

end OMA.Mo29258Helper

open OMA.S_mo_29258 OMA.Mo29258Helper

theorem OMA.solution : type_of% @OMA.S_mo_29258.main := by
  refine ⟨by decide, ?_, ⟨by decide, by decide, dvd_pi_sq⟩, unit_norm,
    unit_enum, unit_inj, associate_inj, unit_cong_inj, primary_assoc, ?_, ?_,
    density, half_planes, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, norm_mul x y, norm_nonneg x, norm_zero x, conj_conj x, conj_mul x y,
      norm_conj x⟩
    · apply eqE <;> simp [addE, negE, zeroE]
    · apply eqE <;> simp only [mulE] <;> ring
  · intro x hx
    exact ⟨fun k => ⟨lift_coprime x hx k, lift_three x k⟩, lift_inj x, lift_surj x⟩
  · intro q beta gamma h
    exact crt q threeE beta gamma h
  · intro q beta x hq hb
    exact ⟨by simp [InUpperHalfPlane, InLowerHalfPlane, conjE],
      conj_cong_iff threeE x twoE rfl rfl, conj_cong_iff q x beta hq hb, norm_conj x⟩
  · intro r1 r2 h
    unfold dirichletUnitRank
    omega
