import OMAStatements.S_mo_318869
import Mathlib

open OMA.S_mo_318869

namespace OMA.Mo318869

private abbrev groupOf (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

section
variable (G : Grp)
local instance : Group G.Carrier := groupOf G

private theorem pow_eq (a : G.Carrier) (n : ℕ) : powNat G a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powNat, ih, pow_succ]; rfl

private theorem zpow_eq (a : G.Carrier) (n : ℤ) : zpow G a n = a ^ n := by
  cases n with
  | ofNat n =>
    change powNat G a n = a ^ (n : ℤ)
    rw [zpow_natCast, pow_eq]
  | negSucc n => rw [zpow, zpow_negSucc]; exact congrArg Inv.inv (pow_eq G a (n + 1))

private def subgroupOf (H : Subgrp G) : Subgroup G.Carrier where
  carrier := H.mem
  one_mem' := H.one_mem
  mul_mem' := H.mul_mem
  inv_mem' := H.inv_mem

private theorem finite_quotient (H : Subgrp G) {d : ℕ} (ht : HasFiniteIndex G H d) :
    Finite (G.Carrier ⧸ subgroupOf G H) := by
  obtain ⟨_, t, ht⟩ := ht
  apply Finite.of_surjective (fun i : Fin d => (((t i)⁻¹ : G.Carrier) : G.Carrier ⧸ subgroupOf G H))
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  obtain ⟨i, hi, _⟩ := ht x⁻¹
  refine ⟨i, QuotientGroup.eq.mpr ?_⟩
  have hm : x⁻¹ * (t i)⁻¹ ∈ subgroupOf G H := hi
  simpa only [mul_inv_rev, inv_inv] using (subgroupOf G H).inv_mem hm

private theorem transfer_obstruction (z : G.Carrier) (e : ℤ)
    (pairs : List (G.Carrier × G.Carrier)) (hz : IsCentral G z) (he : e ≠ 0)
    (hp : commProd G pairs = zpow G z e) : ¬ HasVirtuallySplitCenter G z := by
  rintro ⟨d, H, hH, k, φ, _, hk, hφ, hn⟩
  let S := subgroupOf G H
  let : Finite (G.Carrier ⧸ S) := finite_quotient G H hH
  let : S.FiniteIndex := ⟨S.index_ne_zero_of_finite⟩
  let f : S →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (φ x)
      map_one' := by
        change φ G.one = 0
        have h := hφ G.one G.one H.one_mem H.one_mem
        rw [G.one_mul] at h
        omega
      map_mul' := fun a b => hφ a b a.property b.property }
  let F := MonoidHom.transfer f
  have hc : ∀ l : List (G.Carrier × G.Carrier), F (commProd G l) = 1 := by
    intro l
    induction l with
    | nil => exact F.map_one
    | cons p l ih =>
      rcases p with ⟨a, b⟩
      change F ((a * b * (a⁻¹ * b⁻¹)) * commProd G l) = 1
      simp only [map_mul, map_inv, ih, mul_one]
      change (F a).toAdd + (F b).toAdd + (-((F a).toAdd) + -((F b).toAdd)) = (0 : ℤ)
      omega
  have hz0 : F z = 1 := by
    have h := hc pairs
    rw [hp, zpow_eq, map_zpow] at h
    change e * Multiplicative.toAdd (F z) = 0 at h
    exact (mul_eq_zero.mp h).resolve_left he
  let w := z ^ k
  have hw : w ∈ S := by
    change H.mem (z ^ k)
    rwa [← pow_eq]
  have hcomm (a : G.Carrier) : Commute a z := (hz a).symm
  have key (n : ℕ) (a : G.Carrier) (_ : a⁻¹ * w ^ n * a ∈ S) :
      a⁻¹ * w ^ n * a = w ^ n := by
    rw [mul_assoc, ← ((hcomm a).pow_right k |>.pow_right n).eq, ← mul_assoc, inv_mul_cancel,
      one_mul]
  have hfw : F w = 1 := by
    change F (z ^ k) = 1
    rw [map_pow, hz0, one_pow]
  have h := MonoidHom.transfer_eq_pow f w key
  rw [hfw] at h
  have hpow : (⟨w ^ S.index, MonoidHom.transfer_eq_pow_aux w key⟩ : S) =
      (⟨w, hw⟩ : S) ^ S.index := by
    apply Subtype.ext
    rfl
  rw [hpow, map_pow] at h
  change (0 : ℤ) = S.index * φ w at h
  have hi : (S.index : ℤ) ≠ 0 := by exact_mod_cast S.index_ne_zero_of_finite
  exact hn (by rw [pow_eq]; exact (mul_eq_zero.mp h.symm).resolve_left hi)

private theorem finite_power (H : Subgrp G) {d : ℕ} (h : HasFiniteIndex G H d)
    (x : G.Carrier) : ∃ n : ℕ, 0 < n ∧ H.mem (powNat G x n) := by
  let : Finite (G.Carrier ⧸ subgroupOf G H) := finite_quotient G H h
  obtain ⟨n, hn, _, hm⟩ :=
    (subgroupOf G H).exists_pow_mem_of_index_ne_zero
      (subgroupOf G H).index_ne_zero_of_finite x
  exact ⟨n, hn, by rw [pow_eq]; exact hm⟩

end

private theorem curvature {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v : Fin (n₁ + n₂) → ℝ)
    (huv : ∀ c : ℝ, u ≠ fun i => c * v i) (hv : v ≠ 0) :
    0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 ∧
      prodSecCurv C₁ C₂ u v ≤ 0 := by
  let J := prodIP C₁ C₂
  have symm (x y) : J x y = J y x := by
    exact congrArg₂ (· + ·) (C₁.ip_symm _ _) (C₂.ip_symm _ _)
  have lin (x y z : Fin (n₁ + n₂) → ℝ) (c : ℝ) :
      J (fun i => x i + c * y i) z = J x z + c * J y z := by
    change C₁.ip (fun i => fstVec x i + c * fstVec y i) (fstVec z) +
      C₂.ip (fun i => sndVec x i + c * sndVec y i) (sndVec z) = _
    rw [C₁.ip_add_left, C₂.ip_add_left, C₁.ip_smul_left, C₂.ip_smul_left]
    dsimp only [J, prodIP]
    ring
  have pos (x : Fin (n₁ + n₂) → ℝ) (hx : x ≠ 0) : 0 < J x x := by
    have h₁ := C₁.ip_nonneg (fstVec x)
    have h₂ := C₂.ip_nonneg (sndVec x)
    change 0 < _ + _
    by_contra! h
    have hz₁ := C₁.ip_eq_zero _ (by linarith : C₁.ip (fstVec x) (fstVec x) = 0)
    have hz₂ := C₂.ip_eq_zero _ (by linarith : C₂.ip (sndVec x) (sndVec x) = 0)
    apply hx
    funext i
    change x i = 0
    by_cases hi : i.val < n₁
    · exact congrFun hz₁ ⟨i.val, hi⟩
    · have hlt : i.val - n₁ < n₂ := by have := i.isLt; omega
      have he : (⟨n₁ + (i.val - n₁), Nat.add_lt_add_left hlt n₁⟩ : Fin (n₁ + n₂)) = i :=
        Fin.ext (by change n₁ + (i.val - n₁) = i.val; omega)
      have hh := congrFun hz₂ ⟨i.val - n₁, hlt⟩
      change x ⟨n₁ + (i.val - n₁), Nat.add_lt_add_left hlt n₁⟩ = 0 at hh
      simpa only [he] using hh
  have hvp := pos v hv
  let c := -(J u v / J v v)
  let w : Fin (n₁ + n₂) → ℝ := fun i => u i + c * v i
  have hw : w ≠ 0 := by
    intro h
    apply huv (-c)
    funext i
    have hi := congrFun h i
    change u i + c * v i = 0 at hi
    linarith
  have hwp := pos w hw
  have horth : J w v = 0 := by
    rw [show J w v = J u v + c * J v v from lin u v v c]
    dsimp only [c]
    field_simp
    ring
  have hww : J w w = J u u + c * J u v := by
    calc
      J w w = J u w + c * J v w := lin u v w c
      _ = J u u + c * J u v := by rw [symm v w, horth, mul_zero, add_zero, symm u w,
        show J w u = _ from lin u v u c, symm v u]
  have hdet : J w w * J v v = J u u * J v v - J u v ^ 2 := by
    rw [hww]
    dsimp only [c]
    field_simp
    ring
  have h := hdet ▸ mul_pos hwp hvp
  refine ⟨h, div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt h)⟩
  exact add_nonpos (C₁.R_nonpos _ _) (C₂.R_nonpos _ _)

private def vertical (g : ℕ) (z : ℤ) : (Fin g → ℤ × ℤ) × ℤ :=
  (fun _ => (0, 0), z)

section
variable (g : ℕ) (hg : 0 < g) (e : ℤ)

private theorem vert_mul (a b : ℤ) :
    (surfaceCircleGrp g hg e).mul (vertical g a) (vertical g b) = vertical g (a + b) := by
  simp [surfaceCircleGrp, vertical]

private theorem fiber_pow (n : ℕ) :
    powNat (surfaceCircleGrp g hg e) (fiberGen g) n = vertical g (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (surfaceCircleGrp g hg e).mul
      (powNat (surfaceCircleGrp g hg e) (fiberGen g) n) (fiberGen g) = _
    rw [ih]
    exact (vert_mul g hg e n 1).trans (congrArg (vertical g) (by omega))

private theorem fiber_zpow (n : ℤ) :
    zpow (surfaceCircleGrp g hg e) (fiberGen g) n = vertical g n := by
  cases n with
  | ofNat n => exact fiber_pow g hg e n
  | negSucc n =>
    change (surfaceCircleGrp g hg e).inv
      (powNat (surfaceCircleGrp g hg e) (fiberGen g) (n + 1)) = _
    rw [fiber_pow]
    simp [surfaceCircleGrp, vertical, Int.negSucc_eq]

end

private theorem circle (g : ℕ) (hg : 0 < g) (e : ℤ) :
    let S := surfaceCircleGrp g hg e
    IsCentral S (fiberGen g) ∧
    (∀ k : ℤ, k ≠ 0 → zpow S (fiberGen g) k ≠ S.one) ∧
    (∃ pairs : List (S.Carrier × S.Carrier),
      pairs.length = g ∧ commProd S pairs = zpow S (fiberGen g) e) ∧
    (HasVirtuallySplitCenter S (fiberGen g) ↔ e = 0) := by
  dsimp only
  let G := surfaceCircleGrp g hg e
  have hcentral : IsCentral G (fiberGen g) := by
    intro x
    simp [G, surfaceCircleGrp, fiberGen, add_comm]
  have hpairs : ∃ pairs : List (G.Carrier × G.Carrier),
      pairs.length = g ∧ commProd G pairs = zpow G (fiberGen g) e := by
    let a : G.Carrier := (fun _ => (1, 0), 0)
    let b : G.Carrier := (fun _ => (0, 1), 0)
    have hab : OMA.S_mo_318869.comm G a b = vertical g e := by
      apply Prod.ext
      · funext i
        apply Prod.ext <;> simp [G, OMA.S_mo_318869.comm, surfaceCircleGrp, a, b, vertical]
      · simp [G, OMA.S_mo_318869.comm, surfaceCircleGrp, a, b, vertical]
    have hpad (n : ℕ) : commProd G (List.replicate n (G.one, G.one)) = G.one := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, commProd, ih, G.mul_one]
        have hi : G.inv G.one = G.one :=
          (G.mul_one (G.inv G.one)).symm.trans (G.inv_mul_cancel G.one)
        simp [OMA.S_mo_318869.comm, hi, G.one_mul]
    refine ⟨(a, b) :: List.replicate (g - 1) (G.one, G.one), ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]
      omega
    · rw [commProd, hpad, G.mul_one, hab, fiber_zpow]
  refine ⟨hcentral, ?_, hpairs, ?_⟩
  · intro k hk h
    rw [fiber_zpow] at h
    exact hk (congrArg Prod.snd h)
  · constructor
    · intro h
      by_contra he
      obtain ⟨p, _, hp⟩ := hpairs
      exact transfer_obstruction G (fiberGen g) e p hcentral he hp h
    · rintro rfl
      let S : Subgrp (surfaceCircleGrp g hg 0) :=
        ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
      refine ⟨1, S, ⟨by decide, fun _ => (surfaceCircleGrp g hg 0).one, ?_⟩,
        1, Prod.snd, by decide, trivial, ?_, ?_⟩
      · intro x
        exact ⟨0, trivial, fun i _ => Subsingleton.elim i 0⟩
      · intro a b _ _
        change a.2 + b.2 + 0 * _ * _ = a.2 + b.2
        ring
      · rw [fiber_pow]
        change (1 : ℤ) ≠ 0
        decide

private theorem matrix_ext {A B : SL2Z}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) :
    A = B := by
  cases A
  cases B
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

local instance : Group SL2Z where
  mul := SL2Z.mul
  one := SL2Z.one
  inv := SL2Z.inv
  mul_assoc A B C := by
    change (A.mul B).mul C = A.mul (B.mul C)
    apply matrix_ext <;> simp only [SL2Z.mul] <;> ring
  one_mul A := by
    change SL2Z.one.mul A = A
    apply matrix_ext <;> simp [SL2Z.mul, SL2Z.one]
  mul_one A := by
    change A.mul SL2Z.one = A
    apply matrix_ext <;> simp [SL2Z.mul, SL2Z.one]
  inv_mul_cancel A := by
    change A.inv.mul A = SL2Z.one
    have h := A.det_eq
    apply matrix_ext <;> dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one] <;>
      first | linear_combination h | ring

private theorem matrix_pow (A : SL2Z) (n : ℕ) : SL2Z.powNat A n = A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SL2Z.powNat, ih, pow_succ]
    rfl

private theorem matrix_zpow (A : SL2Z) (n : ℤ) : SL2Z.zpow A n = A ^ n := by
  cases n with
  | ofNat n =>
    change SL2Z.powNat A n = A ^ (n : ℤ)
    rw [zpow_natCast, matrix_pow]
  | negSucc n =>
    rw [SL2Z.zpow, matrix_pow, zpow_negSucc]
    rfl

private theorem act_one (v : ℤ × ℤ) : SL2Z.act (1 : SL2Z) v = v := by
  change SL2Z.one.act v = v
  apply Prod.ext <;> simp [SL2Z.act, SL2Z.one]

private theorem act_mul (A B : SL2Z) (v : ℤ × ℤ) :
    SL2Z.act (A * B) v = SL2Z.act A (SL2Z.act B v) := by
  change (A.mul B).act v = A.act (B.act v)
  apply Prod.ext <;> simp only [SL2Z.act, SL2Z.mul] <;> ring

private theorem act_add (A : SL2Z) (v w : ℤ × ℤ) :
    SL2Z.act A (v + w) = SL2Z.act A v + SL2Z.act A w := by
  apply Prod.ext <;> simp only [SL2Z.act, Prod.fst_add, Prod.snd_add] <;> ring

private theorem act_zero (A : SL2Z) : SL2Z.act A 0 = 0 := by
  simp [SL2Z.act]

private theorem act_neg (A : SL2Z) (v : ℤ × ℤ) :
    SL2Z.act A (-v) = -SL2Z.act A v := by
  apply Prod.ext <;> simp [SL2Z.act, mul_neg, add_comm]

private abbrev torus (A : SL2Z) : Grp where
  Carrier := (ℤ × ℤ) × ℤ
  mul := torusBundleMul A
  one := (0, 0)
  inv := torusBundleInv A
  mul_assoc x y z := by
    simp only [torusBundleMul, matrix_zpow]
    change ((x.1 + (A ^ x.2).act y.1) + (A ^ (x.2 + y.2)).act z.1, x.2 + y.2 + z.2) =
      (x.1 + (A ^ x.2).act (y.1 + (A ^ y.2).act z.1), x.2 + (y.2 + z.2))
    rw [zpow_add, act_mul, act_add, add_assoc, add_assoc]
  one_mul x := by
    simp only [torusBundleMul, matrix_zpow]
    change ((0 : ℤ × ℤ) + (A ^ (0 : ℤ)).act x.1, 0 + x.2) = x
    simp [act_one]
  mul_one x := by
    simp only [torusBundleMul, matrix_zpow]
    change (x.1 + (A ^ x.2).act 0, x.2 + 0) = x
    simp [act_zero]
  inv_mul_cancel x := by
    simp only [torusBundleMul, torusBundleInv, matrix_zpow]
    change ((A ^ (-x.2)).act (-x.1) + (A ^ (-x.2)).act x.1, -x.2 + x.2) = (0, 0)
    simp [act_neg]
  mul_inv_cancel x := by
    simp only [torusBundleMul, torusBundleInv, matrix_zpow]
    change (x.1 + (A ^ x.2).act ((A ^ (-x.2)).act (-x.1)), x.2 + -x.2) = (0, 0)
    rw [← act_mul, ← zpow_add]
    simp [act_one]

private theorem comm_height (A : SL2Z) (x y : (torus A).Carrier) :
    (OMA.S_mo_318869.comm (torus A) x y).2 = 0 := by
  change x.2 + y.2 + (-x.2 + -y.2) = 0
  ring

private theorem torus_solvable (A : SL2Z) (a b c d : (torus A).Carrier) :
    OMA.S_mo_318869.comm (torus A) (OMA.S_mo_318869.comm (torus A) a b)
      (OMA.S_mo_318869.comm (torus A) c d) = (torus A).one := by
  suffices h : ∀ x y : (torus A).Carrier, x.2 = 0 → y.2 = 0 →
      OMA.S_mo_318869.comm (torus A) x y = (torus A).one from
    h _ _ (comm_height A a b) (comm_height A c d)
  intro x y hx hy
  simp only [OMA.S_mo_318869.comm, torus, torusBundleMul, torusBundleInv, matrix_zpow]
  change ((x.1 + (A ^ x.2).act y.1) +
      (A ^ (x.2 + y.2)).act ((A ^ (-x.2)).act (-x.1) +
        (A ^ (-x.2)).act ((A ^ (-y.2)).act (-y.1))),
      x.2 + y.2 + (-x.2 + -y.2)) = (0, 0)
  rw [hx, hy]
  simp only [neg_zero, add_zero, zpow_zero, act_one]
  congr 1
  abel

private theorem periodic (A : SL2Z) (hA : A = SL2Z.one ∨ A = SL2Z.negOne) :
    ∃ (n : ℕ) (H : Subgrp (torus A)), HasFiniteIndex (torus A) H n ∧
      IsAbelianSubgrp (torus A) H := by
  have hsq : A ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    rcases hA with rfl | rfl <;> rfl
  have heven (k : ℤ) (hk : 2 ∣ k) : A ^ k = 1 := by
    obtain ⟨l, rfl⟩ := hk
    rw [zpow_mul, hsq, one_zpow]
  let H : Subgrp (torus A) :=
    { mem := fun x => 2 ∣ x.2
      one_mem := by change (2 : ℤ) ∣ 0; exact dvd_zero _
      mul_mem := fun hx hy => dvd_add hx hy
      inv_mem := fun hx => dvd_neg.mpr hx }
  refine ⟨2, H, ⟨by decide, fun i => (0, (i.val : ℤ)), ?_⟩, ?_⟩
  · intro x
    let j : Fin 2 := ⟨(x.2 % 2).toNat, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · change 2 ∣ x.2 + -(j.val : ℤ)
      dsimp [j]
      omega
    · intro i hi
      change 2 ∣ x.2 + -(i.val : ℤ) at hi
      apply Fin.ext
      change i.val = (x.2 % 2).toNat
      have := i.isLt
      omega
  · intro x y hx hy
    change 2 ∣ x.2 at hx
    change 2 ∣ y.2 at hy
    simp only [torus, torusBundleMul, matrix_zpow]
    change (x.1 + (A ^ x.2).act y.1, x.2 + y.2) =
      (y.1 + (A ^ y.2).act x.1, y.2 + x.2)
    rw [heven _ hx, heven _ hy, act_one, act_one, add_comm x.1, add_comm x.2]

private theorem base_pow (A : SL2Z) (n : ℕ) :
    powNat (torus A) ((0, 0), 1) n = (0, (n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (torus A).mul (powNat (torus A) ((0, 0), 1) n) ((0, 0), 1) = _
    rw [ih]
    simp only [torus, torusBundleMul, matrix_zpow]
    change ((0 : ℤ × ℤ) + (A ^ (n : ℤ)).act 0, (n : ℤ) + 1) = (0, ((n + 1 : ℕ) : ℤ))
    simp [act_zero]

private theorem vector_pow (A : SL2Z) (n : ℕ) :
    powNat (torus A) ((1, 0), 0) n = (((n : ℤ), 0), 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (torus A).mul (powNat (torus A) ((1, 0), 0) n) ((1, 0), 0) = _
    rw [ih]
    simp only [torus, torusBundleMul, matrix_zpow]
    change (((n : ℤ), (0 : ℤ)) + (A ^ (0 : ℤ)).act (1, 0), (0 : ℤ) + 0) =
      ((((n + 1 : ℕ) : ℤ), 0), 0)
    simp [act_one]

private theorem cat_growth (n : ℕ) :
    1 ≤ (SL2Z.powNat catMap n).a ∧ 0 ≤ (SL2Z.powNat catMap n).b ∧
      (0 < n → 2 ≤ (SL2Z.powNat catMap n).a) := by
  induction n with
  | zero => simp [SL2Z.powNat, SL2Z.one]
  | succ n ih =>
    change 1 ≤ (SL2Z.powNat catMap n).a * 2 + (SL2Z.powNat catMap n).b * 1 ∧
      0 ≤ (SL2Z.powNat catMap n).a * 1 + (SL2Z.powNat catMap n).b * 1 ∧
      (0 < n + 1 → 2 ≤ (SL2Z.powNat catMap n).a * 2 + (SL2Z.powNat catMap n).b * 1)
    obtain ⟨ha, hb, _⟩ := ih
    omega

private theorem cat_nonabelian (n : ℕ) (H : Subgrp (torus catMap))
    (hf : HasFiniteIndex (torus catMap) H n) : ¬ IsAbelianSubgrp (torus catMap) H := by
  intro hab
  obtain ⟨j, hj, hjH⟩ := finite_power (torus catMap) H hf ((0, 0), 1)
  obtain ⟨k, hk, hkH⟩ := finite_power (torus catMap) H hf ((1, 0), 0)
  rw [base_pow] at hjH
  rw [vector_pow] at hkH
  have he := congrArg (fun x : torusBundleCarrier => x.1.1) (hab _ _ hjH hkH)
  change 0 + ((SL2Z.zpow catMap (j : ℤ)).act ((k : ℤ), 0)).1 =
    (k : ℤ) + ((SL2Z.zpow catMap 0).act (0, 0)).1 at he
  rw [matrix_zpow, matrix_zpow, zpow_natCast, ← matrix_pow, zpow_zero, act_one] at he
  simp [SL2Z.act] at he
  have hj' := (cat_growth j).2.2 hj
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  nlinarith [mul_pos (show 0 < (SL2Z.powNat catMap j).a - 1 by omega) hk']

end OMA.Mo318869

open OMA.Mo318869

theorem OMA.solution : type_of% @OMA.S_mo_318869.main := by
  refine ⟨curvature, transfer_obstruction, circle, ?_⟩
  intro A
  refine ⟨torus A, fun x => x, fun x => x, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, ?_, periodic A⟩
  rintro rfl
  exact ⟨torus_solvable catMap, cat_nonabelian⟩
