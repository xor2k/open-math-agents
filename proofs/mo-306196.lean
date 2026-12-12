import OMAStatements.S_mo_306196
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

namespace OMA.Mo306196

open OMA.S_mo_306196 Polynomial

private theorem lang (G : Type) [Group G] (f : G →* G) :
    HasTrivialMonoidH1 G f ↔ ∀ a : G, ∃ b : G, b = a * f b := by
  constructor
  · intro h a
    let c : ℕ → G := Nat.rec 1 (fun _ x => a * f x)
    have hc : IsMonoidOneCocycle G f c := by
      refine ⟨rfl, fun m n => ?_⟩
      induction m with
      | zero => simp [c]
      | succ m ih =>
        rw [Nat.succ_add]
        change a * f (c (m + n)) = (a * f (c m)) * (f^[m + 1]) (c n)
        rw [ih, map_mul, Function.iterate_succ_apply', mul_assoc]
    obtain ⟨b, hb⟩ := h c hc
    have e : 1 = b⁻¹ * a * f b := by
      simpa [c] using hb 1
    exact ⟨b, by simpa [mul_assoc] using congrArg (b * ·) e⟩
  · intro h c hc
    obtain ⟨b, hb⟩ := h (c 1)
    have e : ∀ n : ℕ, c n * (f^[n]) b = b := by
      intro n
      induction n with
      | zero => simp [hc.1]
      | succ n ih =>
        rw [show n + 1 = 1 + n by omega, hc.2 1 n, Function.iterate_one,
          Nat.add_comm 1 n, Function.iterate_succ_apply', mul_assoc, ← map_mul, ih, ← hb]
    exact ⟨b, fun n => by rw [mul_assoc, e n, inv_mul_cancel]⟩

private theorem extension (N G Q : Type) [Group N] [Group G] [Group Q]
    (fN : N →* N) (fG : G →* G) (fQ : Q →* Q) (ι : N →* G) (π : G →* Q)
    (hs : Function.Surjective π)
    (hk : ∀ g : G, g ∈ π.ker ↔ ∃ x : N, ι x = g)
    (hi : ∀ x : N, ι (fN x) = fG (ι x))
    (hp : ∀ g : G, π (fG g) = fQ (π g))
    (hN : HasTrivialMonoidH1 N fN) (hQ : HasTrivialMonoidH1 Q fQ) :
    HasTrivialMonoidH1 G fG := by
  rw [lang] at hN hQ ⊢
  intro a
  obtain ⟨q, hq⟩ := hQ (π a)
  obtain ⟨b, rfl⟩ := hs q
  obtain ⟨x, hx⟩ := (hk (b⁻¹ * a * fG b)).mp (by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hp, mul_assoc, ← hq, inv_mul_cancel])
  obtain ⟨y, hy⟩ := hN x
  refine ⟨b * ι y, ?_⟩
  calc
    b * ι y = b * ((b⁻¹ * a * fG b) * fG (ι y)) := by
      rw [← hx, ← hi, ← map_mul, ← hy]
    _ = a * fG (b * ι y) := by rw [map_mul]; group

private theorem quotient (G Q : Type) [Group G] [Group Q] (fG : G →* G)
    (fQ : Q →* Q) (π : G →* Q) (hs : Function.Surjective π)
    (he : ∀ g : G, π (fG g) = fQ (π g)) (h : HasTrivialMonoidH1 G fG) :
    HasTrivialMonoidH1 Q fQ := by
  rw [lang] at h ⊢
  intro q
  obtain ⟨a, rfl⟩ := hs q
  obtain ⟨b, hb⟩ := h a
  exact ⟨π b, by simpa only [map_mul, he] using congrArg π hb⟩

private theorem product (G H : Type) [Group G] [Group H] (f : G →* G) (g : H →* H) :
    HasTrivialMonoidH1 (G × H) (f.prodMap g) ↔
      HasTrivialMonoidH1 G f ∧ HasTrivialMonoidH1 H g := by
  simp only [lang]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := h (a, 1)
      exact ⟨b.1, congrArg Prod.fst hb⟩
    · obtain ⟨b, hb⟩ := h (1, a)
      exact ⟨b.2, congrArg Prod.snd hb⟩
  · rintro ⟨h, k⟩ ⟨a, c⟩
    obtain ⟨b, hb⟩ := h a
    obtain ⟨d, hd⟩ := k c
    exact ⟨(b, d), Prod.ext hb hd⟩

private theorem charP {K : Type} [Field K] (p : ℕ) [ExpChar K p]
    (hp : p.Prime) : CharP K p := by
  cases ‹ExpChar K p› with
  | zero => exact (hp.ne_one rfl).elim
  | prime => assumption

private theorem exponent {K : Type} [Field K] (p r : ℕ) [ExpChar K p]
    (hp : p.Prime) (hr : 1 ≤ r) : 2 ≤ p ^ r ∧ ((p ^ r : ℕ) : K) = 0 := by
  have := charP (K := K) p hp
  exact ⟨hp.two_le.trans (Nat.le_self_pow (by omega) p),
    (CharP.cast_eq_zero_iff K p _).2 (dvd_pow_self p (by omega))⟩

private theorem affine {K : Type} [Field K] (hK : IsSeparablyClosedField K)
    (q : ℕ) (hq : 2 ≤ q) (hz : (q : K) = 0) (a t : K) (ha : a ≠ 0) :
    ∃ x : K, x = a * x ^ q + t := by
  let L : K[X] := C (-a⁻¹) * X + C (a⁻¹ * t)
  let P : K[X] := X ^ q + L
  have hL : L.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    simpa using (natDegree_C_mul_X_pow_le (-a⁻¹) 1)
  have hP : P.natDegree = q := by
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using hL.trans_lt (show 1 < q by omega)
  have hs : P.Separable := by
    simpa [P, L, add_assoc] using separable_C_mul_X_pow_add_C_mul_X_add_C
      1 (-a⁻¹) (a⁻¹ * t) hz (IsUnit.mk0 _ (neg_ne_zero.mpr (inv_ne_zero ha)))
  obtain ⟨x, hx⟩ := hK P (hP ▸ (by omega)) hs
  have he : x ^ q + (-a⁻¹) * x + a⁻¹ * t = 0 := by
    simpa [P, L, add_assoc] using hx
  refine ⟨x, ?_⟩
  have hh := congrArg (a * ·) he
  field_simp [ha] at hh
  linear_combination -hh

private theorem homogeneous {K : Type} [Field K] (hK : IsSeparablyClosedField K)
    (q : ℕ) (hq : 2 ≤ q) (hz : (q : K) = 0) (a : K) (ha : a ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ x = a * x ^ q := by
  have hpos : 0 < q - 1 := by omega
  have hcast : ((q - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), hz]
    simp
  let P : K[X] := X ^ (q - 1) - C a⁻¹
  have hd : P.natDegree = q - 1 := natDegree_X_pow_sub_C
  obtain ⟨x, hx⟩ := hK P (hd ▸ hpos)
    (separable_X_pow_sub_C _ hcast (inv_ne_zero ha))
  have he : x ^ (q - 1) = a⁻¹ := by simpa [P, sub_eq_zero] using hx
  refine ⟨x, ?_, ?_⟩
  · intro h
    rw [h, zero_pow hpos.ne'] at he
    exact (inv_ne_zero ha) he.symm
  · conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ, he, ← mul_assoc,
        mul_inv_cancel₀ ha, one_mul]

private theorem scalars (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : p.Prime) (hr : 1 ≤ r) (hK : IsSeparablyClosedField K) :
    let f := iterateFrobenius K p r
    HasTrivialMonoidH1 (Multiplicative K) (AddMonoidHom.toMultiplicative f.toAddMonoidHom) ∧
    HasTrivialMonoidH1 Kˣ (Units.map f.toMonoidHom) ∧
    (∀ d : ℕ, HasTrivialMonoidH1 (Fin d → Kˣ) (torusEndo d f)) := by
  dsimp only
  obtain ⟨hq, hz⟩ := exponent (K := K) p r hp hr
  have hu : ∀ a : Kˣ, ∃ b : Kˣ, b = a * Units.map (iterateFrobenius K p r).toMonoidHom b := by
    intro a
    obtain ⟨b, hb, he⟩ := homogeneous hK _ hq hz a.val (Units.ne_zero a)
    exact ⟨Units.mk0 b hb, Units.ext he⟩
  refine ⟨(lang _ _).2 ?_, (lang _ _).2 hu, fun d => (lang _ _).2 ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := affine hK _ hq hz 1 a.toAdd one_ne_zero
    exact ⟨Multiplicative.ofAdd b, by
      apply Multiplicative.toAdd.injective
      change b = a.toAdd + b ^ (p ^ r)
      simpa [add_comm] using hb⟩
  · intro a
    choose b hb using fun i => hu (a i)
    exact ⟨b, funext hb⟩

open Matrix
open scoped BigOperators

private abbrev GLFin (n : ℕ) (K : Type) [Field K] := GeneralLinearGroup (Fin n) K

private theorem det_ne {K : Type} [Field K] {n : ℕ} (a : GLFin n K) :
    a.val.det ≠ 0 :=
  GeneralLinearGroup.val_det_apply a ▸ Units.ne_zero (GeneralLinearGroup.det a)

private theorem upper_det {K : Type} [Field K] {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (ha : S_mo_306196.IsUpperTriangular a) : a.det = ∏ i, a i i := by
  have hb : a.BlockTriangular id := ha
  simpa only [Finset.image_id, det_toSquareBlock_id] using hb.det

private theorem upper_mul_diag {K : Type} [Field K] {n : ℕ}
    {a b : Matrix (Fin n) (Fin n) K}
    (ha : S_mo_306196.IsUpperTriangular a) (hb : S_mo_306196.IsUpperTriangular b) (i : Fin n) :
    (a * b) i i = a i i * b i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [ha i j h, zero_mul]
    · rw [hb j i h, mul_zero]
  · simp

private theorem upper_inv {K : Type} [Field K] {n : ℕ} {a b : Matrix (Fin n) (Fin n) K}
    (ha : S_mo_306196.IsUpperTriangular a) (hd : ∀ i, a i i ≠ 0) (hab : a * b = 1) :
    S_mo_306196.IsUpperTriangular b := by
  suffices h : ∀ m : ℕ, ∀ i j : Fin n, n - i.val = m → j < i → b i j = 0 by
    exact fun i j hij => h _ i j rfl hij
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j hi hj
    have e : (a * b) i j = 0 := by rw [hab, Matrix.one_apply_ne (ne_of_gt hj)]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at e
    · exact (mul_eq_zero.mp e).resolve_left (hd i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [ha i k hk, zero_mul]
      · have hk' : i.val < k.val := hk
        have hkn := k.isLt
        rw [ih (n - k.val) (by omega) k j rfl (hj.trans hk), mul_zero]
    · simp

private theorem upper_diag_ne {K : Type} [Field K] {n : ℕ} {a : GLFin n K}
    (ha : S_mo_306196.IsUpperTriangular a.val) (i : Fin n) : a.val i i ≠ 0 := by
  have h := det_ne a
  rw [upper_det ha, Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ _)

private def upper {K : Type} [Field K] (n : ℕ) : Subgroup (GLFin n K) where
  carrier := {a | S_mo_306196.IsUpperTriangular a.val}
  one_mem' := fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)
  mul_mem' ha hb :=
    Matrix.BlockTriangular.mul (b := id) ha hb
  inv_mem' {a} ha :=
    upper_inv ha (upper_diag_ne ha) (congrArg Units.val (mul_inv_cancel a))

private def unitri {K : Type} [Field K] (n : ℕ) : Subgroup (GLFin n K) where
  carrier := {a | IsUnitriangular a.val}
  one_mem' := ⟨(upper n).one_mem, fun _ => Matrix.one_apply_eq _⟩
  mul_mem' {a b} ha hb :=
    ⟨(upper n).mul_mem ha.1 hb.1, fun i => by
      change (a.val * b.val) i i = 1
      rw [upper_mul_diag ha.1 hb.1, ha.2 i, hb.2 i, mul_one]⟩
  inv_mem' {a} ha := by
    have hi := (upper n).inv_mem ha.1
    refine ⟨hi, fun i => ?_⟩
    have h := congrArg (fun u : GLFin n K => u.val i i) (mul_inv_cancel a)
    change (a.val * (a⁻¹).val) i i = (1 : Matrix (Fin n) (Fin n) K) i i at h
    simpa only [upper_mul_diag ha.1 hi, ha.2 i, one_mul, Matrix.one_apply_eq] using h

private theorem upper_map {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (a : GLFin n K) (ha : a ∈ upper n) : GeneralLinearGroup.map f a ∈ upper n :=
  Matrix.BlockTriangular.map (b := id) f ha

private theorem unitri_map {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (a : GLFin n K) (ha : a ∈ unitri n) : GeneralLinearGroup.map f a ∈ unitri n :=
  ⟨upper_map f a ha.1, fun i => by rw [GeneralLinearGroup.map_apply, ha.2 i, map_one]⟩

private theorem column {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (hsolve : ∀ a t : K, a ≠ 0 → ∃ x : K, x = a * f x + t)
    {a : Matrix (Fin n) (Fin n) K} (ha : S_mo_306196.IsUpperTriangular a) (hd : ∀ i, a i i ≠ 0)
    (j : Fin n) (d : K) (he : d = a j j * f d) :
    ∃ v : Fin n → K, (∀ i, j < i → v i = 0) ∧ v j = d ∧
      ∀ i, v i = ∑ k, a i k * f (v k) := by
  classical
  let tail (i : Fin n) (v : Fin n → K) :=
    ∑ k ∈ Finset.univ.filter (i < ·), a i k * f (v k)
  let row (i : Fin n) (v : Fin n → K) := v i = a i i * f (v i) + tail i v
  have auto (v : Fin n → K) (hv : ∀ i, j < i → v i = 0) (hj : v j = d)
      (i : Fin n) (hi : j ≤ i) : row i v := by
    have ht : tail i v = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hv k (hi.trans_lt (Finset.mem_filter.mp hk).2), map_zero, mul_zero]
    change v i = a i i * f (v i) + tail i v
    rw [ht, add_zero]
    rcases hi.eq_or_lt with rfl | hij
    · rwa [hj]
    · rw [hv i hij, map_zero, mul_zero]
  have build (m : ℕ) (hm : m ≤ n) :
      ∃ v : Fin n → K, (∀ i, j < i → v i = 0) ∧ v j = d ∧ ∀ i, m ≤ i.val → row i v := by
    refine Nat.decreasingInduction (n := n) ?_ ?_ hm
    · intro m hm ih
      obtain ⟨v, hv, hj, hr⟩ := ih
      let i : Fin n := ⟨m, hm⟩
      by_cases hij : i < j
      · obtain ⟨x, hx⟩ := hsolve (a i i) (tail i v) (hd i)
        let w : Fin n → K := fun k => if k = i then x else v k
        have hw (k : Fin n) (hk : k ≠ i) : w k = v k := if_neg hk
        have ht (k : Fin n) (hk : i ≤ k) : tail k w = tail k v := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [hw l (ne_of_gt (hk.trans_lt (Finset.mem_filter.mp hl).2))]
        refine ⟨w, fun k hk => (hw k (ne_of_gt (hij.trans hk))).trans (hv k hk),
          (hw j (ne_of_gt hij)).trans hj, ?_⟩
        intro k hk
        have hik : i ≤ k := hk
        rcases hik.eq_or_lt with rfl | hlt
        · change w i = a i i * f (w i) + tail i w
          rw [ht i le_rfl, show w i = x by simp [w]]
          exact hx
        · have hs : m < k.val := hlt
          have hrow := hr k (by omega)
          change v k = a k k * f (v k) + tail k v at hrow
          change w k = a k k * f (w k) + tail k w
          rwa [hw k (ne_of_gt hlt), ht k hik]
      · refine ⟨v, hv, hj, fun k hk => ?_⟩
        have hik : i ≤ k := hk
        exact auto v hv hj k ((not_lt.mp hij).trans hik)
    ·
      refine ⟨fun i => if i = j then d else 0,
        fun i hi => if_neg (ne_of_gt hi), if_pos rfl, fun i hi => ?_⟩
      exact (Nat.not_le_of_lt i.isLt hi).elim
  obtain ⟨v, hv, hj, hr⟩ := build 0 (Nat.zero_le n)
  refine ⟨v, hv, hj, fun i => ?_⟩
  have hs : tail i v = ∑ k ∈ Finset.univ.erase i, a i k * f (v k) := by
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hk).2, Finset.mem_univ _⟩
    · intro k hk hn
      have hki : k < i := lt_of_le_of_ne (by simpa using hn) (Finset.mem_erase.mp hk).1
      rw [ha i k hki, zero_mul]
  have hi := hr i (Nat.zero_le _)
  change v i = a i i * f (v i) + tail i v at hi
  rw [hi, hs, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem upper_solution {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (hsolve : ∀ a t : K, a ≠ 0 → ∃ x : K, x = a * f x + t)
    (a : GLFin n K) (ha : S_mo_306196.IsUpperTriangular a.val)
    (d : Fin n → K) (hd : ∀ j, d j ≠ 0) (he : ∀ j, d j = a.val j j * f (d j)) :
    ∃ b : GLFin n K, S_mo_306196.IsUpperTriangular b.val ∧ (∀ j, b.val j j = d j) ∧
      b = a * GeneralLinearGroup.map f b := by
  classical
  choose v hv hj hh using fun j => column f hsolve ha (upper_diag_ne ha) j (d j) (he j)
  let m : Matrix (Fin n) (Fin n) K := fun i j => v j i
  have hm : S_mo_306196.IsUpperTriangular m := fun i j => hv j i
  have hdet : m.det ≠ 0 := by
    rw [upper_det hm, Finset.prod_ne_zero_iff]
    intro j _
    change v j j ≠ 0
    rw [hj j]
    exact hd j
  refine ⟨GeneralLinearGroup.mkOfDetNeZero m hdet, hm, hj, ?_⟩
  apply GeneralLinearGroup.ext
  intro i j
  exact hh j i

private theorem upper_lang {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (hs : ∀ a t : K, a ≠ 0 → ∃ x : K, x = a * f x + t)
    (hu : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * f x) :
    HasTrivialMonoidH1 (upper n : Subgroup (GLFin n K))
      (restrictEndo (GeneralLinearGroup.map f) (upper n) (upper_map f)) := by
  classical
  apply (lang _ _).2
  intro a
  choose d hd he using fun j => hu (a.val.val j j) (upper_diag_ne a.property j)
  obtain ⟨b, hb, _, h⟩ := upper_solution f hs a.val a.property d hd he
  exact ⟨⟨b, hb⟩, Subtype.ext h⟩

private theorem unitri_lang {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (hs : ∀ a t : K, a ≠ 0 → ∃ x : K, x = a * f x + t) :
    HasTrivialMonoidH1 (unitri n : Subgroup (GLFin n K))
      (restrictEndo (GeneralLinearGroup.map f) (unitri n) (unitri_map f)) := by
  apply (lang _ _).2
  intro a
  obtain ⟨b, hb, hd, h⟩ := upper_solution f hs a.val a.property.1 (fun _ => 1)
    (fun _ => one_ne_zero) (fun j => by rw [a.property.2 j, map_one, mul_one])
  exact ⟨⟨b, hb, hd⟩, Subtype.ext h⟩

private theorem projective_root {K : Type} [Field K] (hK : IsSeparablyClosedField K)
    (q : ℕ) (hq : 2 ≤ q) (hz : (q : K) = 0) (a b c d : K)
    (hc : c ≠ 0) (hdet : a * d - b * c ≠ 0) :
    ∃ t : K, c * t ^ q * t - a * t ^ q + d * t - b = 0 := by
  let L : K[X] := C (-a) * X ^ q + (C d * X + C (-b))
  let P : K[X] := C c * X ^ (q + 1) + L
  have hL : L.natDegree ≤ q := by
    refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (by simpa only [pow_one] using natDegree_C_mul_X_pow_le d 1 : (C d * X).natDegree ≤ 1).trans
      (show 1 ≤ q by omega)
  have hP : P.natDegree = q + 1 := by
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ hc]
    rw [natDegree_C_mul_X_pow _ _ hc]
    exact hL.trans_lt (Nat.lt_succ_self q)
  have hp' : P.derivative = C c * X ^ q + C d := by
    simp [P, L, derivative_X_pow, hz]
  have hbez : C c * P + (C a - C c * X) * P.derivative = C (a * d - b * c) := by
    rw [hp']
    simp only [P, L, pow_succ, C_neg, C_sub, C_mul]
    ring
  have hpsep : P.Separable := by
    refine ⟨C (a * d - b * c)⁻¹ * C c, C (a * d - b * c)⁻¹ * (C a - C c * X), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hbez, ← C_mul, inv_mul_cancel₀ hdet, C_1]
  obtain ⟨t, ht⟩ := hK P (by omega) hpsep
  have ht' : c * (t ^ q * t) + (-a * t ^ q + (d * t + -b)) = 0 := by
    simpa [P, L, pow_succ] using ht
  exact ⟨t, by linear_combination ht'⟩

private theorem upper_two {K : Type} [Field K] {a : Matrix (Fin 2) (Fin 2) K}
    (h : a 1 0 = 0) : S_mo_306196.IsUpperTriangular a := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | (exfalso; revert hij; decide)

private theorem gl_two (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : p.Prime) (hr : 1 ≤ r) (hK : IsSeparablyClosedField K) :
    HasTrivialMonoidH1 (GLFin 2 K) (GeneralLinearGroup.map (iterateFrobenius K p r)) := by
  obtain ⟨hq, hz⟩ := exponent (K := K) p r hp hr
  let f := iterateFrobenius K p r
  let F := GeneralLinearGroup.map (n := Fin 2) f
  apply (lang _ _).2
  intro a
  have solve (u : GLFin 2 K) (hu : S_mo_306196.IsUpperTriangular u.val) :
      ∃ b : GLFin 2 K, b = u * F b := by
    have H := upper_lang (n := 2) f (affine hK _ hq hz) (homogeneous hK _ hq hz)
    obtain ⟨b, hb⟩ := (lang _ _).1 H ⟨u, hu⟩
    exact ⟨b.val, congrArg Subtype.val hb⟩
  by_cases hc : a.val 1 0 = 0
  · exact solve a (upper_two hc)
  have ha := det_ne a
  rw [Matrix.det_fin_two] at ha
  obtain ⟨t, ht⟩ := projective_root hK _ hq hz
    (a.val 0 0) (a.val 0 1) (a.val 1 0) (a.val 1 1) hc ha
  let C₀ : GLFin 2 K :=
    ⟨!![t, 1; 1, 0], !![0, 1; 1, -t],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let u := C₀⁻¹ * a * F C₀
  have hu : u.val 1 0 = 0 := by
    change ((!![0, 1; 1, -t] * a.val) * (!![t, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).map f) 1 0 = 0
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, f, iterateFrobenius_def]
    linear_combination -ht
  obtain ⟨b, hb⟩ := solve u (upper_two hu)
  refine ⟨C₀ * b, ?_⟩
  calc
    C₀ * b = C₀ * (u * F b) := congrArg (C₀ * ·) hb
    _ = a * F (C₀ * b) := by rw [map_mul]; dsimp [u]; group

private theorem special {K : Type} [Field K] (f : K →+* K) (n : ℕ) (hn : 1 ≤ n)
    (h : HasTrivialMonoidH1 (GLFin n K) (GeneralLinearGroup.map f)) :
    HasTrivialMonoidH1 (SpecialLinearGroup (Fin n) K) (SpecialLinearGroup.map f) := by
  rw [lang] at h ⊢
  intro a
  obtain ⟨b, hb⟩ := h (SpecialLinearGroup.toGL a)
  have he : b.val = a.val * f.mapMatrix b.val := congrArg Units.val hb
  let d := b.val.det
  have hd : d ≠ 0 := det_ne b
  have hfixed : d = f d := by
    have e := congrArg Matrix.det he
    rwa [Matrix.det_mul, ← f.map_det, a.property, one_mul] at e
  let i₀ : Fin n := ⟨0, hn⟩
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal (fun i => if i = i₀ then d⁻¹ else 1)
  have hD : D.det = d⁻¹ := by
    simp [D, Matrix.det_diagonal]
  have hDF : f.mapMatrix D = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = i₀ <;>
        simp [RingHom.mapMatrix_apply, D, hi, map_inv₀, ← hfixed]
    · simp [RingHom.mapMatrix_apply, D, hij]
  refine ⟨⟨b.val * D, by rw [Matrix.det_mul, hD, mul_inv_cancel₀ hd]⟩, ?_⟩
  apply Subtype.ext
  change b.val * D = a.val * f.mapMatrix (b.val * D)
  rw [map_mul, hDF, ← mul_assoc, ← he]

private theorem projective {K : Type} [Field K] (f : K →+* K) (n : ℕ)
    (h : HasTrivialMonoidH1 (GLFin n K) (GeneralLinearGroup.map f)) :
    ∃ (g : (GLFin n K ⧸ Subgroup.center (GLFin n K)) →*
        (GLFin n K ⧸ Subgroup.center (GLFin n K))),
      (∀ a, g (QuotientGroup.mk a) = QuotientGroup.mk (GeneralLinearGroup.map f a)) ∧
        HasTrivialMonoidH1 (GLFin n K ⧸ Subgroup.center (GLFin n K)) g := by
  let Z := Subgroup.center (GLFin n K)
  let g := QuotientGroup.map Z Z (GeneralLinearGroup.map f) (GeneralLinearGroup.map_center_le f)
  exact ⟨g, fun _ => rfl,
    quotient _ _ _ g (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z) (fun _ => rfl) h⟩

private theorem invariant_basis {K : Type} [Field K] (f : K →+* K) (n : ℕ) :
    HasTrivialMonoidH1 (GLFin n K) (GeneralLinearGroup.map f) ↔
      ∀ a : GLFin n K, ∃ b : GLFin n K, ∀ j : Fin n,
        a.val.mulVec (fun i => f (b.val i j)) = fun i => b.val i j := by
  rw [lang]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    refine ⟨b, fun j => funext fun i => ?_⟩
    exact (congrArg (fun u : GLFin n K => u.val i j) hb).symm
  · intro h a
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, GeneralLinearGroup.ext (fun i j => (congrFun (hb j) i).symm)⟩

private theorem constant (G : Type) [Group G] [Nontrivial G] :
    ¬ HasTrivialMonoidH1 G (MonoidHom.id G) := by
  rw [lang]
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨b, hb⟩ := h a
  exact ha (by simpa [mul_assoc] using (congrArg (· * b⁻¹) hb).symm)

private theorem transpose_inv {K : Type} [Field K] {n : ℕ} {a : GLFin n K}
    (ha : IsOrthogonal a.val) : (a⁻¹).val = a.val.transpose := by
  have h : a.val * (a⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel a)
  calc
    (a⁻¹).val = (a.val.transpose * a.val) * (a⁻¹).val := by rw [ha, one_mul]
    _ = a.val.transpose := by rw [mul_assoc, h, mul_one]

private def orthogonal {K : Type} [Field K] (n : ℕ) : Subgroup (GLFin n K) where
  carrier := {a | IsOrthogonal a.val}
  one_mem' := by
    show (1 : Matrix (Fin n) (Fin n) K).transpose * 1 = 1
    rw [transpose_one, one_mul]
  mul_mem' {a b} ha hb := by
    show (a.val * b.val).transpose * (a.val * b.val) = 1
    rw [transpose_mul, mul_assoc, ← mul_assoc a.val.transpose, ha, one_mul, hb]
  inv_mem' {a} ha := by
    show (a⁻¹).val.transpose * (a⁻¹).val = 1
    rw [transpose_inv ha, transpose_transpose, ← transpose_inv ha]
    exact congrArg Units.val (mul_inv_cancel a)

private theorem orthogonal_map {K : Type} [Field K] {n : ℕ} (f : K →+* K)
    (a : GLFin n K) (ha : a ∈ orthogonal n) : GeneralLinearGroup.map f a ∈ orthogonal n := by
  change (f.mapMatrix a.val).transpose * f.mapMatrix a.val = 1
  have ht : (f.mapMatrix a.val).transpose = f.mapMatrix a.val.transpose := rfl
  rw [ht, ← map_mul, ha, map_one]

private theorem orthogonal_obstruction {K : Type} [Field K] (f : K →+* K)
    (hneg : (-1 : K) ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    ¬ HasTrivialMonoidH1 (orthogonal n : Subgroup (GLFin n K))
      (restrictEndo (GeneralLinearGroup.map f) (orthogonal n) (orthogonal_map f)) := by
  rw [lang]
  intro h
  let i₀ : Fin n := ⟨0, hn⟩
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal (fun i => if i = i₀ then -1 else 1)
  have hD : D.det = -1 := by simp [D, Matrix.det_diagonal]
  have hDD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = i₀ <;> simp [hi]
  let a : orthogonal n :=
    ⟨⟨D, D, hDD, hDD⟩, by
      change D.transpose * D = 1
      rw [Matrix.diagonal_transpose, hDD]⟩
  obtain ⟨b, hb⟩ := h a
  have hsq : b.val.val.det ^ 2 = 1 := by
    have e := congrArg Matrix.det (show b.val.val.transpose * b.val.val = 1 from b.property)
    simpa only [det_mul, det_transpose, det_one, pow_two] using e
  have hf : f b.val.val.det = b.val.val.det := by
    rcases sq_eq_one_iff.mp hsq with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  have e := congrArg (fun g : orthogonal n => g.val.val.det) hb
  change b.val.val.det = (D * f.mapMatrix b.val.val).det at e
  rw [det_mul, hD, ← f.map_det, hf] at e
  exact hneg ((mul_right_cancel₀ (det_ne b.val) (by rwa [one_mul])).symm)

end OMA.Mo306196

open OMA.Mo306196 in
theorem OMA.solution : type_of% @OMA.S_mo_306196.main := by
  refine ⟨lang, ?_, quotient, product, scalars, ?_, ?_, constant, ?_⟩
  · intro N G Q _ _ _ fN fG fQ ι π _ hs hk hi hp hN hQ
    exact extension N G Q fN fG fQ ι π hs hk hi hp hN hQ
  · intro K _ p r _ hp hr hK f n
    obtain ⟨hq, hz⟩ := exponent (K := K) p r hp hr
    exact ⟨⟨unitri n, unitri_map f, fun _ => Iff.rfl,
        unitri_lang f (affine hK _ hq hz)⟩,
      ⟨upper n, upper_map f, fun _ => Iff.rfl,
        upper_lang f (affine hK _ hq hz) (homogeneous hK _ hq hz)⟩⟩
  · intro K _ p r _ hp hr hK
    let f := iterateFrobenius K p r
    have hg := gl_two K p r hp hr hK
    exact ⟨hg, special f 2 (by decide) hg, fun n hn =>
      ⟨fun h => ⟨special f n hn h, projective f n h⟩, invariant_basis f n⟩⟩
  · intro K _ p r _ hp hp2 _ f n hn
    have := charP (K := K) p hp
    have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    exact ⟨orthogonal n, orthogonal_map f, fun _ => Iff.rfl,
      orthogonal_obstruction f (CharP.neg_one_ne_one K p) n hn⟩
