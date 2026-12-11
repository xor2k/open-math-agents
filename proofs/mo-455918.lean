import OMAStatements.S_mo_455918
import Mathlib

namespace OMA.Mo455918

open OMA.S_mo_455918
open scoped BigOperators Matrix

private theorem sumFin_eq_sum {R : Type} [AddCommMonoid R] :
    ∀ {m : ℕ} (f : Fin m → R), sumFin f = ∑ j, f j
  | 0, f => by simp [sumFin]
  | m + 1, f => by
    rw [sumFin, Fin.sum_univ_succ, sumFin_eq_sum]
    rfl

private def liftIdx {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) : Fin n :=
  ⟨i.val, by omega⟩

private def extend {R : Type} [Zero R] {n : ℕ} (b : Fin 3 → R) (i : Fin n) : R :=
  if h : i.val < 3 then b ⟨i.val, h⟩ else 0

private def cyl {R : Type} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (b v : Fin 3 → R) (x : Fin n → R) : Prop :=
  ∃ s : R, ∀ i : Fin 3, x (liftIdx hn i) = b i + v i * s

private theorem extend_mem {R : Type} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (b v : Fin 3 → R) (s : R) :
    cyl hn b v (extend (fun i => b i + v i * s)) := by
  exact ⟨s, fun i => by simp [extend, liftIdx, i.isLt]⟩

private theorem cyl_plane {R : Type} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (b v : Fin 3 → R) (hv : ∀ t : R, (∀ i, v i * t = 0) → t = 0) :
    IsAffineCodim2Plane R n (cyl hn b v) := by
  let z : Fin (n - 2) := ⟨0, by omega⟩
  let tail : ∀ i : Fin n, 3 ≤ i.val → Fin (n - 2) :=
    fun i hi => ⟨i.val - 2, by omega⟩
  let A : Fin n → Fin (n - 2) → R := fun i j =>
    if h : i.val < 3 then (if j = z then v ⟨i.val, h⟩ else 0)
    else if j = tail i (by omega) then 1 else 0
  have front (u : Fin (n - 2) → R) (i : Fin 3) :
      sumFin (fun j => A (liftIdx hn i) j * u j) = v i * u z := by
    simp [sumFin_eq_sum, A, liftIdx, i.isLt, ite_mul]
  have back (u : Fin (n - 2) → R) (i : Fin n) (hi : 3 ≤ i.val) :
      sumFin (fun j => A i j * u j) = u (tail i hi) := by
    simp [sumFin_eq_sum, A, Nat.not_lt.mpr hi, ite_mul]
  refine ⟨extend b, A, ?_, ?_⟩
  · intro u w huv
    have hz : u z = w z := by
      apply sub_eq_zero.mp
      apply hv
      intro i
      simpa only [front, mul_sub, sub_eq_zero] using huv (liftIdx hn i)
    funext j
    by_cases hj : j = z
    · simpa [hj] using hz
    · have hpos : j.val ≠ 0 := fun h => hj (Fin.ext h)
      let i : Fin n := ⟨j.val + 2, by omega⟩
      have hi : 3 ≤ i.val := by dsimp [i]; omega
      have ht : tail i hi = j := by apply Fin.ext; simp [tail, i]
      simpa only [back u i hi, back w i hi, ht] using huv i
  · intro x
    constructor
    · rintro ⟨s, hs⟩
      let u : Fin (n - 2) → R := fun j =>
        if j = z then s else x ⟨j.val + 2, by omega⟩
      refine ⟨u, funext fun i => ?_⟩
      by_cases hi : i.val < 3
      · have he : liftIdx hn ⟨i.val, hi⟩ = i := rfl
        rw [← he, affineEval, front]
        simpa [extend, liftIdx, hi, u] using (hs ⟨i.val, hi⟩).symm
      · have ht : tail i (by omega) ≠ z := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [tail, z] at hv
          omega
        have he : (⟨(tail i (by omega)).val + 2, by
          have hh := i.isLt
          dsimp [tail]
          omega⟩ : Fin n) = i := by
          apply Fin.ext
          dsimp [tail]
          omega
        rw [affineEval, back u i (by omega)]
        simp [extend, hi, u, ht, he]
    · rintro ⟨u, rfl⟩
      refine ⟨u z, fun i => ?_⟩
      rw [affineEval, front]
      simp [extend, liftIdx, i.isLt]

private theorem pivot_ok {R : Type} [CommRing R] {v : Fin 3 → R}
    (j : Fin 3) (hj : v j = 1) (t : R) (ht : ∀ i, v i * t = 0) : t = 0 := by
  simpa [hj] using ht j

private theorem compare_cyl {R : Type} [CommRing R] {n : ℕ} {hn : 3 ≤ n}
    {b v b' v' : Fin 3 → R} (h : cyl hn b v = cyl hn b' v') (s : R) :
    ∃ t : R, ∀ i, b i + v i * s = b' i + v' i * t := by
  have hm := extend_mem hn b v s
  rw [h] at hm
  obtain ⟨t, ht⟩ := hm
  exact ⟨t, fun i => by simpa [extend, liftIdx, i.isLt] using ht i⟩

private theorem compare_pivot {R : Type} [CommRing R] {n : ℕ} {hn : 3 ≤ n}
    {b v b' v' : Fin 3 → R} (h : cyl hn b v = cyl hn b' v')
    (j : Fin 3) (hb : b j = b' j) (hv : v j = 1) (hv' : v' j = 1) :
    b = b' ∧ v = v' := by
  obtain ⟨s, hs⟩ := compare_cyl h 0
  obtain ⟨t, ht⟩ := compare_cyl h 1
  have h0 : s = 0 := by have hh := hs j; rw [hb, hv, hv'] at hh; simpa using hh.symm
  have h1 : t = 1 := by have hh := ht j; rw [hb, hv, hv'] at hh; simpa using hh.symm
  have hb' : b = b' := funext fun i => by simpa [h0] using hs i
  refine ⟨hb', funext fun i => ?_⟩
  simpa [h1, hb'] using ht i

private theorem cyl_fermat {R : Type} [CommRing R] {n d : ℕ} (hn : 3 ≤ n)
    (b v : Fin 3 → R)
    (h : ∀ s : R, (b 0 + v 0 * s) ^ d + (b 1 + v 1 * s) ^ d +
      (b 2 + v 2 * s) ^ d = 1) :
    LiesOnHypersurface (fermatPoly n d hn) (cyl hn b v) := by
  intro x hx
  obtain ⟨s, hs⟩ := hx
  change x (liftIdx hn 0) ^ d + x (liftIdx hn 1) ^ d + x (liftIdx hn 2) ^ d - 1 = 0
  rw [hs 0, hs 1, hs 2, h s, sub_self]

private theorem linear_planes
    (R : Type) [CommRing R] (n : ℕ) (hn : 3 ≤ n) (c : R)
    (f g : (Fin n → R) → R)
    (hf : ∀ x, f x = (x ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ - c) * g x) :
    ∃ P : R → (Fin n → R) → Prop,
      (∀ t, IsAffineCodim2Plane R n (P t)) ∧
      (∀ t, LiesOnHypersurface f (P t)) ∧
      Function.Injective P := by
  refine ⟨fun t => cyl hn ![c, t, 0] ![0, 0, 1], ?_, ?_, ?_⟩
  · intro t
    exact cyl_plane hn _ _ (pivot_ok 2 rfl)
  · rintro t x ⟨s, hs⟩
    rw [hf]
    change (x (liftIdx hn 0) - c) * g x = 0
    rw [hs 0]
    simp
  · intro t t' hh
    change cyl hn ![c, t, 0] ![0, 0, 1] = cyl hn ![c, t', 0] ![0, 0, 1] at hh
    obtain ⟨s, hs⟩ := compare_cyl hh 0
    simpa using hs 1

private def next (k : Fin 3) : Fin 3 := ![1, 2, 0] k

private def last (k : Fin 3) : Fin 3 := ![2, 0, 1] k

private def fBase {R : Type} [Zero R] (k : Fin 3) (a : R) (i : Fin 3) : R :=
  if i = k then a else 0

private def fDir {R : Type} [Zero R] [One R] (k : Fin 3) (b : R) (i : Fin 3) : R :=
  if i = k then 0 else if i = next k then 1 else b

private theorem next_ne (k : Fin 3) : next k ≠ k := by
  fin_cases k <;> decide

private theorem fDir_next {R : Type} [Zero R] [One R] (k : Fin 3) (b : R) :
    fDir k b (next k) = 1 := by simp [fDir, next_ne]

private theorem fDir_last {R : Type} [Zero R] [One R] (k : Fin 3) (b : R) :
    fDir k b (last k) = b := by
  fin_cases k <;> simp [fDir, last, next]

private theorem pow_one_ne_zero {R : Type} [CommRing R] (h01 : (1 : R) ≠ 0)
    {d : ℕ} (hd : d ≠ 0) {a : R} (ha : a ^ d = 1) : a ≠ 0 := by
  rintro rfl
  exact h01 (ha.symm.trans (zero_pow hd))

private def fermatFamily {R : Type} [CommRing R] {n d : ℕ} (hn : 3 ≤ n)
    (α β : Fin d → R) (k : Fin 3 × Fin d × Fin d) : (Fin n → R) → Prop :=
  cyl hn (fBase k.1 (α k.2.1)) (fDir k.1 (β k.2.2))

private theorem fermat_family {R : Type} [CommRing R] (h01 : (1 : R) ≠ 0)
    {n d : ℕ} (hn : 3 ≤ n) (hd : d ≠ 0) (α β : Fin d → R)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (ha : ∀ j, (α j) ^ d = 1) (hb : ∀ j, (β j) ^ d = -1) :
    (∀ k, IsAffineCodim2Plane R n (fermatFamily hn α β k)) ∧
    (∀ k, LiesOnHypersurface (fermatPoly n d hn) (fermatFamily hn α β k)) ∧
    Function.Injective (fermatFamily hn α β) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, a, b⟩
    exact cyl_plane hn _ _ (pivot_ok (next k) (fDir_next k (β b)))
  · rintro ⟨k, a, b⟩
    apply cyl_fermat
    intro s
    fin_cases k <;> simp [fBase, fDir, next, ha, hb, mul_pow]
  · rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ hh
    change cyl hn (fBase k (α a)) (fDir k (β b)) =
      cyl hn (fBase k' (α a')) (fDir k' (β b')) at hh
    have hk : k = k' := by
      by_contra hne
      obtain ⟨s, hs⟩ := compare_cyl hh.symm 0
      have hh' : (0 : R) = α a := by simpa [fBase, fDir, hne] using hs k
      exact pow_one_ne_zero h01 hd (ha a) hh'.symm
    subst k'
    obtain ⟨hbase, hdir⟩ := compare_pivot hh (next k)
      (by simp [fBase, next_ne]) (fDir_next k _) (fDir_next k _)
    have hia : a = a' := hα (by simpa [fBase] using congrFun hbase k)
    have hib : b = b' := hβ (by simpa only [fDir_last] using congrFun hdir (last k))
    simp [hia, hib]

private theorem hermitian {R : Type} [CommRing R] (q : ℕ)
    (hf : ∀ x y : R, (x + y) ^ q = x ^ q + y ^ q)
    (a b c u v w : R)
    (h0 : a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1)
    (h1 : u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0)
    (h2 : a ^ q * u + b ^ q * v + c ^ q * w = 0)
    (h3 : a * u ^ q + b * v ^ q + c * w ^ q = 0) (s : R) :
    (a + u * s) ^ (q + 1) + (b + v * s) ^ (q + 1) + (c + w * s) ^ (q + 1) = 1 := by
  have hexp (x y : R) : (x + y * s) ^ (q + 1) =
      x ^ (q + 1) + x ^ q * y * s + x * y ^ q * s ^ q + y ^ (q + 1) * s ^ (q + 1) := by
    rw [pow_succ (x + y * s), hf, mul_pow, pow_succ x q, pow_succ y q, pow_succ s q]
    ring
  rw [hexp, hexp, hexp]
  linear_combination h0 + s ^ (q + 1) * h1 + s * h2 + s ^ q * h3

private theorem hermitian_plane {R : Type} [CommRing R] {n q : ℕ} (hn : 3 ≤ n)
    (hf : ∀ x y : R, (x + y) ^ q = x ^ q + y ^ q) (a b c u v w : R)
    (h0 : a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1)
    (h1 : u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0)
    (h2 : a ^ q * u + b ^ q * v + c ^ q * w = 0)
    (h3 : a * u ^ q + b * v ^ q + c * w ^ q = 0)
    (hv : ∀ t : R, t * u = 0 → t * v = 0 → t * w = 0 → t = 0) :
    ∃ P : (Fin n → R) → Prop, IsAffineCodim2Plane R n P ∧
      LiesOnHypersurface (fermatPoly n (q + 1) hn) P ∧
      P (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) := by
  refine ⟨cyl hn ![a, b, c] ![u, v, w], cyl_plane hn _ _ ?_, cyl_fermat hn _ _ ?_, ?_⟩
  · intro t ht
    exact hv t (by simpa [mul_comm] using ht 0) (by simpa [mul_comm] using ht 1)
      (by simpa [mul_comm] using ht 2)
  · intro s
    simpa using hermitian q hf a b c u v w h0 h1 h2 h3 s
  · exact ⟨0, by intro i; fin_cases i <;> simp [liftIdx]⟩

private theorem quadric_lines (R : Type) [CommRing R] :
    ∃ P : R → (Fin 3 → R) → Prop,
      (∀ t, IsAffineCodim2Plane R 3 (P t)) ∧
      (∀ t, LiesOnHypersurface
        (fun x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩ - x ⟨2, by decide⟩) (P t)) ∧
      Function.Injective P := by
  refine ⟨fun t => cyl (by decide) ![t, 0, 0] ![0, 1, t], ?_, ?_, ?_⟩
  · intro t
    exact cyl_plane _ _ _ (pivot_ok 1 rfl)
  · rintro t x ⟨s, hs⟩
    change x (liftIdx (by decide) 0) * x (liftIdx (by decide) 1) -
      x (liftIdx (by decide) 2) = 0
    rw [hs 0, hs 1, hs 2]
    simp
  · intro t t' hh
    change cyl (by decide) ![t, 0, 0] ![0, 1, t] =
      cyl (by decide) ![t', 0, 0] ![0, 1, t'] at hh
    obtain ⟨s, hs⟩ := compare_cyl hh 0
    simpa using hs 0

private theorem count_ineq (q : ℕ) (hq : 3 ≤ q) :
    3 * (q + 1) ^ 2 < (q ^ 3 + 1) * (q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m + 3 := ⟨q - 3, by omega⟩
  have h : 3 * (m + 3 + 1) < (m + 3) ^ 3 + 1 := by
    have he : (m + 3) ^ 3 + 1 = m ^ 3 + 9 * m ^ 2 + 27 * m + 28 := by ring
    rw [he]
    omega
  simpa [pow_two, mul_assoc] using Nat.mul_lt_mul_of_pos_right h (by omega : 0 < m + 3 + 1)

private theorem quartic_roots {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) :
    ∃ α β : Fin 4 → R, Function.Injective α ∧ Function.Injective β ∧
      (∀ j, α j ^ 4 = 1) ∧ (∀ j, β j ^ 4 = -1) := by
  let α : Fin 4 → R := ![1, -1, i, -i]
  let β : Fin 4 → R := fun j => (1 + i) * α j
  have hneg : (1 : R) ≠ -1 := by
    intro h
    apply h01
    linear_combination h3 - h
  have hi₄ : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hi₁ : i ≠ 1 := by
    rintro rfl
    exact hneg (by simpa using hi)
  have hi₂ : i ≠ -1 := by
    rintro rfl
    exact hneg (by simpa using hi)
  have hi₃ : i ≠ -i := by
    intro h
    apply h01
    linear_combination h3 - 2 * hi + i * h
  have ha : Function.Injective α := by
    intro j k h
    fin_cases j <;> fin_cases k <;> first | rfl | exfalso
    all_goals
      dsimp [α] at h
      first
      | exact hneg h
      | exact hneg h.symm
      | exact hi₁ h
      | exact hi₁ h.symm
      | exact hi₂ h
      | exact hi₂ h.symm
      | exact hi₃ h
      | exact hi₃ h.symm
      | exact hi₁ (by linear_combination h)
      | exact hi₁ (by linear_combination -h)
      | exact hi₂ (by linear_combination h)
      | exact hi₂ (by linear_combination -h)
  have hap (j : Fin 4) : α j ^ 4 = 1 := by
    fin_cases j <;> dsimp [α]
    · exact one_pow 4
    · ring
    · exact hi₄
    · calc
        (-i) ^ 4 = i ^ 4 := by ring
        _ = 1 := hi₄
  have hm : (1 + i) ^ 4 = -1 := by
    linear_combination (i ^ 2 + 4 * i + 5) * hi - h3
  have hinv : -(1 + i) ^ 3 * (1 + i) = 1 := by
    calc
      -(1 + i) ^ 3 * (1 + i) = -(1 + i) ^ 4 := by ring
      _ = 1 := by rw [hm, neg_neg]
  refine ⟨α, β, ha, ?_, hap, ?_⟩
  · intro j k h
    apply ha
    have hh := congrArg (fun x => -(1 + i) ^ 3 * x) h
    change -(1 + i) ^ 3 * ((1 + i) * α j) = -(1 + i) ^ 3 * ((1 + i) * α k) at hh
    rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hh
  · intro j
    simp [β, mul_pow, hm, hap]

private def quarticExtra {R : Type} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (α β : Fin 4 → R) (k : Fin 4 × Fin 4 × Fin 4) : (Fin n → R) → Prop :=
  cyl hn ![0, β k.1, β k.2.1]
    ![1, α k.2.2, (β k.1) ^ 3 * β k.2.1 * α k.2.2]

private theorem extra_eval {R : Type} [CommRing R] (h3 : (3 : R) = 0) (a b u : R)
    (ha : a ^ 4 = -1) (hb : b ^ 4 = -1) (hu : u ^ 4 = 1) (s : R) :
    (0 + 1 * s) ^ 4 + (a + u * s) ^ 4 + (b + (a ^ 3 * b * u) * s) ^ 4 = 1 := by
  have hv : (a ^ 3 * b * u) ^ 4 = 1 := by
    calc
      (a ^ 3 * b * u) ^ 4 = (a ^ 4) ^ 3 * b ^ 4 * u ^ 4 := by ring
      _ = 1 := by rw [ha, hb, hu]; ring
  apply hermitian 3 (fun x y => by linear_combination x * y * (x + y) * h3)
  · norm_num [ha, hb]
    linear_combination -h3
  · simp only [one_pow, hu, hv]
    linear_combination h3
  · linear_combination a ^ 3 * u * hb
  · linear_combination a * u ^ 3 * (a ^ 4) ^ 2 * hb -
      a * u ^ 3 * (a ^ 4 - 1) * ha

private def quarticIndex :
    ((Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)) ≃ Fin 112 :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finSumFinEquiv

private theorem quartic_planes (R : Type) [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Fin 112 → (Fin n → R) → Prop,
      (∀ k, IsAffineCodim2Plane R n (P k)) ∧
      (∀ k, LiesOnHypersurface (fermatPoly n 4 hn) (P k)) ∧ Function.Injective P := by
  obtain ⟨α, β, ha, hb, hap, hbp⟩ := quartic_roots h3 h01 i hi
  obtain ⟨hFplane, hFsurface, hFinj⟩ :=
    fermat_family h01 hn (by decide) α β ha hb hap hbp
  have hEplane (k) : IsAffineCodim2Plane R n (quarticExtra hn α β k) := by
    exact cyl_plane hn _ _ (pivot_ok 0 rfl)
  have hEsurface (k) : LiesOnHypersurface (fermatPoly n 4 hn) (quarticExtra hn α β k) := by
    apply cyl_fermat
    intro s
    exact extra_eval h3 _ _ _ (hbp k.1) (hbp k.2.1) (hap k.2.2) s
  have hEinj : Function.Injective (quarticExtra hn α β) := by
    rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ h
    obtain ⟨he, hv⟩ := compare_pivot h 0 rfl rfl rfl
    have e₁ : a = a' := hb (by exact congrFun he 1)
    have e₂ : b = b' := hb (by exact congrFun he 2)
    have e₃ : j = j' := ha (by exact congrFun hv 1)
    simp [e₁, e₂, e₃]
  have hdisj : ∀ k l, quarticExtra hn α β l ≠ fermatFamily hn α β k := by
    rintro ⟨k, a, b⟩ ⟨a', b', j⟩ h
    let v : Fin 3 → R := ![1, α j, (β a') ^ 3 * β b' * α j]
    change cyl hn ![0, β a', β b'] v =
      cyl hn (fBase k (α a)) (fDir k (β b)) at h
    obtain ⟨s, hs⟩ := compare_cyl h 0
    obtain ⟨t, ht⟩ := compare_cyl h 1
    have hs' : (![0, β a', β b'] : Fin 3 → R) k = α a := by
      simpa [fBase, fDir] using hs k
    have ht' : (![0, β a', β b'] : Fin 3 → R) k + v k = α a := by
      simpa [fBase, fDir] using ht k
    have hv : v k ^ 4 = 1 := by
      fin_cases k
      · exact one_pow 4
      · exact hap j
      · change ((β a') ^ 3 * β b' * α j) ^ 4 = 1
        calc
          ((β a') ^ 3 * β b' * α j) ^ 4 =
              ((β a') ^ 4) ^ 3 * (β b') ^ 4 * (α j) ^ 4 := by ring
          _ = 1 := by rw [hbp, hbp, hap]; ring
    exact pow_one_ne_zero h01 (by decide) hv (by linear_combination ht' - hs')
  let F := Sum.elim (fermatFamily hn α β) (quarticExtra hn α β)
  have hF : Function.Injective F := by
    intro k l h
    cases k <;> cases l
    · exact congrArg Sum.inl (hFinj h)
    · exact (hdisj _ _ h.symm).elim
    · exact (hdisj _ _ h).elim
    · exact congrArg Sum.inr (hEinj h)
  refine ⟨F ∘ quarticIndex.symm, ?_, ?_, hF.comp quarticIndex.symm.injective⟩
  · intro k
    change IsAffineCodim2Plane R n (F (quarticIndex.symm k))
    cases quarticIndex.symm k with
    | inl l => exact hFplane l
    | inr l => exact hEplane l
  · intro k
    change LiesOnHypersurface (fermatPoly n 4 hn) (F (quarticIndex.symm k))
    cases quarticIndex.symm k with
    | inl l => exact hFsurface l
    | inr l => exact hEsurface l

private theorem quadric_bound (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (n : ℕ) (hn : 5 ≤ n) (a : Fin n → K) (ha : ∀ i, a i ≠ 0) (c : K)
    (P : (Fin n → K) → Prop) (hP : IsAffineCodim2Plane K n P) :
    ¬ LiesOnHypersurface (diagQuadric a c) P := by
  intro h_on
  obtain ⟨p, A, hA, hmem⟩ := hP
  let M : Matrix (Fin n) (Fin (n - 2)) K := Matrix.of A
  let N : Matrix (Fin (n - 2)) (Fin n) K := Matrix.of (fun j i => a i * A i j)
  let L := M.mulVecLin
  have hL (u : Fin (n - 2) → K) (i : Fin n) :
      L u i = ∑ j, A i j * u j := rfl
  have h_affine (u : Fin (n - 2) → K) (i : Fin n) :
      affineEval p A u i = p i + L u i := by
    rw [affineEval, sumFin_eq_sum, hL]
  have hQ (u : Fin (n - 2) → K) : (∑ i, a i * (p i + L u i) ^ 2) = c := by
    have hu := h_on _ ((hmem _).mpr ⟨u, rfl⟩)
    unfold diagQuadric at hu
    simp_rw [sumFin_eq_sum, h_affine] at hu
    exact sub_eq_zero.mp hu
  have hB (u v : Fin (n - 2) → K) : (∑ i, a i * L u i * L v i) = 0 := by
    apply (mul_eq_zero.mp (_ : (2 : K) * (∑ i, a i * L u i * L v i) = 0)).resolve_left h2
    calc
      (2 : K) * (∑ i, a i * L u i * L v i) =
          ∑ i, (a i * (p i + L (u + v) i) ^ 2 - a i * (p i + L u i) ^ 2 -
            a i * (p i + L v i) ^ 2 + a i * (p i + L 0 i) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_add, Pi.add_apply, map_zero, Pi.zero_apply]
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hQ]
        ring
  have hLi : Function.Injective L := by
    intro u v huv
    exact hA u v fun i => by simpa [sumFin_eq_sum, ← hL] using congrFun huv i
  have hNi : Function.Injective Nᵀ.mulVecLin := by
    intro u v huv
    apply hLi
    funext i
    apply mul_left_cancel₀ (ha i)
    have h := congrFun huv i
    change (∑ j, (a i * A i j) * u j) = ∑ j, (a i * A i j) * v j at h
    simpa only [mul_assoc, ← Finset.mul_sum, hL] using h
  have hker : LinearMap.range L ≤ LinearMap.ker N.mulVecLin := by
    rintro y ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    have hj (i : Fin n) : L (Pi.single j 1) i = A i j := by
      simp [hL, Pi.single_apply, mul_ite]
    change (∑ i, (a i * A i j) * L u i) = 0
    simpa only [hj] using hB (Pi.single j 1) u
  have hLdim : Module.finrank K (LinearMap.range L) = n - 2 := by
    rw [LinearMap.finrank_range_of_inj hLi, Module.finrank_fin_fun]
  have hNdim : Module.finrank K (LinearMap.range N.mulVecLin) = n - 2 := by
    rw [← Matrix.rank, ← Matrix.rank_transpose, Matrix.rank,
      LinearMap.finrank_range_of_inj hNi, Module.finrank_fin_fun]
  have hr := N.mulVecLin.finrank_range_add_finrank_ker
  rw [hNdim, Module.finrank_fin_fun] at hr
  have hd := Submodule.finrank_mono hker
  rw [hLdim] at hd
  omega

end OMA.Mo455918

theorem OMA.solution : type_of% @OMA.S_mo_455918.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact OMA.Mo455918.linear_planes
  · intro R _ h01 n d hn hd α β ha hb hap hbp
    exact ⟨OMA.Mo455918.fermatFamily hn α β,
      OMA.Mo455918.fermat_family h01 hn (by omega) α β
        (fun _ _ h => ha _ _ h) (fun _ _ h => hb _ _ h) hap hbp⟩
  · intro R _ n q hn hf a b c u v w h0 h1 h2 h3 hv
    exact OMA.Mo455918.hermitian_plane hn hf a b c u v w h0 h1 h2 h3 hv
  · exact OMA.Mo455918.quartic_planes
  · exact OMA.Mo455918.count_ineq
  · exact OMA.Mo455918.quadric_lines
  · exact OMA.Mo455918.quadric_bound
