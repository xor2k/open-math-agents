import OMAStatements.S_mo_501634
open OMA.S_mo_501634
open Matrix PowerSeries

namespace Counter501634

abbrev R := PowerSeries (ZMod 3)
noncomputable abbrev S := SL1 3

def mat (A : S) : Matrix (Fin 2) (Fin 2) R := A.1.1

lemma mat_inj {A B : S} (h : mat A = mat B) : A = B :=
  Subtype.ext (Subtype.ext h)

@[simp] lemma mat_mul (A B : S) : mat (A * B) = mat A * mat B := rfl
@[simp] lemma mat_one : mat (1 : S) = 1 := rfl

noncomputable def build (a b c d : R) (h : a * d - b * c = 1)
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 0)
    (hc : constantCoeff c = 0) (hd : constantCoeff d = 1) : S := by
  refine ⟨⟨!![a,b;c,d], ?_⟩, ?_⟩
  · simpa [Matrix.det_fin_two] using h
  · change Matrix.SpecialLinearGroup.map (constantCoeff (R := ZMod 3)) (⟨!![a,b;c,d], _⟩ : Matrix.SpecialLinearGroup (Fin 2) R) = 1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change constantCoeff ((!![a,b;c,d] : Matrix (Fin 2) (Fin 2) R) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

noncomputable def up (x : R) (hx : constantCoeff x = 0) : S :=
  build 1 x 0 1 (by simp) (by simp) hx (by simp) (by simp)

noncomputable def lo (x : R) (hx : constantCoeff x = 0) : S :=
  build 1 0 x 1 (by simp) (by simp) (by simp) hx (by simp)

lemma cc_pow_mul (n : ℕ) (hn : 0 < n) (x : R) :
    constantCoeff ((X : R)^n * x) = 0 := by
  simp [zero_pow (Nat.ne_of_gt hn)]

noncomputable def diag (u : Rˣ) (hu : constantCoeff (u : R) = 1) : S :=
  build u 0 0 (↑u⁻¹) (by simp) hu (by simp) (by simp) (by
    have h := congrArg (constantCoeff (R := ZMod 3)) (Units.mul_inv u)
    rw [map_mul, map_one, hu, one_mul] at h
    exact h)

@[simp] lemma mat_up (x : R) (hx) : mat (up x hx) = !![1,x;0,1] := rfl
@[simp] lemma mat_lo (x : R) (hx) : mat (lo x hx) = !![1,0;x,1] := rfl
@[simp] lemma mat_diag (u : Rˣ) (hu) : mat (diag u hu) = !![↑u,0;0,↑u⁻¹] := rfl

lemma up_add (x y : R) (hx hy) :
    up x hx * up y hy = up (x+y) (by simp [hx, hy]) := by
  apply mat_inj
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma gauss (x y : R) (hx hy) (u : Rˣ) (hu : constantCoeff (u : R) = 1)
    (h : (u : R) = 1 + x*y) :
    up x hx * lo y hy * up (-x * ↑u⁻¹) (by simp [hx]) *
      lo (-↑u * y) (by simp [hy]) = diag u hu := by
  have huv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  have vv : (↑u⁻¹ : R) + x*y*↑u⁻¹ = 1 := by linear_combination huv - h * (↑u⁻¹ : R)
  have vv' : 1 - y*x*↑u⁻¹ = (↑u⁻¹ : R) := by linear_combination -vv
  apply mat_inj
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first
      | linear_combination -h + (u : R)*y*x*vv
      | linear_combination -x*vv
      | linear_combination -y*huv - (u : R)*y*vv'
      | linear_combination vv'

lemma up_move (u : Rˣ) (hu) (z : R) (hz) (w : R) (hw)
    (h : w = ((u : R)^2-1)*z) :
    diag u hu * up z hz = up w hw * up z hz * diag u hu := by
  have huv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
  rw [up_add]
  apply mat_inj
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(↑u⁻¹ : R)*h - (u : R)*z*huv

lemma lo_move (u : Rˣ) (hu) (z : R) (hz) (w : R) (hw)
    (h : w = ((u : R)^2-1)*z) :
    lo z hz * diag u hu = diag u hu * lo w hw * lo z hz := by
  have huv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
  apply mat_inj
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(↑u⁻¹ : R)*h - (u : R)*z*huv

lemma step (k n : ℕ) (hn : 0 < n)
    (hu : ∀ a : R, up (X^n*a) (cc_pow_mul n hn a) ∈ derivedSeries S k)
    (hl : ∀ a : R, lo (X^n*a) (cc_pow_mul n hn a) ∈ derivedSeries S k) :
    (∀ a : R, up (X^(3*n)*a) (cc_pow_mul (3*n) (by omega) a) ∈ derivedSeries S (k+1)) ∧
    (∀ a : R, lo (X^(3*n)*a) (cc_pow_mul (3*n) (by omega) a) ∈ derivedSeries S (k+1)) := by
  let q : R := X^n
  have hq : constantCoeff q = 0 := by simp [q, zero_pow (Nat.ne_of_gt hn)]
  obtain ⟨u, eu⟩ : IsUnit (1 + q*q) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [hq]
  have huc : constantCoeff (u : R) = 1 := by rw [eu]; simp [hq]
  have hd : diag u huc ∈ derivedSeries S k := by
    rw [← gauss q q hq hq u huc eu]
    apply (derivedSeries S k).mul_mem
    · apply (derivedSeries S k).mul_mem
      · apply (derivedSeries S k).mul_mem
        · simpa [q] using hu 1
        · simpa [q] using hl 1
      · simpa [q] using hu (-(↑u⁻¹ : R))
    · simpa [q, mul_comm] using hl (-(u : R))
  obtain ⟨v, ev⟩ : IsUnit (2 + q*q) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp only [map_add, map_ofNat, map_mul, hq, mul_zero, add_zero]
    exact isUnit_iff_ne_zero.mpr (by decide)
  have he (a : R) :
      (X : R)^(3*n)*a = ((u : R)^2-1) * (q * ((↑v⁻¹ : R)*a)) := by
    have hv : (v : R) * (↑v⁻¹ : R) = 1 := Units.mul_inv v
    have hv' : (2 + q*q) * (↑v⁻¹ : R) = 1 := by rwa [ev] at hv
    rw [show 3*n = n+n+n by omega, pow_add, pow_add, eu]
    change q*q*q*a = ((1+q*q)^2-1) * (q * ((↑v⁻¹ : R)*a))
    linear_combination -q^3*a*hv'
  constructor
  · intro a
    let z : R := q * ((↑v⁻¹ : R)*a)
    have hz : constantCoeff z = 0 := by simp [z, hq]
    let w : R := X^(3*n)*a
    have hw : constantCoeff w = 0 := cc_pow_mul _ (by omega) _
    have hu' : up z hz ∈ derivedSeries S k := hu _
    have hm := up_move u huc z hz w hw (he a)
    have hcomm : @Bracket.bracket S S commutatorElement (diag u huc) (up z hz) = up w hw := by
      rw [commutatorElement_def, hm]
      group
    rw [← hcomm, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator hd hu'
  · intro a
    let z : R := q * ((↑v⁻¹ : R)*a)
    have hz : constantCoeff z = 0 := by simp [z, hq]
    let w : R := X^(3*n)*a
    have hw : constantCoeff w = 0 := cc_pow_mul _ (by omega) _
    have hl' : lo z hz ∈ derivedSeries S k := hl _
    have hm := lo_move u huc z hz w hw (he a)
    have hcomm : @Bracket.bracket S S commutatorElement (diag u huc)⁻¹ (lo z hz) = lo w hw := by
      rw [commutatorElement_def, inv_inv, mul_assoc (diag u huc)⁻¹ (lo z hz), hm]
      group
    rw [← hcomm, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ((derivedSeries S k).inv_mem hd) hl'

lemma deep (k : ℕ) : ∃ n : ℕ, ∃ hn : 0 < n,
    (∀ a : R, up (X^n*a) (cc_pow_mul n hn a) ∈ derivedSeries S k) ∧
    (∀ a : R, lo (X^n*a) (cc_pow_mul n hn a) ∈ derivedSeries S k) := by
  induction k with
  | zero => exact ⟨1, by decide, fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩
  | succ k ih =>
    obtain ⟨n, hn, hu, hl⟩ := ih
    exact ⟨3*n, by omega, step k n hn hu hl⟩

lemma ns : ¬ Group.IsSolvable S := by
  intro hs
  obtain ⟨k, hk⟩ := (Group.isSolvable_def S).mp hs
  obtain ⟨n, hn, hu, hl⟩ := deep k
  have hh := hu 1
  rw [hk, Subgroup.mem_bot] at hh
  have he := congrArg (fun A : S => mat A 0 1) hh
  simp at he

noncomputable def seriesMap (f : R →+* R)
    (hf : ∀ a : R, constantCoeff (f a) = constantCoeff a) : S →* S where
  toFun A := ⟨Matrix.SpecialLinearGroup.map f A.1, by
    have hA := A.property
    change Matrix.SpecialLinearGroup.map (constantCoeff (R := ZMod 3)) A.1 = 1 at hA
    change Matrix.SpecialLinearGroup.map (constantCoeff (R := ZMod 3))
      (Matrix.SpecialLinearGroup.map f A.1) = 1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change constantCoeff (f (mat A i j)) = _
    rw [hf]
    exact congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) =>
      (B : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) hA⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext (map_mul _ A.1 B.1)

noncomputable def flipT : S →* S :=
  seriesMap (rescale (-1 : ZMod 3)) (fun a => by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
      (show coeff 0 (rescale (-1 : ZMod 3) a) = coeff 0 a by
        rw [coeff_rescale, pow_zero, one_mul]))

noncomputable def evenT : S →* S :=
  seriesMap (expand 2 (by decide : (2 : ℕ) ≠ 0) : R →ₐ[ZMod 3] R).toRingHom
    (fun a => by
      change constantCoeff (expand 2 (by decide : (2 : ℕ) ≠ 0) a) = constantCoeff a
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
        (show coeff 0 (expand 2 (by decide : (2 : ℕ) ≠ 0) a) = coeff 0 a by
          rw [coeff_expand]
          simp))

noncomputable def evenSub : Subgroup S := flipT.eqLocus (MonoidHom.id S)

lemma mem_even (A : S) : A ∈ evenSub ↔
    ∀ (i j : Fin 2) (k : ℕ), (-1 : ZMod 3)^k * coeff k (mat A i j) = coeff k (mat A i j) := by
  change flipT A = A ↔ _
  constructor
  · intro h i j k
    have e := congrArg (fun B : S => coeff k (mat B i j)) h
    change coeff k (rescale (-1 : ZMod 3) (mat A i j)) = _ at e
    rwa [coeff_rescale] at e
  · intro h
    apply mat_inj
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro k
    change coeff k (rescale (-1 : ZMod 3) (mat A i j)) = _
    rw [coeff_rescale]
    exact h i j k

lemma even_closed : IsTAdicClosed (evenSub : Set S) := by
  classical
  intro M hM
  change M ∉ evenSub at hM
  rw [mem_even] at hM
  push Not at hM
  obtain ⟨i, j, k, hk⟩ := hM
  refine ⟨k+1, ?_⟩
  intro A hA
  refine ⟨i, j, k, by omega, ?_⟩
  intro eq
  have hh := (mem_even A).mp hA i j k
  change coeff k (mat A i j) = coeff k (mat M i j) at eq
  rw [eq] at hh
  exact hk hh

lemma evenT_coeff (A : S) (i j : Fin 2) (k : ℕ) :
    coeff k (mat (evenT A) i j) = if 2 ∣ k then coeff (k/2) (mat A i j) else 0 := by
  exact coeff_expand 2 (by decide) _

lemma evenT_mem (A : S) : evenT A ∈ evenSub := by
  rw [mem_even]
  intro i j k
  rw [evenT_coeff]
  by_cases hk : 2 ∣ k
  · obtain ⟨n, rfl⟩ := hk
    simp [pow_mul]
  · simp [hk]

lemma evenT_inj : Function.Injective evenT := by
  intro A B h
  apply mat_inj
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  have he := congrArg (fun C : S => coeff (2*k) (mat C i j)) h
  have hk : 2 ∣ 2*k := ⟨k, rfl⟩
  have hd : 2*k/2 = k := by omega
  simpa only [evenT_coeff, if_pos hk, hd] using he

lemma even_ns : ¬ Group.IsSolvable evenSub := by
  intro hs
  let f : S →* evenSub := evenT.codRestrict evenSub evenT_mem
  apply ns
  apply Group.isSolvable_of_isSolvable_injective (f := f)
  intro A B h
  exact evenT_inj (congrArg Subtype.val h)

noncomputable def oddUp (n : ℕ) : S :=
  up (X^(2*n+1)) (by simp)

lemma up_sub (x y : R) (hx hy) :
    (up x hx)⁻¹ * up y hy = up (y-x) (by simp [hx, hy]) := by
  apply mul_left_cancel (a := up x hx)
  rw [← mul_assoc, mul_inv_cancel, one_mul, up_add]
  have h : x + (y-x) = y := by ring
  generalize_proofs
  congr 1
  exact h.symm

lemma zero_odd (A : S) (hA : A ∈ evenSub) (i j : Fin 2) (n : ℕ) :
    coeff (2*n+1) (mat A i j) = 0 := by
  have h := (mem_even A).mp hA i j (2*n+1)
  rw [pow_succ, pow_mul] at h
  simp only [neg_one_sq, one_pow, one_mul, neg_one_mul] at h
  exact (show ∀ z : ZMod 3, -z = z → z = 0 by decide) _ h

lemma odd_quot_inj : Function.Injective (fun n : ℕ => (oddUp n : S ⧸ evenSub)) := by
  intro n m h
  by_contra hn
  have hm := QuotientGroup.eq.mp h
  change (oddUp n)⁻¹ * oddUp m ∈ evenSub at hm
  rw [oddUp, oddUp, up_sub] at hm
  have hz := zero_odd _ hm 0 1 m
  have hne : m ≠ n := Ne.symm hn
  simp [coeff_X_pow, hne] at hz

end Counter501634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501634.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hi := h 3 (by decide) Counter501634.evenSub
    Counter501634.even_closed Counter501634.even_ns
  let : Finite (Counter501634.S ⧸ Counter501634.evenSub) :=
    Subgroup.index_ne_zero_iff_finite.mp hi
  let : Finite ℕ := Finite.of_injective _ Counter501634.odd_quot_inj
  exact not_finite ℕ
