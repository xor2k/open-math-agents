import OMAStatements.S_mo_271970
import Mathlib

open scoped BigOperators

namespace OMA.Mo271970Proof

open OMA.S_mo_271970

variable {G : FinGaloisGroup} {n r : ℕ}

private theorem finSum_eq {k : ℕ} (f : Fin k → ℤ) :
    finSumInt f = ∑ i, f i := by
  induction k with
  | zero => simp [finSumInt]
  | succ k ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]

private theorem scale_eq {k : ℕ} (a : ℤ) (x : Fin k → ℤ) :
    vecScale a x = a • x := by
  ext j
  simp [vecScale]

private theorem comb_sum {k l : ℕ} (v : Fin k → Fin l → ℤ) (c : Fin k → ℤ) :
    linComb v c = ∑ i, c i • v i := by
  ext j
  simp [linComb, finSum_eq, Finset.sum_apply]

private def comb {k l : ℕ} (v : Fin k → Fin l → ℤ) :
    (Fin k → ℤ) →+ (Fin l → ℤ) where
  toFun := linComb v
  map_zero' := by simp [comb_sum]
  map_add' c d := by simp only [comb_sum, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private theorem comb_comp {k l m : ℕ} (v : Fin l → Fin m → ℤ)
    (w : Fin k → Fin l → ℤ) (c : Fin k → ℤ) :
    linComb (fun i => linComb v (w i)) c = linComb v (linComb w c) := by
  change linComb (fun i => comb v (w i)) c = comb v (linComb w c)
  simp only [comb_sum, map_sum, map_zsmul]

private theorem combine_scale {k l : ℕ} (v : Fin k → Fin l → ℤ)
    (a c : Fin k → ℤ) :
    linComb (fun i => vecScale (a i) (v i)) c = linComb v (fun i => c i * a i) := by
  simp only [comb_sum, scale_eq, smul_smul]

private theorem finAny_iff {k : ℕ} (p : Fin k → Bool) :
    finAny p = true ↔ ∃ i, p i = true := by
  induction k with
  | zero => simp [finAny]
  | succ k ih =>
    rw [finAny, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj⟩ | hj)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last k, hj⟩
    · rintro ⟨j, hj⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun i h => Or.inl ⟨i, h⟩) j hj

variable (D : QuasiSplitRootDatum G n r)

private theorem orbit_iff (i j : Fin r) :
    sameOrbitBool D.perm i j = true ↔ ∃ g, D.perm g i = j := by
  simp [sameOrbitBool, finAny_iff]

private theorem perm_left (g : Fin G.m) (i : Fin r) :
    D.perm (G.inv g) (D.perm g i) = i := by
  rw [← D.perm_mul, G.inv_mul, D.perm_one]

private noncomputable def permEquiv (g : Fin G.m) : Fin r ≃ Fin r :=
  Equiv.ofBijective (D.perm g)
    (let hi := Function.LeftInverse.injective
       (show Function.LeftInverse (D.perm (G.inv g)) (D.perm g) from perm_left D g)
     ⟨hi, Finite.injective_iff_surjective.mp hi⟩)

private theorem perm_right (g : Fin G.m) (i : Fin r) :
    D.perm g (D.perm (G.inv g) i) = i := by
  obtain ⟨j, rfl⟩ := (permEquiv D g).surjective i
  exact congrArg (D.perm g) (perm_left D g j)

private def action (g : Fin G.m) : (Fin n → ℤ) →+ (Fin n → ℤ) :=
  AddMonoidHom.mk' (D.act g) (D.act_add g)

private theorem act_comb (g : Fin G.m) (c : Fin r → ℤ) :
    D.act g (linComb D.coroot c) = linComb D.coroot (c ∘ D.perm (G.inv g)) := by
  change action D g (linComb D.coroot c) = _
  simp only [comb_sum, map_sum, map_zsmul]
  calc
    (∑ i, c i • action D g (D.coroot i)) =
        ∑ i, (c ∘ D.perm (G.inv g)) (permEquiv D g i) •
          D.coroot (permEquiv D g i) := by
      apply Finset.sum_congr rfl
      intro i _
      change c i • D.act g (D.coroot i) =
        c (D.perm (G.inv g) (D.perm g i)) • D.coroot (D.perm g i)
      rw [D.act_coroot, perm_left]
    _ = _ := Equiv.sum_comp (permEquiv D g) (fun i => (c ∘ D.perm (G.inv g)) i • D.coroot i)

private theorem comb_injective : Function.Injective (linComb D.coroot) := by
  intro c d h
  change comb D.coroot c = comb D.coroot d at h
  have hz : comb D.coroot (c - d) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (funext (D.coroot_indep _ hz))

private theorem orbit_self (i : Fin r) : sameOrbitBool D.perm i i = true :=
  (orbit_iff D i i).2 ⟨G.one, D.perm_one i⟩

private theorem orbit_trans {i j k : Fin r} (hij : sameOrbitBool D.perm i j = true)
    (hjk : sameOrbitBool D.perm j k = true) : sameOrbitBool D.perm i k = true := by
  obtain ⟨g, hg⟩ := (orbit_iff D i j).mp hij
  obtain ⟨h, hh⟩ := (orbit_iff D j k).mp hjk
  exact (orbit_iff D i k).mpr ⟨G.mul h g, by rw [D.perm_mul, hg, hh]⟩

private theorem orbit_symm {i j : Fin r} (hij : sameOrbitBool D.perm i j = true) :
    sameOrbitBool D.perm j i = true := by
  obtain ⟨g, rfl⟩ := (orbit_iff D i j).mp hij
  exact (orbit_iff D _ _).mpr ⟨G.inv g, perm_left D g i⟩

private theorem orbit_perm (i j : Fin r) (g : Fin G.m) :
    sameOrbitBool D.perm i (D.perm g j) = sameOrbitBool D.perm i j := by
  have h : sameOrbitBool D.perm j (D.perm g j) = true :=
    (orbit_iff D _ _).2 ⟨g, rfl⟩
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h' => orbit_trans D h' (orbit_symm D h), fun h' => orbit_trans D h' h⟩

private def indicator (i j : Fin r) : ℤ :=
  if sameOrbitBool D.perm i j then 1 else 0

private theorem full_fixed (i : Fin r) : IsGaloisFixed D (fullRelCoroot D i) := by
  intro g
  change D.act g (linComb D.coroot (indicator D i)) = linComb D.coroot (indicator D i)
  rw [act_comb]
  congr 1
  funext j
  simp [indicator, orbit_perm]

private def orbitSet (i : Fin r) : Finset (Fin r) :=
  Finset.univ.filter (fun j => sameOrbitBool D.perm i j = true)

private theorem mem_orbitSet {i j : Fin r} :
    j ∈ orbitSet D i ↔ sameOrbitBool D.perm i j = true := by
  simp [orbitSet]

private def rep (i : Fin r) : Fin r :=
  (orbitSet D i).min' ⟨i, (mem_orbitSet D).2 (orbit_self D i)⟩

private theorem rep_mem (i : Fin r) : sameOrbitBool D.perm i (rep D i) = true :=
  (mem_orbitSet D).1 (Finset.min'_mem _ _)

private theorem rep_eq {i j : Fin r} (h : sameOrbitBool D.perm i j = true) :
    rep D i = rep D j := by
  have hs : orbitSet D i = orbitSet D j := by
    ext k
    simp only [mem_orbitSet]
    exact ⟨orbit_trans D (orbit_symm D h), orbit_trans D h⟩
  unfold rep
  congr

private theorem full_abs {x : Fin n → ℤ} :
    InFullRelCorootLattice D x → InAbsCorootLattice D x := by
  rintro ⟨c, rfl⟩
  exact ⟨linComb (indicator D) c, comb_comp D.coroot (indicator D) c⟩

private theorem abs_full {x : Fin n → ℤ} (hx : IsGaloisFixed D x) :
    InAbsCorootLattice D x → InFullRelCorootLattice D x := by
  rintro ⟨c, rfl⟩
  have hc (g : Fin G.m) : c ∘ D.perm (G.inv g) = c :=
    comb_injective D ((act_comb D g c).symm.trans (hx g))
  have invariant {i j : Fin r} (h : sameOrbitBool D.perm i j = true) : c i = c j := by
    obtain ⟨g, rfl⟩ := (orbit_iff D i j).1 h
    simpa [Function.comp_def, perm_left] using congrFun (hc g) (D.perm g i)
  let a := fun i => if rep D i = i then c i else 0
  refine ⟨a, ?_⟩
  change linComb D.coroot c = linComb (fun i => linComb D.coroot (indicator D i)) a
  rw [comb_comp]
  congr 1
  funext j
  change c j = finSumInt (fun i => a i * indicator D i j)
  rw [finSum_eq, Finset.sum_eq_single (rep D j)]
  · have h := rep_mem D j
    have hr := (rep_eq D h).symm
    simp [a, indicator, hr, orbit_symm D h, invariant h]
  · intro i _ hi
    by_cases h : sameOrbitBool D.perm i j = true
    · simp [a, rep_eq D h, Ne.symm hi]
    · simp [indicator, h]
  · simp

private def redFactor (i : Fin r) : ℤ :=
  if isTypeII D i then 2 else 1

private theorem red_eq (i : Fin r) :
    redRelCoroot D i = vecScale (redFactor D i) (fullRelCoroot D i) := by
  cases h : isTypeII D i <;> simp [redRelCoroot, redFactor, h, scale_eq]

private theorem red_comb (c : Fin r → ℤ) :
    linComb (redRelCoroot D) c = linComb (fullRelCoroot D) (fun i => c i * redFactor D i) := by
  rw [show redRelCoroot D = _ from funext (red_eq D), combine_scale]

private theorem double_red {x : Fin n → ℤ} :
    InFullRelCorootLattice D x → InRedRelCorootLattice D (vecScale 2 x) := by
  rintro ⟨c, rfl⟩
  let a := fun i => if isTypeII D i then c i else 2 * c i
  refine ⟨a, ?_⟩
  rw [red_comb]
  change vecScale 2 (comb (fullRelCoroot D) c) =
    comb (fullRelCoroot D) (fun i => a i * redFactor D i)
  rw [scale_eq, ← map_zsmul]
  congr 1
  funext i
  change 2 * c i = a i * redFactor D i
  cases h : isTypeII D i <;> simp [a, redFactor, h, mul_comm]

private theorem scaled_fixed {x : Fin n → ℤ} (hx : IsGaloisFixed D x) (a : ℤ) :
    IsGaloisFixed D (vecScale a x) := by
  intro g
  rw [scale_eq]
  change action D g (a • x) = a • x
  rw [map_zsmul]
  exact congrArg (a • ·) (hx g)

private theorem lattice_parts (x : Fin n → ℤ) (hx : IsGaloisFixed D x) :
    (InAbsCorootLattice D x ↔ InFullRelCorootLattice D x) ∧
    (InAbsCorootLattice D x → InRedRelCorootLattice D (vecScale 2 x)) ∧
    ((∃ d : ℕ, 0 < d ∧ InAbsCorootLattice D (vecScale (Int.ofNat d) x)) ↔
      (∃ d : ℕ, 0 < d ∧ InRedRelCorootLattice D (vecScale (Int.ofNat d) x))) := by
  refine ⟨⟨abs_full D hx, full_abs D⟩, fun h => double_red D (abs_full D hx h), ?_, ?_⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨2 * d, by omega, ?_⟩
    have hs : vecScale (Int.ofNat (2 * d)) x = vecScale 2 (vecScale (Int.ofNat d) x) := by
      funext i
      simp [vecScale, mul_assoc]
    rw [hs]
    exact double_red D (abs_full D (scaled_fixed D hx _) h)
  · rintro ⟨d, hd, c, hc⟩
    exact ⟨d, hd, full_abs D ⟨_, hc.trans (red_comb D c)⟩⟩

private def dotHom (x : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun := dot x
  map_zero' := by simp [dot, finSum_eq]
  map_add' u v := by
    simp [dot, finSum_eq, mul_add, Finset.sum_add_distrib]

private theorem dot_comb {k : ℕ} (x : Fin n → ℤ) (v : Fin k → Fin n → ℤ) (c : Fin k → ℤ) :
    dot x (linComb v c) = ∑ i, c i * dot x (v i) := by
  change dotHom x (linComb v c) = _
  simp only [comb_sum, map_sum, map_zsmul, Int.zsmul_eq_mul]
  rfl

private theorem dot_scale (x y : Fin n → ℤ) (a : ℤ) :
    dot x (vecScale a y) = a * dot x y := by
  rw [scale_eq]
  exact (dotHom x).map_zsmul a y

private theorem dot_add_left (x y z : Fin n → ℤ) :
    dot (vecAdd x y) z = dot x z + dot y z := by
  simp [dot, vecAdd, finSum_eq, add_mul, Finset.sum_add_distrib]

private def unit {k : ℕ} (i j : Fin k) : ℤ := if j = i then 1 else 0

private theorem comb_unit {k l : ℕ} (v : Fin k → Fin l → ℤ) (i : Fin k) :
    linComb v (unit i) = v i := by
  rw [comb_sum, Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj
    simp [unit, hj]
  · simp

private theorem pair_indicator {i j : Fin r} (hij : sameOrbitBool D.perm i j = true)
    (hne : j ≠ i) (hpair : ∀ k, sameOrbitBool D.perm i k = true → k = i ∨ k = j) :
    indicator D i = unit i + unit j := by
  funext k
  rcases eq_or_ne k i with rfl | hi
  · simp [indicator, unit, orbit_self, Ne.symm hne]
  rcases eq_or_ne k j with rfl | hj
  · simp [indicator, unit, hij, hne]
  have hk : sameOrbitBool D.perm i k ≠ true := fun h => (hpair k h).elim hi hj
  simp [indicator, unit, hi, hj, hk]

private theorem pairing (i : Fin r) :
    (isTypeII D i = false ∧ dot (D.root i) (fullRelCoroot D i) = 2) ∨
    (isTypeII D i = true ∧ dot (D.root i) (redRelCoroot D i) = 2 ∧
      ∃ j : Fin r, sameOrbitBool D.perm i j = true ∧ j ≠ i ∧
        dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2) := by
  have ht : isTypeII D i = true ↔ ∃ j : Fin r,
      sameOrbitBool D.perm i j = true ∧ j ≠ i ∧ dot (D.root i) (D.coroot j) = -1 := by
    simp [isTypeII, finAny_iff, and_assoc]
  rcases D.orbit_dichotomy i with h | ⟨j, hij, hne, hpair, hij', hji'⟩
  · left
    constructor
    · apply Bool.eq_false_iff.mpr
      rintro ht'
      obtain ⟨j, hj, hne, hj'⟩ := ht.mp ht'
      have := h j hj hne
      omega
    · change dot (D.root i) (linComb D.coroot (indicator D i)) = 2
      rw [dot_comb, Finset.sum_eq_single i]
      · simp [indicator, orbit_self, D.pairing_diag]
      · intro j _ hne
        by_cases hj : sameOrbitBool D.perm i j = true
        · rw [h j hj hne, mul_zero]
        · simp [indicator, hj]
      · simp
  · right
    have ht' := ht.mpr ⟨j, hij, hne, hij'⟩
    have hf : fullRelCoroot D i = D.coroot i + D.coroot j := by
      change comb D.coroot (indicator D i) = _
      rw [pair_indicator D hij hne hpair, map_add]
      exact congrArg₂ (· + ·) (comb_unit D.coroot i) (comb_unit D.coroot j)
    have hi : dot (D.root i) (fullRelCoroot D i) = 1 := by
      rw [hf]
      change dotHom (D.root i) (D.coroot i + D.coroot j) = 1
      rw [map_add]
      change dot (D.root i) (D.coroot i) + dot (D.root i) (D.coroot j) = 1
      rw [D.pairing_diag, hij']
      decide
    have hj : dot (D.root j) (fullRelCoroot D i) = 1 := by
      rw [hf]
      change dotHom (D.root j) (D.coroot i + D.coroot j) = 1
      rw [map_add]
      change dot (D.root j) (D.coroot i) + dot (D.root j) (D.coroot j) = 1
      rw [hji', D.pairing_diag]
      decide
    refine ⟨ht', ?_, j, hij, hne, ?_⟩
    · simp [redRelCoroot, ht', dot_scale, hi]
    · rw [dot_add_left, hi, hj]
      decide

private theorem central
    (h : ∀ c : Fin r → ℤ,
      (∀ i : Fin r, finSumInt (fun j => dot (D.root i) (D.coroot j) * c j) = 0) →
      ∀ j : Fin r, c j = 0)
    (x : Fin n → ℤ) (hx : ∀ i : Fin r, dot (D.root i) x = 0)
    (ha : InAbsCorootLattice D x) : x = zeroVec n := by
  obtain ⟨c, rfl⟩ := ha
  have hc : c = 0 := funext (h c (fun i => by
    simpa [dot_comb, finSum_eq, mul_comm] using hx i))
  change comb D.coroot c = 0
  rw [hc, map_zero]

private theorem lift_fixed (x : Fin n → ℤ)
    (hx : ∀ g : Fin G.m, InAbsCorootLattice D (vecSub (D.act g x) x)) :
    ∃ x' : Fin n → ℤ, IsGaloisFixed D x' ∧ InAbsCorootLattice D (vecSub x x') := by
  classical
  choose b hb using hx
  have hb' (g : Fin G.m) : D.act g x = comb D.coroot (b g) + x :=
    sub_eq_iff_eq_add.mp (hb g)
  have hc (g h : Fin G.m) : b (G.mul g h) = b g + b h ∘ D.perm (G.inv g) := by
    apply comb_injective D
    change comb D.coroot (b (G.mul g h)) = comb D.coroot (b g + b h ∘ D.perm (G.inv g))
    apply add_right_cancel (b := x)
    rw [← hb', D.act_mul, hb' h]
    change action D g (comb D.coroot (b h) + x) = _
    rw [map_add, map_add]
    change D.act g (linComb D.coroot (b h)) + D.act g x = _
    rw [act_comb, hb' g]
    change comb D.coroot (b h ∘ D.perm (G.inv g)) + (comb D.coroot (b g) + x) =
      comb D.coroot (b g) + comb D.coroot (b h ∘ D.perm (G.inv g)) + x
    abel
  let values (i : Fin r) : Finset ℤ := Finset.univ.image (fun g : Fin G.m => b g i)
  have mval (g : Fin G.m) (i : Fin r) : b g i ∈ values i :=
    Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
  let a (i : Fin r) := (values i).max' ⟨b G.one i, mval G.one i⟩
  have amax (i : Fin r) : ∃ h, b h i = a i := by
    obtain ⟨h, _, hh⟩ := Finset.mem_image.mp (Finset.max'_mem (values i) _)
    exact ⟨h, hh⟩
  have below (g : Fin G.m) (i : Fin r) : b g i ≤ a i :=
    Finset.le_max' (values i) _ (mval g i)
  have mul_surj (g : Fin G.m) : Function.Surjective (G.mul g) :=
    Finite.injective_iff_surjective.mp (Function.LeftInverse.injective
      (show Function.LeftInverse (G.mul (G.inv g)) (G.mul g) from
        fun h => by rw [← G.mul_assoc, G.inv_mul, G.one_mul]))
  have ha (g : Fin G.m) : a = b g + a ∘ D.perm (G.inv g) := by
    funext i
    change a i = b g i + a (D.perm (G.inv g) i)
    have hc' (h : Fin G.m) :
        b (G.mul g h) i = b g i + b h (D.perm (G.inv g) i) := congrFun (hc g h) i
    obtain ⟨h, hh⟩ := amax i
    obtain ⟨k, rfl⟩ := mul_surj g h
    obtain ⟨l, hl⟩ := amax (D.perm (G.inv g) i)
    have hk := below k (D.perm (G.inv g) i)
    have hm := below (G.mul g l) i
    linarith [hc' k, hc' l]
  refine ⟨x + comb D.coroot a, ?_, ⟨-a, ?_⟩⟩
  · intro g
    change action D g (x + comb D.coroot a) = x + comb D.coroot a
    rw [map_add]
    change D.act g x + D.act g (linComb D.coroot a) = x + comb D.coroot a
    rw [hb', act_comb]
    have h : comb D.coroot a =
        comb D.coroot (b g) + comb D.coroot (a ∘ D.perm (G.inv g)) :=
      (congrArg (comb D.coroot) (ha g)).trans (map_add _ _ _)
    change comb D.coroot (b g) + x + comb D.coroot (a ∘ D.perm (G.inv g)) =
      x + comb D.coroot a
    rw [h]
    abel
  · change x - (x + comb D.coroot a) = comb D.coroot (-a)
    rw [map_neg]
    abel

private def su3Datum : QuasiSplitRootDatum z2Group 3 2 where
  root := su3Simple
  coroot := su3Simple
  act := su3Act
  perm := su3Perm
  pairing_diag := by decide
  coroot_indep := by
    intro c h i
    have h0 := congrFun h (0 : Fin 3)
    have h2 := congrFun h (2 : Fin 3)
    change 0 + c 0 * 1 + c 1 * 0 = 0 at h0
    change 0 + c 0 * 0 + c 1 * (-1) = 0 at h2
    fin_cases i <;> change c _ = 0 <;> first | exact (by linarith only [h0] : c 0 = 0) |
      exact (by linarith only [h2] : c 1 = 0)
  act_add := by
    intro g u v
    change Fin 2 at g
    fin_cases g
    · rfl
    · funext t
      fin_cases t <;> exact neg_add _ _
  act_one := by intro v; rfl
  act_mul := by
    intro g h v
    change Fin 2 at g h
    fin_cases g <;> fin_cases h <;> try rfl
    funext t
    fin_cases t <;> exact (neg_neg _).symm
  perm_one := by decide
  perm_mul := by decide
  act_coroot := by decide
  orbit_dichotomy := by decide

private theorem su3_full (i : Fin 2) : fullRelCoroot su3Datum i = su3Eta := by
  fin_cases i <;> decide

private theorem su3_red (i : Fin 2) :
    redRelCoroot su3Datum i = vecScale 2 su3Eta := by
  fin_cases i <;> decide

private theorem su3_not_red : ¬ InRedRelCorootLattice su3Datum su3Eta := by
  rintro ⟨c, hc⟩
  have he : redRelCoroot su3Datum = fun _ => vecScale 2 su3Eta := funext su3_red
  rw [he] at hc
  have h := congrFun hc (0 : Fin 3)
  change 1 = 0 + c 0 * (2 * 1) + c 1 * (2 * 1) at h
  omega

end OMA.Mo271970Proof

open OMA.Mo271970Proof OMA.S_mo_271970

theorem OMA.solution : type_of% @OMA.S_mo_271970.main := by
  refine ⟨?_, ?_, fun _ _ _ D => central D, ?_⟩
  · intro G n r D
    exact ⟨fun i => ⟨full_fixed D i, ⟨indicator D i, rfl⟩, pairing D i⟩, lattice_parts D⟩
  · intro G n r D
    refine ⟨lift_fixed D, ?_⟩
    intro x y hx hy
    have hxy : IsGaloisFixed D (vecSub x y) := by
      intro g
      change action D g (x - y) = x - y
      rw [map_sub]
      exact congrArg₂ (· - ·) (hx g) (hy g)
    exact ⟨abs_full D hxy, full_abs D⟩
  · have hf : InFullRelCorootLattice su3Datum su3Eta :=
      ⟨unit 0, (su3_full 0).symm.trans (comb_unit _ _).symm⟩
    refine ⟨su3Datum, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      ?_, full_abs su3Datum hf, hf, su3_not_red, ?_⟩
    · rw [← su3_full 0]
      exact full_fixed su3Datum 0
    · exact ⟨unit 0, (su3_red 0).symm.trans (comb_unit _ _).symm⟩
