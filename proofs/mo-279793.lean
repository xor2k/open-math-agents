import OMAStatements.S_mo_279793

open scoped commutatorElement

namespace M279793

open OMA.S_mo_279793 (M)

private abbrev F := FreeGroup (Fin 2)

private abbrev relations (n : ℕ) : Subgroup F :=
  derivedSeries F 2 ⊔ Subgroup.normalClosure {w ^ n | w : F}

private abbrev projection (n : ℕ) : F →* M n := QuotientGroup.mk' (relations n)

private abbrev generator (n : ℕ) (i : Fin 2) : M n := projection n (FreeGroup.of i)

private lemma exponent (n : ℕ) (x : M n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (relations n) x
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).2
  exact (show Subgroup.normalClosure {u ^ n | u : F} ≤ relations n from le_sup_right)
    (Subgroup.subset_normalClosure ⟨w, rfl⟩)

private lemma derived_two (n : ℕ) : derivedSeries (M n) 2 = ⊥ := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (relations n))]
  exact le_antisymm (by
    rw [Subgroup.map_le_iff_le_comap]
    change derivedSeries F 2 ≤ (projection n).ker
    rw [QuotientGroup.ker_mk']
    exact le_sup_left) bot_le

private def descend {H : Type*} [Group H] (n : ℕ) (a : Fin 2 → H)
    (hH : derivedSeries H 2 = ⊥) (hn : ∀ h : H, h ^ n = 1) : M n →* H :=
  QuotientGroup.lift (relations n) (FreeGroup.lift a) <| sup_le (by
    change derivedSeries F 2 ≤ (⊥ : Subgroup H).comap (FreeGroup.lift a)
    rw [← Subgroup.map_le_iff_le_comap, ← hH]
    exact map_derivedSeries_le_derivedSeries (FreeGroup.lift a) 2) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    change FreeGroup.lift a (w ^ n) = 1
    rw [map_pow, hn])

private structure Heis (n : ℕ) where
  a : ZMod n
  b : ZMod n
  c : ZMod n

private lemma Heis.ext {n : ℕ} {x y : Heis n}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all

-- This is an alternating-cocycle variant of the Heisenberg model in mo-461987.
-- Vanishing of the cocycle on the diagonal makes powers coordinatewise.
private instance (n : ℕ) : Group (Heis n) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a * y.b - x.b * y.a)⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c⟩
  mul_assoc x y z := by
    apply Heis.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change x.c + y.c + (x.a * y.b - x.b * y.a) + z.c +
          ((x.a + y.a) * z.b - (x.b + y.b) * z.a) =
        x.c + (y.c + z.c + (y.a * z.b - y.b * z.a)) +
          (x.a * (y.b + z.b) - x.b * (y.a + z.a))
      ring
  one_mul x := by
    apply Heis.ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + x.c + (0 * x.b - 0 * x.a) = x.c
      simp
  mul_one x := by
    apply Heis.ext
    · exact add_zero _
    · exact add_zero _
    · change x.c + 0 + (x.a * 0 - x.b * 0) = x.c
      simp
  inv_mul_cancel x := by
    apply Heis.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -x.c + x.c + ((-x.a) * x.b - (-x.b) * x.a) = 0
      ring

namespace Heis

variable {n : ℕ}

@[simp] private lemma mul_a (x y : Heis n) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma mul_b (x y : Heis n) : (x * y).b = x.b + y.b := rfl
@[simp] private lemma mul_c (x y : Heis n) :
    (x * y).c = x.c + y.c + (x.a * y.b - x.b * y.a) := rfl
@[simp] private lemma inv_a (x : Heis n) : x⁻¹.a = -x.a := rfl
@[simp] private lemma inv_b (x : Heis n) : x⁻¹.b = -x.b := rfl
@[simp] private lemma inv_c (x : Heis n) : x⁻¹.c = -x.c := rfl
@[simp] private lemma one_a : (1 : Heis n).a = 0 := rfl
@[simp] private lemma one_b : (1 : Heis n).b = 0 := rfl
@[simp] private lemma one_c : (1 : Heis n).c = 0 := rfl

private lemma pow_coords (x : Heis n) (k : ℕ) :
    x ^ k = ⟨(k : ZMod n) * x.a, k * x.b, k * x.c⟩ := by
  induction k with
  | zero => apply Heis.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Heis.ext <;> simp <;> ring

private lemma exponent (x : Heis n) : x ^ n = 1 := by
  rw [pow_coords]
  apply Heis.ext <;> simp

private lemma commutator_le_center : commutator (Heis n) ≤ Subgroup.center (Heis n) := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  have ha : (⁅x, y⁆ : Heis n).a = 0 := by
    simp only [commutatorElement_def, mul_a, inv_a]
    abel
  have hb : (⁅x, y⁆ : Heis n).b = 0 := by
    simp only [commutatorElement_def, mul_b, inv_b]
    abel
  rw [Subgroup.mem_center_iff]
  intro z
  apply Heis.ext <;> simp [ha, hb, add_comm]

private lemma derived_two : derivedSeries (Heis n) 2 = ⊥ := by
  rw [derivedSeries_succ, derivedSeries_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact commutator_le_center.trans (Subgroup.center_le_centralizer _)

private def gen (i : Fin 2) : Heis n :=
  if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

private lemma comm_gen_c : (⁅gen (n := n) 0, gen 1⁆ : Heis n).c = 2 := by
  norm_num [commutatorElement_def, gen]

end Heis

private def detector (n : ℕ) : M n →* Heis n :=
  descend n Heis.gen Heis.derived_two Heis.exponent

private lemma detector_generator (n : ℕ) (i : Fin 2) :
    detector n (generator n i) = Heis.gen i := by
  simp [detector, descend]

private lemma detector_commutator_ne_one {n : ℕ} (hn : 2 < n) :
    detector n ⁅generator n 0, generator n 1⁆ ≠ 1 := by
  intro h
  have hc := congrArg Heis.c h
  rw [map_commutatorElement, detector_generator, detector_generator,
    Heis.comm_gen_c, Heis.one_c, ← Nat.cast_two, ZMod.natCast_eq_zero_iff] at hc
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hc)

private lemma generator_ne_one {n : ℕ} (hn : 1 < n) : generator n 0 ≠ 1 := by
  intro h
  have ha : (detector n (generator n 0)).a = (detector n (1 : M n)).a :=
    congrArg (fun x => (detector n x).a) h
  rw [detector_generator, map_one, Heis.one_a] at ha
  change (1 : ZMod n) = 0 at ha
  have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).1 (by simpa only [Nat.cast_one] using ha)
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd)

private lemma derived_comm (n : ℕ) : IsMulCommutative (commutator (M n)) := by
  apply (commutator_eq_bot_iff _).1
  apply Subgroup.map_injective (commutator (M n)).subtype_injective
  rw [Subgroup.map_subtype_commutator, Subgroup.map_bot]
  simpa only [derivedSeries_succ, derivedSeries_zero, ← commutator_def] using derived_two n

open scoped IsMulCommutative in
private lemma derived_finite (n : ℕ) (hn : 0 < n) : Finite (commutator (M n)) := by
  have : Group.FG (M n) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (relations n))
  have ht : IsMulTorsion (M n) := fun x =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, exponent n x⟩
  have hab : Function.Surjective (Abelianization.of (G := M n)) :=
    QuotientGroup.mk'_surjective (commutator (M n))
  have : Group.FG (Abelianization (M n)) := Group.fg_of_surjective hab
  have : Finite (Abelianization (M n)) :=
    CommGroup.finite_of_fg_isMulTorsion _ (ht.of_surjective hab)
  have : Finite (M n ⧸ commutator (M n)) := ‹Finite (Abelianization (M n))›
  have : (commutator (M n)).FiniteIndex :=
    (commutator (M n)).finiteIndex_of_finite_quotient
  have : IsMulCommutative (commutator (M n)) := derived_comm n
  exact CommGroup.finite_of_fg_isMulTorsion _ (ht.subgroup _)

private lemma end_mul_apply {A : Type*} [Group A] (f g : Monoid.End A) (a : A) :
    (f * g) a = f (g a) := rfl

-- Subtracting a periodic iterate puts the element into the kernel of a power.
private lemma eventually_killed_div {A : Type*} [Group A] [Finite A]
    (f : Monoid.End A) (a : A) :
    ∃ i j : ℕ, 0 < j ∧ (f ^ i) (a / (f ^ j) a) = 1 := by
  obtain ⟨i, j, hne, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (f ^ k) a)
  have aux {i j : ℕ} (hij : i < j) (he : (f ^ i) a = (f ^ j) a) :
      ∃ i j : ℕ, 0 < j ∧ (f ^ i) (a / (f ^ j) a) = 1 := by
    refine ⟨i, j - i, Nat.sub_pos_of_lt hij, ?_⟩
    rw [map_div, ← end_mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, he, div_self']
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact aux hij h
  · exact aux hji h.symm

private lemma last_nonidentity_iterate {A : Type*} [Group A]
    (f : Monoid.End A) (i : ℕ) (a : A) (ha : a ≠ 1) (hi : (f ^ i) a = 1) :
    ∃ j : ℕ, (f ^ j) a ≠ 1 ∧ f ((f ^ j) a) = 1 := by
  induction i generalizing a with
  | zero => exact (ha hi).elim
  | succ i ih =>
    by_cases h : f a = 1
    · exact ⟨0, ha, h⟩
    · rw [pow_succ, end_mul_apply] at hi
      obtain ⟨j, hj, hj'⟩ := ih (f a) h hi
      exact ⟨j + 1, by simpa only [pow_succ, end_mul_apply] using hj,
        by simpa only [pow_succ, end_mul_apply] using hj'⟩

-- Passing to the two eventual kernels preserves the image under q.
-- Taking the last nonidentity iterate in each direction gives a common kernel element.
private lemma common_kernel_nontrivial {A B : Type*} [Group A] [Group B] [Finite A]
    (f g : Monoid.End A) (hfg : Commute f g) (q : A →* B) (a : A) (ha : q a ≠ 1)
    (hf : ∀ x, q (f x) = 1) (hg : ∀ x, q (g x) = 1) :
    ∃ z : A, z ≠ 1 ∧ f z = 1 ∧ g z = 1 := by
  obtain ⟨i, j, hj, hi⟩ := eventually_killed_div f a
  let b := a / (f ^ j) a
  have hqb : q b = q a := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp [b, pow_succ', end_mul_apply, hf]
  obtain ⟨k, l, hl, hk⟩ := eventually_killed_div g b
  let c := b / (g ^ l) b
  have hqc : q c = q b := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    simp [c, pow_succ', end_mul_apply, hg]
  have hc : c ≠ 1 := by
    intro he
    apply ha
    rw [← hqb, ← hqc, he, map_one]
  have hcf : (f ^ i) c = 1 := by
    dsimp only [c]
    rw [map_div, ← end_mul_apply, (hfg.pow_pow i l).eq, end_mul_apply, hi, map_one, div_one]
  obtain ⟨r, hr, hfr⟩ := last_nonidentity_iterate f i c hc hcf
  have hgr : (g ^ k) ((f ^ r) c) = 1 := by
    rw [← end_mul_apply, (hfg.symm.pow_pow k r).eq, end_mul_apply, hk, map_one]
  obtain ⟨s, hs, hgs⟩ := last_nonidentity_iterate g k ((f ^ r) c) hr hgr
  refine ⟨(g ^ s) ((f ^ r) c), hs, ?_, hgs⟩
  rw [← end_mul_apply, (hfg.pow_right s).eq, end_mul_apply, hfr, map_one]

private lemma commutator_mem {G : Type*} [Group G] (a b : G) : ⁅a, b⁆ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

section Conjugation

open scoped IsMulCommutative

variable {G : Type*} [Group G] [IsMulCommutative (commutator G)]

private def difference (a : G) : Monoid.End (commutator G) where
  toFun x := MulAut.conjNormal a x / x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_div_mul_comm]

private lemma difference_commute (a b : G) : Commute (difference a) (difference b) := by
  let A : MulAut (commutator G) := MulAut.conjNormal a
  let B : MulAut (commutator G) := MulAut.conjNormal b
  have hAB : Commute A B := by
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅MulAut.conjNormal (H := commutator G) a,
      MulAut.conjNormal (H := commutator G) b⁆ = 1
    rw [← map_commutatorElement (MulAut.conjNormal (H := commutator G))]
    let c : commutator G := ⟨⁅a, b⁆, commutator_mem a b⟩
    change MulAut.conjNormal (H := commutator G) (c : G) = 1
    rw [MulAut.conjNormal_val]
    apply MulEquiv.ext
    intro x
    change c * x * c⁻¹ = x
    rw [mul_comm c x, mul_assoc, mul_inv_cancel, mul_one]
  show difference a * difference b = difference b * difference a
  apply Monoid.End.ext
  intro x
  change A (B x / x) / (B x / x) = B (A x / x) / (A x / x)
  simp only [map_div]
  have h := DFunLike.congr_fun hAB.eq x
  change A (B x) = B (A x) at h
  rw [h, div_div_div_comm]

private lemma commute_of_difference_eq_one (a : G) (z : commutator G)
    (h : difference a z = 1) : Commute a (z : G) := by
  apply commutatorElement_eq_one_iff_commute.mp
  have hz := congrArg Subtype.val h
  change (a * (z : G) * a⁻¹) / (z : G) = 1 at hz
  simpa only [div_eq_mul_inv, commutatorElement_def] using hz

end Conjugation

private lemma mem_center_of_generators {n : ℕ} {z : M n}
    (h : ∀ i, Commute (generator n i) z) : z ∈ Subgroup.center (M n) := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (relations n) y
  change Commute (projection n w) z
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one]
    exact Commute.one_left _
  | of i => exact h i
  | inv_of i ih =>
    rw [map_inv]
    exact ih.inv_left
  | mul u v hu hv =>
    rw [map_mul]
    exact hu.mul_left hv

open scoped IsMulCommutative in
private lemma center_ne_bot_of_two_lt {n : ℕ} (hn : 2 < n) :
    Subgroup.center (M n) ≠ ⊥ := by
  let D := commutator (M n)
  have : IsMulCommutative D := derived_comm n
  have : Finite D := derived_finite n (by omega)
  let q := (detector n).comp D.subtype
  have hmap : D.map (detector n) ≤ commutator (Heis n) := by
    dsimp only [D]
    rw [map_commutator_eq, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have hkill (a : M n) (x : D) : q (difference a x) = 1 := by
    have hc : detector n (x : M n) ∈ Subgroup.center (Heis n) :=
      Heis.commutator_le_center (hmap (Subgroup.mem_map_of_mem (detector n) x.property))
    change detector n ((a * (x : M n) * a⁻¹) / (x : M n)) = 1
    rw [map_div, map_mul, map_mul, map_inv, Subgroup.mem_center_iff.mp hc (detector n a)]
    simp [mul_assoc]
  let a := generator n 0
  let b := generator n 1
  let c : D := ⟨⁅a, b⁆, commutator_mem a b⟩
  have hc : q c ≠ 1 := detector_commutator_ne_one hn
  obtain ⟨z, hzne, hza, hzb⟩ :=
    common_kernel_nontrivial (difference a) (difference b) (difference_commute a b)
      q c hc (hkill a) (hkill b)
  have hz : (z : M n) ∈ Subgroup.center (M n) := by
    apply mem_center_of_generators
    intro i
    fin_cases i
    · exact commute_of_difference_eq_one a z hza
    · exact commute_of_difference_eq_one b z hzb
  intro he
  rw [he, Subgroup.mem_bot] at hz
  exact hzne (Subtype.ext hz)

private lemma center_ne_bot_at_two : Subgroup.center (M 2) ≠ ⊥ := by
  have hinv (x : M 2) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponent 2 x)
  have hcomm (x y : M 2) : x * y = y * x := calc
    x * y = (x * y)⁻¹ := (hinv _).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]
  have hz : generator 2 0 ∈ Subgroup.center (M 2) :=
    Subgroup.mem_center_iff.2 (fun x => hcomm x _)
  intro he
  rw [he, Subgroup.mem_bot] at hz
  exact generator_ne_one (by decide : 1 < 2) hz

end M279793

open M279793 in
theorem OMA.solution : type_of% @OMA.S_mo_279793.main := by
  intro n hn
  constructor
  · intro hc
    by_contra hn1
    by_cases hn2 : n = 2
    · subst n
      exact center_ne_bot_at_two hc
    · exact center_ne_bot_of_two_lt (by omega) hc
  · rintro rfl
    apply le_antisymm ?_ bot_le
    intro x _
    exact Subgroup.mem_bot.mpr (by simpa using exponent 1 x)
