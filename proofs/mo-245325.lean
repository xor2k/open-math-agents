import OMAStatements.S_mo_245325
import Mathlib

namespace OMA.P_mo_245325

open OMA.S_mo_245325 Subgroup MulAction Finset

noncomputable section

variable {G H : Type*} [Group G] [Group H]

private abbrev Exponents (k : ℕ) := {a : Fin k // a.val.Coprime k}

private def generated {k : ℕ} (x : G) (hx : orderOf x = k) : CyclicSub G k :=
  ⟨zpowers x, x, hx, rfl⟩

private theorem order_conj (g x : G) : orderOf (g * x * g⁻¹) = orderOf x := by
  simpa only [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq x

private theorem smul_generated {k : ℕ} (g x : G) (hx : orderOf x = k) :
    g • generated x hx =
      generated (g * x * g⁻¹) ((order_conj g x).trans hx) := by
  apply Subtype.ext
  exact MonoidHom.map_zpowers _ _

private theorem power_exponent [Finite G] {k : ℕ} {x y : G}
    (hx : orderOf x = k) (hy : orderOf y = k) (hm : y ∈ zpowers x) :
    ∃ a : Exponents k, x ^ a.val.val = y := by
  classical
  have hm' := mem_zpowers_iff_mem_range_orderOf.mp hm
  rw [hx] at hm'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm'
  have ha := Finset.mem_range.mp ha
  refine ⟨⟨⟨a, ha⟩, ?_⟩, rfl⟩
  have hk : 0 < k := Nat.zero_lt_of_lt ha
  rw [orderOf_pow, hx] at hy
  have hd : 0 < k.gcd a := Nat.gcd_pos_of_pos_left _ hk
  by_contra hn
  have hne : k.gcd a ≠ 1 := by
    simpa [Nat.Coprime, Nat.gcd_comm] using hn
  exact (Nat.ne_of_lt (Nat.div_lt_self hk (by omega))) hy

private theorem power_injective {k : ℕ} {x : G} (hx : orderOf x = k) :
    Function.Injective (fun a : Fin k => x ^ a.val) := by
  intro a b h
  exact Fin.ext (pow_injOn_Iio_orderOf (hx ▸ a.isLt) (hx ▸ b.isLt) h)

private theorem zpowers_coprime [Finite G] {k : ℕ} {x : G} (hx : orderOf x = k)
    (a : Exponents k) : zpowers (x ^ a.val.val) = zpowers x := by
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers x) _))
  rw [Nat.card_zpowers, Nat.card_zpowers]
  exact le_of_eq (Nat.Coprime.orderOf_pow (hx ▸ a.property.symm)).symm

private theorem generators_card [Finite G] {k : ℕ} (K : CyclicSub G k) :
    Nat.card {x : G // orderOf x = k ∧ zpowers x = K.val} = k.totient := by
  classical
  obtain ⟨x, hx, hK⟩ := K.property
  let f : Exponents k → {y : G // orderOf y = k ∧ zpowers y = K.val} :=
    fun a => by
      have ha : orderOf (x ^ a.val.val) = k :=
        (Nat.Coprime.orderOf_pow (hx ▸ a.property.symm)).trans hx
      refine ⟨x ^ a.val.val, ha, ?_⟩
      exact (zpowers_coprime hx a).trans hK
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (power_injective hx (congrArg Subtype.val h))
    · intro ⟨y, hy, hY⟩
      obtain ⟨a, ha⟩ := power_exponent hx hy (by rw [hK, ← hY]; exact mem_zpowers y)
      exact ⟨a, Subtype.ext ha⟩
  let e : Exponents k ≃ {a : ℕ // a < k ∧ k.Coprime a} :=
    { toFun := fun a => ⟨a.val.val, a.val.isLt, a.property.symm⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr e,
    Nat.totient_eq_card_lt_and_coprime]
  rfl

private theorem fixed_sum [Finite G] (k : ℕ) (g : G) :
    (∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) =
      Nat.card (fixedBy (CyclicSub G k) g) * k.totient := by
  classical
  let X (a : Exponents k) := {x : G // orderOf x = k ∧ g * x * g⁻¹ = x ^ a.val.val}
  let Y (K : fixedBy (CyclicSub G k) g) := {x : G // orderOf x = k ∧ zpowers x = K.val.val}
  let f : (Σ a, X a) → (Σ K, Y K) := fun ⟨a, x, hx, hconj⟩ => by
    have hfixed : g • generated x hx = generated x hx := by
      rw [smul_generated]
      apply Subtype.ext
      change zpowers (g * x * g⁻¹) = zpowers x
      rw [hconj]
      exact zpowers_coprime hx a
    exact ⟨⟨generated x hx, mem_fixedBy.mpr hfixed⟩, ⟨x, hx, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, x, hx, hax⟩ ⟨b, y, hy, hby⟩ h
      have he : x = y := congrArg (fun z : Σ K, Y K => z.2.val) h
      subst y
      have hab : a = b := Subtype.ext (power_injective hx (hax.symm.trans hby))
      subst b
      rfl
    · rintro ⟨⟨K, hK⟩, x, hx, hgen⟩
      have hg : generated x hx = K := Subtype.ext hgen
      subst K
      have h := mem_fixedBy.mp hK
      rw [smul_generated] at h
      have hz : zpowers (g * x * g⁻¹) = zpowers x := congrArg Subtype.val h
      have hmem : g * x * g⁻¹ ∈ zpowers x := hz ▸ mem_zpowers _
      obtain ⟨a, ha⟩ := power_exponent hx ((order_conj g x).trans hx) hmem
      exact ⟨⟨a, x, hx, ha.symm⟩, rfl⟩
  let : Fintype (fixedBy (CyclicSub G k) g) := Fintype.ofFinite _
  calc
    _ = ∑ a : Exponents k, Nat.card (X a) := by
      change _ = ∑ a : Exponents k, fixedGen k g a.val
      rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun a : Fin k => a.val.Coprime k) (fixedGen k g)).symm
    _ = Nat.card (Σ a, X a) := Nat.card_sigma.symm
    _ = Nat.card (Σ K, Y K) := Nat.card_congr (Equiv.ofBijective f hf)
    _ = _ := by
      rw [Nat.card_sigma, Nat.card_eq_fintype_card]
      simp [Y, generators_card]

private theorem burnside_count [Fintype G] {k : ℕ} (hk : 0 < k) :
    classCount G k =
      (∑ g : G, ∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) /
        (Fintype.card G * k.totient) := by
  classical
  let (g : G) : Fintype (fixedBy (CyclicSub G k) g) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G (CyclicSub G k)) := Fintype.ofFinite _
  simp_rw [fixed_sum, Nat.card_eq_fintype_card]
  rw [← Finset.sum_mul, sum_card_fixedBy_eq_card_orbits_mul_card_group, mul_assoc]
  have hpos : 0 < Fintype.card G * k.totient :=
    Nat.mul_pos Fintype.card_pos (Nat.totient_pos.mpr hk)
  rw [Nat.mul_div_cancel _ hpos]
  exact Nat.card_eq_fintype_card

private theorem fixed_prod [Fintype G] [Fintype H] (k : ℕ) (g : G × H) (a : Fin k) :
    fixedGen k g a =
      ∑ d : OrderPairs k,
        Nat.card {x : G // orderOf x = d.1.1.val ∧ g.1 * x * g.1⁻¹ = x ^ a.val} *
        Nat.card {y : H // orderOf y = d.1.2.val ∧ g.2 * y * g.2⁻¹ = y ^ a.val} := by
  classical
  let X (d : OrderPairs k) :=
    {x : G // orderOf x = d.1.1.val ∧ g.1 * x * g.1⁻¹ = x ^ a.val}
  let Y (d : OrderPairs k) :=
    {y : H // orderOf y = d.1.2.val ∧ g.2 * y * g.2⁻¹ = y ^ a.val}
  let f : (Σ d, X d × Y d) → {z : G × H // orderOf z = k ∧ g * z * g⁻¹ = z ^ a.val} :=
    fun ⟨d, x, y⟩ => ⟨(x.val, y.val), by
      rw [Prod.orderOf_mk, x.property.1, y.property.1]
      exact d.property, Prod.ext x.property.2 y.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨d, x, y⟩ ⟨e, u, v⟩ h
      have hxy : (x.val, y.val) = (u.val, v.val) := congrArg Subtype.val h
      have hxu := congrArg Prod.fst hxy
      have hyv := congrArg Prod.snd hxy
      have hde : d = e := by
        apply Subtype.ext
        exact Prod.ext (Fin.ext (x.property.1.symm.trans ((congrArg orderOf hxu).trans u.property.1)))
          (Fin.ext (y.property.1.symm.trans ((congrArg orderOf hyv).trans v.property.1)))
      subst e
      rw [show x = u from Subtype.ext hxu, show y = v from Subtype.ext hyv]
    · rintro ⟨⟨x, y⟩, horder, hfix⟩
      rw [Prod.orderOf_mk] at horder
      have hx : orderOf x ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_lt a.isLt)
        (horder ▸ Nat.dvd_lcm_left (orderOf x) (orderOf y))
      have hy : orderOf y ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_lt a.isLt)
        (horder ▸ Nat.dvd_lcm_right (orderOf x) (orderOf y))
      let d : OrderPairs k := ⟨(⟨orderOf x, Nat.lt_succ_of_le hx⟩,
        ⟨orderOf y, Nat.lt_succ_of_le hy⟩), horder⟩
      exact ⟨⟨d, ⟨x, rfl, congrArg Prod.fst hfix⟩, ⟨y, rfl, congrArg Prod.snd hfix⟩⟩, rfl⟩
  rw [fixedGen, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp only [Nat.card_prod, X, Y]

private theorem product_count [Fintype G] [Fintype H] {k : ℕ} (hk : 0 < k) :
    classCount (G × H) k = productAnswer G H k := by
  classical
  rw [burnside_count hk, productAnswer, Fintype.card_prod, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ha
  · simp_rw [fixed_prod]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.sum_prod_type, twistedOrder, twistedOrder, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
  · simp

/-- If all lifts of a given `k`-th root of unity are conjugate, then cyclic subgroups of
order `k` correspond up to conjugacy. -/
private theorem classCount_of_reduction [Finite G] [Finite H] {k : ℕ} (f : G →* H)
    (hf : Function.Surjective f)
    (hconj : ∀ x y : G, x ^ k = 1 → y ^ k = 1 → f x = f y →
      ∃ g : G, g * x * g⁻¹ = y) :
    classCount G k = classCount H k := by
  have htrivial (x : G) (hx : x ^ k = 1) (hm : f x = 1) : x = 1 := by
    obtain ⟨g, hg⟩ := hconj 1 x (one_pow _) hx (by simpa using hm.symm)
    simpa using hg.symm
  have horder (x : G) (hx : x ^ k = 1) : orderOf (f x) = orderOf x := by
    refine Nat.dvd_antisymm (orderOf_map_dvd f x) (orderOf_dvd_iff_pow_eq_one.mpr ?_)
    apply htrivial
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
    · rw [map_pow, pow_orderOf_eq_one]
  have hlift (y : H) (hy : orderOf y = k) : ∃ x : G, f x = y ∧ orderOf x = k := by
    obtain ⟨z, hz⟩ := hf y
    have hz' : f (z ^ k) = 1 := by rw [map_pow, hz, ← hy, pow_orderOf_eq_one]
    let N := orderOf (z ^ k)
    have hN : N.Coprime k := by
      let d := N.gcd k
      let t := (z ^ k) ^ (N / d)
      have hd : orderOf t = d :=
        orderOf_pow_orderOf_div (orderOf_pos (z ^ k)).ne' (Nat.gcd_dvd_left N k)
      have ht : t = 1 := htrivial _ (orderOf_dvd_iff_pow_eq_one.mp (hd ▸ Nat.gcd_dvd_right N k))
        (by simp [t, hz'])
      simpa [Nat.Coprime, ht] using hd.symm
    obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (hy.symm ▸ hN)
    let x := (z ^ N) ^ j
    have hx : x ^ k = 1 := by
      have hzk : (z ^ N) ^ k = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        exact pow_orderOf_eq_one (z ^ k)
      rw [show x = (z ^ N) ^ j from rfl, ← pow_mul, Nat.mul_comm, pow_mul, hzk, one_pow]
    have hxy : f x = y := by simpa [x, hz] using hj
    exact ⟨x, hxy, (horder x hx).symm.trans (hxy ▸ hy)⟩
  have hmap (x : G) (hx : orderOf x = k) : orderOf (f x) = k :=
    (horder x (hx ▸ pow_orderOf_eq_one x)).trans hx
  let F : CyclicSub G k → CyclicSub H k := fun K =>
    ⟨K.val.map f, by
      obtain ⟨x, hx, hK⟩ := K.property
      exact ⟨f x, hmap x hx, (MonoidHom.map_zpowers f x).symm.trans (congrArg (map f) hK)⟩⟩
  have hF_gen (x : G) (hx : orderOf x = k) :
      F (generated x hx) = generated (f x) (hmap x hx) :=
    Subtype.ext (MonoidHom.map_zpowers f x)
  have hF_smul (g : G) (K : CyclicSub G k) : F (g • K) = f g • F K := by
    obtain ⟨x, hx, hK⟩ := K.property
    have : generated x hx = K := Subtype.ext hK
    subst K
    rw [smul_generated, hF_gen, hF_gen, smul_generated]
    apply Subtype.ext
    change zpowers (f (g * x * g⁻¹)) = zpowers (f g * f x * (f g)⁻¹)
    simp
  have hrel (A B : CyclicSub G k) :
      orbitRel H (CyclicSub H k) (F A) (F B) ↔ orbitRel G (CyclicSub G k) A B := by
    simp only [orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨w, rfl⟩ := hf v
      rw [← hF_smul] at hv
      obtain ⟨x, hx, hA⟩ := A.property
      obtain ⟨y, hy, hB⟩ := (w • B).property
      have hA' : generated x hx = A := Subtype.ext hA
      have hB' : generated y hy = w • B := Subtype.ext hB
      rw [← hA', ← hB', hF_gen, hF_gen] at hv
      have he : zpowers (f y) = zpowers (f x) := congrArg Subtype.val hv
      obtain ⟨a, ha⟩ := power_exponent (hmap x hx) (hmap y hy) (he ▸ mem_zpowers (f y))
      have hxa : orderOf (x ^ a.val.val) = k :=
        (Nat.Coprime.orderOf_pow (hx ▸ a.property.symm)).trans hx
      have hroot : (x ^ a.val.val) ^ k = 1 := by
        simpa only [hxa] using pow_orderOf_eq_one (x ^ a.val.val)
      obtain ⟨u, hu⟩ := hconj y (x ^ a.val.val) (hy ▸ pow_orderOf_eq_one y)
        hroot (by rw [map_pow, ha])
      refine ⟨u * w, ?_⟩
      rw [mul_smul, ← hB', smul_generated, ← hA']
      apply Subtype.ext
      change zpowers (u * y * u⁻¹) = zpowers x
      rw [hu, zpowers_coprime hx a]
    · rintro ⟨g, hg⟩
      exact ⟨f g, (hF_smul g B).symm.trans (congrArg F hg)⟩
  let Q : orbitRel.Quotient G (CyclicSub G k) → orbitRel.Quotient H (CyclicSub H k) :=
    Quotient.map' F (fun A B => (hrel A B).mpr)
  have hQ : Function.Bijective Q := by
    constructor
    · intro a b
      obtain ⟨A, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨B, rfl⟩ := Quotient.mk_surjective b
      intro h
      exact Quotient.sound ((hrel A B).mp (Quotient.exact h))
    · intro b
      obtain ⟨B, rfl⟩ := Quotient.mk_surjective b
      obtain ⟨y, hy, hB⟩ := B.property
      obtain ⟨x, hxy, hx⟩ := hlift y hy
      refine ⟨Quotient.mk _ (generated x hx), ?_⟩
      change Quotient.mk _ (F (generated x hx)) = Quotient.mk _ B
      congr 1
      rw [hF_gen]
      exact Subtype.ext (by rw [show (generated (f x) (hmap x hx)).val = zpowers (f x) from rfl,
        hxy, hB])
  exact Nat.card_congr (Equiv.ofBijective Q hQ)

section PrimePower

open Matrix

variable {p n m k : ℕ} [hp : Fact p.Prime]

private def reduction (hm : 0 < m) : ZMod (p ^ m) →+* ZMod p :=
  ZMod.castHom (by simpa using Nat.pow_dvd_pow p (show 1 ≤ m from hm)) _

private theorem isUnit_of_reduction_ne_zero (hm : 0 < m) {x : ZMod (p ^ m)}
    (hx : reduction hm x ≠ (0 : ZMod p)) : IsUnit x := by
  let : NeZero (p ^ m) := NeZero.pow
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hm]
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd]

private theorem matrix_unit_of_reduction (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) (hA : IsUnit ((reduction hm).mapMatrix A)) :
    IsUnit A.det := by
  apply isUnit_of_reduction_ne_zero hm
  rw [RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero

private theorem reduction_surjective (hm : 0 < m) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) (reduction (p := p) hm)) := by
  intro B
  have hsurj : Function.Surjective (reduction (p := p) hm) := ZMod.castHom_surjective _
  choose A hA using fun i j => hsurj (B.val i j)
  have he : (reduction hm).mapMatrix A = B.val := Matrix.ext hA
  let U := GeneralLinearGroup.mk'' A
    (matrix_unit_of_reduction hm A (he.symm ▸ B.isUnit))
  refine ⟨U, Units.ext ?_⟩
  exact he

/-- Summing the intertwiners `y^i x^{-i}` produces an invertible intertwiner because its
reduction is the scalar matrix `k I`. -/
private theorem conjugate_roots (hm : 0 < m) (hk : k.Coprime p)
    (x y : matrixGroup n (p ^ m)) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (hxy : GeneralLinearGroup.map (reduction hm) x = GeneralLinearGroup.map (reduction hm) y) :
    ∃ g : matrixGroup n (p ^ m), g * x * g⁻¹ = y := by
  let A := x.val
  let B := y.val
  let C := (x⁻¹).val
  let F := (reduction (p := p) hm).mapMatrix (m := Fin n)
  have hB : B ^ k = 1 := congrArg Units.val hy
  have hC : C ^ k = 1 := by
    have h : x⁻¹ ^ k = 1 := by rw [inv_pow, hx, inv_one]
    exact congrArg Units.val h
  have hCA : C * A = 1 := x.inv_val
  have hAB : F A = F B := congrArg Units.val hxy
  let S := ∑ i ∈ range k, B ^ i * C ^ i
  have hS : F S = (k : Matrix (Fin n) (Fin n) (ZMod p)) := by
    have ht (i : ℕ) : F (B ^ i * C ^ i) = 1 := by
      rw [map_mul, map_pow, ← hAB, ← map_pow, ← map_mul]
      change F (A ^ i * C ^ i) = 1
      rw [show A ^ i * C ^ i = 1 from congrArg Units.val
        (show x ^ i * x⁻¹ ^ i = 1 by rw [inv_pow, mul_inv_cancel]), map_one]
    simp [S, map_sum, ht]
  have hk' : (k : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff k p).not.mpr (hp.out.coprime_iff_not_dvd.mp hk.symm)
  have hunit : IsUnit (F S) := by
    rw [hS]
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hk').map
      (algebraMap (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)))
  have hintertwine : B * S * C = S := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hshift := (Finset.sum_range_succ (fun i => B ^ i * C ^ i) k).symm.trans
      (Finset.sum_range_succ' (fun i => B ^ i * C ^ i) k)
    simp only [hB, hC, pow_zero, mul_one] at hshift
    rw [add_right_cancel hshift]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ' B, pow_succ C]
    simp only [mul_assoc]
  let g := GeneralLinearGroup.mk'' S (matrix_unit_of_reduction hm S hunit)
  refine ⟨g, mul_inv_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change g.val * A = B * g.val
  dsimp only [g]
  rw [GeneralLinearGroup.val_mk'']
  simpa only [mul_assoc, hCA, mul_one] using (congrArg (· * A) hintertwine).symm

private theorem prime_power_count (p n k m : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hc : k.Coprime p) (hm : 0 < m) :
    classCount (matrixGroup n (p ^ m)) k = localAnswer p n k := by
  let : NeZero (p ^ m) := NeZero.pow
  rw [classCount_of_reduction (GeneralLinearGroup.map (reduction hm))
    (reduction_surjective hm) (fun x y hx hy hxy => conjugate_roots hm hc x y hx hy hxy)]
  exact burnside_count hk

end PrimePower

end
end OMA.P_mo_245325

theorem OMA.solution : type_of% @OMA.S_mo_245325.main := by
  refine ⟨?_, ?_, OMA.P_mo_245325.prime_power_count⟩
  · intro p q n m hp hq _ _ _
    exact OMA.P_mo_245325.product_count (Nat.mul_pos hp.out.pos hq.out.pos)
  · intro p n k hp _ hk hc
    exact OMA.P_mo_245325.prime_power_count p n k _ hk hc (orderOf_pos _)
