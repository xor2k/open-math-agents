import OMAStatements.S_mo_304511

open OMA.S_mo_304511

namespace OMA.P304511

theorem coker {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (T : A →+ B)
    (g : B →+ C) (hg : Function.Surjective g) (h : ∀ b, g b = 0 ↔ ∃ a, T a = b) :
    Nonempty (B ⧸ T.range ≃+ C) := by
  have e : T.range = g.ker := by
    ext b
    rw [AddMonoidHom.mem_ker, h]
    rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq e).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg)⟩

theorem ee : (DualNumber.eps * DualNumber.eps : K) = 0 := DualNumber.eps_mul_eps

theorem Lpow (n : ℤ) : ((L ^ n : Kˣ) : K) = 1 + (n : K) * DualNumber.eps := by
  have hL : (L : K) = 1 + DualNumber.eps := rfl
  have hL' : ((L⁻¹ : Kˣ) : K) = 1 - DualNumber.eps := rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hL]
    push_cast
    linear_combination (n : K) * ee
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hL']
    push_cast
    linear_combination (n : K) * ee

/-- the two coordinates -/
def fs : K →+ ℤ := { toFun := fun x => x.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
def sn : K →+ ℤ := { toFun := fun x => x.snd, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem fs_mk (a b : ℤ) : fs (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) = a := by
  change a + 0 = a
  ring
theorem sn_mk (a b : ℤ) : sn (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) = b := by
  change 0 + b = b
  ring

theorem kext {x y : K} (h1 : fs x = fs y) (h2 : sn x = sn y) : x = y := TrivSqZeroExt.ext h1 h2

theorem cast_eq (n : ℤ) : ((n : ℤ) : K) = TrivSqZeroExt.inl n + TrivSqZeroExt.inr 0 := by
  have : ((n : ℤ) : K) = algebraMap ℤ K n := by simp
  rw [this]
  exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
    (by simp [TrivSqZeroExt.algebraMap_eq_inl])

theorem fs_mul (x y : K) : fs (x * y) = fs x * fs y := TrivSqZeroExt.fst_mul _ _
theorem sn_mul (x y : K) : sn (x * y) = fs x * sn y + fs y * sn x := by
  change (x * y).snd = x.fst * y.snd + y.fst * x.snd
  rw [TrivSqZeroExt.snd_mul]
  simp
  ring

theorem fs_c (n : ℤ) : fs (n : K) = n := by rw [cast_eq, fs_mk]
theorem sn_c (n : ℤ) : sn (n : K) = 0 := by rw [cast_eq, sn_mk]
theorem fs_L (n : ℤ) : fs ((L ^ n : Kˣ) : K) = 1 := by
  rw [Lpow, map_add, fs_mul]
  have h1 : fs (1 : K) = 1 := rfl
  have h2 : fs (DualNumber.eps : K) = 0 := rfl
  rw [h1, h2]; simp
theorem sn_L (n : ℤ) : sn ((L ^ n : Kˣ) : K) = n := by
  rw [Lpow, map_add, sn_mul, fs_c, sn_c]
  have h1 : sn (1 : K) = 0 := rfl
  have h2 : sn (DualNumber.eps : K) = 1 := rfl
  have h3 : fs (DualNumber.eps : K) = 0 := rfl
  rw [h1, h2, h3]; simp

theorem g3f (n : ℤ) (p : ℤ × ℤ) : fs (glue3 n p) = p.1 - p.2 := by
  change fs ((p.1 : K) - ((L ^ n : Kˣ) : K) * (p.2 : K)) = _
  rw [map_sub, fs_mul, fs_L, fs_c, fs_c, one_mul]
theorem g3s (n : ℤ) (p : ℤ × ℤ) : sn (glue3 n p) = -(n * p.2) := by
  change sn ((p.1 : K) - ((L ^ n : Kˣ) : K) * (p.2 : K)) = _
  rw [map_sub, sn_mul, fs_L, sn_L, sn_c, sn_c, fs_c]; ring
theorem g12f (s : ℤˣ) (n : ℤ) (x : K) : fs (glue12 s n x) = (1 - s) * fs x := by
  change fs (x - ((s : ℤ) : K) * ((L ^ n : Kˣ) : K) * x) = _
  rw [map_sub, fs_mul, fs_mul, fs_L, fs_c]; ring
theorem g12s (s : ℤˣ) (n : ℤ) (x : K) :
    sn (glue12 s n x) = (1 - s) * sn x - s * n * fs x := by
  change sn (x - ((s : ℤ) : K) * ((L ^ n : Kˣ) : K) * x) = _
  rw [map_sub, sn_mul, sn_mul, fs_mul, fs_L, sn_L, sn_c, fs_c]; ring

theorem filt (A : Type) [CommRing A] (I : Ideal A) (l s : A) (k : ℕ) (hl : l - 1 ∈ I)
    (x : A) (hx : x ∈ I ^ k) : s * l * x - s * x ∈ I ^ (k + 1) := by
  have e : s * l * x - s * x = s * (x * (l - 1)) := by ring
  rw [e, pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hl)

theorem d3coker (n : ℤ) : Nonempty (ℤ ⧸ (d3 n).range ≃+ ZMod n.natAbs) := by
  refine coker (d3 n) (Int.castAddHom (ZMod n.natAbs)) ZMod.intCast_surjective fun b => ?_
  rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

theorem g3coker (n : ℤ) : Nonempty (K ⧸ (glue3 n).range ≃+ ZMod n.natAbs) := by
  refine coker (glue3 n) ((Int.castAddHom (ZMod n.natAbs)).comp sn) ?_ fun b => ?_
  · intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr a, by
      rw [AddMonoidHom.comp_apply, sn_mk]; rfl⟩
  · rw [AddMonoidHom.comp_apply, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natAbs_dvd]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨(fs b - c, -c), kext ?_ ?_⟩
      · rw [g3f]; simp
      · rw [g3s, hc]; simp
    · rintro ⟨p, rfl⟩
      rw [g3s]
      exact ⟨-p.2, by ring⟩

theorem mem3 (n : ℤ) (p : ℤ × ℤ) : p ∈ (glue3 n).ker ↔ p.1 = p.2 ∧ n * p.2 = 0 := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h1 := g3f n p
    have h2 := g3s n p
    rw [h, map_zero] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine kext ?_ ?_
    · rw [g3f, map_zero, h1, sub_self]
    · rw [g3s, map_zero, h2, neg_zero]

theorem g3ker (n : ℤ) : Nonempty ((glue3 n).ker ≃+ (d3 n).ker) := by
  refine ⟨{ toFun := fun p => ⟨p.1.2, ((mem3 n p.1).1 p.2).2⟩
            invFun := fun a => ⟨(a.1, a.1), (mem3 n _).2 ⟨rfl, a.2⟩⟩
            left_inv := fun p => ?_
            right_inv := fun a => rfl
            map_add' := fun p q => rfl }⟩
  apply Subtype.ext
  exact Prod.ext ((mem3 n p.1).1 p.2).1.symm rfl

theorem g3bot (n : ℤ) (hn : n ≠ 0) : (glue3 n).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro p hp
  obtain ⟨h1, h2⟩ := (mem3 n p).1 hp
  have h3 := (mul_eq_zero.1 h2).resolve_left hn
  exact Prod.ext (h1.trans h3) h3

theorem one_f (n : ℤ) (x : K) : fs (glue12 1 n x) = 0 := by rw [g12f]; simp
theorem one_s (n : ℤ) (x : K) : sn (glue12 1 n x) = -(n * fs x) := by rw [g12s]; simp
theorem neg_f (n : ℤ) (x : K) : fs (glue12 (-1) n x) = 2 * fs x := by
  rw [g12f]; push_cast; ring
theorem neg_s (n : ℤ) (x : K) : sn (glue12 (-1) n x) = 2 * sn x + n * fs x := by
  rw [g12s]; push_cast; ring

theorem oneker (n : ℤ) (hn : n ≠ 0) : Nonempty ((glue12 1 n).ker ≃+ ℤ) := by
  have hm : ∀ x, x ∈ (glue12 1 n).ker ↔ fs x = 0 := by
    intro x
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h
      have h1 := one_s n x
      rw [h, map_zero] at h1
      have h2 : n * fs x = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hn
    · intro h
      refine kext ?_ ?_
      · rw [one_f, map_zero]
      · rw [one_s, h, map_zero]; simp
  refine ⟨{ toFun := fun x => sn x.1
            invFun := fun a => ⟨TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr a, (hm _).2 (fs_mk _ _)⟩
            left_inv := fun x => ?_
            right_inv := fun a => sn_mk _ _
            map_add' := fun p q => rfl }⟩
  apply Subtype.ext
  refine kext ?_ ?_
  · rw [fs_mk, (hm _).1 x.2]
  · rw [sn_mk]

theorem onecoker (n : ℤ) : Nonempty (K ⧸ (glue12 1 n).range ≃+ ℤ × ZMod n.natAbs) := by
  refine coker (glue12 1 n) (fs.prod ((Int.castAddHom (ZMod n.natAbs)).comp sn)) ?_ fun b => ?_
  · rintro ⟨a, z⟩
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr c, by
      rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, sn_mk, fs_mk]; rfl⟩
  · rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, Int.coe_castAddHom, Prod.mk_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    constructor
    · rintro ⟨h0, c, hc⟩
      refine ⟨TrivSqZeroExt.inl (-c) + TrivSqZeroExt.inr 0, kext ?_ ?_⟩
      · rw [one_f, h0]
      · rw [one_s, fs_mk, hc]; ring
    · rintro ⟨p, rfl⟩
      rw [one_s, one_f]
      exact ⟨rfl, -fs p, by ring⟩

theorem circker : (circ (-1)).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h : (1 - ((-1 : ℤˣ) : ℤ)) * x = 0 := hx
  push_cast at h
  omega

theorem circcoker : Nonempty (ℤ ⧸ (circ (-1)).range ≃+ ZMod 2) := by
  refine coker (circ (-1)) (Int.castAddHom (ZMod 2)) ZMod.intCast_surjective fun b => ?_
  rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : ∀ x, circ (-1) x = 2 * x := fun x => by
    change (1 - ((-1 : ℤˣ) : ℤ)) * x = 2 * x
    push_cast; ring
  simp only [h]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [hc]; rfl⟩, fun ⟨c, hc⟩ => ⟨c, by rw [← hc]; rfl⟩⟩

theorem negker (n : ℤ) : (glue12 (-1) n).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have h1 := neg_f n x
  have h2 := neg_s n x
  rw [hx, map_zero] at h1 h2
  have h3 : fs x = 0 := by omega
  rw [h3, mul_zero, add_zero] at h2
  refine kext ?_ ?_
  · rw [h3, map_zero]
  · rw [map_zero]; omega

theorem negeven (n : ℤ) (hn : Even n) :
    Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨m, hm⟩ := hn
  refine coker (glue12 (-1) n)
    (((Int.castAddHom (ZMod 2)).comp fs).prod ((Int.castAddHom (ZMod 2)).comp sn)) ?_ fun b => ?_
  · rintro ⟨y, z⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr c, by
      rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, sn_mk,
        fs_mk]; rfl⟩
  · rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Int.coe_castAddHom, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨c, hc⟩, e, he⟩
      push_cast at hc he
      refine ⟨TrivSqZeroExt.inl c + TrivSqZeroExt.inr (e - m * c), kext ?_ ?_⟩
      · rw [neg_f, fs_mk, hc]
      · rw [neg_s, sn_mk, fs_mk, he, hm]; ring
    · rintro ⟨p, rfl⟩
      rw [neg_s, neg_f]
      exact ⟨⟨fs p, rfl⟩, sn p + m * fs p, by rw [hm]; push_cast; ring⟩

theorem negodd (n : ℤ) (hn : Odd n) :
    Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 4) := by
  obtain ⟨m, hm⟩ := hn
  refine coker (glue12 (-1) n)
    ((Int.castAddHom (ZMod 4)).comp (fs + (2 : ℕ) • sn)) ?_ fun b => ?_
  · intro y
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr 0, ?_⟩
    rw [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, sn_mk, fs_mk]
    simp
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
      Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      push_cast at hc
      rw [nsmul_eq_mul] at hc
      push_cast at hc
      -- fs b = 2 (2 c - sn b)
      refine ⟨TrivSqZeroExt.inl (2 * c - sn b) +
        TrivSqZeroExt.inr (sn b * (m + 1) - n * c), kext ?_ ?_⟩
      · rw [neg_f, fs_mk]; linarith
      · rw [neg_s, sn_mk, fs_mk, hm]; ring
    · rintro ⟨p, rfl⟩
      rw [neg_s, neg_f, nsmul_eq_mul]
      exact ⟨sn p + (m + 1) * fs p, by rw [hm]; push_cast; ring⟩

end OMA.P304511

open OMA.P304511 in
theorem OMA.solution : type_of% @OMA.S_mo_304511.main := by
  refine ⟨filt, Lpow, fun n => ⟨g3ker n, ?_, g3bot n, g3coker n⟩,
    fun n hn => ⟨oneker n hn, onecoker n⟩, ⟨circker, circcoker⟩,
    fun n => ⟨negker n, negeven n, negodd n⟩⟩
  obtain ⟨a⟩ := g3coker n
  obtain ⟨b⟩ := d3coker n
  exact ⟨a.trans b.symm⟩
