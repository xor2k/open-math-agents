import OMAStatements.S_mo_357694
import Mathlib

open Polynomial Set Topology OMA.S_mo_357694

theorem OMA.solution : type_of% @OMA.S_mo_357694.main := by
  intro K _ v hv q hq hlt
  have hlog := (Real.log_neg (v.pos hq) hlt).ne
  have ht : Continuous (trop v q) :=
    ((continuous_apply X |>.comp continuous_subtype_val).log
      (fun x : Torus v => x.property.2.2.2.2.ne')).div_const _
  have hs : Function.Surjective (trop v q) := by
    intro t
    let r := Real.exp (t * Real.log (v q))
    have hr : 0 < r := Real.exp_pos _
    have hx : gaussNorm v r X = r := by
      change gaussNorm v r (monomial 1 1) = r
      rw [gaussNorm_monomial, map_one, pow_one, one_mul]
    refine ⟨⟨gaussNorm v r, fun p => gaussNorm_nonneg v p hr.le, gaussNorm_C v r,
      gaussNorm_mul hv hr, isNonarchimedean_gaussNorm v hv hr.le, hx.symm ▸ hr⟩, ?_⟩
    change Real.log (gaussNorm v r X) / _ = t
    rw [hx, Real.log_exp, mul_div_cancel_right₀ _ hlog]
  have hb : ∀ x y : ℝ, base x = base y ↔ ∃ n : ℤ, y = x + n := by
    intro x y
    unfold base
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    apply exists_congr
    intro n
    rw [zsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  have bc : Continuous base := AddCircle.continuous_mk' _
  have bs : Function.Surjective base := QuotientAddGroup.mk_surjective
  let S : ℤ → Torus v → Torus v := fun n x =>
    ⟨fun p => x.val (p.comp (C (q^n) * X)), by
      obtain ⟨hn, hc, hm, ha, hp⟩ := x.property
      refine ⟨fun p => hn _, fun c => ?_, fun p r => ?_, ?_, ?_⟩
      · simp only [C_comp, hc]
      · simp only [mul_comp, hm]
      · intro p r
        simp only [add_comp]
        exact ha _ _
      · simp only [X_comp, hm, hc]
        exact mul_pos (v.pos (zpow_ne_zero _ hq)) hp⟩
  have sc (n : ℤ) : Continuous (S n) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply _).comp continuous_subtype_val
  have sz (x : Torus v) : S 0 x = x := by
    ext p
    simp [S]
  have sa (m n : ℤ) (x : Torus v) : S m (S n x) = S (m+n) x := by
    ext p
    simp [S, comp_assoc, mul_comp, zpow_add₀ hq, mul_assoc]
  have st (n : ℤ) (x : Torus v) : trop v q (S n x) = trop v q x + n := by
    change Real.log (x.val (X.comp (C (q^n) * X))) / _ = _
    rw [X_comp, x.property.2.2.1, x.property.2.1, map_zpow₀,
      Real.log_mul (zpow_ne_zero _ (v.pos hq).ne') x.property.2.2.2.2.ne',
      Real.log_zpow, add_div, mul_div_cancel_right₀ _ hlog, add_comm]
    rfl
  let Q : Setoid (Torus v) := {
    r := fun x y => ∃ n, S n x = y
    iseqv := by
      refine ⟨fun x => ⟨0, sz x⟩, ?_, ?_⟩
      · rintro x _ ⟨n, rfl⟩
        exact ⟨-n, by rw [sa, neg_add_cancel, sz]⟩
      · rintro x _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
        exact ⟨m+n, (sa m n x).symm⟩ }
  have compat : ∀ x y, Q.r x y → base (trop v q x) = base (trop v q y) := by
    rintro x _ ⟨n, rfl⟩
    exact (hb _ _).mpr ⟨n, st n x⟩
  let ρ : Quotient Q → OMA.S_mo_357694.Circle :=
    Quotient.lift (fun x => base (trop v q x)) compat
  have op : IsOpenMap (Quotient.mk Q) := by
    intro U hU
    apply isOpen_coinduced.mpr
    have he : Quotient.mk Q ⁻¹' (Quotient.mk Q '' U) = ⋃ n, S n ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨n, hn⟩ := Quotient.exact e.symm
        exact mem_iUnion.mpr ⟨n, show S n x ∈ U from hn.symm ▸ hy⟩
      · intro h
        obtain ⟨n, hn⟩ := mem_iUnion.mp h
        exact ⟨S n x, hn, (Quotient.sound (s := Q) ⟨n, rfl⟩).symm⟩
    change IsOpen (Quotient.mk Q ⁻¹' (Quotient.mk Q '' U))
    rw [he]
    exact isOpen_iUnion fun n => hU.preimage (sc n)
  refine ⟨ht, hs, Q, ?_, ρ, continuous_quot_lift compat (bc.comp ht), ?_,
    fun _ => rfl, ?_, ?_⟩
  · intro x y
    change (∃ n, S n x = y) ↔ _
    apply exists_congr
    intro n
    exact ⟨fun h p => congrFun (congrArg Subtype.val h.symm) p,
      fun h => Subtype.ext (funext h).symm⟩
  · intro t
    obtain ⟨x, hx⟩ := bs.comp hs t
    exact ⟨Quotient.mk Q x, hx⟩
  · intro t
    obtain ⟨x, rfl⟩ := bs t
    exact ⟨x - 1/2, x, ⟨by linarith, by linarith⟩, rfl⟩
  intro a
  have inj : InjOn base (Ioo a (a+1)) := by
    intro x hx y hy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩).mp
  have bo : IsOpenMap base := QuotientAddGroup.isOpenMap_coe
  have so : IsOpen (strip v q a) := isOpen_Ioo.preimage ht
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (bc.comp continuous_subtype_val) ?_ (bo.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap),
    IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtype_val) ?_
    (op.comp so.isOpenEmbedding_subtypeVal.isOpenMap), ?_⟩
  · exact fun x y e => Subtype.ext (inj x.property y.property e)
  · intro x y e
    have h := Quotient.exact e
    have he := inj x.property y.property (compat _ _ h)
    obtain ⟨n, hn⟩ := h
    have hz : (n : ℝ) = 0 := by
      have hh := st n x.val
      rw [hn, ← he] at hh
      linarith
    have h0 : n = 0 := by exact_mod_cast hz
    rw [h0, sz] at hn
    exact Subtype.ext hn
  · ext z
    induction z using Quotient.inductionOn with
    | _ x =>
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨trop v q y, hy, compat _ _ (Quotient.exact e)⟩
      · rintro ⟨t, ht', e⟩
        obtain ⟨n, hn⟩ := (hb (trop v q x) t).mp e.symm
        refine ⟨S n x, ?_, (Quotient.sound (s := Q) ⟨n, rfl⟩).symm⟩
        change trop v q (S n x) ∈ Ioo a (a+1)
        rwa [st, ← hn]
