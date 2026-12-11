import OMAStatements.S_mo_440090

namespace OMA.S_mo_440090

open scoped TensorProduct

variable {K F A : Type*} [Field K] [Field F] [Ring A]
  [Algebra K F] [Algebra K A]

private lemma change_embed (t : A →ₗ[K] A) (x : A) :
    t.baseChange F (embed K F A x) = embed K F A (t x) :=
  t.baseChange_tmul 1 x

private lemma coord_embed {ι : Type*} (b : Module.Basis ι K A) (x : A) (i : ι) :
    coord b (embed K F A x) i = algebraMap K F (b.repr x i) := by
  change (b.baseChange F).repr (1 ⊗ₜ[K] x) i = _
  rw [Module.Basis.baseChange_repr_tmul (S := F)]
  simp [Algebra.smul_def]

private lemma embed_inj {ι : Type*} (b : Module.Basis ι K A) :
    Function.Injective (embed K F A) := by
  intro x y h
  apply b.ext_elem
  intro i
  apply (algebraMap K F).injective
  simpa only [coord_embed] using congrArg (fun z => coord b z i) h

private lemma embed_span {P : ScalarExtension K F A → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : F) x, P x → P (c • x))
    (h : ∀ x, P (embed K F A x)) : ∀ x, P x := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul c x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact hsmul c _ (h x)
  | add x y hx hy => exact hadd x y hx hy

private noncomputable def extract (d : F →ₗ[K] K) : ScalarExtension K F A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map d LinearMap.id)

private lemma extract_tmul (d : F →ₗ[K] K) (c : F) (x : A) :
    extract d (c ⊗ₜ[K] x) = d c • x := by
  simp [extract]

private lemma extract_embed (d : F →ₗ[K] K) (x : A) :
    extract d (embed K F A x) = d 1 • x := extract_tmul d 1 x

private lemma extract_left (d : F →ₗ[K] K) (x : A) (z : ScalarExtension K F A) :
    extract d (embed K F A x * z) = x * extract d z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    change extract d ((1 ⊗ₜ[K] x) * (c ⊗ₜ[K] y)) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul, extract_tmul]
  | add y z hy hz => simp [mul_add, hy, hz]

private lemma extract_right (d : F →ₗ[K] K) (x : A) (z : ScalarExtension K F A) :
    extract d (z * embed K F A x) = extract d z * x := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    change extract d ((c ⊗ₜ[K] y) * (1 ⊗ₜ[K] x)) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul, extract_tmul]
  | add y z hy hz => simp [add_mul, hy, hz]

private lemma extract_change (d : F →ₗ[K] K) (t : A →ₗ[K] A) (z : ScalarExtension K F A) :
    extract d (t.baseChange F z) = t (extract d z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp [LinearMap.baseChange_tmul, extract_tmul]
  | add x y hx hy => simp [hx, hy]

private lemma extract_coord {ι : Type*} (b : Module.Basis ι K A)
    (d : F →ₗ[K] K) (z : ScalarExtension K F A) (i : ι) :
    b.repr (extract d z) i = d (coord b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coord]
  | tmul c x =>
    unfold coord
    rw [extract_tmul, Module.Basis.baseChange_repr_tmul (S := F)]
    simp [mul_comm]
  | add x y hx hy =>
    simp [coord] at hx hy ⊢
    rw [hx, hy]

private lemma unitary_of_change {ι : Type*} (b : Module.Basis ι K A)
    (t : A →ₗ[K] A) (h : Unitary (t.baseChange F)) : Unitary t := by
  have inj := embed_inj (F := F) b
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply inj
    simpa only [← change_embed, map_one] using h.1
  · intro x y
    apply inj
    simpa only [← change_embed, map_mul] using h.2.1 (embed K F A x) (embed K F A y)
  · intro x
    apply inj
    simpa only [change_embed] using h.2.2.1 (embed K F A x)
  · intro z hz htz
    have hc : ∀ x : ScalarExtension K F A, embed K F A z * x = x * embed K F A z := by
      apply embed_span
      · simp
      · intro x y hx hy
        simp [mul_add, add_mul, hx, hy]
      · intro c x hx
        rw [mul_smul_comm, smul_mul_assoc, hx]
      · intro x
        rw [← map_mul, ← map_mul, hz x]
    obtain ⟨c, hc⟩ := h.2.2.2 _ hc (by rw [change_embed, htz])
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
    have hc' : algebraMap F (ScalarExtension K F A) c = c • embed K F A 1 := by
      rw [map_one, Algebra.smul_def, mul_one]
    rw [hc'] at hc
    have hscalar : embed K F A z = c ⊗ₜ[K] (1 : A) := by
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact hc.symm
    have hcz : z = d c • (1 : A) := by
      simpa only [extract_embed, hd, one_smul, extract_tmul] using congrArg (extract d) hscalar
    exact ⟨d c, by simpa [Algebra.algebraMap_eq_smul_one] using hcz.symm⟩

private lemma embed_iff_coords {ι : Type*} [Fintype ι] (b : Module.Basis ι K A)
    (z : ScalarExtension K F A) :
    (∃ x, embed K F A x = z) ↔
      ∀ i, ∃ c : K, algebraMap K F c = coord b z i := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨b.repr x i, (coord_embed b x i).symm⟩
  · intro h
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    calc
      embed K F A (∑ i, c i • b i) =
          ∑ i, coord b z i • (b.baseChange F) i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hc i, IsScalarTower.algebraMap_smul F, Module.Basis.baseChange_apply (S := F)]
        exact (embed K F A).toLinearMap.map_smul (c i) (b i)
      _ = z := (b.baseChange F).sum_repr z

private lemma descent_iff_embed {ι : Type*} [Fintype ι] (b : Module.Basis ι K A)
    (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s) :
    Descends s ↔ ∀ j, ∃ x, embed K F A x = s (embed K F A (b j)) := by
  constructor
  · rintro ⟨t, _, rfl⟩ j
    exact ⟨t (b j), (change_embed t (b j)).symm⟩
  · intro h
    choose f hf using h
    let t : A →ₗ[K] A := b.constr K f
    have ht : t.baseChange F = s := by
      apply (b.baseChange F).ext
      intro i
      rw [Module.Basis.baseChange_apply (S := F)]
      change t.baseChange F (embed K F A (b i)) = s (embed K F A (b i))
      rw [change_embed]
      exact (congrArg (embed K F A) (b.constr_basis K f i)).trans (hf i)
    exact ⟨t, unitary_of_change b t (ht.symm ▸ hs), ht⟩

private lemma unit_of_embed {x : A}
    (hx : IsUnit (embed K F A x)) : IsUnit x := by
  obtain ⟨y, hy, hy'⟩ := isUnit_iff_exists.mp hx
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
  have he : extract d (1 : ScalarExtension K F A) = 1 := by
    rw [← map_one (embed K F A), extract_embed, hd, one_smul]
  exact isUnit_iff_exists.mpr ⟨extract d y,
    by simpa only [extract_left, he] using congrArg (extract d) hy,
    by simpa only [extract_right, he] using congrArg (extract d) hy'⟩

private lemma some_coord_ne_zero {ι : Type*} (b : Module.Basis ι K A)
    {z : ScalarExtension K F A} (hz : z ≠ 0) : ∃ p, coord b z p ≠ 0 := by
  by_contra! h
  apply hz
  apply (b.baseChange F).ext_elem
  intro i
  simpa [coord] using h i

private lemma coord_smul {ι : Type*} (b : Module.Basis ι K A) (c : F)
    (z : ScalarExtension K F A) (i : ι) : coord b (c • z) i = c * coord b z i := by
  simp [coord]

private lemma scaled_unit (c : Fˣ) (u : (ScalarExtension K F A)ˣ) :
    IsUnit ((c : F) • (u : ScalarExtension K F A)) := by
  rw [Algebra.smul_def]
  exact (c.isUnit.map (algebraMap F (ScalarExtension K F A))).mul u.isUnit

private lemma units_iff_coords {ι : Type*} [Fintype ι] [Nontrivial A]
    (b : Module.Basis ι K A) (u : (ScalarExtension K F A)ˣ) :
    (∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A)) ↔
      ∃ p, coord b (u : ScalarExtension K F A) p ≠ 0 ∧
        ∀ i, ∃ c : K, algebraMap K F c =
          coord b (u : ScalarExtension K F A) i / coord b (u : ScalarExtension K F A) p := by
  let : Nontrivial (ScalarExtension K F A) := (embed_inj (F := F) b).nontrivial
  constructor
  · rintro ⟨v, c, hv⟩
    obtain ⟨p, hp⟩ := some_coord_ne_zero b u.ne_zero
    have hc (i : ι) : algebraMap K F (b.repr (v : A) i) =
        (c : F) * coord b (u : ScalarExtension K F A) i := by
      simpa only [coord_embed, coord_smul] using congrArg (fun z => coord b z i) hv
    refine ⟨p, hp, fun i => ⟨b.repr (v : A) i / b.repr (v : A) p, ?_⟩⟩
    rw [map_div₀, hc i, hc p, mul_div_mul_left _ _ c.ne_zero]
  · rintro ⟨p, hp, h⟩
    let c : Fˣ := Units.mk0 _ (inv_ne_zero hp)
    obtain ⟨x, hx⟩ := (embed_iff_coords b ((c : F) • (u : ScalarExtension K F A))).mpr
      (fun i => by simpa only [coord_smul, c, Units.val_mk0, div_eq_mul_inv, mul_comm] using h i)
    obtain ⟨v, rfl⟩ := unit_of_embed (F := F) (hx.symm ▸ scaled_unit c u)
    exact ⟨v, c, hx⟩

private lemma twist_iff_units {ι : Type*} [Fintype ι] [Nontrivial A]
    (b : Module.Basis ι K A)
    (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s)
    (t : A →ₗ[K] A) (ht : Unitary t)
    (u : (ScalarExtension K F A)ˣ)
    (hsym : t.baseChange F (u : ScalarExtension K F A) = u)
    (hu : ∀ x, s x * (u : ScalarExtension K F A) = (u : ScalarExtension K F A) * t.baseChange F x) :
    Descends s ↔
      ∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A) := by
  let : Nontrivial (ScalarExtension K F A) := (embed_inj (F := F) b).nontrivial
  constructor
  · rintro ⟨r, _, hr⟩
    obtain ⟨p, hp⟩ := some_coord_ne_zero b u.ne_zero
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one K hp
    let a : A := extract d (u : ScalarExtension K F A)
    let w := embed K F A a
    have ha : a ≠ 0 := by
      intro ha
      have he := extract_coord b d (u : ScalarExtension K F A) p
      change b.repr a p = _ at he
      simp [ha, hd] at he
    have hwfix : t.baseChange F w = w := by
      rw [change_embed]
      exact congrArg (embed K F A) (by
        simpa only [extract_change] using congrArg (extract d) hsym)
    have hw (x : ScalarExtension K F A) : s x * w = w * t.baseChange F x := by
      apply embed_span (P := fun x => s x * w = w * t.baseChange F x)
      · simp
      · intro x y hx hy
        simp [add_mul, mul_add, hx, hy]
      · intro c x hx
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, hx]
      · intro x
        rw [← hr, change_embed, change_embed, ← map_mul, ← map_mul]
        apply congrArg (embed K F A)
        simpa only [← hr, change_embed, extract_left, extract_right] using
          congrArg (extract d) (hu (embed K F A x))
    have hant (x y : ScalarExtension K F A) :
        t.baseChange F (x * y) = t.baseChange F y * t.baseChange F x := by
      apply u.isUnit.mul_left_cancel
      calc
        (u : ScalarExtension K F A) * t.baseChange F (x * y) = s (x * y) * u := (hu _).symm
        _ = s y * (s x * u) := by rw [hs.2.1, mul_assoc]
        _ = (u : ScalarExtension K F A) * (t.baseChange F y * t.baseChange F x) := by
          rw [hu x, ← mul_assoc, hu y, mul_assoc]
    have hinv (x : ScalarExtension K F A) : t.baseChange F (t.baseChange F x) = x := by
      apply embed_span (P := fun x => t.baseChange F (t.baseChange F x) = x)
      · simp
      · intro x y hx hy
        simp [hx, hy]
      · intro c x hx
        simp [hx]
      · intro x
        rw [change_embed, change_embed, ht.2.2.1 x]
    let z := (↑(u⁻¹) : ScalarExtension K F A) * w
    have huz : (u : ScalarExtension K F A) * z = w := by
      simp [z, ← mul_assoc]
    have hz (x : ScalarExtension K F A) : z * x = x * z := by
      obtain ⟨y, rfl⟩ := (show Function.Involutive (t.baseChange F) from hinv).surjective x
      apply u.isUnit.mul_left_cancel
      calc
        (u : ScalarExtension K F A) * (z * t.baseChange F y) = w * t.baseChange F y := by
          rw [← mul_assoc, huz]
        _ = s y * w := (hw y).symm
        _ = (u : ScalarExtension K F A) * (t.baseChange F y * z) := by
          rw [← huz, ← mul_assoc, hu y, mul_assoc]
    have hzt : t.baseChange F z = z := by
      apply u.isUnit.mul_right_cancel
      calc
        t.baseChange F z * (u : ScalarExtension K F A) = t.baseChange F w := by
          rw [← hsym, ← hant, huz]
        _ = w := hwfix
        _ = z * (u : ScalarExtension K F A) := (hz u).trans huz |>.symm
    have hzs : s z = z := by
      apply u.isUnit.mul_right_cancel
      rw [hu, hzt, hz u]
    obtain ⟨c, hc⟩ := hs.2.2.2 z hz hzs
    have hscale : w = c • (u : ScalarExtension K F A) := by
      rw [← huz, ← hz u, ← hc, Algebra.smul_def]
    have hcn : c ≠ 0 := by
      intro h
      apply ha
      apply embed_inj (F := F) b
      simpa [h] using hscale
    let C : Fˣ := Units.mk0 c hcn
    have hunit : IsUnit w := hscale.symm ▸ scaled_unit C u
    obtain ⟨v, hv⟩ := unit_of_embed (F := F) hunit
    exact ⟨v, C, by rw [hv]; exact hscale⟩
  · rintro ⟨v, c, hv⟩
    apply (descent_iff_embed b s hs).mpr
    intro j
    have hj : s (embed K F A (b j)) * embed K F A (v : A) =
        embed K F A (v : A) * embed K F A (t (b j)) := by
      rw [hv, mul_smul_comm, smul_mul_assoc, ← change_embed]
      exact congrArg (fun z : ScalarExtension K F A => (c : F) • z) (hu _)
    refine ⟨(v : A) * t (b j) * (↑(v⁻¹) : A), ?_⟩
    rw [map_mul, map_mul, ← hj, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

end OMA.S_mo_440090

open OMA.S_mo_440090

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_440090.main := by
  intro K F A _ _ _ _ _ ι _ _ b s hs
  have hm := descent_iff_embed b s hs
  refine ⟨hm.trans ⟨fun h i j => (embed_iff_coords b _).mp (h j) i,
    fun h j => (embed_iff_coords b _).mpr (fun i => h i j)⟩, ?_⟩
  intro t ht u hsym hu
  have h := twist_iff_units b s hs t ht u hsym hu
  exact ⟨h, h.trans (units_iff_coords b u)⟩
