import OMAStatements.S_mo_453118
import Mathlib

open OMA.S_mo_453118
open scoped TensorProduct

namespace OMA453118

lemma part1 (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (α : A →+ B) (σ : B →+ C) (hα : Function.Injective α) (hex : σ.ker = α.range)
    (hσ : Function.Surjective σ) :
    ((∃ r : B →+ A, r.comp α = AddMonoidHom.id A) ↔
      (∃ s : C →+ B, σ.comp s = AddMonoidHom.id C)) ∧
    (∀ s : C →+ B, σ.comp s = AddMonoidHom.id C →
      ∃! r : B →+ A, ∀ b : B, α (r b) + s (σ b) = b) ∧
    (∀ (r : B →+ A) (s : C →+ B), (∀ b : B, α (r b) + s (σ b) = b) →
      r.comp α = AddMonoidHom.id A ∧ σ.comp s = AddMonoidHom.id C ∧
      (∃ e : B ≃+ A × C, (∀ b, e b = (r b, σ b)) ∧ ∀ p, e.symm p = α p.1 + s p.2) ∧
      ∀ b : B, σ b = 0 ↔ α (r b) = b) ∧
    (∀ s₀ : C →+ B, σ.comp s₀ = AddMonoidHom.id C →
      ∃ e : (C →+ A) ≃ { s : C →+ B // σ.comp s = AddMonoidHom.id C },
        ∀ f c, (e f).1 c = s₀ c + α (f c)) := by
  have hσα : ∀ a : A, σ (α a) = 0 := fun a => by
    have : α a ∈ α.range := ⟨a, rfl⟩
    rw [← hex] at this
    exact AddMonoidHom.mem_ker.mp this
  have hof_sec : ∀ s : C →+ B, σ.comp s = AddMonoidHom.id C →
      ∃! r : B →+ A, ∀ b : B, α (r b) + s (σ b) = b := by
    intro s hs
    have hmem : ∀ b : B, ∃ a : A, α a = b - s (σ b) := fun b => by
      have hk : σ (b - s (σ b)) = 0 := by
        rw [map_sub]
        have := congrArg (fun g : C →+ C => g (σ b)) hs
        change σ (s (σ b)) = σ b at this
        rw [this, sub_self]
      have : b - s (σ b) ∈ σ.ker := AddMonoidHom.mem_ker.mpr hk
      rw [hex] at this
      exact this
    let r : B →+ A :=
      { toFun := fun b => (hmem b).choose
        map_zero' := hα (by rw [(hmem 0).choose_spec]; simp)
        map_add' := fun b₁ b₂ => hα (by
          have h12 := (hmem (b₁ + b₂)).choose_spec
          have h1 := (hmem b₁).choose_spec
          have h2 := (hmem b₂).choose_spec
          rw [map_add α, h12, h1, h2, map_add σ, map_add s]; abel) }
    have hr : ∀ b : B, α (r b) + s (σ b) = b := fun b => by
      rw [show r b = (hmem b).choose from rfl, (hmem b).choose_spec, sub_add_cancel]
    refine ⟨r, hr, fun r' hr' => by
      ext b; exact hα (add_right_cancel (by rw [hr' b, hr b]))⟩
  have hof_ret : ∀ r : B →+ A, r.comp α = AddMonoidHom.id A →
      ∃ s : C →+ B, σ.comp s = AddMonoidHom.id C := by
    intro r hr
    have hwd : ∀ b₁ b₂ : B, σ b₁ = σ b₂ → b₁ - α (r b₁) = b₂ - α (r b₂) := fun b₁ b₂ h => by
      have hk : σ (b₁ - b₂) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := (hex ▸ (AddMonoidHom.mem_ker.mpr hk) : b₁ - b₂ ∈ α.range)
      have hsub : b₁ - b₂ = α (r (b₁ - b₂)) := by
        rw [← ha]
        have := congrArg (fun g : A →+ A => g a) hr
        change r (α a) = a at this
        rw [this]
      rw [map_sub, map_sub] at hsub
      exact sub_eq_sub_iff_sub_eq_sub.mpr (by rw [hsub])
    let s : C →+ B :=
      { toFun := fun c => (hσ c).choose - α (r (hσ c).choose)
        map_zero' := by
          have := hwd (hσ 0).choose 0 (by rw [(hσ 0).choose_spec, map_zero])
          simpa using this
        map_add' := fun c₁ c₂ => by
          have := hwd (hσ (c₁ + c₂)).choose ((hσ c₁).choose + (hσ c₂).choose)
            (by rw [(hσ (c₁ + c₂)).choose_spec, map_add, (hσ c₁).choose_spec, (hσ c₂).choose_spec])
          rw [map_add, map_add] at this
          rw [this]; abel }
    refine ⟨s, ?_⟩
    ext c
    change σ ((hσ c).choose - α (r (hσ c).choose)) = c
    rw [map_sub, hσα, sub_zero, (hσ c).choose_spec]
  refine ⟨⟨fun ⟨r, hr⟩ => hof_ret r hr, fun ⟨s, hs⟩ => by
      obtain ⟨r, hr, _⟩ := hof_sec s hs
      refine ⟨r, ?_⟩; ext a
      apply hα
      have h := hr (α a)
      rw [hσα, map_zero, add_zero] at h
      exact h⟩,
    hof_sec,
    fun r s hsum => by
      have hr : r.comp α = AddMonoidHom.id A := by
        ext a; apply hα
        have h := hsum (α a)
        rw [hσα, map_zero, add_zero] at h
        exact h
      have hs : σ.comp s = AddMonoidHom.id C := by
        ext c
        obtain ⟨b, rfl⟩ := hσ c
        have h := congrArg σ (hsum b)
        rw [map_add, hσα, zero_add] at h
        exact h
      let e : B ≃+ A × C :=
        { toFun := fun b => (r b, σ b)
          invFun := fun p => α p.1 + s p.2
          left_inv := hsum
          right_inv := fun ⟨a, c⟩ => by
            apply Prod.ext
            · apply hα
              have hsc : σ (s c) = c := congrArg (fun g : C →+ C => g c) hs
              have h := hsum (α a + s c)
              change α (r (α a + s c)) + s (σ (α a + s c)) = α a + s c at h
              rw [map_add σ, hσα, zero_add, hsc] at h
              have h' := add_right_cancel h
              change α (r (α a + s c)) = α a
              exact h'
            · change σ (α a + s c) = c
              rw [map_add, hσα, zero_add]
              exact congrArg (fun g : C →+ C => g c) hs
          map_add' := fun a b => Prod.ext (map_add r a b) (map_add σ a b) }
      refine ⟨hr, hs, ⟨e, fun _ => rfl, fun _ => rfl⟩, fun b => ?_⟩
      constructor
      · intro h0; have h := hsum b; rw [h0, map_zero, add_zero] at h; exact h
      · intro heq; rw [← heq]; exact hσα (r b),
    fun s₀ hs₀ => by
      let toF : (C →+ A) → { s : C →+ B // σ.comp s = AddMonoidHom.id C } :=
        fun f => ⟨s₀ + α.comp f, by
          ext c
          change σ (s₀ c + α (f c)) = c
          rw [map_add, hσα, add_zero]
          exact congrArg (fun g : C →+ C => g c) hs₀⟩
      have hdiff : ∀ (s : { s : C →+ B // σ.comp s = AddMonoidHom.id C }) (c : C),
          ∃ a : A, α a = s.1 c - s₀ c := fun s c => by
        have hk : σ (s.1 c - s₀ c) = 0 := by
          rw [map_sub,
            show σ (s.1 c) = c from congrArg (fun g : C →+ C => g c) s.2,
            show σ (s₀ c) = c from congrArg (fun g : C →+ C => g c) hs₀,
            sub_self]
        have : s.1 c - s₀ c ∈ σ.ker := AddMonoidHom.mem_ker.mpr hk
        rw [hex] at this; exact this
      let invF : { s : C →+ B // σ.comp s = AddMonoidHom.id C } → (C →+ A) :=
        fun s =>
          { toFun := fun c => (hdiff s c).choose
            map_zero' := hα (by rw [(hdiff s 0).choose_spec]; simp)
            map_add' := fun c₁ c₂ => hα (by
              have h12 := (hdiff s (c₁ + c₂)).choose_spec
              have h1 := (hdiff s c₁).choose_spec
              have h2 := (hdiff s c₂).choose_spec
              rw [map_add α, h12, h1, h2, map_add s.1, map_add s₀]; abel) }
      refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }, fun _ _ => rfl⟩
      · intro f; ext c; apply hα
        rw [show invF (toF f) c = (hdiff (toF f) c).choose from rfl,
          (hdiff (toF f) c).choose_spec]
        change (s₀ c + α (f c)) - s₀ c = α (f c); abel
      · intro s; apply Subtype.ext; ext c
        change s₀ c + α (hdiff s c).choose = s.1 c
        rw [(hdiff s c).choose_spec, add_sub_cancel]⟩

lemma part2 (m n : ℕ) : Nonempty (TensorProduct ℤ (ZMod m) (ZMod n) ≃+ ZMod (Nat.gcd m n)) := by
  have hzmod_cast : ∀ {a b : ℕ}, a = b → Nonempty (ZMod a ≃+ ZMod b) := by
    intro a b h; subst h; exact ⟨AddEquiv.refl _⟩
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨ec⟩ := hzmod_cast (Nat.gcd_zero_left n).symm
    exact ⟨((TensorProduct.lid ℤ (ZMod n)).toAddEquiv).trans ec⟩
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨ec⟩ := hzmod_cast (Nat.gcd_zero_right m).symm
    exact ⟨((TensorProduct.rid ℤ (ZMod m)).toAddEquiv).trans ec⟩
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero n := ⟨hn0⟩
  let g := Nat.gcd m n
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hm0
  haveI : NeZero g := ⟨hg0⟩
  let toF : TensorProduct ℤ (ZMod m) (ZMod n) →ₗ[ℤ] ZMod g :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b =>
              (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod g) a) *
              (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g) b)
            map_add' := fun b₁ b₂ => by rw [map_add, mul_add]
            map_smul' := fun z b => by
              change (ZMod.castHom _ (ZMod g) a) * (ZMod.castHom _ (ZMod g) (z • b)) =
                z • ((ZMod.castHom _ (ZMod g) a) * (ZMod.castHom _ (ZMod g) b))
              rw [map_zsmul, mul_smul_comm] }
        map_add' := fun a₁ a₂ => by apply LinearMap.ext; intro b; simp [map_add, add_mul]
        map_smul' := fun z a => by
          apply LinearMap.ext; intro b
          change (ZMod.castHom _ (ZMod g) (z • a)) * (ZMod.castHom _ (ZMod g) b) =
            z • ((ZMod.castHom _ (ZMod g) a) * (ZMod.castHom _ (ZMod g) b))
          rw [map_zsmul, smul_mul_assoc] }
  let invMap : ZMod g →+ TensorProduct ℤ (ZMod m) (ZMod n) :=
    ZMod.lift g ⟨zmultiplesHom _ ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)), by
      have hm : (m : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
        rw [show (m : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) =
            ((m : ℤ) • (1 : ZMod m)) ⊗ₜ[ℤ] (1 : ZMod n) from (TensorProduct.smul_tmul' _ _ _).symm,
          zsmul_one, Int.cast_natCast, ZMod.natCast_self, TensorProduct.zero_tmul]
      have hn : (n : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
        rw [show (n : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) =
            (1 : ZMod m) ⊗ₜ[ℤ] ((n : ℤ) • (1 : ZMod n)) from (TensorProduct.tmul_smul _ _ _).symm,
          zsmul_one, Int.cast_natCast, ZMod.natCast_self, TensorProduct.tmul_zero]
      have hbez : (g : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := Nat.gcd_eq_gcd_ab m n
      change (g : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0
      rw [hbez, add_smul, mul_comm (m : ℤ), mul_comm (n : ℤ), mul_smul, mul_smul, hm, hn,
        smul_zero, smul_zero, add_zero]⟩
  have hinv1 : invMap 1 = (1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n) := by
    have h1 : invMap ((1 : ℤ) : ZMod g) = zmultiplesHom _ ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) 1 :=
      ZMod.lift_coe g _ 1
    simpa using h1
  have hcast : ∀ (z : ℤ), invMap (z : ZMod g) = z • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) :=
    fun z => by rw [show (z : ZMod g) = z • (1 : ZMod g) by simp, map_zsmul, hinv1]
  refine ⟨{ toFun := toF
            invFun := invMap
            map_add' := toF.map_add
            left_inv := fun x => by
              induction x using TensorProduct.induction_on with
              | zero => simp
              | add a b ha hb => rw [map_add, map_add, ha, hb]
              | tmul a b =>
                have ha_eq : a = (a.val : ℤ) • (1 : ZMod m) := by simp [zsmul_one]
                have hb_eq : b = (b.val : ℤ) • (1 : ZMod n) := by simp [zsmul_one]
                have hval : toF (a ⊗ₜ[ℤ] b) = (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod g) := by
                  change (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod g) a) *
                    (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g) b) = _
                  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
                  simp [map_natCast]
                rw [hval, hcast, mul_smul, ← TensorProduct.tmul_smul,
                  show (a.val : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] ((b.val : ℤ) • (1 : ZMod n))) =
                    ((a.val : ℤ) • (1 : ZMod m)) ⊗ₜ[ℤ] ((b.val : ℤ) • (1 : ZMod n)) from
                    (TensorProduct.smul_tmul' _ _ _).symm,
                  ← ha_eq, ← hb_eq]
            right_inv := fun c => by
              have h1 : toF ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 1 := by
                change (ZMod.castHom _ (ZMod g) 1) * (ZMod.castHom _ (ZMod g) 1) = 1
                rw [map_one, map_one, one_mul]
              have hc : c = ((c.val : ℤ) : ZMod g) := by simp
              rw [hc, hcast, map_zsmul, h1, zsmul_one] }⟩

lemma part3 :
    Function.Injective mul2Mod4 ∧ redMod2.ker = mul2Mod4.range ∧ Function.Surjective redMod2 ∧
    ¬ (∃ r : ZMod 4 →+ ZMod 2, r.comp mul2Mod4 = AddMonoidHom.id (ZMod 2)) ∧
    ¬ (∃ s : ZMod 2 →+ ZMod 4, redMod2.comp s = AddMonoidHom.id (ZMod 2)) := by
  have hmul0 : mul2Mod4 0 = 0 := by
    change 2 * ZMod.cast (0 : ZMod 2) = (0 : ZMod 4); decide
  have hmul1 : mul2Mod4 1 = 2 := by
    change 2 * ZMod.cast (1 : ZMod 2) = (2 : ZMod 4); decide
  have hred0 : redMod2 0 = 0 := by
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 = 0; simp
  have hred1 : redMod2 1 = 1 := by
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 1 = 1; simp
  have hred2 : redMod2 2 = 0 := by
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide, map_natCast]; decide
  have hred3 : redMod2 3 = 1 := by
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 3 = 1
    rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide, map_natCast]; decide
  have hinj : Function.Injective mul2Mod4 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · change mul2Mod4 0 = mul2Mod4 1 at hab; rw [hmul0, hmul1] at hab; exact absurd hab (by decide)
    · change mul2Mod4 1 = mul2Mod4 0 at hab; rw [hmul1, hmul0] at hab; exact absurd hab (by decide)
    · rfl
  have hker : redMod2.ker = mul2Mod4.range := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      have hv := ZMod.val_lt x
      have hc := (ZMod.natCast_zmod_val x).symm
      interval_cases h : x.val <;> simp [hc]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => ⟨0, hmul0⟩, fun _ => hred0⟩
    · exact ⟨fun h => absurd (hred1.symm.trans h) (by decide), fun ⟨y, hy⟩ => by
        fin_cases y
        · change mul2Mod4 0 = 1 at hy; rw [hmul0] at hy; exact absurd hy (by decide)
        · change mul2Mod4 1 = 1 at hy; rw [hmul1] at hy; exact absurd hy (by decide)⟩
    · exact ⟨fun _ => ⟨1, hmul1⟩, fun _ => hred2⟩
    · exact ⟨fun h => absurd (hred3.symm.trans h) (by decide), fun ⟨y, hy⟩ => by
        fin_cases y
        · change mul2Mod4 0 = 3 at hy; rw [hmul0] at hy; exact absurd hy (by decide)
        · change mul2Mod4 1 = 3 at hy; rw [hmul1] at hy; exact absurd hy (by decide)⟩
  have hsurj : Function.Surjective redMod2 := by
    intro y; fin_cases y
    · exact ⟨0, hred0⟩
    · exact ⟨1, hred1⟩
  have hnos : ¬ ∃ s : ZMod 2 →+ ZMod 4, redMod2.comp s = AddMonoidHom.id (ZMod 2) := by
    rintro ⟨s, hs⟩
    have h2 : s 1 + s 1 = 0 := by
      rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
    have hred : redMod2 (s 1) = 1 := congrArg (fun g : ZMod 2 →+ ZMod 2 => g 1) hs
    have hval : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 ∨ s 1 = 3 := by
      have hv := ZMod.val_lt (s 1)
      have hcast := (ZMod.natCast_zmod_val (s 1)).symm
      interval_cases h : (s 1).val <;> simp [hcast]
    rcases hval with h | h | h | h
    · rw [h, hred0] at hred; exact absurd hred (by decide)
    · rw [h] at h2; exact absurd h2 (by decide)
    · rw [h, hred2] at hred; exact absurd hred (by decide)
    · rw [h] at h2; exact absurd h2 (by decide)
  have hnor : ¬ ∃ r : ZMod 4 →+ ZMod 2, r.comp mul2Mod4 = AddMonoidHom.id (ZMod 2) := by
    intro hr
    exact hnos ((part1 (ZMod 2) (ZMod 4) (ZMod 2) mul2Mod4 redMod2 hinj hker hsurj).1.mp hr)
  exact ⟨hinj, hker, hsurj, hnor, hnos⟩

end OMA453118

theorem OMA.solution : type_of% @OMA.S_mo_453118.main :=
  ⟨OMA453118.part1, OMA453118.part2, OMA453118.part3⟩
