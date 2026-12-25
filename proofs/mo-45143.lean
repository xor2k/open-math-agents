import OMAStatements.S_mo_45143
import Mathlib

open CategoryTheory MonoidalCategory OMA.S_mo_45143

namespace Aux45143

universe u

/-! ### Degrees -/

lemma map_scale {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (j : ℕ) (t : k) :
    exteriorPower.map j (t • (LinearMap.id : V →ₗ[k] V)) = t ^ j • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  ext v
  have h := (exteriorPower.ιMulti k j (M := V)).map_smul_univ (fun _ => t) v
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have e : (exteriorPower.map j (t • (LinearMap.id : V →ₗ[k] V)))
      (exteriorPower.ιMulti k j v) = t ^ j • exteriorPower.ιMulti k j v := by
    rw [exteriorPower.map_apply_ιMulti, ← h]
    rfl
  exact congrArg Subtype.val e

lemma scale_ne {k : Type u} [Field k] [Infinite k] {j i : ℕ} (h : j ≠ i) :
    ∃ t : k, t ≠ 0 ∧ t ^ j ≠ t ^ i := by
  by_contra hc
  push Not at hc
  have hp : (Polynomial.X ^ (j + 1) - Polynomial.X ^ (i + 1) : Polynomial k) = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases ht : t = 0
    · simp [ht]
    · rw [pow_succ, pow_succ, hc t ht, sub_self]
  have := congrArg (fun p => Polynomial.coeff p (j + 1)) hp
  simp [Polynomial.coeff_X_pow, h] at this

lemma scal {k W : Type u} [Field k] [AddCommGroup W] [Module k W] {a b : k} (h : a ≠ b) (y : W)
    (e : a • y = b • y) : y = 0 := by
  rw [← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h)

lemma part1 (k V : Type u) [Field k] [Infinite k] [AddCommGroup V] [Module k V] (n m : ℕ)
    (hnm : n ≠ m) (j i : ℕ) (Φ : ⋀[k]^j V →ₗ[k] ⋀[k]^i V)
    (hd : (n : ℤ) * j - n = m * i - m)
    (h : ∀ t : k, t ≠ 0 → Φ ∘ₗ exteriorPower.map j (t • LinearMap.id) =
        exteriorPower.map i (t • LinearMap.id) ∘ₗ Φ) (hj : j ≠ 1) : Φ = 0 := by
  have hji : j ≠ i := by
    rintro rfl
    have : ((n : ℤ) - m) * (j - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hnm (by omega)
    · exact hj (by omega)
  obtain ⟨t, ht, hne⟩ := scale_ne (k := k) hji
  have := h t ht
  rw [map_scale, map_scale] at this
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun this x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hx
  exact scal hne (Φ x) hx

/-! ### Commutativity -/

lemma unit_comm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have hf : f = (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by simp
  have hg : g = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal]
    simp [unitors_inv_equal.symm]
  have e : f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g = 𝟙_ C ◁ g ≫ f ▷ 𝟙_ C := (whisker_exchange f g).symm
  calc f ≫ g = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom := by
        conv_lhs => rw [hf, hg]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g ≫ f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by rw [e]
    _ = g ≫ f := by
        conv_rhs => rw [hf, hg]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma part2 (B : Type u) [Ring B] [MonoidalCategory (ModuleCat.{u} B)]
    (i : 𝟙_ (ModuleCat.{u} B) ≅ ModuleCat.of B B) (x y : B) : x * y = y * x := by
  let r : B → (ModuleCat.of B B ⟶ ModuleCat.of B B) := fun b =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton B B b)
  have h := unit_comm (i.hom ≫ r y ≫ i.inv) (i.hom ≫ r x ≫ i.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  have h1 := congrArg (fun f => f.hom (1 : B)) h
  have e : ∀ a b : B, (r a ≫ r b).hom (1 : B) = a * b := fun a b => by
    change ((1 : B) • a) • b = a * b
    simp
  have h2 : (r y ≫ r x).hom (1 : B) = (r x ≫ r y).hom (1 : B) := h1
  rw [e, e] at h2
  exact h2.symm

/-! ### Rigidity of associators and braidings -/

section rigid

variable {B : Type u} [CommRing B]


/-- the map `B → M` that sends `1` to `m` -/
noncomputable def pt (M : ModuleCat.{u} B) (m : M) : ModuleCat.of B B ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton B M m)

lemma pt_one (M : ModuleCat.{u} B) (m : M) : (pt M m).hom (1 : B) = m := one_smul _ _

open TensorProduct in
lemma gen2 (x : (ModuleCat.of B B ⊗ ModuleCat.of B B : ModuleCat.{u} B)) :
    ∃ c : B, x = c • ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) := by
  change B ⊗[B] B at x
  induction x with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul a b => exact ⟨a * b, by rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul']; simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [add_smul, ← hc, ← hd]⟩

open TensorProduct in
lemma gen3 (x : ((ModuleCat.of B B ⊗ ModuleCat.of B B) ⊗ ModuleCat.of B B : ModuleCat.{u} B)) :
    ∃ c : B, x = c • (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) := by
  change (B ⊗[B] B) ⊗[B] B at x
  induction x with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul a b =>
    obtain ⟨c, hc⟩ := gen2 a
    refine ⟨c * b, ?_⟩
    have hc' : a = c • ((1 : B) ⊗ₜ[B] (1 : B)) := hc
    rw [hc', ← TensorProduct.smul_tmul', mul_smul, ← TensorProduct.tmul_smul b, smul_eq_mul,
      mul_one]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [add_smul, ← hc, ← hd]⟩

open TensorProduct in
lemma gen3' (x : (ModuleCat.of B B ⊗ (ModuleCat.of B B ⊗ ModuleCat.of B B) : ModuleCat.{u} B)) :
    ∃ c : B, x = c • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := by
  change B ⊗[B] (B ⊗[B] B) at x
  induction x with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul b a =>
    obtain ⟨c, hc⟩ := gen2 a
    refine ⟨c * b, ?_⟩
    have hc' : a = c • ((1 : B) ⊗ₜ[B] (1 : B)) := hc
    rw [hc', TensorProduct.tmul_smul, mul_smul, TensorProduct.smul_tmul' b]
    simp
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [add_smul, ← hc, ← hd]⟩

open TensorProduct in
lemma assoc_scalar (a : Associator B) : ∃ b : B, ∀ (M N P : ModuleCat.{u} B) (m : M) (n : N)
    (p : P), (a.iso M N P).hom.hom ((m ⊗ₜ[B] n) ⊗ₜ[B] p : (M ⊗[B] N) ⊗[B] P) =
      b • (m ⊗ₜ[B] (n ⊗ₜ[B] p) : M ⊗[B] (N ⊗[B] P)) := by
  obtain ⟨b, hb⟩ := gen3' ((a.iso _ _ _).hom.hom
    (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B))
  refine ⟨b, fun M N P m n p => ?_⟩
  have h := congrArg (fun f => f.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) :
    (B ⊗[B] B) ⊗[B] B)) (a.natural (pt M m) (pt N n) (pt P p))
  have h1 : (a.iso M N P).hom.hom ((((pt M m).hom (1 : B)) ⊗ₜ[B] ((pt N n).hom (1 : B))) ⊗ₜ[B]
      ((pt P p).hom (1 : B)) : (M ⊗[B] N) ⊗[B] P) =
      (pt M m ⊗ₘ (pt N n ⊗ₘ pt P p)).hom ((a.iso _ _ _).hom.hom
        (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B)) := h
  rw [hb, map_smul] at h1
  have h2 : (pt M m ⊗ₘ (pt N n ⊗ₘ pt P p)).hom
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) =
      (((pt M m).hom (1 : B)) ⊗ₜ[B] (((pt N n).hom (1 : B)) ⊗ₜ[B]
      ((pt P p).hom (1 : B))) : M ⊗[B] (N ⊗[B] P)) := rfl
  rw [h2, pt_one, pt_one, pt_one] at h1
  exact h1

open TensorProduct in
lemma inj3 {b c : B} (h : b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) =
    c • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B))) : b = c := by
  have := congrArg (fun x => TensorProduct.lid B B (TensorProduct.lid B _ x)) h
  simpa using this

open TensorProduct in
lemma inj4 {b c : B}
    (h : b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B))) =
      c • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B)))) : b = c := by
  have := congrArg (fun x => TensorProduct.lid B _ x) h
  simp only [map_smul, TensorProduct.lid_tmul, one_smul] at this
  exact inj3 this

open TensorProduct in
lemma assoc_eq (a : Associator B) (M N P : ModuleCat.{u} B) : a.iso M N P = α_ M N P := by
  obtain ⟨b, hb⟩ := assoc_scalar a
  let I : ModuleCat.{u} B := ModuleCat.of B B
  have hunit : ∃ c, c * b = 1 := by
    obtain ⟨c, hc⟩ := gen3 ((a.iso I I I).inv.hom
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)))
    refine ⟨c, inj3 ?_⟩
    have h := congrArg (fun f => f.hom
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B))) (a.iso I I I).inv_hom_id
    have h1 : (a.iso I I I).hom.hom ((a.iso I I I).inv.hom
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B))) =
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := h
    rw [hc, map_smul] at h1
    erw [hb I I I 1 1 1] at h1
    rw [mul_smul, one_smul]
    exact h1
  have hp := congrArg (fun f => f.hom ((((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) :
    ((B ⊗[B] B) ⊗[B] B) ⊗[B] B)) (a.pentagon I I I I)
  have hl : ((a.iso I I I).hom ▷ I ≫ (a.iso I (I ⊗ I) I).hom ≫ I ◁ (a.iso I I I).hom).hom
      ((((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B) =
      (b * b * b) • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B))) := by
    have s1 : ((a.iso I I I).hom ▷ I).hom
        ((((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B) =
        b • ((((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) ⊗ₜ[B] (1 : B)) :
          (B ⊗[B] (B ⊗[B] B)) ⊗[B] B) := by
      change ((a.iso I I I).hom.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) :
        (B ⊗[B] B) ⊗[B] B) : B ⊗[B] (B ⊗[B] B)) ⊗ₜ[B] (1 : B) = _
      erw [hb I I I 1 1 1]
      rfl
    have s2 : (a.iso I (I ⊗ I) I).hom.hom
        ((((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) ⊗ₜ[B] (1 : B)) :
          (B ⊗[B] (B ⊗[B] B)) ⊗[B] B) =
        b • ((1 : B) ⊗ₜ[B] (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) :
          B ⊗[B] ((B ⊗[B] B) ⊗[B] B)) :=
      hb I (I ⊗ I) I (1 : B) ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) (1 : B)
    have s3 : (I ◁ (a.iso I I I).hom).hom
        ((1 : B) ⊗ₜ[B] (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) :
          B ⊗[B] ((B ⊗[B] B) ⊗[B] B)) =
        b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B))) := by
      change (1 : B) ⊗ₜ[B] ((a.iso I I I).hom.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) :
        (B ⊗[B] B) ⊗[B] B) : B ⊗[B] (B ⊗[B] B)) = _
      erw [hb I I I 1 1 1]
      exact TensorProduct.tmul_smul _ _ _
    change (I ◁ (a.iso I I I).hom).hom ((a.iso I (I ⊗ I) I).hom.hom
      (((a.iso I I I).hom ▷ I).hom _)) = _
    rw [s1, map_smul, s2, map_smul, map_smul, s3, smul_smul, smul_smul]
  have hr : ((a.iso (I ⊗ I) I I).hom ≫ (a.iso I I (I ⊗ I)).hom).hom
      ((((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B) =
      (b * b) • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B))) := by
    have s1 : (a.iso (I ⊗ I) I I).hom.hom
        ((((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B) =
        b • (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) :
          (B ⊗[B] B) ⊗[B] (B ⊗[B] B)) :=
      hb (I ⊗ I) I I ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) (1 : B) (1 : B)
    have s2 : (a.iso I I (I ⊗ I)).hom.hom
        (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) :
          (B ⊗[B] B) ⊗[B] (B ⊗[B] B)) =
        b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) :
        B ⊗[B] (B ⊗[B] (B ⊗[B] B))) :=
      hb I I (I ⊗ I) (1 : B) (1 : B) ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)
    change (a.iso I I (I ⊗ I)).hom.hom ((a.iso (I ⊗ I) I I).hom.hom _) = _
    rw [s1, map_smul, s2, smul_smul]
  have h32 : b * b * b = b * b := inj4 (hl.symm.trans (hp.trans hr))
  obtain ⟨c, hc⟩ := hunit
  have h1 : b = 1 := by
    calc b = (c * b) * (c * b) * b := by rw [hc]; ring
      _ = c * c * (b * b * b) := by ring
      _ = c * c * (b * b) := by rw [h32]
      _ = (c * b) * (c * b) := by ring
      _ = 1 := by rw [hc, one_mul]
  subst h1
  refine Iso.ext (ModuleCat.MonoidalCategory.tensor_ext₃' fun m n p => ?_)
  exact (hb M N P m n p).trans (one_smul _ _)

open TensorProduct in
lemma braid_eq (a : Associator B) (c : Braiding B a) (M N : ModuleCat.{u} B) :
    c.iso M N = β_ M N := by
  let I : ModuleCat.{u} B := ModuleCat.of B B
  obtain ⟨b, hb⟩ : ∃ b : B, ∀ (M N : ModuleCat.{u} B) (m : M) (n : N),
      (c.iso M N).hom.hom (m ⊗ₜ[B] n : M ⊗[B] N) = b • (n ⊗ₜ[B] m : N ⊗[B] M) := by
    obtain ⟨b, hb⟩ := gen2 ((c.iso I I).hom.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B))
    refine ⟨b, fun M N m n => ?_⟩
    have h1 : (c.iso M N).hom.hom (((pt M m).hom (1 : B)) ⊗ₜ[B] ((pt N n).hom (1 : B)) :
        M ⊗[B] N) = (pt N n ⊗ₘ pt M m).hom ((c.iso I I).hom.hom
          ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)) :=
      congrArg (fun f => f.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)) (c.natural (pt M m) (pt N n))
    rw [hb, map_smul] at h1
    have h2 : (pt N n ⊗ₘ pt M m).hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) =
      (((pt N n).hom (1 : B)) ⊗ₜ[B] ((pt M m).hom (1 : B)) : N ⊗[B] M) := rfl
    rw [h2, pt_one, pt_one] at h1
    exact h1
  have hunit : ∃ d, d * b = 1 := by
    obtain ⟨d, hd⟩ := gen2 ((c.iso I I).inv.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B))
    refine ⟨d, ?_⟩
    have h1 : (c.iso I I).hom.hom ((c.iso I I).inv.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)) =
        ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) :=
      congrArg (fun f => f.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)) (c.iso I I).inv_hom_id
    rw [hd, map_smul] at h1
    erw [hb I I 1 1] at h1
    have h2 := congrArg (TensorProduct.lid B B) h1
    simpa [mul_comm] using h2
  have hx := c.hexagon I I I
  simp only [assoc_eq a] at hx
  have hx1 := congrArg (fun f => f.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) :
    (B ⊗[B] B) ⊗[B] B)) hx
  have hl : ((α_ I I I).hom ≫ (c.iso I (I ⊗ I)).hom ≫ (α_ I I I).hom).hom
      (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) =
      b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := by
    have s1 : (c.iso I (I ⊗ I)).hom.hom
        ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) =
        b • (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) :=
      hb I (I ⊗ I) (1 : B) ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B)
    change (α_ I I I).hom.hom ((c.iso I (I ⊗ I)).hom.hom
        ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B))) = _
    rw [s1, map_smul]
    rfl
  have hr : ((c.iso I I).hom ▷ I ≫ (α_ I I I).hom ≫ I ◁ (c.iso I I).hom).hom
      (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) =
      (b * b) • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := by
    have s1 : ((c.iso I I).hom ▷ I).hom
        (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) =
        b • (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) := by
      change ((c.iso I I).hom.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) : B ⊗[B] B) ⊗ₜ[B] (1 : B) = _
      erw [hb I I 1 1]
      rfl
    have s2 : (I ◁ (c.iso I I).hom).hom
        ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) =
        b • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := by
      change (1 : B) ⊗ₜ[B] ((c.iso I I).hom.hom ((1 : B) ⊗ₜ[B] (1 : B) : B ⊗[B] B) : B ⊗[B] B) = _
      erw [hb I I 1 1]
      exact TensorProduct.tmul_smul _ _ _
    have s3 : (α_ I I I).hom.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B) : (B ⊗[B] B) ⊗[B] B) =
        ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)) : B ⊗[B] (B ⊗[B] B)) := rfl
    change (I ◁ (c.iso I I).hom).hom ((α_ I I I).hom.hom (((c.iso I I).hom ▷ I).hom _)) = _
    rw [s1, map_smul, s3, map_smul, s2, smul_smul]
  have h21 : b = b * b := inj3 (hl.symm.trans (hx1.trans hr))
  obtain ⟨d, hd⟩ := hunit
  have h1 : b = 1 := by
    calc b = (d * b) * b := by rw [hd, one_mul]
      _ = d * (b * b) := by ring
      _ = d * b := by rw [← h21]
      _ = 1 := hd
  subst h1
  refine Iso.ext (ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_)
  exact (hb M N m n).trans (one_smul _ _)

end rigid

/-! ### Poisson brackets on `A[ħ]` -/

section poisson

open Polynomial

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

lemma PB.ext' {P : Type u} [CommRing P] [Algebra k P] {b c : PoissonBracket k P}
    (h : b.br = c.br) : b = c := by
  cases b; cases c; cases h; rfl

lemma P3.ext' {b c : P3Structure k A} (h : b.br = c.br) : b = c := by
  obtain ⟨b, _, _⟩ := b
  obtain ⟨c, _, _⟩ := c
  have : b = c := PB.ext' h
  subst this
  rfl

lemma skew {P : Type u} [CommRing P] [Algebra k P] (b : PoissonBracket k P) (x y : P) :
    b.br x y = - b.br y x := by
  have h := b.alt (x + y)
  simp only [map_add, LinearMap.add_apply, b.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- monomials as `k`-linear maps -/
noncomputable def mono (n : ℕ) : A →ₗ[k] A[X] where
  toFun a := monomial n a
  map_add' := map_add _
  map_smul' r a := by
    simp [← Polynomial.smul_monomial]

noncomputable def brX (β : PoissonBracket k A) : A[X] →ₗ[k] A[X] →ₗ[k] A[X] :=
  Polynomial.lsum fun i =>
    { toFun := fun a => Polynomial.lsum fun j => mono (i + j + 1) ∘ₗ β.br a
      map_add' := fun a b => by
        refine LinearMap.ext fun p => ?_
        simp [Polynomial.lsum, Polynomial.sum_def, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        refine LinearMap.ext fun p => ?_
        simp [Polynomial.lsum, Polynomial.sum_def, Finset.smul_sum] }

lemma brX_mono (β : PoissonBracket k A) (i j : ℕ) (a b : A) :
    brX β (monomial i a) (monomial j b) = monomial (i + j + 1) (β.br a b) := by
  have h1 : brX β (monomial i a) = Polynomial.lsum fun j => mono (i + j + 1) ∘ₗ β.br a := by
    change Polynomial.sum _ _ = _
    exact Polynomial.sum_monomial_index _ _ (map_zero _)
  rw [h1]
  change Polynomial.sum _ _ = _
  exact Polynomial.sum_monomial_index _ _ (map_zero _)

lemma brX_skew (β : PoissonBracket k A) (x y : A[X]) : brX β x y = - brX β y x := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, neg_add]
  | monomial i a =>
    induction y using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, neg_add]
    | monomial j b =>
      rw [brX_mono, brX_mono, skew β a b, map_neg, add_comm i j]

/-- the `P_3` structure `{a, b} = ħ β(a, b)` -/
noncomputable def P3of (β : PoissonBracket k A) : P3Structure k A where
  br := brX β
  alt x := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, hp, hq, zero_add, add_zero]
      rw [brX_skew β p q]
      simp
    | monomial i a => rw [brX_mono, β.alt, map_zero]
  leibniz x y z := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]; ring
      | monomial j b =>
        induction z using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, mul_add, hp, hq]; ring
        | monomial l c =>
          simp only [Polynomial.monomial_mul_monomial, brX_mono, β.leibniz, map_add]
          congr 3 <;> ring
  jacobi x y z := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
      | monomial j b =>
        induction z using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]; ring
        | monomial l c =>
          simp only [brX_mono, β.jacobi a b c, map_add]
          congr 3 <;> ring
  linear x y := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, LinearMap.add_apply, hp, hq]
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | monomial j b =>
        rw [Polynomial.X_mul_monomial, brX_mono, brX_mono, Polynomial.X_mul_monomial]
        congr 1; ring
  degree i j a b := ⟨_, brX_mono β i j a b⟩

lemma X_C (a : A) : (X : A[X]) * C a = monomial 1 a := by
  rw [← Polynomial.monomial_zero_left, Polynomial.X_mul_monomial]

lemma P3of_C (β : PoissonBracket k A) (a b : A) :
    (P3of β).br (C a) (C b) = X * C (β.br a b) := by
  rw [X_C]
  exact brX_mono β 0 0 a b

lemma linear_pow (S : P3Structure k A) (n : ℕ) (x y : A[X]) :
    S.br (X ^ n * x) y = X ^ n * S.br x y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, S.linear, ih, mul_assoc]

lemma linear_pow' (S : P3Structure k A) (n : ℕ) (x y : A[X]) :
    S.br x (X ^ n * y) = X ^ n * S.br x y := by
  rw [skew S.toPoissonBracket, linear_pow, skew S.toPoissonBracket y x, mul_neg, neg_neg]

lemma P3.unique {S T : P3Structure k A} (h : ∀ a b, S.br (C a) (C b) = T.br (C a) (C b)) :
    S = T := by
  refine P3.ext' (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | monomial i a =>
    induction y using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial j b =>
      have e : ∀ (n : ℕ) (a : A), monomial n a = X ^ n * C a := fun n a => by
        rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
      rw [e, e, linear_pow, linear_pow, linear_pow', linear_pow', h]

/-- the linear part of a `P_3` structure -/
noncomputable def lin (S : P3Structure k A) : A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mk₂ k (fun a b => (S.br (mono 0 a) (mono 0 b)).coeff 1)
    (fun a b c => by rw [map_add, map_add, LinearMap.add_apply, Polynomial.coeff_add])
    (fun r a c => by rw [map_smul, map_smul, LinearMap.smul_apply, Polynomial.coeff_smul])
    (fun a b c => by rw [map_add, map_add, Polynomial.coeff_add])
    (fun r a c => by rw [map_smul, map_smul, Polynomial.coeff_smul])

lemma lin_eq (S : P3Structure k A) (a b : A) : S.br (C a) (C b) = X * C (lin S a b) := by
  obtain ⟨c, hc⟩ := S.degree 0 0 a b
  have h : lin S a b = c := by
    change (S.br (monomial 0 a) (monomial 0 b)).coeff 1 = c
    rw [hc]
    simp
  rw [h, X_C]
  exact hc

lemma X_C_inj {a b : A} (h : (X : A[X]) * C a = X * C b) : a = b := by
  rw [X_C, X_C] at h
  exact Polynomial.monomial_injective 1 h

lemma br_XC (S : P3Structure k A) (x y : A[X]) : S.br x (X * y) = X * S.br x y := by
  simpa using linear_pow' S 1 x y

noncomputable def PBof (S : P3Structure k A) : PoissonBracket k A where
  br := lin S
  alt a := by
    apply X_C_inj
    rw [← lin_eq, S.alt, map_zero, mul_zero]
  leibniz a b c := by
    apply X_C_inj
    rw [← lin_eq, map_mul, S.leibniz, lin_eq, lin_eq]
    simp only [map_add, map_mul]
    ring
  jacobi a b c := by
    apply X_C_inj
    have h := S.jacobi (C a) (C b) (C c)
    rw [lin_eq S b c, lin_eq S a b, lin_eq S a c, br_XC, br_XC, S.linear, lin_eq, lin_eq, lin_eq,
      ← mul_add] at h
    have hX : Function.Injective fun p : A[X] => X * p := by
      intro p q hpq
      ext n
      have := congrArg (fun r => coeff r (n + 1)) hpq
      simpa using this
    have := hX h
    rw [this, map_add, mul_add]

end poisson

end Aux45143

theorem OMA.solution : type_of% @OMA.S_mo_45143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ _ n m _ _ hnm j i Φ hd h hj
    exact Aux45143.part1 k V n m hnm j i Φ hd h hj
  · intro B _ _ ⟨i⟩ x y
    exact Aux45143.part2 B i x y
  · intro B _ a
    exact ⟨Aux45143.assoc_eq a, fun c => Aux45143.braid_eq a c⟩
  · intro k A _ _ _
    refine ⟨fun β => ⟨Aux45143.P3of β, Aux45143.P3of_C β, fun S hS => ?_⟩,
      fun S => ⟨Aux45143.PBof S, Aux45143.lin_eq S, fun β hβ => ?_⟩⟩
    · exact Aux45143.P3.unique fun a b => (hS a b).trans (Aux45143.P3of_C β a b).symm
    · refine Aux45143.PB.ext' (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
      exact Aux45143.X_C_inj ((hβ a b).symm.trans (Aux45143.lin_eq S a b))
