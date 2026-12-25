import OMAStatements.S_mo_152048
import Mathlib

open OMA.S_mo_152048

namespace OMA152048

lemma k0_ind {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {P : K0 Obj SES → Prop}
    (h0 : P 0) (hcl : ∀ A, P (cl Obj SES A)) (hneg : ∀ x, P x → P (-x))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : K0 Obj SES) : P x := by
  induction x using QuotientAddGroup.induction_on with
  | H g =>
    induction g using FreeAbelianGroup.induction_on with
    | zero => exact h0
    | of A => exact hcl A
    | neg a ha => exact hneg _ ha
    | add a b ha hb => exact hadd _ _ ha hb

lemma k0_hom_ext {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {G : Type u} [AddCommGroup G]
    {f g : K0 Obj SES →+ G} (h : ∀ A, f (cl Obj SES A) = g (cl Obj SES A)) : f = g := by
  apply AddMonoidHom.ext; intro x
  exact k0_ind (P := fun x => f x = g x)
    (by rw [map_zero, map_zero]) h
    (fun y hy => by rw [map_neg, map_neg, hy])
    (fun y z hy hz => by rw [map_add, map_add, hy, hz]) x

lemma k0_ses {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {A B C : Obj} (h : SES A B C) :
    cl Obj SES B = cl Obj SES A + cl Obj SES C := by
  have hmem : FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C ∈ k0Rel Obj SES :=
    AddSubgroup.subset_closure ⟨A, B, C, h, rfl⟩
  have hz : QuotientAddGroup.mk (s := k0Rel Obj SES)
      (FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  simp only [QuotientAddGroup.mk_sub] at hz
  change cl Obj SES B - cl Obj SES A - cl Obj SES C = 0 at hz
  rw [sub_eq_zero] at hz
  exact eq_add_of_sub_eq' hz

lemma k0_lift_exists {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {G : Type u} [AddCommGroup G]
    (f : Obj → G) (hf : ∀ A B C, SES A B C → f B = f A + f C) :
    ∃! Φ : K0 Obj SES →+ G, ∀ A : Obj, Φ (cl Obj SES A) = f A := by
  let g0 : FreeAbelianGroup Obj →+ G := FreeAbelianGroup.lift f
  have hker : k0Rel Obj SES ≤ g0.ker := by
    rw [k0Rel, AddSubgroup.closure_le]
    rintro _ ⟨A, B, C, h, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
    simp only [g0, FreeAbelianGroup.lift_apply_of]
    rw [hf A B C h]; abel
  let Φ : K0 Obj SES →+ G := QuotientAddGroup.lift (k0Rel Obj SES) g0 hker
  refine ⟨Φ, fun A => ?_, fun Φ' hΦ' => k0_hom_ext fun A => by
    rw [hΦ' A]; symm; change g0 (FreeAbelianGroup.of A) = f A; simp [g0]⟩
  change g0 (FreeAbelianGroup.of A) = f A
  simp [g0]

-- Pure helper with NO `Ring` class in scope: extracts canonical-`+`/`0`/`-` laws from a `Ring`
-- whose `toAddCommGroup` equals the canonical `QuotientAddGroup` instance.
structure RingOps {α : Type u} (g : AddCommGroup α) (m : α → α → α) : Prop where
  ld : ∀ a b c, m a (g.add b c) = g.add (m a b) (m a c)
  rd : ∀ a b c, m (g.add a b) c = g.add (m a c) (m b c)
  zl : ∀ a, m g.zero a = g.zero
  zr : ∀ a, m a g.zero = g.zero
  nl : ∀ a b, m (g.neg a) b = g.neg (m a b)
  nr : ∀ a b, m a (g.neg b) = g.neg (m a b)

lemma ringOps_of_eq {α : Type u} {g : AddCommGroup α} (R : Ring α) (hR : R.toAddCommGroup = g) :
    RingOps g R.mul := by
  have hld : ∀ a b c, R.mul a (g.add b c) = g.add (R.mul a b) (R.mul a c) := fun a b c => by
    have h := R.left_distrib a b c
    change R.mul a (R.toAddCommGroup.add b c) = R.toAddCommGroup.add (R.mul a b) (R.mul a c) at h
    rwa [hR] at h
  have hrd : ∀ a b c, R.mul (g.add a b) c = g.add (R.mul a c) (R.mul b c) := fun a b c => by
    have h := R.right_distrib a b c
    change R.mul (R.toAddCommGroup.add a b) c = R.toAddCommGroup.add (R.mul a c) (R.mul b c) at h
    rwa [hR] at h
  have hzl : ∀ a, R.mul g.zero a = g.zero := fun a => by
    have h := R.zero_mul a
    change R.mul R.toAddCommGroup.zero a = R.toAddCommGroup.zero at h
    rwa [hR] at h
  have hzr : ∀ a, R.mul a g.zero = g.zero := fun a => by
    have h := R.mul_zero a
    change R.mul a R.toAddCommGroup.zero = R.toAddCommGroup.zero at h
    rwa [hR] at h
  have hnr : ∀ a b, R.mul a (g.neg b) = g.neg (R.mul a b) := fun a b => by
    have h : R.mul a (R.toAddCommGroup.neg b) = R.toAddCommGroup.neg (R.mul a b) := by
      letI := R; exact mul_neg a b
    rwa [hR] at h
  have hnl : ∀ a b, R.mul (g.neg a) b = g.neg (R.mul a b) := fun a b => by
    have h : R.mul (R.toAddCommGroup.neg a) b = R.toAddCommGroup.neg (R.mul a b) := by
      letI := R; exact neg_mul a b
    rwa [hR] at h
  exact ⟨hld, hrd, hzl, hzr, hnl, hnr⟩

-- Pure helper with NO `Ring` in scope: uniqueness of bi-additive multiplication from generators.
lemma biadd_eq_of_gen {Obj : Type u} {SES : Obj → Obj → Obj → Prop}
    (m₁ m₂ : K0 Obj SES → K0 Obj SES → K0 Obj SES)
    (h₁ : RingOps (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)) m₁)
    (h₂ : RingOps (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)) m₂)
    (hgen : ∀ A B : Obj, m₁ (cl Obj SES A) (cl Obj SES B) = m₂ (cl Obj SES A) (cl Obj SES B)) :
    ∀ x y : K0 Obj SES, m₁ x y = m₂ x y := by
  intro x y
  exact k0_ind (P := fun x => m₁ x y = m₂ x y)
    (by rw [show (0 : K0 Obj SES) = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).zero from rfl, h₁.zl, h₂.zl])
    (fun A => k0_ind (P := fun y => m₁ (cl Obj SES A) y = m₂ (cl Obj SES A) y)
      (by rw [show (0 : K0 Obj SES) = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).zero from rfl, h₁.zr, h₂.zr])
      (hgen A)
      (fun w hw => by rw [show -w = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg w from rfl, h₁.nr, h₂.nr]; exact congrArg Neg.neg hw)
      (fun w₁ w₂ ha hb => by rw [show w₁ + w₂ = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add w₁ w₂ from rfl, h₁.ld, h₂.ld]; exact congrArg₂ HAdd.hAdd ha hb) y)
    (fun v hv => by rw [show -v = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg v from rfl, h₁.nl, h₂.nl]; exact congrArg Neg.neg hv)
    (fun v₁ v₂ ha hb => by rw [show v₁ + v₂ = (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add v₁ v₂ from rfl, h₁.rd, h₂.rd]; exact congrArg₂ HAdd.hAdd ha hb) x

-- Pure helper with NO `Ring` in scope: AddMonoidHom preserves mul if it does on generators.
lemma hom_map_mul_of_gen {Obj₁ : Type u} {SES₁ : Obj₁ → Obj₁ → Obj₁ → Prop}
    {G₂ : Type u} (g₂ : AddCommGroup G₂)
    (m₁ : K0 Obj₁ SES₁ → K0 Obj₁ SES₁ → K0 Obj₁ SES₁)
    (m₂ : G₂ → G₂ → G₂)
    (h₁ : RingOps (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)) m₁)
    (h₂ : RingOps g₂ m₂)
    (φ : K0 Obj₁ SES₁ → G₂)
    (hφ0 : φ (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)).zero = g₂.zero)
    (hφn : ∀ x, φ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)).neg x) = g₂.neg (φ x))
    (hφa : ∀ x y, φ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)).add x y) = g₂.add (φ x) (φ y))
    (hgen : ∀ A B : Obj₁, φ (m₁ (cl Obj₁ SES₁ A) (cl Obj₁ SES₁ B)) = m₂ (φ (cl Obj₁ SES₁ A)) (φ (cl Obj₁ SES₁ B))) :
    ∀ x y : K0 Obj₁ SES₁, φ (m₁ x y) = m₂ (φ x) (φ y) := by
  intro x y
  let g₁ := QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)
  exact k0_ind (P := fun x => φ (m₁ x y) = m₂ (φ x) (φ y))
    (by
      have hz1 : m₁ g₁.zero y = g₁.zero := h₁.zl y
      have hz2 : m₂ g₂.zero (φ y) = g₂.zero := h₂.zl (φ y)
      change φ (m₁ g₁.zero y) = m₂ (φ g₁.zero) (φ y)
      rw [hz1, hφ0, hz2])
    (fun A => k0_ind (P := fun y => φ (m₁ (cl Obj₁ SES₁ A) y) = m₂ (φ (cl Obj₁ SES₁ A)) (φ y))
      (by
        have hz1 : m₁ (cl Obj₁ SES₁ A) g₁.zero = g₁.zero := h₁.zr _
        have hz2 : m₂ (φ (cl Obj₁ SES₁ A)) g₂.zero = g₂.zero := h₂.zr _
        change φ (m₁ (cl Obj₁ SES₁ A) g₁.zero) = m₂ (φ (cl Obj₁ SES₁ A)) (φ g₁.zero)
        rw [hz1, hφ0, hz2])
      (hgen A)
      (fun w hw => by
        have hn1 : m₁ (cl Obj₁ SES₁ A) (g₁.neg w) = g₁.neg (m₁ (cl Obj₁ SES₁ A) w) := h₁.nr _ w
        have hn2 : m₂ (φ (cl Obj₁ SES₁ A)) (g₂.neg (φ w)) = g₂.neg (m₂ (φ (cl Obj₁ SES₁ A)) (φ w)) := h₂.nr _ (φ w)
        change φ (m₁ (cl Obj₁ SES₁ A) (g₁.neg w)) = m₂ (φ (cl Obj₁ SES₁ A)) (φ (g₁.neg w))
        rw [hn1, hφn, hw, hφn, hn2])
      (fun w₁ w₂ ha hb => by
        have ha1 : m₁ (cl Obj₁ SES₁ A) (g₁.add w₁ w₂) = g₁.add (m₁ (cl Obj₁ SES₁ A) w₁) (m₁ (cl Obj₁ SES₁ A) w₂) := h₁.ld _ w₁ w₂
        have ha2 : m₂ (φ (cl Obj₁ SES₁ A)) (g₂.add (φ w₁) (φ w₂)) = g₂.add (m₂ (φ (cl Obj₁ SES₁ A)) (φ w₁)) (m₂ (φ (cl Obj₁ SES₁ A)) (φ w₂)) := h₂.ld _ (φ w₁) (φ w₂)
        change φ (m₁ (cl Obj₁ SES₁ A) (g₁.add w₁ w₂)) = m₂ (φ (cl Obj₁ SES₁ A)) (φ (g₁.add w₁ w₂))
        rw [ha1, hφa, ha, hb, hφa, ha2]) y)
    (fun v hv => by
      have hn1 : m₁ (g₁.neg v) y = g₁.neg (m₁ v y) := h₁.nl v y
      have hn2 : m₂ (g₂.neg (φ v)) (φ y) = g₂.neg (m₂ (φ v) (φ y)) := h₂.nl (φ v) (φ y)
      change φ (m₁ (g₁.neg v) y) = m₂ (φ (g₁.neg v)) (φ y)
      rw [hn1, hφn, hv, hφn, hn2])
    (fun v₁ v₂ ha hb => by
      have ha1 : m₁ (g₁.add v₁ v₂) y = g₁.add (m₁ v₁ y) (m₁ v₂ y) := h₁.rd v₁ v₂ y
      have ha2 : m₂ (g₂.add (φ v₁) (φ v₂)) (φ y) = g₂.add (m₂ (φ v₁) (φ y)) (m₂ (φ v₂) (φ y)) := h₂.rd (φ v₁) (φ v₂) (φ y)
      change φ (m₁ (g₁.add v₁ v₂) y) = m₂ (φ (g₁.add v₁ v₂)) (φ y)
      rw [ha1, hφa, ha, hb, hφa, ha2]) x

lemma eq_of_k0_add {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {G : Type u}
    (gG : AddCommGroup G) (f₁ f₂ : K0 Obj SES → G)
    (h10 : f₁ (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).zero = gG.zero)
    (h20 : f₂ (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).zero = gG.zero)
    (h1n : ∀ x, f₁ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg x) = gG.neg (f₁ x))
    (h2n : ∀ x, f₂ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg x) = gG.neg (f₂ x))
    (h1a : ∀ x y, f₁ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add x y) = gG.add (f₁ x) (f₁ y))
    (h2a : ∀ x y, f₂ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add x y) = gG.add (f₂ x) (f₂ y))
    (hgen : ∀ A, f₁ (cl Obj SES A) = f₂ (cl Obj SES A)) :
    ∀ x, f₁ x = f₂ x := fun x =>
  k0_ind (P := fun x => f₁ x = f₂ x) (h10.trans h20.symm) hgen
    (fun y hy => by
      change f₁ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg y) =
        f₂ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg y)
      rw [h1n, h2n, hy])
    (fun y z hy hz => by
      change f₁ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add y z) =
        f₂ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add y z)
      rw [h1a, h2a, hy, hz]) x

lemma k0_lift_fn {Obj : Type u} {SES : Obj → Obj → Obj → Prop} {G : Type u}
    (gG : AddCommGroup G) (f : Obj → G)
    (hf : ∀ A B C, SES A B C → f B = gG.add (f A) (f C)) :
    ∃ φ : K0 Obj SES → G,
      φ (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).zero = gG.zero ∧
      (∀ x, φ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).neg x) = gG.neg (φ x)) ∧
      (∀ x y, φ ((QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)).add x y) = gG.add (φ x) (φ y)) ∧
      (∀ A, φ (cl Obj SES A) = f A) := by
  letI := gG
  obtain ⟨Φ, hΦ, _⟩ := k0_lift_exists f hf
  exact ⟨Φ, Φ.map_zero, fun x => map_neg Φ x, Φ.map_add, hΦ⟩

lemma part1 (Obj : Type u) (SES : Obj → Obj → Obj → Prop) :
    (∀ A B C : Obj, SES A B C → cl Obj SES B = cl Obj SES A + cl Obj SES C) ∧
    (∀ (G : Type u) [AddCommGroup G] (f : Obj → G),
      (∀ A B C : Obj, SES A B C → f B = f A + f C) →
      ∃! Φ : K0 Obj SES →+ G, ∀ A : Obj, Φ (cl Obj SES A) = f A) ∧
    (∀ (m₁ m₂ : K0 Obj SES →+ (K0 Obj SES →+ K0 Obj SES)),
      (∀ A B : Obj, m₁ (cl Obj SES A) (cl Obj SES B) = m₂ (cl Obj SES A) (cl Obj SES B)) →
      m₁ = m₂) := by
  refine ⟨fun _ _ _ h => k0_ses h, fun _ _ f hf => k0_lift_exists f hf, fun m₁ m₂ hm => ?_⟩
  apply k0_hom_ext; intro A
  apply k0_hom_ext; intro B
  exact hm A B

lemma part2 (Obj : Type u) (SES : Obj → Obj → Obj → Prop) (mul : Obj → Obj → Obj) (unitObj : Obj)
    (hbi : IsBiExact Obj SES mul)
    (hassoc : ∀ A B C : Obj, cl Obj SES (mul (mul A B) C) = cl Obj SES (mul A (mul B C)))
    (hlone : ∀ A : Obj, cl Obj SES (mul unitObj A) = cl Obj SES A)
    (hrone : ∀ A : Obj, cl Obj SES (mul A unitObj) = cl Obj SES A) :
    ∃ (R : Ring (K0 Obj SES)),
      R.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES) ∧
      R.one = cl Obj SES unitObj ∧
      (∀ A B : Obj, R.mul (cl Obj SES A) (cl Obj SES B) = cl Obj SES (mul A B)) ∧
      (∀ (R' : Ring (K0 Obj SES)),
        R'.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES) →
        R'.one = cl Obj SES unitObj →
        (∀ A B : Obj, R'.mul (cl Obj SES A) (cl Obj SES B) = cl Obj SES (mul A B)) →
        (∀ x y : K0 Obj SES, R'.mul x y = R.mul x y)) ∧
      ((∀ A B : Obj, cl Obj SES (mul A B) = cl Obj SES (mul B A)) →
        ∀ x y : K0 Obj SES, R.mul x y = R.mul y x) := by
  let leftEx := fun A => k0_lift_exists (fun B => cl Obj SES (mul A B))
    (fun B₁ B₂ B₃ h => k0_ses (hbi.2 A B₁ B₂ B₃ h))
  let leftHom : Obj → (K0 Obj SES →+ K0 Obj SES) := fun A => (leftEx A).choose
  have hleft : ∀ A B, leftHom A (cl Obj SES B) = cl Obj SES (mul A B) := fun A =>
    (leftEx A).choose_spec.1
  let mulEx := k0_lift_exists leftHom (fun A₁ A₂ A₃ h => k0_hom_ext fun B => by
    simp only [AddMonoidHom.add_apply, hleft]
    exact k0_ses (hbi.1 A₁ A₂ A₃ B h))
  let mulHom : K0 Obj SES →+ (K0 Obj SES →+ K0 Obj SES) := mulEx.choose
  have hmul : ∀ A B, mulHom (cl Obj SES A) (cl Obj SES B) = cl Obj SES (mul A B) := fun A B => by
    rw [mulEx.choose_spec.1 A, hleft A B]
  let oneEl : K0 Obj SES := cl Obj SES unitObj
  have hmul_assoc : ∀ x y z, mulHom (mulHom x y) z = mulHom x (mulHom y z) := fun x y z =>
    k0_ind (P := fun x => mulHom (mulHom x y) z = mulHom x (mulHom y z))
      (by simp)
      (fun A => k0_ind (P := fun y => mulHom (mulHom (cl Obj SES A) y) z = mulHom (cl Obj SES A) (mulHom y z))
        (by simp)
        (fun B => k0_ind (P := fun z => mulHom (mulHom (cl Obj SES A) (cl Obj SES B)) z = mulHom (cl Obj SES A) (mulHom (cl Obj SES B) z))
          (by simp)
          (fun C => by rw [hmul A B, hmul (mul A B) C, hmul B C, hmul A (mul B C)]; exact hassoc A B C)
          (fun w hw => by rw [map_neg, map_neg, map_neg, hw])
          (fun w₁ w₂ h1 h2 => by rw [map_add, map_add, map_add, h1, h2]) z)
        (fun v hv => by rw [map_neg, map_neg, AddMonoidHom.neg_apply, map_neg, AddMonoidHom.neg_apply, map_neg, hv])
        (fun v₁ v₂ h1 h2 => by rw [map_add, map_add, AddMonoidHom.add_apply, map_add, AddMonoidHom.add_apply, map_add, h1, h2]) y)
      (fun u hu => by rw [map_neg mulHom u, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_neg mulHom, AddMonoidHom.neg_apply, hu])
      (fun u₁ u₂ h1 h2 => by rw [map_add mulHom u₁ u₂, AddMonoidHom.add_apply, AddMonoidHom.add_apply, map_add mulHom, AddMonoidHom.add_apply, h1, h2]) x
  let R : Ring (K0 Obj SES) :=
    { toAddCommGroup := inferInstance
      mul := fun x y => mulHom x y
      one := oneEl
      left_distrib := fun x y z => (mulHom x).map_add y z
      right_distrib := fun x y z => by
        change (mulHom (x + y)) z = mulHom x z + mulHom y z
        rw [map_add, AddMonoidHom.add_apply]
      zero_mul := fun x => by change mulHom 0 x = 0; simp
      mul_zero := fun x => (mulHom x).map_zero
      mul_assoc := hmul_assoc
      one_mul := fun x => k0_ind (P := fun x => mulHom oneEl x = x)
        (by simp)
        (fun A => by change mulHom (cl Obj SES unitObj) (cl Obj SES A) = cl Obj SES A; rw [hmul]; exact hlone A)
        (fun y hy => by rw [map_neg, hy])
        (fun y z hy hz => by rw [map_add, hy, hz]) x
      mul_one := fun x => k0_ind (P := fun x => mulHom x oneEl = x)
        (by simp)
        (fun A => by change mulHom (cl Obj SES A) (cl Obj SES unitObj) = cl Obj SES A; rw [hmul]; exact hrone A)
        (fun y hy => by rw [map_neg, AddMonoidHom.neg_apply, hy])
        (fun y z hy hz => by rw [map_add, AddMonoidHom.add_apply, hy, hz]) x }
  have hRops : RingOps (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)) R.mul :=
    ringOps_of_eq R rfl
  refine ⟨R, rfl, rfl, hmul, fun R' hR'add _ hm' => ?_, fun hcomm x y => ?_⟩
  · exact biadd_eq_of_gen R'.mul R.mul (ringOps_of_eq R' hR'add) hRops fun A B => by
      rw [hm' A B]; exact (hmul A B).symm
  · have hflip : RingOps (QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj SES)) (fun a b => R.mul b a) :=
      ⟨fun a b c => hRops.rd b c a, fun a b c => hRops.ld c a b,
       fun a => hRops.zr a, fun a => hRops.zl a,
       fun a b => hRops.nr b a, fun a b => hRops.nl b a⟩
    exact biadd_eq_of_gen R.mul (fun a b => R.mul b a) hRops hflip (fun A B => by
      change mulHom (cl Obj SES A) (cl Obj SES B) = mulHom (cl Obj SES B) (cl Obj SES A)
      rw [hmul A B, hmul B A, hcomm A B]) x y

lemma part3 (Obj₁ Obj₂ : Type u)
    (SES₁ : Obj₁ → Obj₁ → Obj₁ → Prop) (SES₂ : Obj₂ → Obj₂ → Obj₂ → Prop)
    (R₁ : Ring (K0 Obj₁ SES₁)) (R₂ : Ring (K0 Obj₂ SES₂))
    (mul₁ : Obj₁ → Obj₁ → Obj₁) (mul₂ : Obj₂ → Obj₂ → Obj₂) (u₁ : Obj₁) (u₂ : Obj₂)
    (hR₁ : R₁.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁))
    (hR₂ : R₂.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₂ SES₂))
    (hu₁ : R₁.one = cl Obj₁ SES₁ u₁)
    (hm₁ : ∀ A B, R₁.mul (cl Obj₁ SES₁ A) (cl Obj₁ SES₁ B) = cl Obj₁ SES₁ (mul₁ A B))
    (hu₂ : R₂.one = cl Obj₂ SES₂ u₂)
    (hm₂ : ∀ A B, R₂.mul (cl Obj₂ SES₂ A) (cl Obj₂ SES₂ B) = cl Obj₂ SES₂ (mul₂ A B))
    (F : Obj₁ → Obj₂) (hFses : ∀ A B C, SES₁ A B C → SES₂ (F A) (F B) (F C))
    (hFu : cl Obj₂ SES₂ (F u₁) = cl Obj₂ SES₂ u₂)
    (hFm : ∀ A B, cl Obj₂ SES₂ (F (mul₁ A B)) = cl Obj₂ SES₂ (mul₂ (F A) (F B))) :
    ∃! Φ : @RingHom (K0 Obj₁ SES₁) (K0 Obj₂ SES₂) R₁.toNonAssocSemiring R₂.toNonAssocSemiring,
      ∀ A, Φ (cl Obj₁ SES₁ A) = cl Obj₂ SES₂ (F A) := by
  have h1ops := ringOps_of_eq R₁ hR₁
  have h2ops := ringOps_of_eq R₂ hR₂
  let g₁ := QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₁ SES₁)
  let g₂ := QuotientAddGroup.Quotient.addCommGroup (k0Rel Obj₂ SES₂)
  obtain ⟨φ, hφ0, hφn, hφa, hφ⟩ := k0_lift_fn g₂ (fun A => cl Obj₂ SES₂ (F A))
    (fun A B C h => k0_ses (hFses A B C h))
  have hΦ_mul : ∀ x y, φ (R₁.mul x y) = R₂.mul (φ x) (φ y) :=
    hom_map_mul_of_gen g₂ R₁.mul R₂.mul h1ops h2ops φ hφ0 hφn hφa
      (fun A B => by
        rw [hm₁ A B, hφ, hFm A B, ← hm₂, ← hφ A, ← hφ B])
  let Φ : @RingHom (K0 Obj₁ SES₁) (K0 Obj₂ SES₂) R₁.toNonAssocSemiring R₂.toNonAssocSemiring :=
    { toFun := φ
      map_one' := by
        change φ R₁.one = R₂.one
        rw [hu₁, hφ u₁, hFu, ← hu₂]
      map_mul' := hΦ_mul
      map_zero' := by
        change φ R₁.toAddCommGroup.zero = R₂.toAddCommGroup.zero
        rw [hR₁, hR₂]; exact hφ0
      map_add' := fun x y => by
        change φ (R₁.toAddCommGroup.add x y) = R₂.toAddCommGroup.add (φ x) (φ y)
        rw [hR₁, hR₂]; exact hφa x y }
  refine ⟨Φ, hφ, fun Φ' hΦ' => ?_⟩
  have hΦ'0 : Φ'.toFun g₁.zero = g₂.zero := by
    have h : Φ'.toFun R₁.toAddCommGroup.zero = R₂.toAddCommGroup.zero := Φ'.map_zero'
    rwa [hR₁, hR₂] at h
  have hΦ'a : ∀ x y, Φ'.toFun (g₁.add x y) = g₂.add (Φ'.toFun x) (Φ'.toFun y) := fun x y => by
    have h : Φ'.toFun (R₁.toAddCommGroup.add x y) = R₂.toAddCommGroup.add (Φ'.toFun x) (Φ'.toFun y) :=
      Φ'.map_add' x y
    rwa [hR₁, hR₂] at h
  have hΦ'n : ∀ x, Φ'.toFun (g₁.neg x) = g₂.neg (Φ'.toFun x) := fun x =>
    @eq_neg_of_add_eq_zero_left _ g₂.toSubtractionMonoid _ _
      (((hΦ'a (g₁.neg x) x).symm.trans (congrArg Φ'.toFun (g₁.neg_add_cancel x))).trans hΦ'0)
  have hfun : ∀ x, Φ'.toFun x = φ x :=
    eq_of_k0_add g₂ Φ'.toFun φ hΦ'0 hφ0 hΦ'n hφn hΦ'a hφa (fun A => (hΦ' A).trans (hφ A).symm)
  exact @RingHom.ext _ _ R₁.toNonAssocSemiring R₂.toNonAssocSemiring Φ' Φ hfun

lemma build_nat_equiv :
    ∃ e : K0.{0} ℕ (fun a b c => b = a + c) ≃+ ℤ,
      (∀ n : ℕ, e (cl.{0} ℕ (fun a b c => b = a + c) n) = n) ∧
      e (QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} ℕ (fun a b c => b = a + c))).zero = 0 ∧
      (∀ x, e ((QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} ℕ (fun a b c => b = a + c))).neg x) = -e x) ∧
      (∀ x y, e ((QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} ℕ (fun a b c => b = a + c))).add x y) = e x + e y) := by
  let SESn : ℕ → ℕ → ℕ → Prop := fun a b c => b = a + c
  obtain ⟨φ, hφ, _⟩ := k0_lift_exists (SES := SESn) (fun n : ℕ => (n : ℤ))
    (fun a b c h => by rw [h, Nat.cast_add])
  let ψ : ℤ →+ K0 ℕ SESn := zmultiplesHom _ (cl ℕ SESn 1)
  have hcl_nat : ∀ n : ℕ, cl ℕ SESn n = n • cl ℕ SESn 1 := fun n => by
    induction n with
    | zero =>
      have h0 : cl ℕ SESn 0 = cl ℕ SESn 0 + cl ℕ SESn 0 := k0_ses (by rfl : SESn 0 0 0)
      simpa using (left_eq_add.mp h0)
    | succ n ih =>
      rw [k0_ses (rfl : SESn n (n + 1) 1), ih, succ_nsmul]
  let e : K0 ℕ SESn ≃+ ℤ :=
    { toFun := φ
      invFun := ψ
      map_add' := φ.map_add
      left_inv := k0_ind (P := fun x => ψ (φ x) = x) (by simp)
        (fun n => by rw [hφ n]; change (n : ℤ) • cl ℕ SESn 1 = cl ℕ SESn n; rw [natCast_zsmul, ← hcl_nat])
        (fun x hx => by simp [map_neg, hx])
        (fun x y hx hy => by simp [map_add, hx, hy])
      right_inv := fun z => by
        change φ (z • cl ℕ SESn 1) = z
        rw [map_zsmul, hφ 1, Nat.cast_one, zsmul_one]
        rfl }
  exact ⟨e, hφ, e.map_zero, e.map_neg, e.map_add⟩

lemma part4 :
    ∃ (Rnat : Ring (K0.{0} ℕ (fun a b c => b = a + c)))
      (e : K0.{0} ℕ (fun a b c => b = a + c) ≃+ ℤ),
      Rnat.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} ℕ (fun a b c => b = a + c)) ∧
      Rnat.one = cl.{0} ℕ (fun a b c => b = a + c) 1 ∧
      (∀ a b, Rnat.mul (cl.{0} ℕ (fun a b c => b = a + c) a) (cl.{0} ℕ (fun a b c => b = a + c) b) =
        cl.{0} ℕ (fun a b c => b = a + c) (a * b)) ∧
      (∀ n : ℕ, e (cl.{0} ℕ (fun a b c => b = a + c) n) = n) ∧
      (∀ x y, e (Rnat.mul x y) = e x * e y) := by
  let SESn : ℕ → ℕ → ℕ → Prop := fun a b c => b = a + c
  obtain ⟨e, he, he0, hen, hea⟩ := build_nat_equiv
  obtain ⟨Rnat, hRadd, hu, hm, _, _⟩ := part2 ℕ SESn (· * ·) 1
    ⟨fun a₁ a₂ a₃ b h => by dsimp only [SESn] at h ⊢; rw [h, add_mul],
     fun a b₁ b₂ b₃ h => by dsimp only [SESn] at h ⊢; rw [h, mul_add]⟩
    (fun a b c => by rw [mul_assoc])
    (fun a => by rw [one_mul])
    (fun a => by rw [mul_one])
  have hmul_e : ∀ x y, e.toFun (Rnat.mul x y) = e.toFun x * e.toFun y :=
    hom_map_mul_of_gen inferInstance Rnat.mul (· * ·)
      (ringOps_of_eq Rnat hRadd) (ringOps_of_eq (inferInstance : Ring ℤ) rfl)
      e.toFun he0 hen hea
      (fun a b => by
        change e (Rnat.mul (cl ℕ SESn a) (cl ℕ SESn b)) = e (cl ℕ SESn a) * e (cl ℕ SESn b)
        rw [hm a b, he (a * b), he a, he b, Nat.cast_mul])
  let e' : @AddEquiv (K0.{0} ℕ SESn) ℤ Rnat.toAddCommGroup.toAdd Int.instAdd :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := fun x y => by
        change e.toFun (Rnat.toAddCommGroup.add x y) = e.toFun x + e.toFun y
        rw [hRadd]; exact hea x y }
  exact ⟨Rnat, e', hRadd, hu, hm, he, hmul_e⟩

lemma build_c2_equiv :
    ∃ e : K0.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) ≃+ RepC2,
      (∀ p : ℕ × ℕ, e (cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) p) = ⟨p.1, p.2⟩) ∧
      e (QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2))).zero = 0 ∧
      (∀ x, e ((QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2))).neg x) = -e x) ∧
      (∀ x y, e ((QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2))).add x y) = e x + e y) := by
  let SESc : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2
  obtain ⟨φ, hφ, _⟩ := k0_lift_exists (SES := SESc) (fun p : ℕ × ℕ => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : RepC2))
    (fun a b c h => by
      obtain ⟨h1, h2⟩ := h
      change (⟨(b.1 : ℤ), (b.2 : ℤ)⟩ : RepC2) = ⟨(a.1 : ℤ) + (c.1 : ℤ), (a.2 : ℤ) + (c.2 : ℤ)⟩
      rw [h1, h2, Nat.cast_add, Nat.cast_add])
  let ψ : RepC2 →+ K0 (ℕ × ℕ) SESc :=
    { toFun := fun r => r.even • cl (ℕ × ℕ) SESc (1, 0) + r.odd • cl (ℕ × ℕ) SESc (0, 1)
      map_zero' := by
        change (0 : ℤ) • cl (ℕ × ℕ) SESc (1, 0) + (0 : ℤ) • cl (ℕ × ℕ) SESc (0, 1) = 0
        rw [zero_smul, zero_smul, add_zero]
      map_add' := fun a b => by
        change (a.even + b.even) • _ + (a.odd + b.odd) • _ = _
        rw [add_smul, add_smul]; abel }
  have hcl_p : ∀ p : ℕ × ℕ,
      cl (ℕ × ℕ) SESc p = p.1 • cl (ℕ × ℕ) SESc (1, 0) + p.2 • cl (ℕ × ℕ) SESc (0, 1) := by
    intro ⟨a, b⟩
    have h0 : cl (ℕ × ℕ) SESc (0, 0) = 0 :=
      left_eq_add.mp (k0_ses (⟨rfl, rfl⟩ : SESc (0, 0) (0, 0) (0, 0)))
    have h10 : ∀ n : ℕ, cl (ℕ × ℕ) SESc (n, 0) = n • cl (ℕ × ℕ) SESc (1, 0) := fun n => by
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [k0_ses (⟨rfl, rfl⟩ : SESc (n, 0) (n + 1, 0) (1, 0)), ih, succ_nsmul]
    have h01 : ∀ n : ℕ, cl (ℕ × ℕ) SESc (0, n) = n • cl (ℕ × ℕ) SESc (0, 1) := fun n => by
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [k0_ses (⟨rfl, rfl⟩ : SESc (0, n) (0, n + 1) (0, 1)), ih, succ_nsmul]
    rw [k0_ses (⟨by simp, by simp⟩ : SESc (a, 0) (a, b) (0, b)), h10 a, h01 b]
  have hzsmulC : ∀ (z : ℤ) (x : RepC2), z • x = ⟨z * x.even, z * x.odd⟩ := fun z x => by
    induction z using Int.induction_on with
    | zero => exact congrArg₂ RepC2.mk (by simp) (by simp)
    | succ n ih =>
      have : (n + 1 : ℤ) • x = (n : ℤ) • x + x := by rw [add_smul, one_smul]
      rw [this, ih]
      exact congrArg₂ RepC2.mk (by change (n : ℤ) * x.even + x.even = (n + 1) * x.even; ring)
        (by change (n : ℤ) * x.odd + x.odd = (n + 1) * x.odd; ring)
    | pred n ih =>
      have : (-n - 1 : ℤ) • x = (-n : ℤ) • x + -x := by rw [sub_smul, one_smul, sub_eq_add_neg]
      rw [this, ih]
      exact congrArg₂ RepC2.mk (by change (-n : ℤ) * x.even + -x.even = (-n - 1) * x.even; ring)
        (by change (-n : ℤ) * x.odd + -x.odd = (-n - 1) * x.odd; ring)
  let e : K0 (ℕ × ℕ) SESc ≃+ RepC2 :=
    { toFun := φ
      invFun := ψ
      map_add' := φ.map_add
      left_inv := k0_ind (P := fun x => ψ (φ x) = x) (by simp)
        (fun p => by
          rw [hφ p]
          change (p.1 : ℤ) • cl (ℕ × ℕ) SESc (1, 0) + (p.2 : ℤ) • cl (ℕ × ℕ) SESc (0, 1) =
            cl (ℕ × ℕ) SESc p
          rw [natCast_zsmul, natCast_zsmul, ← hcl_p p])
        (fun x hx => by simp [map_neg, hx])
        (fun x y hx hy => by simp [map_add, hx, hy])
      right_inv := fun ⟨ev, od⟩ => by
        change φ (ev • cl (ℕ × ℕ) SESc (1, 0) + od • cl (ℕ × ℕ) SESc (0, 1)) = ⟨ev, od⟩
        rw [map_add, map_zsmul, map_zsmul, hφ (1, 0), hφ (0, 1), hzsmulC, hzsmulC]
        exact congrArg₂ RepC2.mk (by change ev * 1 + od * 0 = ev; ring)
          (by change ev * 0 + od * 1 = od; ring) }
  exact ⟨e, hφ, e.map_zero, e.map_neg, e.map_add⟩

lemma part5 :
    ∃ (Rc2 : Ring (K0.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2)))
      (e : K0.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) ≃+ RepC2),
      Rc2.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2)) ∧
      Rc2.one = cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) (1, 0) ∧
      (∀ p q, Rc2.mul (cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) p)
          (cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) q) =
        cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2)
          (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)) ∧
      (∀ p : ℕ × ℕ, e (cl.{0} (ℕ × ℕ) (fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2) p) = ⟨p.1, p.2⟩) ∧
      (∀ x y, e (Rc2.mul x y) = e x * e y) := by
  let SESc : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun a b c => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2
  let mulC : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) := fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)
  obtain ⟨e, he, he0, hen, hea⟩ := build_c2_equiv
  obtain ⟨Rc2, hRc2add, hu, hm, _, _⟩ := part2 (ℕ × ℕ) SESc mulC (1, 0)
    ⟨fun a₁ a₂ a₃ b ⟨h1, h2⟩ => ⟨by dsimp [mulC]; rw [h1, h2]; ring, by dsimp [mulC]; rw [h1, h2]; ring⟩,
     fun a b₁ b₂ b₃ ⟨h1, h2⟩ => ⟨by dsimp [mulC]; rw [h1, h2]; ring, by dsimp [mulC]; rw [h1, h2]; ring⟩⟩
    (fun a b c => congrArg (cl (ℕ × ℕ) SESc) (Prod.ext (by dsimp [mulC]; ring) (by dsimp [mulC]; ring)))
    (fun a => congrArg (cl (ℕ × ℕ) SESc) (Prod.ext (by dsimp [mulC]; ring) (by dsimp [mulC]; ring)))
    (fun a => congrArg (cl (ℕ × ℕ) SESc) (Prod.ext (by dsimp [mulC]; ring) (by dsimp [mulC]; ring)))
  have hmul_e : ∀ x y, e.toFun (Rc2.mul x y) = e.toFun x * e.toFun y :=
    hom_map_mul_of_gen inferInstance Rc2.mul (· * ·)
      (ringOps_of_eq Rc2 hRc2add) (ringOps_of_eq (inferInstance : Ring RepC2) rfl)
      e.toFun he0 hen hea
      (fun a b => by
        change e (Rc2.mul (cl (ℕ × ℕ) SESc a) (cl (ℕ × ℕ) SESc b)) = e (cl (ℕ × ℕ) SESc a) * e (cl (ℕ × ℕ) SESc b)
        rw [hm a b, he, he, he]
        change (⟨((a.1 * b.1 + a.2 * b.2 : ℕ) : ℤ), ((a.1 * b.2 + a.2 * b.1 : ℕ) : ℤ)⟩ : RepC2) =
          ⟨(a.1 : ℤ) * b.1 + a.2 * b.2, (a.1 : ℤ) * b.2 + a.2 * b.1⟩
        push_cast; rfl)
  let e' : @AddEquiv (K0.{0} (ℕ × ℕ) SESc) RepC2 Rc2.toAddCommGroup.toAdd _ :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := fun x y => by
        change e.toFun (Rc2.toAddCommGroup.add x y) = e.toFun x + e.toFun y
        rw [hRc2add]; exact hea x y }
  exact ⟨Rc2, e', hRc2add, hu, hm, he, hmul_e⟩

end OMA152048

theorem OMA.solution : type_of% @OMA.S_mo_152048.main :=
  ⟨OMA152048.part1, OMA152048.part2, OMA152048.part3, OMA152048.part4, OMA152048.part5⟩