import OMAStatements.S_mo_79821
import Mathlib

namespace OMA.Helper
open OMA.S_mo_79821

section Abstract
variable {R : CommRingData}

theorem R_neg_unique (a b : R.Carrier) (h : R.add a b = R.zero) : b = R.neg a := by
  have h2 : R.add (R.neg a) (R.add a b) = R.neg a := by rw [h, R.add_zero]
  rw [← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add] at h2
  exact h2

theorem R_eq_of_sub (a b : R.Carrier) (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 : R.add (R.add a (R.neg b)) b = a := by
    rw [R.add_assoc, R.add_comm (R.neg b) b, R.add_neg, R.add_zero]
  rw [h, R.zero_add] at h1
  exact h1.symm

theorem R_self_add (a : R.Carrier) (h : R.add a a = a) : a = R.zero := by
  have h1 : R.add (R.add a a) (R.neg a) = R.add a (R.neg a) := by rw [h]
  rw [R.add_assoc, R.add_neg, R.add_zero] at h1
  exact h1

variable {M : StarAlg R}

theorem M_eq_of_sub (x y : M.Carrier) (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 : M.add (M.add x (M.neg y)) y = x := by
    rw [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg, M.add_zero]
  rw [h, M.zero_add] at h1
  exact h1.symm

theorem M_self_add (a : M.Carrier) (h : M.add a a = a) : a = M.zero := by
  have h1 : M.add (M.add a a) (M.neg a) = M.add a (M.neg a) := by rw [h]
  rw [M.add_assoc, M.add_neg, M.add_zero] at h1
  exact h1

theorem M_neg_unique (a b : M.Carrier) (h : M.add a b = M.zero) : b = M.neg a := by
  have h2 : M.add (M.neg a) (M.add a b) = M.neg a := by rw [h, M.add_zero]
  rw [← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg, M.zero_add] at h2
  exact h2

theorem M_mul_zero (x : M.Carrier) : M.mul x M.zero = M.zero := by
  apply M_self_add
  rw [← M.left_distrib, M.zero_add]

theorem M_mul_neg (x y : M.Carrier) : M.mul x (M.neg y) = M.neg (M.mul x y) := by
  apply M_neg_unique
  rw [← M.left_distrib, M.add_neg, M_mul_zero]

theorem phi_zero (φ : LinearFunc M) : φ.toFun M.zero = R.zero := by
  apply R_self_add
  rw [← φ.map_add, M.zero_add]

theorem phi_neg (φ : LinearFunc M) (x : M.Carrier) :
    φ.toFun (M.neg x) = R.neg (φ.toFun x) := by
  apply R_neg_unique
  rw [← φ.map_add, M.add_neg, phi_zero]

theorem phi_sub_mul (φ : LinearFunc M) (z u v : M.Carrier)
    (h : φ.toFun (M.mul z u) = φ.toFun (M.mul z v)) :
    φ.toFun (M.mul z (M.add u (M.neg v))) = R.zero := by
  rw [M.left_distrib, φ.map_add, M_mul_neg, phi_neg, h, R.add_neg]

theorem faithful_ext (φ : LinearFunc M) (hφ : IsFaithful φ) (u v : M.Carrier)
    (h : ∀ y, φ.toFun (M.mul (M.star y) u) = φ.toFun (M.mul (M.star y) v)) : u = v :=
  M_eq_of_sub u v (hφ _ (fun y => phi_sub_mul φ _ u v (h y)))

theorem faithfulOn_ext (A : SubStarAlg M) (φ : LinearFunc M) (hφ : IsFaithfulOn A φ)
    (u v : M.Carrier) (hu : A.mem u) (hv : A.mem v)
    (h : ∀ b, A.mem b → φ.toFun (M.mul (M.star b) u) = φ.toFun (M.mul (M.star b) v)) :
    u = v :=
  M_eq_of_sub u v (hφ _ (A.add_mem hu (A.neg_mem hv)) (fun b hb => phi_sub_mul φ _ u v (h b hb)))

variable {A : SubStarAlg M} {φ : LinearFunc M}

theorem keyR (E : CondExp M A) (hE : PreservesState E φ) (y u : M.Carrier) (hu : A.mem u) :
    φ.toFun (M.mul y u) = φ.toFun (M.mul (E.toFun y) u) := by
  rw [← hE (M.mul y u), E.bimod_right _ _ hu]

theorem keyL (E : CondExp M A) (hE : PreservesState E φ) (b x : M.Carrier) (hb : A.mem b) :
    φ.toFun (M.mul b (E.toFun x)) = φ.toFun (M.mul b x) := by
  rw [← hE (M.mul b x), E.bimod_left _ _ hb]

theorem cent_of_pres (hA : IsAbelianSub A) (E : CondExp M A) (hE : PreservesState E φ)
    (a : M.Carrier) (ha : A.mem a) : InCentralizer φ a := by
  intro x
  rw [← keyL E hE a x ha, hA _ _ ha (E.range_mem x), ← keyR E hE x a ha]

theorem uniq (hφ : IsFaithful φ) (E₁ E₂ : CondExp M A) (h₁ : PreservesState E₁ φ)
    (h₂ : PreservesState E₂ φ) (x : M.Carrier) : E₁.toFun x = E₂.toFun x := by
  apply faithful_ext φ hφ
  intro y
  rw [keyR E₁ h₁ (M.star y) (E₁.toFun x) (E₁.range_mem x),
    keyL E₁ h₁ (E₁.toFun (M.star y)) x (E₁.range_mem _),
    keyR E₁ h₁ (M.star y) (E₂.toFun x) (E₂.range_mem x),
    keyL E₂ h₂ (E₁.toFun (M.star y)) x (E₁.range_mem _)]

theorem phi_sigma (σ : ModularAut M φ) (x : M.Carrier) : φ.toFun (σ.toFun x) = φ.toFun x := by
  have h := σ.kms x M.one
  rw [M.mul_one, M.one_mul] at h
  exact h.symm

theorem cent_iff (hφ : IsFaithful φ) (σ : ModularAut M φ) (a : M.Carrier) :
    InCentralizer φ a ↔ σ.toFun a = a := by
  constructor
  · intro h
    apply faithful_ext φ hφ
    intro y
    rw [← σ.kms a (M.star y)]
    exact h _
  · intro h x
    rw [σ.kms a x, h]

theorem E_sigma (hA : IsAbelianSub A) (hφ : IsFaithful φ) (σ : ModularAut M φ) (E : CondExp M A)
    (hE : PreservesState E φ) (x : M.Carrier) : E.toFun (σ.toFun x) = E.toFun x := by
  apply faithful_ext φ hφ
  intro y
  have hc : A.mem (E.toFun (M.star y)) := E.range_mem _
  have hσc : σ.toFun (E.toFun (M.star y)) = E.toFun (M.star y) :=
    (cent_iff hφ σ _).1 (cent_of_pres hA E hE _ hc)
  rw [keyR E hE (M.star y) (E.toFun (σ.toFun x)) (E.range_mem _),
    keyL E hE _ (σ.toFun x) hc,
    keyR E hE (M.star y) (E.toFun x) (E.range_mem _), keyL E hE _ x hc]
  rw [← phi_sigma σ (M.mul (E.toFun (M.star y)) x), σ.map_mul, hσc]

def compF (E : CondExp M A) (ψ : LinearFunc M) : LinearFunc M where
  toFun x := ψ.toFun (E.toFun x)
  map_add x y := by rw [E.map_add, ψ.map_add]
  map_smul r x := by rw [E.map_smul, ψ.map_smul]

theorem orth_eq (P : OrthProjData M A φ) (x b : M.Carrier) (hb : A.mem b) :
    φ.toFun (M.mul (M.star b) x) = φ.toFun (M.mul (M.star b) (P.proj x)) := by
  have h := P.orth x b hb
  rw [M.left_distrib, φ.map_add, M_mul_neg, phi_neg] at h
  exact R_eq_of_sub _ _ h

theorem proj_char (hφA : IsFaithfulOn A φ) (P : OrthProjData M A φ) (x p : M.Carrier)
    (hp : A.mem p)
    (h : ∀ b, A.mem b → φ.toFun (M.mul (M.star b) x) = φ.toFun (M.mul (M.star b) p)) :
    P.proj x = p := by
  apply faithfulOn_ext A φ hφA _ _ (P.proj_mem x) hp
  intro b hb
  rw [← h b hb]
  exact (orth_eq P x b hb).symm

def projCE (hφA : IsFaithfulOn A φ) (hH : IsHermitian φ)
    (hC : ∀ a, A.mem a → InCentralizer φ a) (P : OrthProjData M A φ) : CondExp M A where
  toFun := P.proj
  map_add x y := proj_char hφA P _ _ (A.add_mem (P.proj_mem x) (P.proj_mem y)) (fun b hb => by
    rw [M.left_distrib, M.left_distrib, φ.map_add, φ.map_add, orth_eq P x b hb, orth_eq P y b hb])
  map_smul r x := proj_char hφA P _ _ (A.smul_mem r (P.proj_mem x)) (fun b hb => by
    rw [M.smul_mul_right, M.smul_mul_right, φ.map_smul, φ.map_smul, orth_eq P x b hb])
  range_mem := P.proj_mem
  idemp a ha := proj_char hφA P _ _ ha (fun b hb => rfl)
  bimod_left a x ha := proj_char hφA P _ _ (A.mul_mem ha (P.proj_mem x)) (fun b hb => by
    have hab : A.mem (M.mul (M.star a) b) := A.mul_mem (A.star_mem ha) hb
    have e : M.mul (M.star b) a = M.star (M.mul (M.star a) b) := by rw [M.star_mul, M.star_star]
    rw [← M.mul_assoc, ← M.mul_assoc, e, orth_eq P x _ hab])
  bimod_right x a ha := proj_char hφA P _ _ (A.mul_mem (P.proj_mem x) ha) (fun b hb => by
    have hba : A.mem (M.mul b (M.star a)) := A.mul_mem hb (A.star_mem ha)
    have hCa : ∀ z, φ.toFun (M.mul a z) = φ.toFun (M.mul z a) := hC a ha
    have e : M.mul a (M.star b) = M.star (M.mul b (M.star a)) := by rw [M.star_mul, M.star_star]
    rw [← M.mul_assoc, ← M.mul_assoc, ← hCa, ← hCa, ← M.mul_assoc, ← M.mul_assoc, e,
      orth_eq P x _ hba])
  preserves_star x := proj_char hφA P _ _ (A.star_mem (P.proj_mem x)) (fun b hb => by
    have hCb : ∀ z, φ.toFun (M.mul b z) = φ.toFun (M.mul z b) := hC b hb
    have hH' : ∀ z, φ.toFun (M.star z) = φ.toFun z := hH
    have h1 := orth_eq P x (M.star b) (A.star_mem hb)
    rw [M.star_star] at h1
    rw [← M.star_mul, ← M.star_mul, hH', hH', ← hCb, ← hCb, h1])

end Abstract

theorem pillar1 : ∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M), IsAbelianSub A →
      (∀ (φ : LinearFunc M), IsFaithful φ →
        (∀ E₁ E₂ : CondExp M A, PreservesState E₁ φ → PreservesState E₂ φ →
          ∀ x, E₁.toFun x = E₂.toFun x) ∧
        (∀ E : CondExp M A, PreservesState E φ →
          ∀ a, A.mem a → InCentralizer φ a) ∧
        (∀ σ : ModularAut M φ,
          (∀ a, InCentralizer φ a ↔ σ.toFun a = a) ∧
          (∀ E : CondExp M A, PreservesState E φ →
            (∀ a, A.mem a → σ.toFun a = a) ∧
            (∀ x, E.toFun (σ.toFun x) = E.toFun x)))) ∧
      (∀ (E : CondExp M A) (ψ : LinearFunc M),
        IsFaithfulCondExp E → IsFaithfulOn A ψ →
        ∃ φ : LinearFunc M,
          IsFaithful φ ∧ PreservesState E φ ∧ ∀ a, A.mem a → InCentralizer φ a) := by
  intro R M A hA
  refine ⟨fun φ hφ => ⟨fun E₁ E₂ h₁ h₂ x => uniq hφ E₁ E₂ h₁ h₂ x,
    fun E hE a ha => cent_of_pres hA E hE a ha,
    fun σ => ⟨fun a => cent_iff hφ σ a, fun E hE =>
      ⟨fun a ha => (cent_iff hφ σ a).1 (cent_of_pres hA E hE a ha),
       fun x => E_sigma hA hφ σ E hE x⟩⟩⟩, ?_⟩
  intro E ψ hE hψ
  refine ⟨compF E ψ, ?_, ?_, ?_⟩
  · intro x hx
    apply hE x
    intro y
    apply hψ _ (E.range_mem _)
    intro b hb
    rw [← E.bimod_left (M.star b) (M.mul (M.star y) x) (A.star_mem hb), ← M.mul_assoc,
      ← M.star_mul]
    exact hx (M.mul y b)
  · intro x
    show ψ.toFun (E.toFun (E.toFun x)) = ψ.toFun (E.toFun x)
    rw [E.idemp _ (E.range_mem x)]
  · intro a ha x
    show ψ.toFun (E.toFun (M.mul a x)) = ψ.toFun (E.toFun (M.mul x a))
    rw [E.bimod_left _ _ ha, E.bimod_right _ _ ha, hA _ _ ha (E.range_mem x)]

theorem pillar2 : ∀ (R : CommRingData) (M : StarAlg R) (τ : LinearFunc M),
      IsFaithful τ → IsTracial τ →
      (∀ σ : ModularAut M τ, ∀ x, σ.toFun x = x) ∧
      (∀ A : SubStarAlg M, IsMasa A → ∀ a, A.mem a → InCentralizer τ a) := by
  intro R M τ hτ htr
  refine ⟨fun σ x => ?_, fun A _ a _ x => htr a x⟩
  apply faithful_ext τ hτ
  intro y
  rw [← σ.kms x (M.star y)]
  exact htr _ _

theorem pillar3 : ∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M) (φ : LinearFunc M),
      IsAbelianSub A → IsFaithful φ → IsFaithfulOn A φ → IsHermitian φ →
      (∀ a, A.mem a → InCentralizer φ a) →
      ∀ P : OrthProjData M A φ,
        ∃ E : CondExp M A,
          PreservesState E φ ∧ (∀ x, E.toFun x = P.proj x) ∧
          (∀ E' : CondExp M A, PreservesState E' φ → ∀ x, E'.toFun x = E.toFun x) := by
  intro R M A φ _ _ hφA hH hC P
  refine ⟨projCE hφA hH hC P, ?_, fun x => rfl, ?_⟩
  · intro x
    have h := orth_eq P x M.one A.one_mem
    rw [M.star_one, M.one_mul, M.one_mul] at h
    exact h.symm
  · intro E' hE' x
    exact (proj_char hφA P x _ (E'.range_mem x)
      (fun b hb => (keyL E' hE' _ _ (A.star_mem hb)).symm)).symm

theorem mat2_ext {x y : Mat2} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c)
    (h4 : x.d = y.d) : x = y := by
  cases x; cases y
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem diag_masa : IsMasa diagSub := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply mat2_ext <;> simp [mat2Alg, mat2Mul] <;> ring
  · rintro ⟨a, b, c, d⟩ h
    have h1 := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
    have e1 := congrArg Mat2.b h1
    have e2 := congrArg Mat2.c h1
    simp [mat2Alg, mat2Mul] at e1 e2
    exact ⟨e1, e2.symm⟩

theorem sym_abel : IsAbelianSub symOffSub := by
  rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  apply mat2_ext <;> simp [mat2Alg, mat2Mul] <;> ring

theorem sym_masa : IsMasa symOffSub := by
  refine ⟨sym_abel, ?_⟩
  rintro ⟨a, b, c, d⟩ h
  have h1 := h ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩
  have e1 := congrArg Mat2.a h1
  have e2 := congrArg Mat2.b h1
  simp [mat2Alg, mat2Mul] at e1 e2
  exact ⟨e2.symm, e1.symm⟩

theorem tr_faithful : IsFaithful trState := by
  rintro ⟨a, b, c, d⟩ h
  have h1 := h ⟨1, 0, 0, 0⟩
  have h2 := h ⟨0, 1, 0, 0⟩
  have h3 := h ⟨0, 0, 1, 0⟩
  have h4 := h ⟨0, 0, 0, 1⟩
  simp [trState, mat2Alg, mat2Mul, mat2Star, ratRing] at h1 h2 h3 h4
  apply mat2_ext <;> simp [mat2Alg, mat2Zero] <;> assumption

theorem pw_faithful : IsFaithful powersState := by
  rintro ⟨a, b, c, d⟩ h
  have h1 := h ⟨1, 0, 0, 0⟩
  have h2 := h ⟨0, 1, 0, 0⟩
  have h3 := h ⟨0, 0, 1, 0⟩
  have h4 := h ⟨0, 0, 0, 1⟩
  simp [powersState, mat2Alg, mat2Mul, mat2Star, ratRing] at h1 h2 h3 h4
  apply mat2_ext <;> simp [mat2Alg, mat2Zero] <;> assumption

def diagE : CondExp mat2Alg diagSub where
  toFun := fun (x : Mat2) => (⟨x.a, 0, 0, x.d⟩ : Mat2)
  map_add := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    apply mat2_ext <;> simp [mat2Alg, mat2Add]
  map_smul := by
    rintro (r : ℚ) ⟨a1, b1, c1, d1⟩
    apply mat2_ext <;> simp [mat2Alg, mat2Smul]
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    rfl
  bimod_left := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    apply mat2_ext <;> simp [mat2Alg, mat2Mul]
  bimod_right := by
    rintro ⟨a2, b2, c2, d2⟩ ⟨a1, b1, c1, d1⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    apply mat2_ext <;> simp [mat2Alg, mat2Mul]
  preserves_star := by
    rintro ⟨a1, b1, c1, d1⟩
    rfl

def symE : CondExp mat2Alg symOffSub where
  toFun := fun (x : Mat2) =>
    (⟨(x.a + x.d) / 2, (x.b + x.c) / 2, (x.b + x.c) / 2, (x.a + x.d) / 2⟩ : Mat2)
  map_add := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    apply mat2_ext <;> simp [mat2Alg, mat2Add] <;> ring
  map_smul := by
    rintro (r : ℚ) ⟨a1, b1, c1, d1⟩
    apply mat2_ext <;> simp [mat2Alg, mat2Smul] <;> ring
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    apply mat2_ext <;> simp <;> ring
  bimod_left := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    apply mat2_ext <;> simp [mat2Alg, mat2Mul] <;> ring
  bimod_right := by
    rintro ⟨a2, b2, c2, d2⟩ ⟨a1, b1, c1, d1⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    apply mat2_ext <;> simp [mat2Alg, mat2Mul] <;> ring
  preserves_star := by
    rintro ⟨a1, b1, c1, d1⟩
    apply mat2_ext <;> simp [mat2Alg, mat2Star] <;> ring

theorem diagE_faithful : IsFaithfulCondExp diagE := by
  rintro ⟨a, b, c, d⟩ h
  have h1 := congrArg Mat2.a (h ⟨1, 0, 0, 0⟩)
  have h2 := congrArg Mat2.d (h ⟨0, 1, 0, 0⟩)
  have h3 := congrArg Mat2.a (h ⟨0, 0, 1, 0⟩)
  have h4 := congrArg Mat2.d (h ⟨0, 0, 0, 1⟩)
  simp [diagE, mat2Alg, mat2Mul, mat2Star, mat2Zero] at h1 h2 h3 h4
  apply mat2_ext <;> simp [mat2Alg, mat2Zero] <;> assumption

theorem pillar4 : (IsMasa diagSub ∧ IsMasa symOffSub ∧
     IsFaithful trState ∧ IsTracial trState ∧
     (∃ E : CondExp mat2Alg diagSub, PreservesState E trState) ∧
     (∃ E : CondExp mat2Alg symOffSub, PreservesState E trState) ∧
     IsFaithful powersState ∧ ¬ IsTracial powersState ∧
     (∀ a, diagSub.mem a → InCentralizer powersState a) ∧
     (∃ E : CondExp mat2Alg diagSub, IsFaithfulCondExp E ∧ PreservesState E powersState) ∧
     (∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a)) ∧
     ¬ (∃ E : CondExp mat2Alg symOffSub, PreservesState E powersState)) := by
  refine ⟨diag_masa, sym_masa, tr_faithful, ?_, ⟨diagE, fun _ => rfl⟩, ⟨symE, ?_⟩,
    pw_faithful, ?_, ?_, ⟨diagE, diagE_faithful, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    show (1/2 : ℚ) * (_ + _) = (1/2 : ℚ) * (_ + _)
    simp only [mat2Alg, mat2Mul]
    ring
  · rintro ⟨a1, b1, c1, d1⟩
    show (1/2 : ℚ) * (_ + _) = (1/2 : ℚ) * (_ + _)
    simp only [symE]
    ring
  · intro h
    have := h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
    change (1/3 : ℚ) * (0 * 0 + 1 * 1) + (2/3 : ℚ) * (0 * 0 + 0 * 0) =
      (1/3 : ℚ) * (0 * 0 + 0 * 0) + (2/3 : ℚ) * (1 * 1 + 0 * 0) at this
    norm_num at this
  · rintro ⟨a1, b1, c1, d1⟩ ⟨h1, h2⟩ ⟨a2, b2, c2, d2⟩
    simp only at h1 h2
    subst h1 h2
    show (1/3 : ℚ) * _ + (2/3 : ℚ) * _ = (1/3 : ℚ) * _ + (2/3 : ℚ) * _
    simp only [mat2Alg, mat2Mul]
    ring
  · refine ⟨⟨0, 1, 1, 0⟩, ⟨rfl, rfl⟩, ?_⟩
    intro h
    have := h.2
    change (1/2 : ℚ) * 1 = 2 * 1 at this
    norm_num at this
  · rintro ⟨E, hE⟩
    have := cent_of_pres sym_abel E hE ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩ ⟨0, 1, 0, 0⟩
    change (1/3 : ℚ) * (0 * 0 + 1 * 0) + (2/3 : ℚ) * (1 * 1 + 0 * 0) =
      (1/3 : ℚ) * (0 * 0 + 1 * 1) + (2/3 : ℚ) * (0 * 1 + 0 * 0) at this
    norm_num at this

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_79821.main :=
  ⟨OMA.Helper.pillar1, OMA.Helper.pillar2, OMA.Helper.pillar3, OMA.Helper.pillar4⟩
