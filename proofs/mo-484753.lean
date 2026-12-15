import OMAStatements.S_mo_484753
import Mathlib

open OMA.S_mo_484753 Module
namespace Tor
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

lemma det_one (f : E →ₗ[ℝ] E) (e : E →ₗ[ℝ] (Fin n → ℝ))
    (inj : Function.Injective e)
    (orth : ∀ x y, dotProduct (e (f x)) (e (f y)) = dotProduct (e x) (e y))
    (hn : ∀ x, f x + x = 0 → x = 0) : f.det = 1 := by
  classical
  let B : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun x y => dotProduct (e (f x + x)) (e y))
      (by intros; rw [map_add f, add_add_add_comm, map_add, add_dotProduct])
      (by intros; rw [map_smul, ← smul_add, map_smul, smul_dotProduct])
      (by intros; simp only [map_add, dotProduct_add])
      (by intros; rw [map_smul, dotProduct_smul])
  have diag (x : E) (hx : B x x = 0) : x = 0 := by
    apply hn
    apply inj
    rw [map_zero, ← dotProduct_self_eq_zero]
    change dotProduct (e (f x + x)) (e x) = 0 at hx
    rw [map_add, add_dotProduct] at hx
    rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, orth,
      dotProduct_comm (e x) (e (f x))]
    linarith
  have nd : B.Nondegenerate :=
    ⟨fun x h => diag x (h x), fun x h => diag x (h x)⟩
  let b := Module.finBasis ℝ E
  let A := LinearMap.BilinForm.toMatrix b B
  have ha : A.det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd
  have eq : A * LinearMap.toMatrix b b f = A.transpose := by
    dsimp [A]
    rw [← LinearMap.BilinForm.toMatrix_compRight]
    ext i j
    rw [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    change dotProduct (e (f (b i) + b i)) (e (f (b j))) =
      dotProduct (e (f (b j) + b j)) (e (b i))
    rw [map_add, map_add, add_dotProduct, add_dotProduct, orth,
      dotProduct_comm (e (b i)) (e (b j)), dotProduct_comm (e (b i)) (e (f (b j))), add_comm]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul, LinearMap.det_toMatrix, Matrix.det_transpose] at h
  exact mul_left_cancel₀ ha (h.trans (mul_one _).symm)

lemma det_minus : (-LinearMap.id : E →ₗ[ℝ] E).det = (-1 : ℝ) ^ finrank ℝ E := by
  simpa using LinearMap.det_smul (-1 : ℝ) (LinearMap.id : E →ₗ[ℝ] E)

lemma det_formula (f : E →ₗ[ℝ] E) (e : E →ₗ[ℝ] (Fin n → ℝ))
    (inj : Function.Injective e)
    (orth : ∀ x y, dotProduct (e (f x)) (e (f y)) = dotProduct (e x) (e y)) :
    f.det = (-1 : ℝ) ^ finrank ℝ (LinearMap.ker (f + LinearMap.id)) := by
  let R := LinearMap.range (f + LinearMap.id)
  let K := LinearMap.ker (f + LinearMap.id)
  have zero (x : E) (hx : x ∈ R) (hk : f x + x = 0) : x = 0 := by
    obtain ⟨y, hy⟩ := hx
    change f y + y = x at hy
    have h := orth x y
    rw [eq_neg_of_add_eq_zero_left hk, map_neg, neg_dotProduct] at h
    apply inj
    rw [map_zero, ← dotProduct_self_eq_zero]
    calc
      _ = dotProduct (e x) (e (f y + y)) := by rw [hy]
      _ = 0 := by rw [map_add, dotProduct_add]; linarith
  have hc : IsCompl R K := by
    apply (Submodule.isCompl_iff_disjoint R K
      (LinearMap.finrank_range_add_finrank_ker (f + LinearMap.id)).ge).mpr
    exact Submodule.disjoint_def.mpr fun x hx hk => zero x hx (LinearMap.mem_ker.mp hk)
  have hr : ∀ x ∈ R, f x ∈ R := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_add f (f x) x).symm⟩
  let g := f.restrict hr
  have hg : g.det = 1 := by
    apply det_one g (e.comp R.subtype) (inj.comp Subtype.val_injective)
      (fun x y => orth x y)
    intro x h
    exact Subtype.ext (zero x x.property (congrArg R.subtype h))
  let p := R.prodEquivOfIsCompl K hc
  let d := g.prodMap (-LinearMap.id : K →ₗ[ℝ] K)
  have he : p.conj d = f := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨a,b⟩, rfl⟩ := p.surjective x
    change p (d (p.symm (p (a,b)))) = _
    rw [p.symm_apply_apply]
    change f a.val + -b.val = f (a.val + b.val)
    have hb : f b.val + b.val = 0 := LinearMap.mem_ker.mp b.property
    rw [map_add, eq_neg_of_add_eq_zero_left hb]
  calc
    _ = (p.conj d).det := by rw [he]
    _ = _ := by
      rw [show (p.conj d).det = d.det from LinearMap.det_conj d p]
      unfold d
      rw [LinearMap.det_prodMap, hg, one_mul, det_minus]

variable {G : Type} [Group G] {m : ℕ}

def splitFin (n m : ℕ) : (Fin (n+m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin m → ℝ) where
  toFun x := (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd n i))
  invFun x := Fin.append x.1 x.2
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; exact Fin.append_left _ _ j
    · intro j; exact Fin.append_right _ _ j
  right_inv x := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_sign (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G) :
    tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
  let e := splitFin n m
  have act (g : G) (x : Fin (n+m) → ℝ) :
      e ((directSumRep V W).ρ g x) = (V.ρ g (e x).1, W.ρ g (e x).2) := by
    apply Prod.ext
    · funext i
      simp [e, splitFin, directSumRep]
    · funext i
      simp [e, splitFin, directSumRep, Fin.natAdd]
  have iffmem (x : Fin (n+m) → ℝ) :
      x ∈ fixedSubspace (directSumRep V W) H ↔
      (e x).1 ∈ fixedSubspace V H ∧ (e x).2 ∈ fixedSubspace W H := by
    constructor
    · intro h
      exact ⟨fun g hg => congrArg Prod.fst ((act g x).symm.trans (congrArg e (h g hg))),
        fun g hg => congrArg Prod.snd ((act g x).symm.trans (congrArg e (h g hg)))⟩
    · rintro ⟨h,k⟩ g hg
      exact e.injective ((act g x).trans (Prod.ext (h g hg) (k g hg)))
  let p : fixedSubspace (directSumRep V W) H ≃ₗ[ℝ] fixedSubspace V H × fixedSubspace W H :=
    { toFun := fun x => (⟨(e x).1, ((iffmem x).mp x.property).1⟩,
          ⟨(e x).2, ((iffmem x).mp x.property).2⟩)
      invFun := fun y => ⟨e.symm (y.1,y.2), by
        rw [iffmem, e.apply_symm_apply]
        exact ⟨y.1.property, y.2.property⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => by
        have h := e.apply_symm_apply (y.1.val,y.2.val)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold tomDieckSign
  rw [p.finrank_eq, Module.finrank_prod, pow_add]

lemma double_sign (V : OrthogonalRep G n) (H : Subgroup G) :
    tomDieckSign (directSumRep V V) H = 1 := by
  rw [sum_sign]
  unfold tomDieckSign
  rw [← mul_pow]
  simp

def triv : OrthogonalRep C2 1 where
  ρ := 1
  isOrth _ _ _ := rfl

def parityRep : OrthogonalRep C2 1 where
  ρ := {
    toFun := fun g => if g = C2.neg then -LinearMap.id else LinearMap.id
    map_one' := rfl
    map_mul' := by
      intro a b
      cases a <;> cases b <;> apply LinearMap.ext <;> intro x
      · rfl
      · rfl
      · rfl
      · change x = - -x
        rw [neg_neg] }
  isOrth g x y := by
    cases g
    · rfl
    · change dotProduct (-x) (-y) = _
      rw [neg_dotProduct, dotProduct_neg, neg_neg]

lemma triv_sign (H : Subgroup C2) : tomDieckSign triv H = -1 := by
  have h : fixedSubspace triv H = ⊤ := top_unique fun _ _ _ _ => rfl
  unfold tomDieckSign
  rw [h]
  simp

open scoped Classical

lemma parity_sign (H : Subgroup C2) :
    tomDieckSign parityRep H = if C2.neg ∈ H then 1 else -1 := by
  split
  next h =>
    have k : fixedSubspace parityRep H = ⊥ := by
      apply bot_unique
      intro x hx
      have hh : -x = x := hx C2.neg h
      rw [Submodule.mem_bot]
      funext i
      have hi : -x i = x i := congrFun hh i
      change x i = 0
      linarith
    unfold tomDieckSign
    rw [k]
    simp
  next h =>
    have k : fixedSubspace parityRep H = ⊤ := by
      apply top_unique
      intro x _ g hg
      cases g
      · rfl
      · exact (h hg).elim
    unfold tomDieckSign
    rw [k]
    simp

lemma realize (u : Subgroup C2 → ℤ) (hu : ∀ H, u H = 1 ∨ u H = -1) :
    ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H, tomDieckSign V H = u H := by
  have val (H : Subgroup C2) : u H = if C2.neg ∈ H then u ⊤ else u ⊥ := by
    split
    next h =>
      have ht : H = ⊤ := by
        apply top_unique
        intro g _
        cases g
        · exact H.one_mem
        · exact h
      rw [ht]
    next h =>
      have hb : H = ⊥ := by
        apply bot_unique
        intro g hg
        cases g
        · exact (⊥ : Subgroup C2).one_mem
        · exact (h hg).elim
      rw [hb]
  rcases hu ⊤ with ht|ht <;> rcases hu ⊥ with hb|hb
  · exact ⟨_, directSumRep triv triv, fun H => by rw [double_sign, val H, ht, hb]; simp⟩
  · exact ⟨_, parityRep, fun H => by rw [parity_sign, val H, ht, hb]⟩
  · refine ⟨_, directSumRep triv parityRep, fun H => ?_⟩
    rw [sum_sign, triv_sign, parity_sign, val H, ht, hb]
    split <;> norm_num
  · exact ⟨_, triv, fun H => by rw [triv_sign, val H, ht, hb]; simp⟩

lemma fixed_det (V : OrthogonalRep G n) (T : EquivOrthAut V) (H : Subgroup G) :
    (fixedRestriction V T H).det = (-1 : ℝ) ^ finrank ℝ (negOneFixedSubspace V T H) := by
  let F := fixedSubspace V H
  let f := fixedRestriction V T H
  let K := LinearMap.ker (f + LinearMap.id)
  have hk (x : F) : x ∈ K ↔ x.val ∈ negOneEigenspace V T := by
    change (f x + x = 0) ↔ T.toLinearMap x.val + x.val = 0
    exact ⟨fun h => congrArg F.subtype h, fun h => Subtype.ext h⟩
  let p : K ≃ₗ[ℝ] negOneFixedSubspace V T H :=
    { toFun := fun x => ⟨x.val.val, (hk x.val).mp x.property, x.val.property⟩
      invFun := fun y => ⟨⟨y.val,y.property.2⟩, (hk _).mpr y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (det_formula f F.subtype Subtype.val_injective (fun x y => T.isOrth x y)).trans
    (congrArg (fun k : ℕ => (-1 : ℝ)^k) p.finrank_eq)

lemma complex_sign (V : OrthogonalRep G n) (h : HasEquivComplexStructure V)
    (H : Subgroup G) : tomDieckSign V H = 1 := by
  obtain ⟨J, sq, comm⟩ := h
  let j := J.restrict (p := fixedSubspace V H) (q := fixedSubspace V H)
    (by intro x hx g hg; rw [← comm, hx g hg])
  have hj : j.comp j = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun sq x.val)
  have hd := congrArg LinearMap.det hj
  rw [LinearMap.det_comp, det_minus] at hd
  have hp : (0 : ℝ) ≤ (-1 : ℝ) ^ finrank ℝ (fixedSubspace V H) :=
    hd ▸ mul_self_nonneg j.det
  unfold tomDieckSign
  apply Int.cast_injective (α := ℝ)
  push_cast
  rcases neg_one_pow_eq_or ℝ (finrank ℝ (fixedSubspace V H)) with h|h
  · exact h
  · linarith

end
end Tor

theorem OMA.solution : type_of% @OMA.S_mo_484753.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Tor.realize⟩
  · intro G _ n V T
    refine ⟨?_, Tor.fixed_det V T⟩
    intro g x hx
    change T.toLinearMap x + x = 0 at hx
    change T.toLinearMap (V.ρ g x) + V.ρ g x = 0
    rw [T.comm, ← map_add, hx, map_zero]
  · intro G _ n V H
    change (-LinearMap.id : fixedSubspace V H →ₗ[ℝ] fixedSubspace V H).det = _
    rw [Tor.det_minus]
    simp [tomDieckSign]
  · intro G _ n m V W H
    exact Tor.sum_sign V W H
  · intro G _ n V H
    exact Tor.double_sign V H
  · intro G _ n V
    exact Tor.complex_sign V
