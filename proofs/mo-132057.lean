import OMAStatements.S_mo_132057
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_132057
universe u

section
variable {M N P : Type u} [Group M] [Group N] [Group P] [MulDistribMulAction P M]
  [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)

theorem rel_l (m m' : M) (n : N) :
    ten X Y (m * m') n = ten X Y (X.bd m • m') (X.bd m • n) * ten X Y m n := by
  have h := PresentedGroup.one_of_mem (rels := rels X Y) (Or.inl ⟨m, m', n, rfl⟩)
  rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h
  exact h

theorem rel_r (m : M) (n n' : N) :
    ten X Y m (n * n') = ten X Y m n * ten X Y (Y.bd n • m) (Y.bd n • n') := by
  have h := PresentedGroup.one_of_mem (rels := rels X Y) (Or.inr ⟨m, n, n', rfl⟩)
  rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h
  exact h

variable {X Y}

theorem exists_lift {G : Type u} [Group G] (f : M → N → G)
    (hl : ∀ m m' n, f (m * m') n = f (X.bd m • m') (X.bd m • n) * f m n)
    (hr : ∀ m n n', f m (n * n') = f m n * f (Y.bd n • m) (Y.bd n • n')) :
    ∃ φ : Tensor X Y →* G, ∀ m n, φ (ten X Y m n) = f m n := by
  have h : ∀ r ∈ rels X Y, FreeGroup.lift (fun x : M × N => f x.1 x.2) r = 1 := by
    rintro r (⟨m, m', n, rfl⟩ | ⟨m, n, n', rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hl m m' n
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hr m n n'
  exact ⟨PresentedGroup.toGroup h, fun m n => PresentedGroup.toGroup.of h⟩

theorem hom_ext {G : Type u} [Group G] {φ ψ : Tensor X Y →* G}
    (h : ∀ m n, φ (ten X Y m n) = ψ (ten X Y m n)) : φ = ψ :=
  PresentedGroup.ext fun x => h x.1 x.2

theorem ind {p : Tensor X Y → Prop} (h1 : p 1) (hg : ∀ m n, p (ten X Y m n))
    (hm : ∀ a b, p a → p b → p (a * b)) (hi : ∀ a, p a → p a⁻¹) (t : Tensor X Y) : p t := by
  have ht : t ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels X Y))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction ht using Subgroup.closure_induction with
  | mem x hx => obtain ⟨⟨m, n⟩, rfl⟩ := hx; exact hg m n
  | one => exact h1
  | mul a b _ _ ha hb => exact hm a b ha hb
  | inv a _ ha => exact hi a ha

theorem exists_act (p : P) : ∃ φ : Tensor X Y →* Tensor X Y,
    ∀ m n, φ (ten X Y m n) = ten X Y (p • m) (p • n) := by
  apply exists_lift (fun m n => ten X Y (p • m) (p • n))
  · intro m m' n
    simp only [smul_mul', rel_l, X.equivariant, ← mul_smul, inv_mul_cancel_right]
  · intro m n n'
    simp only [smul_mul', rel_r, Y.equivariant, ← mul_smul, inv_mul_cancel_right]

noncomputable def act (p : P) : Tensor X Y →* Tensor X Y := (exists_act p).choose

theorem act_ten (p : P) (m : M) (n : N) :
    act p (ten X Y m n) = ten X Y (p • m) (p • n) := (exists_act p).choose_spec m n

noncomputable instance actT : MulDistribMulAction P (Tensor X Y) where
  smul p t := act p t
  one_smul t := by
    change act 1 t = t
    have : act (1 : P) = MonoidHom.id (Tensor X Y) := hom_ext fun m n => by simp [act_ten]
    rw [this]; rfl
  mul_smul p q t := by
    change act (p * q) t = act p (act q t)
    have : act (p * q) = (act p).comp (act q : Tensor X Y →* Tensor X Y) :=
      hom_ext fun m n => by simp [act_ten, mul_smul]
    rw [this]; rfl
  smul_mul p a b := map_mul (act p) a b
  smul_one p := map_one (act p)

theorem smul_ten (p : P) (m : M) (n : N) :
    p • ten X Y m n = ten X Y (p • m) (p • n) := act_ten p m n

theorem mul_l (m m' : M) (n : N) :
    ten X Y (m * m') n = (X.bd m • ten X Y m' n) * ten X Y m n := by
  rw [rel_l, smul_ten]

theorem mul_r (m : M) (n n' : N) :
    ten X Y m (n * n') = ten X Y m n * (Y.bd n • ten X Y m n') := by
  rw [rel_r, smul_ten]

theorem one_l (n : N) : ten X Y 1 n = 1 := by
  have h := mul_l (X := X) (Y := Y) 1 1 n
  simpa using h

theorem one_r (m : M) : ten X Y m 1 = 1 := by
  have h := mul_r (X := X) (Y := Y) m 1 1
  simpa using h

theorem inv_l (m : M) (n : N) : ten X Y m⁻¹ n = (X.bd m)⁻¹ • (ten X Y m n)⁻¹ := by
  have h := mul_l (X := X) (Y := Y) m m⁻¹ n
  rw [mul_inv_cancel, one_l] at h
  rw [eq_inv_smul_iff]
  exact eq_inv_of_mul_eq_one_left h.symm

theorem inv_r (m : M) (n : N) : ten X Y m n⁻¹ = (Y.bd n)⁻¹ • (ten X Y m n)⁻¹ := by
  have h := mul_r (X := X) (Y := Y) m n n⁻¹
  rw [mul_inv_cancel, one_r] at h
  rw [eq_inv_smul_iff]
  exact eq_inv_of_mul_eq_one_right h.symm

theorem key (m : M) (n : N) (x : Tensor X Y) :
    ((X.bd m * Y.bd n) • x) * ten X Y m n = ten X Y m n * ((Y.bd n * X.bd m) • x) := by
  have : ∀ x : Tensor X Y, (X.bd m * Y.bd n) • x =
      ten X Y m n * ((Y.bd n * X.bd m) • x) * (ten X Y m n)⁻¹ := by
    intro x
    induction x using ind with
    | h1 => simp
    | hg m' n' =>
      have a := mul_l (X := X) (Y := Y) m m' (n * n')
      have b := mul_r (X := X) (Y := Y) (m * m') n n'
      rw [a, mul_r, mul_r, mul_l, mul_l] at b
      simp only [smul_mul', ← mul_smul, mul_assoc] at b
      have c := mul_left_cancel b
      rw [← mul_assoc, ← mul_assoc] at c
      exact eq_mul_inv_of_mul_eq (mul_right_cancel c)
    | hm a b ha hb => rw [smul_mul', ha, hb, smul_mul']; group
    | hi a ha => rw [smul_inv', ha, smul_inv']; group
  rw [this]; group

theorem key' (m : M) (n : N) (x : Tensor X Y) :
    (X.bd m * Y.bd n * (X.bd m)⁻¹ * (Y.bd n)⁻¹) • x =
      ten X Y m n * x * (ten X Y m n)⁻¹ := by
  have h := key m n ((Y.bd n * X.bd m)⁻¹ • x)
  rw [smul_inv_smul, ← mul_smul] at h
  rw [← h]
  simp [mul_assoc]

theorem exists_lam : ∃ φ : Tensor X Y →* M, ∀ m n, φ (ten X Y m n) = m * (Y.bd n • m)⁻¹ := by
  apply exists_lift (fun m n => m * (Y.bd n • m)⁻¹)
  · intro m m' n
    simp only [Y.equivariant, ← mul_smul, inv_mul_cancel_right]
    simp only [mul_smul, X.peiffer, smul_mul']
    group
  · intro m n n'
    simp only [Y.equivariant, ← mul_smul, inv_mul_cancel_right, map_mul]
    group

theorem exists_lam' : ∃ φ : Tensor X Y →* N, ∀ m n, φ (ten X Y m n) = (X.bd m • n) * n⁻¹ := by
  apply exists_lift (fun m n => (X.bd m • n) * n⁻¹)
  · intro m m' n
    simp only [X.equivariant, ← mul_smul, inv_mul_cancel_right, map_mul]
    group
  · intro m n n'
    simp only [X.equivariant, ← mul_smul, inv_mul_cancel_right]
    simp only [mul_smul, Y.peiffer, smul_mul']
    group

variable (X Y) in
theorem exists_square : ∃ T : CrossedSquare X Y (Tensor X Y), T.h = ten X Y := by
  obtain ⟨lam, hlam⟩ := exists_lam (X := X) (Y := Y)
  obtain ⟨lam', hlam'⟩ := exists_lam' (X := X) (Y := Y)
  have comm : ∀ l, X.bd (lam l) = Y.bd (lam' l) := by
    intro l
    have : X.bd.comp lam = Y.bd.comp lam' := hom_ext fun m n => by
      simp only [MonoidHom.comp_apply, hlam, hlam', map_mul, map_inv, X.equivariant, Y.equivariant]
      group
    exact DFunLike.congr_fun this l
  have bdl : ∀ m n, X.bd (lam (ten X Y m n)) =
      X.bd m * Y.bd n * (X.bd m)⁻¹ * (Y.bd n)⁻¹ := by
    intro m n
    simp only [hlam, map_mul, map_inv, X.equivariant]
    group
  have pf : ∀ l l' : Tensor X Y, X.bd (lam l) • l' = l * l' * l⁻¹ := by
    intro l
    induction l using ind with
    | h1 => simp
    | hg m n => intro l'; rw [bdl, key']
    | hm a b ha hb => intro l'; rw [map_mul, map_mul, mul_smul, hb, ha]; group
    | hi a ha => intro l'; rw [map_inv, map_inv, inv_smul_eq_iff, ha]; group
  have c1 : ∀ (p : P) (l : Tensor X Y), lam (p • l) = p • lam l := by
    intro p l
    induction l using ind with
    | h1 => simp
    | hg m n =>
      simp only [smul_ten, hlam, Y.equivariant, smul_mul', smul_inv', ← mul_smul,
        inv_mul_cancel_right]
    | hm a b ha hb => simp only [smul_mul', map_mul, ha, hb]
    | hi a ha => simp only [smul_inv', map_inv, ha]
  have c2 : ∀ (p : P) (l : Tensor X Y), lam' (p • l) = p • lam' l := by
    intro p l
    induction l using ind with
    | h1 => simp
    | hg m n =>
      simp only [smul_ten, hlam', X.equivariant, smul_mul', smul_inv', ← mul_smul,
        inv_mul_cancel_right]
    | hm a b ha hb => simp only [smul_mul', map_mul, ha, hb]
    | hi a ha => simp only [smul_inv', map_inv, ha]
  have c3 : ∀ l n, ten X Y (lam l) n = l * (Y.bd n • l)⁻¹ := by
    intro l n
    induction l using ind with
    | h1 => simp [one_l]
    | hg m n' =>
      have e1 : ten X Y (Y.bd n' • m) n =
          (ten X Y m n')⁻¹ * (ten X Y m n * (Y.bd n • ten X Y m n')) := by
        rw [← mul_r, eq_inv_mul_iff_mul_eq]
        have := mul_r (X := X) (Y := Y) m n' (n'⁻¹ * n * n')
        rw [smul_ten, Y.peiffer] at this
        rw [show n' * (n'⁻¹ * n * n') * n'⁻¹ = n by group,
          show n' * (n'⁻¹ * n * n') = n * n' by group] at this
        exact this.symm
      rw [hlam, mul_l, inv_l, ← mul_smul, ← map_inv X.bd, ← map_mul X.bd, ← hlam, pf, e1]
      group
    | hm a b ha hb => rw [map_mul, mul_l, ha, hb, pf, smul_mul']; group
    | hi a ha =>
      rw [map_inv, inv_l, ha, ← map_inv X.bd, ← map_inv lam, pf, smul_inv']; group
  have c4 : ∀ m l, ten X Y m (lam' l) = (X.bd m • l) * l⁻¹ := by
    intro m l
    induction l using ind with
    | h1 => simp [one_r]
    | hg m' n =>
      have e1 : ten X Y m (X.bd m' • n) =
          (X.bd m • ten X Y m' n) * ten X Y m n * (ten X Y m' n)⁻¹ := by
        rw [← mul_l, eq_mul_inv_iff_mul_eq]
        have := mul_l (X := X) (Y := Y) m' (m'⁻¹ * m * m') n
        rw [smul_ten, X.peiffer] at this
        rw [show m' * (m'⁻¹ * m * m') * m'⁻¹ = m by group,
          show m' * (m'⁻¹ * m * m') = m * m' by group] at this
        exact this.symm
      rw [hlam', mul_r, inv_r, ← mul_smul, ← map_inv Y.bd, ← map_mul Y.bd, ← hlam', ← comm,
        pf, e1]
      group
    | hm a b ha hb => rw [map_mul, mul_r, ha, hb, ← comm, pf, smul_mul']; group
    | hi a ha =>
      rw [map_inv, inv_r, ha, ← map_inv Y.bd, ← map_inv lam', ← comm, pf, smul_inv']; group
  exact ⟨{ lam := lam, lam' := lam', h := ten X Y, comm := comm, peiffer := pf,
           lam_smul := c1, lam'_smul := c2, h_lam := c3, h_lam' := c4,
           lam_h := hlam, lam'_h := hlam', h_mul_left := mul_l, h_mul_right := mul_r,
           h_smul := fun p m n => (smul_ten p m n).symm }, rfl⟩

theorem universal (T : CrossedSquare X Y (Tensor X Y)) (hT : T.h = ten X Y)
    {M' N' P' L' : Type u} [Group M'] [Group N'] [Group P'] [Group L']
    [MulDistribMulAction P' M'] [MulDistribMulAction P' N'] [MulDistribMulAction P' L']
    {X' : CrossedModule M' P'} {Y' : CrossedModule N' P'} (S : CrossedSquare X' Y' L')
    (α : M →* M') (β : N →* N') (γ : P →* P')
    (hX : ∀ m, X'.bd (α m) = γ (X.bd m)) (hY : ∀ n, Y'.bd (β n) = γ (Y.bd n))
    (hα : ∀ (p : P) m, α (p • m) = γ p • α m) (hβ : ∀ (p : P) n, β (p • n) = γ p • β n) :
    ∃! φ : Tensor X Y →* L',
      (∀ t, S.lam (φ t) = α (T.lam t)) ∧ (∀ t, S.lam' (φ t) = β (T.lam' t)) ∧
      (∀ (p : P) t, φ (p • t) = γ p • φ t) ∧ ∀ m n, φ (T.h m n) = S.h (α m) (β n) := by
  obtain ⟨φ, hφ⟩ := exists_lift (X := X) (Y := Y) (fun m n => S.h (α m) (β n))
    (fun m m' n => by simp only [map_mul, S.h_mul_left, hα, hβ, S.h_smul, hX])
    (fun m n n' => by simp only [map_mul, S.h_mul_right, hα, hβ, S.h_smul, hY])
  have t1 : ∀ m n, T.lam (ten X Y m n) = m * (Y.bd n • m)⁻¹ := fun m n => by
    rw [← hT, T.lam_h]
  have t2 : ∀ m n, T.lam' (ten X Y m n) = (X.bd m • n) * n⁻¹ := fun m n => by
    rw [← hT, T.lam'_h]
  refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have : S.lam.comp φ = α.comp T.lam := hom_ext fun m n => by
      simp only [MonoidHom.comp_apply, hφ, S.lam_h, t1, map_mul, map_inv, hα, hY]
    exact DFunLike.congr_fun this t
  · intro t
    have : S.lam'.comp φ = β.comp T.lam' := hom_ext fun m n => by
      simp only [MonoidHom.comp_apply, hφ, S.lam'_h, t2, map_mul, map_inv, hβ, hX]
    exact DFunLike.congr_fun this t
  · intro p t
    induction t using ind with
    | h1 => simp
    | hg m n => simp only [smul_ten, hφ, hα, hβ, S.h_smul]
    | hm a b ha hb => simp only [smul_mul', map_mul, ha, hb]
    | hi a ha => simp only [smul_inv', map_inv, ha]
  · intro m n
    rw [hT, hφ]
  · rintro ψ ⟨-, -, -, h⟩
    exact hom_ext fun m n => by rw [hφ, ← h, hT]

theorem triv (h : Subsingleton M ∨ Subsingleton N) : Subsingleton (Tensor X Y) := by
  have : ∀ t : Tensor X Y, t = 1 := by
    intro t
    induction t using ind with
    | h1 => rfl
    | hg m n =>
      rcases h with h | h
      · rw [Subsingleton.elim m 1, one_l]
      · rw [Subsingleton.elim n 1, one_r]
    | hm a b ha hb => rw [ha, hb, mul_one]
    | hi a ha => rw [ha, inv_one]
  exact ⟨fun a b => by rw [this a, this b]⟩

end

theorem abelian {M N P : Type u} [CommGroup M] [CommGroup N] [Group P] [MulDistribMulAction P M]
    [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)
    (hP : Subsingleton P) :
    ∃ e : Additive (Tensor X Y) ≃+ TensorProduct ℤ (Additive M) (Additive N),
      ∀ m n, e (Additive.ofMul (ten X Y m n)) =
        TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n) := by
  have ts : ∀ {A : Type u} [Group A] [MulDistribMulAction P A] (p : P) (a : A), p • a = a := by
    intro A _ _ p a
    rw [Subsingleton.elim p 1, one_smul]
  obtain ⟨T, -⟩ := exists_square X Y
  have hc : ∀ a b : Tensor X Y, a * b = b * a := fun a b => by
    have := T.peiffer a b
    rw [ts] at this
    exact (eq_mul_inv_iff_mul_eq.mp this).symm
  obtain ⟨φ, hφ⟩ := exists_lift (X := X) (Y := Y)
    (G := Multiplicative (TensorProduct ℤ (Additive M) (Additive N)))
    (fun m n => Multiplicative.ofAdd
      (TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)))
    (fun m m' n => by
      rw [ts, ts, ofMul_mul, TensorProduct.add_tmul, ofAdd_add, mul_comm])
    (fun m n n' => by
      rw [ts, ts, ofMul_mul, TensorProduct.tmul_add, ofAdd_add])
  letI : CommGroup (Tensor X Y) := { (inferInstance : Group (Tensor X Y)) with mul_comm := hc }
  let f : Additive M →+ Additive N →+ Additive (Tensor X Y) :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun n => Additive.ofMul (ten X Y m.toMul n.toMul))
      (fun n n' => by
        rw [toMul_add, mul_r, ts]; rfl))
      (fun m m' => by
        refine AddMonoidHom.ext fun n => ?_
        change Additive.ofMul (ten X Y (m.toMul * m'.toMul) n.toMul) = _
        rw [mul_l, ts, hc]; rfl)
  let ψ : TensorProduct ℤ (Additive M) (Additive N) →+ Additive (Tensor X Y) :=
    TensorProduct.liftAddHom f (fun r m n => by simp)
  have hψ : ∀ m n, ψ (TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)) =
      Additive.ofMul (ten X Y m n) := fun m n => rfl
  have hl : ∀ s : Tensor X Y, ψ (φ s).toAdd = Additive.ofMul s := by
    intro s
    induction s using ind with
    | h1 => exact (congrArg (fun z => ψ (Multiplicative.toAdd z)) (map_one φ)).trans (map_zero ψ)
    | hg m n => rw [hφ]; exact hψ m n
    | hm a b ha hb =>
      exact (congrArg (fun z => ψ (Multiplicative.toAdd z)) (map_mul φ a b)).trans
        ((map_add ψ _ _).trans (congrArg₂ (· + ·) ha hb))
    | hi a ha =>
      exact (congrArg (fun z => ψ (Multiplicative.toAdd z)) (map_inv φ a)).trans
        ((map_neg ψ _).trans (congrArg (fun z => -z) ha))
  refine ⟨{ toFun := fun t => (φ t.toMul).toAdd, invFun := ψ, left_inv := ?_, right_inv := ?_,
            map_add' := ?_ }, ?_⟩
  · intro t
    exact hl t.toMul
  · intro t
    change (φ (ψ t).toMul).toAdd = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact map_one φ
    | tmul m n => exact hφ m.toMul n.toMul
    | add a b ha hb =>
      rw [map_add]
      exact (map_mul φ (ψ a).toMul (ψ b).toMul).trans (congrArg₂ (· + ·) ha hb)
  · intro a b
    exact map_mul φ a.toMul b.toMul
  · intro m n
    exact hφ m n

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_132057.main := by
  refine ⟨?_, ?_⟩
  · intro M N P _ _ _ _ _ X Y
    refine ⟨?_, OMA_Helpers.triv⟩
    obtain ⟨T, hT⟩ := OMA_Helpers.exists_square X Y
    refine ⟨OMA_Helpers.actT, T, hT, OMA_Helpers.smul_ten, ?_⟩
    intro M' N' P' L' _ _ _ _ _ _ _ X' Y' S α β γ hX hY hα hβ
    exact OMA_Helpers.universal T hT S α β γ hX hY hα hβ
  · intro M N P _ _ _ _ _ X Y hP
    exact OMA_Helpers.abelian X Y hP
