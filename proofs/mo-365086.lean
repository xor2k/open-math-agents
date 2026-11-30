import OMAStatements.S_mo_365086
import Mathlib

namespace OMA.P_mo_365086

open OMA.S_mo_365086

/-- permutation action on coordinate functions -/
def act (N : ℕ) : Equiv.Perm (Fin N) →* MulAut (Fin N → ℂˣ) where
  toFun σ :=
    { toFun := fun d i => d (σ⁻¹ i)
      invFun := fun d i => d (σ i)
      left_inv := fun d => by funext i; simp
      right_inv := fun d => by funext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext d i; simp
  map_mul' := by
    intro a b; ext d i
    simp [Equiv.Perm.mul_apply, MulAut.mul_apply]

/-- the monomial group: diagonal torus extended by all coordinate permutations -/
abbrev Gr (N : ℕ) := (Fin N → ℂˣ) ⋊[act N] Equiv.Perm (Fin N)

/-- the linear map of a monomial element -/
def repFun {N : ℕ} (g : Gr N) : Aut (Fin N) where
  toFun v i := (g.left i : ℂ) * v (g.right⁻¹ i)
  invFun v i := ((g.left (g.right i))⁻¹ : ℂˣ) * v (g.right i)
  map_add' v w := by funext i; simp [mul_add]
  map_smul' a v := by funext i; simp; ring
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

lemma repFun_apply {N : ℕ} (g : Gr N) (v : Fin N → ℂ) (i : Fin N) :
    repFun g v i = (g.left i : ℂ) * v (g.right⁻¹ i) := rfl

/-- the faithful monomial representation -/
def rep (N : ℕ) : Gr N →* Aut (Fin N) where
  toFun := repFun
  map_one' := by
    ext v i; simp [repFun_apply]
  map_mul' := by
    intro a b; ext v i
    simp [repFun_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right, act,
      Equiv.Perm.mul_apply, mul_assoc]

lemma rep_injective (N : ℕ) : Function.Injective (rep N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : ∀ v : Fin N → ℂ, ∀ i, (g.left i : ℂ) * v (g.right⁻¹ i) = v i := by
    intro v i
    have := congrArg (fun T : Aut (Fin N) => T v i) hg
    simpa [rep, repFun_apply] using this
  have hr : g.right = 1 := by
    refine Equiv.ext fun i => ?_
    have hfix : g.right⁻¹ i = i := by
      by_contra hne
      have hne' : i ≠ g.right⁻¹ i := fun h => hne h.symm
      have := h1 (Pi.single (g.right⁻¹ i) 1) i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne', mul_one] at this
      exact (g.left i).ne_zero this
    have := congrArg g.right hfix
    simpa using this.symm
  have hl : g.left = 1 := by
    funext i
    have := h1 (fun _ => 1) i
    simp at this
    exact Units.ext (by simpa using this)
  ext i <;> simp [hl, hr]

lemma diag_comm {I : Type} {X Y : Aut I} (hX : actsDiagonally X) (hY : actsDiagonally Y) :
    X * Y = Y * X := by
  obtain ⟨d, hd⟩ := hX
  obtain ⟨e, he⟩ := hY
  ext v i
  change X (Y v) i = Y (X v) i
  simp only [hd, he]
  ring

end OMA.P_mo_365086

open OMA.P_mo_365086 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365086.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 0
  have key := hc (Fin (c + 1)) (Fin (c + 1)) rfl (Gr (c + 1)) (Equiv.Perm (Fin (c + 1)))
    (rep (c + 1)) SemidirectProduct.inl SemidirectProduct.rightHom (rep_injective _)
    SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom
    ⟨fun i j => if i = j then 1 else 0, by
      intro z v i
      have hp : (∏ j, ((z j ^ (if i = j then (1 : ℤ) else 0) : ℂˣ) : ℂ)) = z i := by
        rw [Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj])]
        simp
      rw [hp]
      simp [rep, repFun_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl]⟩
  obtain ⟨A, -, -, hA, P, hP⟩ := key
  have hbot : A = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hfix : ∀ z : Fin (c + 1) → ℂˣ, act (c + 1) σ z = z := by
      intro z
      have hg := hP (SemidirectProduct.inr σ) (by simpa using hσ)
      have hz := hP (SemidirectProduct.inl z) (by simp)
      have hcomm := diag_comm hg hz
      have h2 : rep (c + 1) (SemidirectProduct.inr σ * SemidirectProduct.inl z) =
          rep (c + 1) (SemidirectProduct.inl z * SemidirectProduct.inr σ) := by
        rw [map_mul, map_mul]
        have := congrArg (fun X => P⁻¹ * X * P) hcomm
        simpa [mul_assoc] using this
      have h3 := congrArg SemidirectProduct.left (rep_injective _ h2)
      simpa [SemidirectProduct.mul_left] using h3
    refine Equiv.ext fun i => ?_
    show σ i = i
    by_contra hne
    have := congrFun (hfix (Function.update 1 i (Units.mk0 2 two_ne_zero))) i
    simp [act] at this
    rw [Function.update_of_ne] at this
    · exact absurd (congrArg Units.val this) (by norm_num)
    · intro h; apply hne
      have : σ i = i := by
        conv_lhs => rw [← h]
        simp
      simpa using this
  rw [hbot, Subgroup.index_bot, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at hA
  have := Nat.self_le_factorial (c + 1)
  omega
