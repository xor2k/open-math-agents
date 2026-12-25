import OMAStatements.S_mo_506233
import Mathlib

namespace OMA_Helpers

theorem exists_equiv {A B C : Type} [Group A] [Group B] [Group C] (p : A →* B) (f : A →* C)
    (hp : Function.Surjective p) (hf : Function.Surjective f) (h : p.ker = f.ker) :
    ∃ φ : B ≃* C, ∀ x, φ (p x) = f x := by
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective p hp).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)), fun x => ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective p hp).symm (p x) = (x : A ⧸ p.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [MulEquiv.trans_apply, h1]
  rfl

theorem central {G T G1 : Type} [Group G] [CommGroup T] [Group G1] (π : G × T →* G1)
    (φ : G1 ≃* G × T) (h : ∀ g, φ (π (g, 1)) = (g, 1)) (t : T) :
    (φ (π (1, t))).1 ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 : φ (π (g, 1)) * φ (π (1, t)) = φ (π (1, t)) * φ (π (g, 1)) := by
    simp only [← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [h] at h1
  exact congrArg Prod.fst h1

theorem value {G T G1 : Type} [Group G] [CommGroup T] [Group G1] (π : G × T →* G1)
    (φ : G1 ≃* G × T) (h : ∀ g, φ (π (g, 1)) = (g, 1)) (z : G) (ε : T)
    (hk : π.ker = Subgroup.zpowers (z, ε)) : z * (φ (π (1, ε))).1 = 1 := by
  have h0 : π (z, ε) = 1 := by
    rw [← MonoidHom.mem_ker, hk]; exact Subgroup.mem_zpowers _
  have h1 : φ (π (z, 1)) * φ (π (1, ε)) = 1 := by
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one, h0, map_one]
  rw [h] at h1
  exact congrArg Prod.fst h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_506233.main := by
  refine ⟨?_, ?_⟩
  · intro G T G1 _ _ _ z ε hz hz2 hε hε1 π hπ hk sq hsq hsk
    constructor
    · rintro ⟨φ, h1, -⟩
      refine ⟨(MonoidHom.fst G T).comp (φ.toMonoidHom.comp (π.comp (MonoidHom.inr G T))),
        fun t => OMA_Helpers.central π φ h1 t, ?_⟩
      have h := OMA_Helpers.value π φ h1 z ε hk
      have h2 : z * z = 1 := by rw [← pow_two, hz2]
      exact mul_left_cancel (h.trans h2.symm)
    · rintro ⟨lam, hc, hl⟩
      let f : G × T →* G × T :=
        { toFun := fun x => (x.1 * lam x.2, sq x.2)
          map_one' := by simp
          map_mul' := by
            rintro ⟨a, s⟩ ⟨b, t⟩
            have := Subgroup.mem_center_iff.1 (hc s) b
            simp only [Prod.mk_mul_mk, map_mul, Prod.mk.injEq, and_true]
            rw [mul_assoc, mul_assoc, ← mul_assoc b, this, mul_assoc] }
      have hfa : ∀ g t, f (g, t) = (g * lam t, sq t) := fun _ _ => rfl
      have h2 : z * z = 1 := by rw [← pow_two, hz2]
      have hf : Function.Surjective f := by
        rintro ⟨h, s⟩
        obtain ⟨t, rfl⟩ := hsq s
        exact ⟨(h * (lam t)⁻¹, t), by simp [hfa]⟩
      have hker : π.ker = f.ker := by
        rw [hk]
        apply le_antisymm
        · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, hfa, hl, h2, (hsk ε).2 (Or.inr rfl)]
          rfl
        · rintro ⟨g, t⟩ hx
          rw [MonoidHom.mem_ker, hfa, Prod.mk_eq_one] at hx
          obtain ⟨hg, ht⟩ := hx
          rcases (hsk t).1 ht with rfl | rfl
          · rw [map_one, mul_one] at hg
            subst hg
            exact one_mem _
          · rw [hl] at hg
            have : g = z := mul_right_cancel (hg.trans h2.symm)
            subst this
            exact Subgroup.mem_zpowers _
      obtain ⟨φ, hφ⟩ := OMA_Helpers.exists_equiv π f hπ hf hker
      exact ⟨φ, fun g => by simp [hφ, hfa], fun g t => by simp [hφ, hfa]⟩
  · intro k _ _ h2 G1 _ π hπ hk
    rintro ⟨φ, h1⟩
    have hv := OMA_Helpers.value π φ h1 _ _ hk
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by norm_num)
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    let u : kˣ := Units.mk0 i hi0
    have hu : u * u = -1 := by
      ext
      simp [u, ← pow_two, hi]
    have hc := OMA_Helpers.central π φ h1 u
    have hs : (φ (π (1, -1))).1 = (φ (π (1, u))).1 * (φ (π (1, u))).1 := by
      rw [← Prod.fst_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, one_mul, hu]
    obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    rw [hs] at hv
    have h3 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) k => M.1 0 0) hv
    simp only [Fintype.card_fin] at hr
    simp [← hA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h3
    apply h2
    linear_combination -h3 - hr
