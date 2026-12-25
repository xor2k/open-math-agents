import OMAStatements.S_mo_269640

open OMA.S_mo_269640

namespace OMA.P269640

theorem ramified {n : ℕ} {L L' : Type} [AddCommGroup L] [AddCommGroup L'] (S : SpectralCover n L L')
    (F : Type) [Group F] (H : Subgroup F) (a : H →* Multiplicative L') (b : F →* Multiplicative L) (c : F)
    (hb : Function.Surjective b) (hab : ∀ h : H, S.push (a h).toAdd = (b h).toAdd) (hc : b c = 1)
    (ht : ∀ g : F, ∃ k : ℤ, c ^ k * g ∈ H) : Function.Surjective S.push := by
  intro x
  obtain ⟨g, hg⟩ := hb (Multiplicative.ofAdd x)
  obtain ⟨k, hk⟩ := ht g
  refine ⟨(a ⟨_, hk⟩).toAdd, ?_⟩
  rw [hab]
  change (b (c ^ k * g)).toAdd = x
  rw [map_mul, map_zpow, hc, one_zpow, one_mul, hg]
  rfl

section
variable {n : ℕ} {L L' : Type} [AddCommGroup L] [AddCommGroup L'] (S : SpectralCover n L L')

/-- restriction of the pairing with a cycle to the Prym lattice -/
def res : L' →ₗ[ℤ] (S.Prym →ₗ[ℤ] ℤ) := (LinearMap.lcomp ℤ ℤ S.Prym.subtype) ∘ₗ S.form'

theorem res_apply (y : L') (k : S.Prym) : res S y k = S.form' y k.1 := rfl

theorem pol_eq (k : S.Prym) : S.polarization k = res S k.1 := rfl

theorem push_prym (k : S.Prym) : S.push k.1 = 0 := k.2

theorem res_pull (x : L) : res S (S.pull x) = 0 := by
  ext k
  rw [res_apply, S.adjoint, push_prym, map_zero]
  rfl

variable [Module.Free ℤ L] (hS : Function.Surjective S.push)
include hS

theorem section_ex : ∃ s : L →ₗ[ℤ] L', ∀ x, S.push (s x) = x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.push LinearMap.id hS
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

theorem res_surj : Function.Surjective (res S) := by
  intro f
  obtain ⟨s, hs⟩ := section_ex S hS
  let r : L' →ₗ[ℤ] S.Prym := LinearMap.codRestrict S.Prym (LinearMap.id - s ∘ₗ S.push) fun y => by
    change S.push (y - s (S.push y)) = 0
    rw [map_sub, hs, sub_self]
  obtain ⟨y, hy⟩ := S.unimodular'.2 (f ∘ₗ r)
  refine ⟨y, LinearMap.ext fun k => ?_⟩
  rw [res_apply, hy]
  change f (r k.1) = f k
  congr 1
  refine Subtype.ext ?_
  change k.1 - s (S.push k.1) = k.1
  rw [push_prym, map_zero, sub_zero]

theorem res_ker (y : L') (hy : res S y = 0) : ∃ x, S.pull x = y := by
  obtain ⟨s, hs⟩ := section_ex S hS
  obtain ⟨x, hx⟩ := S.unimodular.2 (S.form' y ∘ₗ s)
  refine ⟨x, S.unimodular'.1 (LinearMap.ext fun z => ?_)⟩
  rw [S.adjoint, hx]
  change S.form' y (s (S.push z)) = S.form' y z
  have hz : S.push (z - s (S.push z)) = 0 := by rw [map_sub, hs, sub_self]
  have h : S.form' y (z - s (S.push z)) = 0 := LinearMap.congr_fun hy ⟨_, hz⟩
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem res_eq (y y' : L') (h : res S y = res S y') : ∃ x : L, S.push y = S.push y' + (n : ℤ) • x := by
  obtain ⟨x, hx⟩ := res_ker S hS (y - y') (by rw [map_sub, h, sub_self])
  refine ⟨x, ?_⟩
  rw [← S.push_pull, hx, map_sub, add_sub_cancel]

theorem res_mem (y : L') (x : L) (h : S.push y = (n : ℤ) • x) : ∃ k, S.polarization k = res S y := by
  have hk : S.push (y - S.pull x) = 0 := by rw [map_sub, S.push_pull, h, sub_self]
  refine ⟨⟨_, hk⟩, ?_⟩
  rw [pol_eq]
  change res S (y - S.pull x) = res S y
  rw [map_sub, res_pull, sub_zero]

theorem pol_inj (hn : 0 < n) : Function.Injective S.polarization := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  obtain ⟨x, hx⟩ := res_ker S hS k.1 hk
  have h : (n : ℤ) • x = 0 := by rw [← S.push_pull, hx, push_prym]
  have hx0 : x = 0 := (smul_eq_zero.1 h).resolve_left (by exact_mod_cast hn.ne')
  refine Subtype.ext ?_
  rw [← hx, hx0, map_zero]
  rfl

theorem coker : Nonempty (((S.Prym →ₗ[ℤ] ℤ) ⧸ LinearMap.range S.polarization) ≃ₗ[ℤ]
        (L ⧸ LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L)))) := by
  let A := (LinearMap.range S.polarization).mkQ ∘ₗ res S
  let B := (LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))).mkQ ∘ₗ S.push
  have hA : Function.Surjective A := (Submodule.mkQ_surjective _).comp (res_surj S hS)
  have hB : Function.Surjective B := (Submodule.mkQ_surjective _).comp hS
  have hAB : LinearMap.ker A = LinearMap.ker B := by
    ext y
    have h1 : y ∈ LinearMap.ker A ↔ ∃ k, S.polarization k = res S y := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
    have h2 : y ∈ LinearMap.ker B ↔ ∃ x : L, (n : ℤ) • x = S.push y := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
      rfl
    rw [h1, h2]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx⟩ := res_eq S hS y k.1 hk.symm
      exact ⟨x, by rw [hx, push_prym, zero_add]⟩
    · rintro ⟨x, hx⟩
      exact res_mem S hS y x hx.symm
  exact ⟨(A.quotKerEquivOfSurjective hA).symm.trans
    ((Submodule.quotEquivOfEq _ _ hAB).trans (B.quotKerEquivOfSurjective hB))⟩

theorem dual_surj (hn : 0 < n) : Function.Surjective S.toDual := by
  intro ψ
  obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible UnitAddCircle)
    S.polarization.toAddMonoidHom (pol_inj S hS hn) ψ
  exact ⟨χ, hχ⟩

theorem ker_dual : Nonempty (S.toDual.ker ≃+
    (nsmulAddMonoidHom n : (L →+ UnitAddCircle) →+ (L →+ UnitAddCircle)).ker) := by
  obtain ⟨s, hs⟩ := section_ex S hS
  have hker : ∀ χ : S.toDual.ker, ∀ k, χ.1 (S.polarization k) = 0 := fun χ k => DFunLike.congr_fun χ.2 k
  have key : ∀ (χ : S.toDual.ker) (y : L'), χ.1 (res S y) = χ.1 (res S (s (S.push y))) := by
    intro χ y
    obtain ⟨k, hk⟩ := res_mem S hS (y - s (S.push y)) 0 (by rw [map_sub, hs, sub_self, smul_zero])
    have h := hker χ k
    rw [hk, map_sub, map_sub, sub_eq_zero] at h
    exact h
  let f : S.toDual.ker →+ (nsmulAddMonoidHom n : (L →+ UnitAddCircle) →+ (L →+ UnitAddCircle)).ker :=
    { toFun := fun χ => ⟨χ.1.comp ((res S).toAddMonoidHom.comp s.toAddMonoidHom), by
        rw [AddMonoidHom.mem_ker]
        refine AddMonoidHom.ext fun x => ?_
        change n • χ.1 (res S (s x)) = 0
        obtain ⟨k, hk⟩ := res_mem S hS (n • s x) x (by rw [map_nsmul, hs, natCast_zsmul])
        have h := hker χ k
        rw [hk, map_nsmul, map_nsmul] at h
        exact h⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : ∀ χ x, (f χ).1 x = χ.1 (res S (s x)) := fun _ _ => rfl
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro χ hχ
    refine Subtype.ext (AddMonoidHom.ext fun g => ?_)
    obtain ⟨y, rfl⟩ := res_surj S hS g
    rw [key, ← hf, hχ]
    rfl
  · rintro ⟨α, hα⟩
    have hα' : ∀ x, n • α x = 0 := fun x => DFunLike.congr_fun hα x
    have wd : ∀ y y', res S y = res S y' → α (S.push y) = α (S.push y') := by
      intro y y' h
      obtain ⟨x, hx⟩ := res_eq S hS y y' h
      rw [hx, map_add, natCast_zsmul, map_nsmul, hα', add_zero]
    let σ := Function.surjInv (res_surj S hS)
    have hσ : ∀ g, res S (σ g) = g := Function.surjInv_eq (res_surj S hS)
    let χ : S.SLFibre := AddMonoidHom.mk' (fun g => α (S.push (σ g))) fun g g' => by
      rw [← map_add, ← map_add]
      exact wd _ _ (by rw [map_add, hσ, hσ, hσ])
    have hχ : ∀ y, χ (res S y) = α (S.push y) := fun y => wd _ _ (hσ _)
    refine ⟨⟨χ, ?_⟩, Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    · rw [AddMonoidHom.mem_ker]
      refine AddMonoidHom.ext fun k => ?_
      change χ (res S k.1) = 0
      rw [hχ, push_prym, map_zero]
    · rw [hf]
      change χ (res S (s x)) = α x
      rw [hχ, hs]

end

end OMA.P269640

open OMA.P269640 in
theorem OMA.solution : type_of% @OMA.S_mo_269640.main := by
  intro n hn L L' _ _ _ _ S
  exact ⟨fun F _ H a b c => ramified S F H a b c,
    fun hS => ⟨pol_inj S hS hn, coker S hS, dual_surj S hS hn, ker_dual S hS⟩⟩
