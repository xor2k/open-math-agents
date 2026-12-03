import OMAStatements.S_mo_415474
import Mathlib

open OMA.S_mo_415474

lemma finrank_submodule_eq_of_mem {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (S : Submodule K M) (hS : ∀ y : M, y ∈ S) :
    Module.finrank K S = Module.finrank K M := by
  have hbij : Function.Bijective (Submodule.subtype S) :=
    ⟨fun a b hab => Subtype.ext hab, fun y => ⟨⟨y, hS y⟩, rfl⟩⟩
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Submodule.subtype S) hbij : S ≃ₗ[K] M)

lemma finrank_eq_zero_of_all_zero {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] (hN : ∀ y : N, y = 0) :
    Module.finrank K N = 0 := by
  let z : N →ₗ[K] N := 0
  have hr : Module.finrank K (LinearMap.range z) = Module.finrank K N :=
    finrank_submodule_eq_of_mem (LinearMap.range z) (fun y =>
      LinearMap.mem_range.mpr ⟨0, by simp [z, hN y]⟩)
  have hk : Module.finrank K (LinearMap.ker z) = Module.finrank K N :=
    finrank_submodule_eq_of_mem (LinearMap.ker z) (fun y =>
      LinearMap.mem_ker.mpr (by simp [z]))
  have hrk : Module.finrank K (LinearMap.range z) + Module.finrank K (LinearMap.ker z) =
      Module.finrank K N :=
    LinearMap.finrank_range_add_finrank_ker z
  rw [hr, hk] at hrk
  omega

lemma finrank_quotient_add_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Submodule K V) :
    Module.finrank K (V ⧸ S) + Module.finrank K S = Module.finrank K V := by
  have hr : Module.finrank K (LinearMap.range (Submodule.mkQ S)) = Module.finrank K (V ⧸ S) :=
    finrank_submodule_eq_of_mem (LinearMap.range (Submodule.mkQ S)) (fun y =>
      LinearMap.mem_range.mpr (Submodule.mkQ_surjective S y))
  have hk : Module.finrank K (LinearMap.ker (Submodule.mkQ S)) = Module.finrank K S :=
    congrArg (fun p : Submodule K V => Module.finrank K p) (Submodule.ker_mkQ S)
  have hrk :
      Module.finrank K (LinearMap.range (Submodule.mkQ S)) +
        Module.finrank K (LinearMap.ker (Submodule.mkQ S)) =
      Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker (Submodule.mkQ S)
  rw [hr, hk] at hrk
  exact hrk

lemma eq_zero_of_finrank_zero {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (hM : Module.finrank K M = 0) (x : M) :
    x = 0 := by
  by_contra hx
  let φ : K →ₗ[K] M :=
    { toFun := fun c => c • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun a b => by simp [mul_smul] }
  have hker : ∀ c : LinearMap.ker φ, c = 0 := by
    intro c
    apply Subtype.ext
    change c.1 = 0
    have hc : c.1 • x = 0 := LinearMap.mem_ker.mp c.2
    by_contra hc0
    exact hx (by simpa [← mul_smul, hc0] using congrArg (fun m => c.1⁻¹ • m) hc)
  have hk0 : Module.finrank K (LinearMap.ker φ) = 0 :=
    finrank_eq_zero_of_all_zero hker
  have hq : Module.finrank K (M ⧸ LinearMap.range φ) + Module.finrank K (LinearMap.range φ) =
      Module.finrank K M :=
    finrank_quotient_add_finrank_eq (LinearMap.range φ)
  have hrk : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
      Module.finrank K K :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hKK : Module.finrank K K = 1 := by simp
  rw [hk0, hKK] at hrk
  have hr1 : Module.finrank K (LinearMap.range φ) = 1 := by omega
  rw [hr1, hM] at hq
  omega

lemma main_aux {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hd : Module.finrank K V = Module.finrank K W) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hker_f_zero : ∀ x : LinearMap.ker f, x = 0 := by
    intro x
    apply Subtype.ext
    change x.1 = 0
    apply hf
    exact (LinearMap.mem_ker.mp x.2).trans (map_zero f).symm
  have hfk : Module.finrank K (LinearMap.ker f) = 0 :=
    finrank_eq_zero_of_all_zero hker_f_zero
  have hfrk : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K U :=
    LinearMap.finrank_range_add_finrank_ker f
  rw [hfk] at hfrk
  have hfr_eq : Module.finrank K (LinearMap.range f) = Module.finrank K U := by omega
  have hfq : Module.finrank K (V ⧸ LinearMap.range f) + Module.finrank K (LinearMap.range f) =
      Module.finrank K V :=
    finrank_quotient_add_finrank_eq (LinearMap.range f)
  have hgr : Module.finrank K (LinearMap.range g) = Module.finrank K W :=
    finrank_submodule_eq_of_mem (LinearMap.range g) (fun w => LinearMap.mem_range.mpr (hg w))
  have hgrk : Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.ker g) =
      Module.finrank K U :=
    LinearMap.finrank_range_add_finrank_ker g
  rw [hgr] at hgrk
  rw [hfr_eq, hd, ← hgrk] at hfq
  have hq0 : Module.finrank K (V ⧸ LinearMap.range f) = 0 := by omega
  have hgk0 : Module.finrank K (LinearMap.ker g) = 0 := by omega
  have hf_surj : Function.Surjective f := by
    intro v
    have hv0 : (Submodule.mkQ (LinearMap.range f)) v = 0 :=
      eq_zero_of_finrank_zero hq0 ((Submodule.mkQ (LinearMap.range f)) v)
    have hv1 : v ∈ LinearMap.ker (Submodule.mkQ (LinearMap.range f)) :=
      LinearMap.mem_ker.mpr hv0
    rw [Submodule.ker_mkQ] at hv1
    exact LinearMap.mem_range.mp hv1
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ hu
    have hmem : u₁ - u₂ ∈ LinearMap.ker g :=
      LinearMap.mem_ker.mpr (by rw [map_sub, hu, sub_self])
    have hz : (⟨u₁ - u₂, hmem⟩ : LinearMap.ker g) = 0 :=
      eq_zero_of_finrank_zero hgk0 ⟨u₁ - u₂, hmem⟩
    have hz' : u₁ - u₂ = 0 := congrArg Subtype.val hz
    exact sub_eq_zero.mp hz'
  exact ⟨⟨hf, hf_surj⟩, ⟨hg_inj, hg⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 f g hf hg hd
  exact main_aux f g hf hg hd
