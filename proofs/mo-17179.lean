import OMAStatements.S_mo_17179
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousOn

open Set Topology

namespace OMA.Mo17179Helper

lemma free_of_isPrincipalBundle {G P B : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    {p : P → B} (hp : OMA.S_mo_17179.IsPrincipalBundle G p)
    {g : G} {x : P} (h : g • x = x) : g = 1 := by
  rcases hp.2.2 (p x) with ⟨U, -, hxU, φ, -, hφ_eq⟩
  have hgx : g • x ∈ p ⁻¹' U := by simpa [hp.2.1 g x] using hxU
  have heq := hφ_eq g ⟨x, hxU⟩ hgx
  have hsub : (⟨g • x, hgx⟩ : p ⁻¹' U) = ⟨x, hxU⟩ := Subtype.ext h
  rw [hsub] at heq
  have h2 : g * (φ ⟨x, hxU⟩).2 = (φ ⟨x, hxU⟩).2 := congrArg Prod.snd heq.symm
  exact mul_eq_right.mp h2

lemma transitive_fiber_of_isPrincipalBundle {G P B : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    {p : P → B} (hp : OMA.S_mo_17179.IsPrincipalBundle G p)
    {x y : P} (hxy : p x = p y) : ∃ g : G, g • x = y := by
  rcases hp.2.2 (p x) with ⟨U, -, hxU, φ, hφ_proj, hφ_eq⟩
  have hyU : y ∈ p ⁻¹' U := by simpa [hxy] using hxU
  refine ⟨(φ ⟨y, hyU⟩).2 * (φ ⟨x, hxU⟩).2⁻¹, ?_⟩
  have hgx : ((φ ⟨y, hyU⟩).2 * (φ ⟨x, hxU⟩).2⁻¹) • x ∈ p ⁻¹' U := by
    simpa [hp.2.1] using hxU
  have hφ_gx := hφ_eq ((φ ⟨y, hyU⟩).2 * (φ ⟨x, hxU⟩).2⁻¹) ⟨x, hxU⟩ hgx
  have h1 : (φ ⟨x, hxU⟩).1 = (φ ⟨y, hyU⟩).1 := by
    ext
    rw [hφ_proj, hφ_proj, hxy]
  have h2 : (φ ⟨y, hyU⟩).2 * (φ ⟨x, hxU⟩).2⁻¹ * (φ ⟨x, hxU⟩).2 = (φ ⟨y, hyU⟩).2 :=
    inv_mul_cancel_right _ _
  have hφ_eq_y : φ ⟨((φ ⟨y, hyU⟩).2 * (φ ⟨x, hxU⟩).2⁻¹) • x, hgx⟩ = φ ⟨y, hyU⟩ := by
    rw [hφ_gx, h1, h2]
  exact congrArg Subtype.val (φ.injective hφ_eq_y)

lemma exists_mem_fiber_of_isPrincipalBundle {G P B : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    {p : P → B} (hp : OMA.S_mo_17179.IsPrincipalBundle G p) (b : B) :
    ∃ x : P, p x = b := by
  rcases hp.2.2 b with ⟨U, -, hbU, φ, hφ_proj, -⟩
  refine ⟨(φ.symm (⟨b, hbU⟩, 1)).1, ?_⟩
  have h := hφ_proj (φ.symm (⟨b, hbU⟩, 1))
  simp only [Homeomorph.apply_symm_apply] at h
  exact h.symm

end OMA.Mo17179Helper

theorem OMA.solution : type_of% @OMA.S_mo_17179.main := by
  intro G P₁ P₂ B _ _ _ _ _ _ _ _ p₁ p₂ hp₁ hp₂ f hf hpf hgf
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hpxy : p₁ x = p₁ y := by rw [← hpf x, ← hpf y, hxy]
    rcases OMA.Mo17179Helper.transitive_fiber_of_isPrincipalBundle hp₁ hpxy with ⟨g, rfl⟩
    have hgfx : g • f x = f x := by rw [← hgf, hxy]
    have hg1 : g = 1 := OMA.Mo17179Helper.free_of_isPrincipalBundle hp₂ hgfx
    rw [hg1, one_smul]
  have hf_surj : Function.Surjective f := by
    intro y
    rcases OMA.Mo17179Helper.exists_mem_fiber_of_isPrincipalBundle hp₁ (p₂ y) with ⟨x₀, hx₀⟩
    have hpx : p₂ (f x₀) = p₂ y := by rw [hpf, hx₀]
    rcases OMA.Mo17179Helper.transitive_fiber_of_isPrincipalBundle hp₂ hpx with ⟨g, hg⟩
    refine ⟨g • x₀, ?_⟩
    rw [hgf, hg]
  let e₀ : P₁ ≃ P₂ := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he₀_symm_cont : Continuous e₀.symm := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases hp₁.2.2 (p₂ z) with ⟨U₁, hU₁_open, hzU₁, φ₁, hφ₁_proj, hφ₁_eq⟩
    rcases hp₂.2.2 (p₂ z) with ⟨U₂, hU₂_open, hzU₂, φ₂, hφ₂_proj, hφ₂_eq⟩
    let V : Set P₂ := p₂ ⁻¹' (U₁ ∩ U₂)
    have hV_open : IsOpen V := (hU₁_open.inter hU₂_open).preimage hp₂.1
    have hzV : z ∈ V := ⟨hzU₁, hzU₂⟩
    let u₁ : V → U₁ := fun w => ⟨p₂ w.1, w.2.1⟩
    have hu₁_cont : Continuous u₁ :=
      (hp₂.1.comp continuous_subtype_val).subtype_mk _
    let s₁ : V → p₁ ⁻¹' U₁ := fun w => φ₁.symm (u₁ w, 1)
    have hs₁_cont : Continuous s₁ :=
      φ₁.symm.continuous.comp (hu₁_cont.prodMk continuous_const)
    have hs₁_proj (w : V) : p₁ (s₁ w).1 = p₂ w.1 := by
      have h := (hφ₁_proj (s₁ w)).symm
      simp only [s₁, Homeomorph.apply_symm_apply] at h
      exact h
    have hfs₁_mem : ∀ w : V, f (s₁ w).1 ∈ p₂ ⁻¹' U₂ := by
      intro w
      change p₂ (f (s₁ w).1) ∈ U₂
      rw [hpf, hs₁_proj]
      exact w.2.2
    let fs₁ : V → p₂ ⁻¹' U₂ := fun w => ⟨f (s₁ w).1, hfs₁_mem w⟩
    have hfs₁_cont : Continuous fs₁ :=
      (hf.comp (continuous_subtype_val.comp hs₁_cont)).subtype_mk _
    let w₂ : V → p₂ ⁻¹' U₂ := fun w => ⟨w.1, w.2.2⟩
    have hw₂_cont : Continuous w₂ := continuous_subtype_val.subtype_mk _
    let hfun : V → G := fun w => (φ₂ (w₂ w)).2 * (φ₂ (fs₁ w)).2⁻¹
    have hh_cont : Continuous hfun :=
      (continuous_snd.comp (φ₂.continuous.comp hw₂_cont)).mul
        ((continuous_snd.comp (φ₂.continuous.comp hfs₁_cont)).inv)
    let loc : V → P₁ := fun w => (φ₁.symm (u₁ w, hfun w)).1
    have hloc_cont : Continuous loc :=
      continuous_subtype_val.comp (φ₁.symm.continuous.comp (hu₁_cont.prodMk hh_cont))
    have hloc_eq : ∀ w : V, e₀.symm w.1 = loc w := by
      intro w
      apply e₀.injective
      rw [e₀.apply_symm_apply]
      symm
      change f (loc w) = w.1
      have h_smul : hfun w • (s₁ w).1 = loc w := by
        have hmem : hfun w • (s₁ w).1 ∈ p₁ ⁻¹' U₁ := by
          change p₁ (hfun w • (s₁ w).1) ∈ U₁
          rw [hp₁.2.1]
          exact (s₁ w).2
        have hφ := hφ₁_eq (hfun w) (s₁ w) hmem
        simp only [s₁, Homeomorph.apply_symm_apply, mul_one] at hφ
        have hloc_mem : loc w ∈ p₁ ⁻¹' U₁ := (φ₁.symm (u₁ w, hfun w)).2
        have hφ2 : φ₁ ⟨hfun w • (s₁ w).1, hmem⟩ = φ₁ ⟨loc w, hloc_mem⟩ := by
          rw [hφ]
          simp only [loc, Subtype.coe_eta, Homeomorph.apply_symm_apply]
        exact congrArg Subtype.val (φ₁.injective hφ2)
      rw [← h_smul, hgf]
      have hmem2 : hfun w • (fs₁ w).1 ∈ p₂ ⁻¹' U₂ := by
        change p₂ (hfun w • (fs₁ w).1) ∈ U₂
        rw [hp₂.2.1]
        exact (fs₁ w).2
      have hφ2_eq := hφ₂_eq (hfun w) (fs₁ w) hmem2
      have hproj2 : (φ₂ (fs₁ w)).1 = (φ₂ (w₂ w)).1 := by
        apply Subtype.ext
        rw [hφ₂_proj, hφ₂_proj]
        change p₂ (f (s₁ w).1) = p₂ w.1
        rw [hpf, hs₁_proj]
      have hsnd2 : hfun w * (φ₂ (fs₁ w)).2 = (φ₂ (w₂ w)).2 := by
        simp only [hfun, inv_mul_cancel_right]
      have hφ_final : φ₂ ⟨hfun w • (fs₁ w).1, hmem2⟩ = φ₂ (w₂ w) := by
        rw [hφ2_eq, hproj2, hsnd2]
      exact congrArg Subtype.val (φ₂.injective hφ_final)
    have hcont_on : ContinuousOn e₀.symm V := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun w : V => e₀.symm w.1)
      rw [funext hloc_eq]
      exact hloc_cont
    exact hcont_on.continuousAt (hV_open.mem_nhds hzV)
  exact ⟨⟨e₀, hf, he₀_symm_cont⟩, fun x => rfl⟩
