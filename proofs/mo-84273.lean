import OMAStatements.S_mo_84273

open OMA.S_mo_84273

namespace OMA.P84273

variable {W M E : Type} [CommRing W] [AddCommGroup M] [Module W M] [AddCommGroup E] [Module W E]

theorem mem_graph (f : M →ₗ[W] E) (x : M × E) : x ∈ f.graph ↔ x.2 = f x.1 := Iff.rfl

theorem isLift_graph (p : W) (φ : M →ₗ[W] E) : IsLift p (p • φ).graph := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rw [mem_graph] at hx hy
    have h1 : x.1 = y.1 := h
    apply Subtype.ext
    exact Prod.ext h1 (by rw [hx, hy, h1])
  · intro m
    exact ⟨⟨(m, (p • φ) m), (mem_graph _ _).2 rfl⟩, rfl⟩
  · intro x hx
    rw [mem_graph] at hx
    refine ⟨(x.1, 0), (mem_graph _ _).2 (by simp), (0, φ x.1), ?_⟩
    apply Prod.ext
    · simp
    · simp [hx]
  · intro x hx
    rw [mem_graph] at hx
    refine ⟨(x.1, (p • φ) x.1), (mem_graph _ _).2 rfl, (0, -φ x.1), ?_⟩
    apply Prod.ext
    · simp
    · simp [hx]

theorem lift_eq_graph (p : W) (hp : ∀ e : E, p • e = 0 → e = 0) (L : Submodule W (M × E))
    (hL : IsLift p L) : ∃ φ : M →ₗ[W] E, L = (p • φ).graph := by
  obtain ⟨⟨hinj, hsurj⟩, h1, -⟩ := hL
  have key : ∀ m : M, ∃ e : E, ((m, p • e) : M × E) ∈ L := by
    intro m
    obtain ⟨⟨x, hx⟩, hxm⟩ := hsurj m
    have hxm' : x.1 = m := hxm
    obtain ⟨y, hy, d, hd⟩ := h1 x hx
    rw [mem_graph] at hy
    refine ⟨d.2, ?_⟩
    have hxe : x = (m, p • d.2) := by
      apply Prod.ext
      · exact hxm'
      · rw [hd]; simp [hy]
    rw [← hxe]; exact hx
  choose φ0 hφ0 using key
  have uniq : ∀ x ∈ L, x.2 = p • φ0 x.1 := by
    intro x hx
    have h2 := @hinj ⟨x, hx⟩ ⟨(x.1, p • φ0 x.1), hφ0 x.1⟩ rfl
    have h3 : x = (x.1, p • φ0 x.1) := congrArg Subtype.val h2
    exact congrArg Prod.snd h3
  have hadd : ∀ a b, φ0 (a + b) = φ0 a + φ0 b := by
    intro a b
    have h2 := uniq _ (L.add_mem (hφ0 a) (hφ0 b))
    simp only [Prod.snd_add, Prod.fst_add] at h2
    have h3 : p • (φ0 (a + b) - (φ0 a + φ0 b)) = 0 := by
      rw [smul_sub, smul_add, ← h2, sub_self]
    exact sub_eq_zero.mp (hp _ h3)
  have hsmul : ∀ (c : W) (a : M), φ0 (c • a) = c • φ0 a := by
    intro c a
    have h2 := uniq _ (L.smul_mem c (hφ0 a))
    simp only [Prod.smul_snd, Prod.smul_fst] at h2
    have h3 : p • (φ0 (c • a) - c • φ0 a) = 0 := by
      rw [smul_sub, ← h2, smul_comm p c, sub_self]
    exact sub_eq_zero.mp (hp _ h3)
  refine ⟨{ toFun := φ0, map_add' := hadd, map_smul' := hsmul }, ?_⟩
  ext x
  constructor
  · intro hx
    exact (mem_graph _ _).2 (uniq x hx)
  · intro hx
    rw [mem_graph] at hx
    have h3 : x = (x.1, p • φ0 x.1) := Prod.ext rfl hx
    rw [h3]; exact hφ0 x.1

theorem graph_inj (p : W) (hp : ∀ e : E, p • e = 0 → e = 0) (φ ψ : M →ₗ[W] E)
    (h : (p • φ).graph = (p • ψ).graph) : φ = ψ := by
  apply LinearMap.ext
  intro m
  have hm : ((m, (p • φ) m) : M × E) ∈ (p • ψ).graph := by
    rw [← h]; exact (mem_graph _ _).2 rfl
  rw [mem_graph] at hm
  have h1 : p • φ m = p • ψ m := hm
  have h0 : p • (φ m - ψ m) = 0 := by
    rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.mp (hp _ h0)

theorem split_iff (p : W) (hp : ∀ e : E, p • e = 0 → e = 0) (φ : M →ₗ[W] E) :
    (p • φ).graph = (0 : M →ₗ[W] E).graph ↔ φ = 0 := by
  constructor
  · intro h
    apply graph_inj p hp
    rw [h, smul_zero]
  · intro h
    rw [h, smul_zero]

theorem compat_iff (L L' : Submodule W (M × E)) :
    (∃ e : L ≃ₗ[W] L', (∀ x : L, (e x : M × E).1 = (x : M × E).1) ∧
      ∀ x : L, (e x : M × E) = (x : M × E)) ↔ L = L' := by
  constructor
  · rintro ⟨e', -, h2⟩
    apply le_antisymm
    · intro x hx
      have h3 : (e' ⟨x, hx⟩ : M × E) = x := h2 ⟨x, hx⟩
      rw [← h3]; exact (e' ⟨x, hx⟩).2
    · intro y hy
      have h3 := h2 (e'.symm ⟨y, hy⟩)
      rw [LinearEquiv.apply_symm_apply] at h3
      have h4 : y = (e'.symm ⟨y, hy⟩ : M × E) := h3
      rw [h4]; exact (e'.symm ⟨y, hy⟩).2
  · rintro rfl
    exact ⟨LinearEquiv.refl W L, fun _ => rfl, fun _ => rfl⟩

theorem compare (L L' : Submodule W (M × E))
    (hL : Function.Bijective (fun x : L => (x : M × E).1))
    (hL' : Function.Bijective (fun x : L' => (x : M × E).1)) :
    ∃! e : L ≃ₗ[W] L', ∀ x : L, (e x : M × E).1 = (x : M × E).1 := by
  let f : L →ₗ[W] M := (LinearMap.fst W M E).comp L.subtype
  let f' : L' →ₗ[W] M := (LinearMap.fst W M E).comp L'.subtype
  have hf : Function.Bijective f := hL
  have hf' : Function.Bijective f' := hL'
  let e : L ≃ₗ[W] L' := (LinearEquiv.ofBijective f hf).trans (LinearEquiv.ofBijective f' hf').symm
  have he : ∀ x : L, (e x : M × E).1 = (x : M × E).1 := by
    intro x
    have h1 : (LinearEquiv.ofBijective f' hf') (e x) = (LinearEquiv.ofBijective f hf) x := by
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact h1
  refine ⟨e, he, ?_⟩
  intro e' he'
  have he'' : ∀ x : L, (e' x : M × E).1 = (x : M × E).1 := he'
  apply LinearEquiv.ext
  intro x
  apply hL'.1
  show (e' x : M × E).1 = (e x : M × E).1
  rw [he'' x, he x]

theorem padic_cancel (q : ℕ) [Fact q.Prime] : ∀ e : PadicInt q, (q : PadicInt q) • e = 0 → e = 0 := by
  intro e he
  rw [smul_eq_mul] at he
  rcases mul_eq_zero.mp he with h | h
  · exact absurd h (PadicInt.prime_p.ne_zero)
  · exact h

end OMA.P84273

open OMA.P84273 in
theorem OMA.solution : type_of% @OMA.S_mo_84273.main := by
  refine ⟨?_, ?_⟩
  · intro W M E _ _ _ _ _ p hp
    refine ⟨fun φ => isLift_graph p φ, ?_, fun φ => split_iff p hp φ, ?_⟩
    · intro L hL
      obtain ⟨φ, hφ⟩ := lift_eq_graph p hp L hL
      refine ⟨φ, hφ, ?_⟩
      intro ψ hψ
      exact graph_inj p hp ψ φ (by rw [← hψ, ← hφ])
    · intro L L' hL hL'
      exact ⟨compare L L' hL.1 hL'.1, compat_iff L L'⟩
  · intro q _
    have hp := padic_cancel q
    refine ⟨fun a => isLift_graph _ _, ?_, ?_⟩
    · intro L hL
      obtain ⟨φ, hφ⟩ := lift_eq_graph (q : PadicInt q) hp L hL
      have hφ1 : φ = φ 1 • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q) := by
        apply LinearMap.ext_ring
        simp
      refine ⟨φ 1, by beta_reduce; rw [← hφ1]; exact hφ, ?_⟩
      intro b hb
      have h1 : b • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q) = φ :=
        graph_inj (q : PadicInt q) hp _ _ (by rw [← hb, ← hφ])
      have h2 := congrArg (fun g : PadicInt q →ₗ[PadicInt q] PadicInt q => g 1) h1
      simpa using h2
    · intro h
      have h1 := (split_iff (q : PadicInt q) hp _).1 h
      have h2 := congrArg (fun g : PadicInt q →ₗ[PadicInt q] PadicInt q => g 1) h1
      simp at h2
