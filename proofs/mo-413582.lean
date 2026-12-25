import OMAStatements.S_mo_413582

namespace OMA.S_mo_413582.Sol1

theorem line_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0)
    (L : Projectivization K V) (h : v ∈ L.submodule) : L = Projectivization.mk K v hv := by
  induction L with
  | h w hw =>
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    exact ((Projectivization.mk_eq_mk_iff' K v w hv hw).2 ⟨a, ha⟩).symm

theorem part1 (K V : Type) [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0) :
    ∃! L : Projectivization K V, v ∈ L.submodule :=
  ⟨Projectivization.mk K v hv, by simp [Submodule.mem_span_singleton_self],
    fun L h => line_eq v hv L h⟩

theorem part2 (K V : Type) [Field K] [AddCommGroup V] [Module K V] (g : V →ₗ[K] V) :
    ((∀ p : Taut K V, g p.1.2 ∈ p.1.1.submodule) ↔ ∃ a : K, g = a • LinearMap.id) ∧
      ((∀ p : Taut K V, g p.1.2 = p.1.2) ↔ g = LinearMap.id) := by
  constructor
  · constructor
    · intro h
      obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := g)
        (fun v => by
          by_cases hv : v = 0
          · subst hv; simp only [LinearIndependent.pair_iff]; push_neg; exact ⟨0, 1, by simp⟩
          · have := h ⟨(Projectivization.mk K v hv, v), by simp [Submodule.mem_span_singleton_self]⟩
            simp only [Projectivization.submodule_mk, Submodule.mem_span_singleton] at this
            obtain ⟨a, ha⟩ := this
            rw [LinearIndependent.pair_iff]
            push_neg
            exact ⟨a, -1, by simp [ha], by simp⟩)
      exact ⟨a, by rw [ha]; rfl⟩
    · rintro ⟨a, rfl⟩ p
      simpa using p.1.1.submodule.smul_mem a p.2
  · constructor
    · intro h
      ext v
      by_cases hv : v = 0
      · subst hv; simp
      · exact h ⟨(Projectivization.mk K v hv, v), by simp [Submodule.mem_span_singleton_self]⟩
    · rintro rfl p; rfl


theorem taut_zero (V : Type) [AddCommGroup V] [Module ℂ V]
    (h : {h : Taut ℂ V → ℝ // ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
              h q = ‖c‖ ^ 2 * h p}) (p : Taut ℂ V) (hp : p.1.2 = 0) : h.1 p = 0 := by
  have := h.2 p p 0 rfl (by simp [hp])
  simpa using this

noncomputable def fwd (V : Type) [AddCommGroup V] [Module ℂ V]
    (h : {h : Taut ℂ V → ℝ // ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
              h q = ‖c‖ ^ 2 * h p}) : V → ℝ := by
  classical
  exact fun v => if hv : v = 0 then 0 else
    h.1 ⟨(Projectivization.mk ℂ v hv, v), by simp [Submodule.mem_span_singleton_self]⟩

theorem fwd_eq (V : Type) [AddCommGroup V] [Module ℂ V]
    (h : {h : Taut ℂ V → ℝ // ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
              h q = ‖c‖ ^ 2 * h p}) (p : Taut ℂ V) : fwd V h p.1.2 = h.1 p := by
  unfold fwd
  split_ifs with hv
  · exact (taut_zero V h p hv).symm
  · have e : p.1.1 = Projectivization.mk ℂ p.1.2 hv := line_eq _ hv _ p.2
    exact congrArg h.1 (Subtype.ext (Prod.ext e.symm rfl))

theorem part3 (V : Type) [AddCommGroup V] [Module ℂ V] :
      ∃ e : {h : Taut ℂ V → ℝ // ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
              h q = ‖c‖ ^ 2 * h p} ≃
            {F : V → ℝ // ∀ (c : ℂ) (v : V), F (c • v) = ‖c‖ ^ 2 * F v},
        ∀ h (p : Taut ℂ V), (e h).1 p.1.2 = h.1 p := by
  classical
  refine ⟨{ toFun := fun h => ⟨fwd V h, ?_⟩
            invFun := fun F => ⟨fun p => F.1 p.1.2, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro c v
    by_cases hv : v = 0
    · subst hv
      have := taut_zero V h
      simp [fwd]
    by_cases hc : c = 0
    · subst hc; simp [fwd]
    have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have m2 : c • v ∈ (Projectivization.mk ℂ v hv).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have m1 : v ∈ (Projectivization.mk ℂ v hv).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v
    have h1 := fwd_eq V h ⟨(Projectivization.mk ℂ v hv, c • v), m2⟩
    have h2 := fwd_eq V h ⟨(Projectivization.mk ℂ v hv, v), m1⟩
    have key := h.2 ⟨(Projectivization.mk ℂ v hv, v), m1⟩ ⟨(Projectivization.mk ℂ v hv, c • v), m2⟩
      c rfl rfl
    exact h1.trans (key.trans (by rw [← h2]))
  · intro p q c _ hq
    simp only [hq, F.2]
  · intro h
    apply Subtype.ext
    funext p
    exact fwd_eq V h p
  · intro F
    apply Subtype.ext
    funext v
    simp only [fwd]
    split_ifs with hv
    · subst hv; simpa using (F.2 0 0).symm
    · rfl
  · intro h p
    exact fwd_eq V h p

theorem part4 (A : Type) [CommRing A] [Nontrivial A] (f : Polynomial A) (hf : f.Monic) :
      ∃ b : Module.Basis (Fin f.natDegree) A (AdjoinRoot f),
        (∀ i, b i = AdjoinRoot.root f ^ (i : ℕ)) ∧
        (Algebra.leftMulMatrix b (AdjoinRoot.root f)).charpoly = f := by
  refine ⟨(AdjoinRoot.powerBasis' hf).basis, fun i => (AdjoinRoot.powerBasis' hf).basis_eq_pow i, ?_⟩
  set b : Module.Basis (Fin f.natDegree) A (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf (Matrix.charpoly_monic _)
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    apply Algebra.leftMulMatrix_injective b
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly _
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end OMA.S_mo_413582.Sol1

open OMA.S_mo_413582.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_413582.main :=
  ⟨part1, part2, part3, part4⟩
