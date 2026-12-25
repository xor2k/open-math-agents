import OMAStatements.S_mo_283025

/-!
Source: https://mathoverflow.net/questions/283025
Credit: @Kay0k1

Algebraic dichotomy behind asking whether abstract isomorphism between
K_G(EG_bar) and K(C*_r(G)) forces the Baum-Connes assembly map mu to be an
isomorphism.

Proved:
1. For A = B = (N ->_0 Z) (nontrivial free abelian group of countable rank),
   there exists an injective non-surjective homomorphism mu : A ->+ B and a
   surjective non-injective homomorphism nu : A ->+ B, even though A and B
   are abstractly isomorphic (indeed A = B).
2. Even for rank 1 (A = B = Z), there exists an injective non-surjective
   homomorphism (multiplication by 2).
3. Noetherian rigidity (positive converse): if A is a Noetherian Z-module
   (e.g. finitely generated abelian group), B is abstractly isomorphic to A,
   and mu : A ->+ B is surjective, then mu is automatically an isomorphism
   (bijective).

Scope caveat: This proves the exact abelian-group / K-theory obstruction and
Noetherian rigidity theorem; it does NOT exhibit a specific locally compact
group G with unknown Baum-Connes status.
-/

open OMA.S_mo_283025

theorem OMA.solution : type_of% @OMA.S_mo_283025.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- A = ℕ →₀ ℤ
    refine ⟨inferInstance, ⟨AddEquiv.refl _⟩, ?_, ?_⟩
    · -- Injective, not surjective: forward shift n ↦ n + 1
      let μ : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) :=
        (Finsupp.lmapDomain ℤ ℤ Nat.succ).toAddMonoidHom
      refine ⟨μ, ?_, ?_⟩
      · intro f g hfg
        ext n
        have := congrArg (fun h : ℕ →₀ ℤ => h (n + 1)) hfg
        simpa [μ, Finsupp.mapDomain_apply, Nat.succ_injective] using this
      · intro hsurj
        obtain ⟨f, hf⟩ := hsurj (Finsupp.single 0 1)
        have h0 : (Finsupp.mapDomain Nat.succ f) 0 = 1 := by
          have := congrArg (fun h : ℕ →₀ ℤ => h 0) hf
          simpa [μ] using this
        have hz : (Finsupp.mapDomain Nat.succ f) 0 = 0 :=
          Finsupp.mapDomain_notin_range f 0 (by rintro ⟨k, hk⟩; omega)
        rw [hz] at h0
        omega
    · -- Surjective, not injective: backward shift (0 ↦ 0, n+1 ↦ n)
      let ν : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) :=
        (Finsupp.lmapDomain ℤ ℤ Nat.pred).toAddMonoidHom
      refine ⟨ν, ?_, ?_⟩
      · intro g
        refine ⟨Finsupp.mapDomain Nat.succ g, ?_⟩
        change Finsupp.mapDomain Nat.pred (Finsupp.mapDomain Nat.succ g) = g
        rw [← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
      · intro hinj
        have h12 : ν (Finsupp.single 0 1) = ν (Finsupp.single 1 1) := by
          simp [ν, Finsupp.mapDomain_single]
        have heq := hinj h12
        have h0 := congrArg (fun h : ℕ →₀ ℤ => h 0) heq
        simp at h0
  · -- ℤ: multiplication by 2 is injective, not surjective
    let μ : ℤ →+ ℤ := AddMonoidHom.mulLeft (2 : ℤ)
    refine ⟨μ, ?_, ?_⟩
    · intro a b hab
      change 2 * a = 2 * b at hab
      omega
    · intro hsurj
      obtain ⟨k, hk⟩ := hsurj 1
      change 2 * k = 1 at hk
      omega
  · -- Noetherian rigidity: surjective homomorphism to isomorphic group is bijective
    intro A B _ _ hN e μ hsurj
    refine ⟨?_, hsurj⟩
    let f : Module.End ℤ A := (e.symm.toAddMonoidHom.comp μ).toIntLinearMap
    have hf_surj : Function.Surjective f := e.symm.surjective.comp hsurj
    have hf_inj : Function.Injective f := by
      have hpow_surj : ∀ k : ℕ, Function.Surjective (f ^ k) := by
        intro k
        induction k with
        | zero => exact Function.surjective_id
        | succ k ih =>
          rw [pow_succ']
          exact hf_surj.comp ih
      have hmono : Monotone (fun k : ℕ => LinearMap.ker (f ^ k)) := by
        intro i j hij x hx
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        change (f ^ (i + d)) x = 0
        have hmul : (f ^ (i + d)) x = (f ^ d) ((f ^ i) x) := by
          rw [add_comm, pow_add]; rfl
        rw [hmul, LinearMap.mem_ker.mp hx, map_zero]
      obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN ⟨fun k => LinearMap.ker (f ^ k), hmono⟩
      have hstab : LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n) :=
        (hn (n + 1) (Nat.le_succ n)).symm
      rw [← LinearMap.ker_eq_bot]
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hpow_surj n x
        have hy_mem : y ∈ LinearMap.ker (f ^ (n + 1)) := by
          change (f ^ (n + 1)) y = 0
          have hstep : (f ^ (n + 1)) y = f ((f ^ n) y) := by
            rw [pow_succ']; rfl
          rw [hstep, hy]
          exact LinearMap.mem_ker.mp hx
        rw [hstab] at hy_mem
        rw [← hy]
        exact LinearMap.mem_ker.mp hy_mem
      · intro hx
        rw [hx]
        exact Submodule.zero_mem _
    intro a b hab
    apply hf_inj
    change e.symm (μ a) = e.symm (μ b)
    rw [hab]
