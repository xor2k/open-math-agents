import OMAStatements.S_mo_433281
open OMA.S_mo_433281

namespace CliffordCounterexample

abbrev K := ZMod 2
abbrev V := ℕ →₀ K
noncomputable abbrev Q : QuadraticForm K V := 0
noncomputable abbrev A := CliffordAlgebra Q
abbrev E := TrivSqZeroExt A A

noncomputable def aug : A →ₐ[K] K :=
  CliffordAlgebra.lift Q ⟨0, by intro v; simp⟩

noncomputable def proj (n : ℕ) : V →ₗ[K] V :=
  LinearMap.id - (Finsupp.lsingle n).comp (Finsupp.lapply n)

noncomputable def gen (n : ℕ) : V →ₗ[K] E :=
  { toFun := fun v => ⟨CliffordAlgebra.ι Q (proj n v), v n • (1 : A)⟩
    map_add' := by
      intro x y
      ext
      · change CliffordAlgebra.ι Q (proj n (x + y)) =
            CliffordAlgebra.ι Q (proj n x) + CliffordAlgebra.ι Q (proj n y)
        simp
      · change (x + y) n • (1 : A) = x n • (1 : A) + y n • (1 : A)
        simp [add_smul]
    map_smul' := by
      intro c v
      ext
      · change CliffordAlgebra.ι Q (proj n (c • v)) = c • CliffordAlgebra.ι Q (proj n v)
        simp
      · change (c • v) n • (1 : A) = c • (v n • (1 : A))
        simp [smul_smul] }

lemma gen_sq (n : ℕ) (v : V) : gen n v * gen n v = algebraMap K E (Q v) := by
  rw [show Q v = 0 by rfl, map_zero]
  ext
  · change CliffordAlgebra.ι Q (proj n v) * CliffordAlgebra.ι Q (proj n v) = 0
    rw [CliffordAlgebra.ι_sq_scalar]
    simp
  · change CliffordAlgebra.ι Q (proj n v) * (v n • (1 : A)) +
        (v n • (1 : A)) * CliffordAlgebra.ι Q (proj n v) = 0
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← add_smul, ← two_mul, show (2 : K) = 0 by decide, zero_mul, zero_smul]

noncomputable def liftGen (n : ℕ) : A →ₐ[K] E :=
  CliffordAlgebra.lift Q ⟨gen n, gen_sq n⟩

lemma liftGen_ι (n : ℕ) (v : V) : liftGen n (CliffordAlgebra.ι Q v) = gen n v := by
  simp [liftGen]

lemma fix_large (x : A) : ∃ N : ℕ, ∀ n ≥ N, (liftGen n x).fst = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, fun n _ => ?_⟩
    rw [(liftGen n).commutes]
    rfl
  | ι v =>
    obtain ⟨N, hN⟩ := v.support.bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    have hz : v n = 0 := by
      by_contra hv
      have hh := hN (Finsupp.mem_support_iff.mpr hv)
      omega
    rw [liftGen_ι]
    change CliffordAlgebra.ι Q (proj n v) = _
    simp [proj, hz]
  | mul x y hx hy =>
    obtain ⟨Nx, hx⟩ := hx
    obtain ⟨Ny, hy⟩ := hy
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    rw [map_mul]
    change (liftGen n x).fst * (liftGen n y).fst = x * y
    rw [hx n (le_trans (le_max_left _ _) hn), hy n (le_trans (le_max_right _ _) hn)]
  | add x y hx hy =>
    obtain ⟨Nx, hx⟩ := hx
    obtain ⟨Ny, hy⟩ := hy
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    rw [map_add]
    change (liftGen n x).fst + (liftGen n y).fst = x + y
    rw [hx n (le_trans (le_max_left _ _) hn), hy n (le_trans (le_max_right _ _) hn)]

lemma annihilator (x : A) (h : ∀ v : V, x * CliffordAlgebra.ι Q v = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := fix_large x
  have hh := congrArg (fun a : A => (liftGen n a).snd) (h (Finsupp.single n 1))
  have hg : gen n (Finsupp.single n 1) = ⟨0, 1⟩ := by
    ext
    · change CliffordAlgebra.ι Q (proj n (Finsupp.single n 1)) = 0
      simp [proj]
    · change (Finsupp.single n (1 : K) n) • (1 : A) = 1
      simp
  simp only [map_mul, map_zero, liftGen_ι, hg] at hh
  change (liftGen n x).fst * 1 + (liftGen n x).snd * 0 = 0 at hh
  simpa [hn n le_rfl] using hh

end CliffordCounterexample

open CliffordCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  obtain ⟨e, he⟩ := h K V Q A
  let f : Module.Dual K A := aug.toLinearMap
  have ha : ∀ v : V, f.comp (Algebra.lsmul K K A (CliffordAlgebra.reverse (CliffordAlgebra.ι Q v))) = 0 := by
    intro v
    apply LinearMap.ext
    intro x
    change aug (CliffordAlgebra.reverse (CliffordAlgebra.ι Q v) * x) = 0
    simp [aug]
  have hz : e f 1 = 0 := annihilator _ (fun v => by
    have hh := he (CliffordAlgebra.ι Q v) f 1
    rw [ha] at hh
    simpa using hh.symm)
  have hzero : e f = 0 := by
    apply LinearMap.ext
    intro x
    have hh := (e f).map_smul x (1 : A)
    change e f (x * 1) = x * e f 1 at hh
    simpa [hz] using hh
  have hf : f = 0 := e.injective (hzero.trans e.map_zero.symm)
  have hh := LinearMap.congr_fun hf (1 : A)
  change aug 1 = 0 at hh
  rw [map_one] at hh
  exact one_ne_zero hh
