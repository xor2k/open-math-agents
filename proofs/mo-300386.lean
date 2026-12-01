import OMAStatements.S_mo_300386

/-!
# Proof of transversality of the Kostant slice for a principal sl₂-triple

Let `g` be a finite-dimensional complex semisimple Lie algebra with principal `sl₂`-triple
`(h, e, f)` (so `dim ker(ad e) = rank g`). For `x ∈ f + ker(ad e)`, we prove `g = ker(ad e) ⊕ [x, g]`:

1. Using finite-dimensional `sl₂`-endomorphism theory and Casimir generalized-eigenspace
   decomposition, we prove `ker(ad e)^(k+1) ≤ ker(ad e) ⊔ [f, ker(ad e)^k]`.
2. By induction on `k`, since `x - f ∈ ker(ad e)` commutes with `ad e`, we obtain
   `ker(ad e)^k ≤ ker(ad e) ⊔ [x, g]` for all `k`, and since `ad e` is nilpotent,
   `ker(ad e) ⊔ [x, g] = ⊤`.
3. Using regularity on a line `(1 - t) • x + t • y₀` to a regular element `y₀`, where the
   Engel subalgebra is an abelian Cartan subalgebra, we show `rank g ≤ dim ker(ad x)`,
   whence `dim ker(ad e) + dim [x, g] ≤ dim g` and `ker(ad e) ⊓ [x, g] = ⊥`.
-/

namespace MO300386

open LieAlgebra Module

section GenEigenspace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

lemma exists_sum_maxGenEigenspace (T : Module.End ℂ V) (w : V) :
    ∃ (t : Finset ℂ) (f : ℂ → V),
      (∀ μ ∈ t, f μ ∈ T.maxGenEigenspace μ) ∧ (∑ μ ∈ t, f μ = w) := by
  have htop : w ∈ ⨆ (μ : ℂ), T.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    trivial
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  refine ⟨g.support, fun μ => g μ, fun μ _ => hg μ, ?_⟩
  simpa [Finsupp.sum] using hsum

omit [Module.Finite ℂ V] in
lemma eq_zero_of_sum_maxGenEigenspace_eq_zero (T : Module.End ℂ V)
    {ι : Type*} (t : Finset ι) (φ : ι → ℂ) (hφ : Set.InjOn φ t)
    (g : ι → V) (hg : ∀ i ∈ t, g i ∈ T.maxGenEigenspace (φ i))
    (hsum : ∑ i ∈ t, g i = 0) :
    ∀ i ∈ t, g i = 0 := by
  classical
  let u : Finset ℂ := t.image φ
  let h : ℂ → V := fun μ => if hμ : ∃ i ∈ t, φ i = μ then g hμ.choose else 0
  have hh_mem : ∀ μ ∈ u, h μ ∈ T.maxGenEigenspace μ := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨i, hi, rfl⟩
    have hex : ∃ j ∈ t, φ j = φ i := ⟨i, hi, rfl⟩
    have hj_mem := hex.choose_spec.1
    have hj_eq : φ hex.choose = φ i := hex.choose_spec.2
    simp only [h, dif_pos hex]
    convert hg _ hj_mem using 2
    exact hj_eq.symm
  have hsum_u : ∑ μ ∈ u, h μ = 0 := by
    rw [← hsum]
    symm
    refine Finset.sum_nbij φ (fun i hi => Finset.mem_image_of_mem φ hi) hφ ?_ ?_
    · intro μ hμ
      rcases Finset.mem_image.mp hμ with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · intro i hi
      have hex : ∃ j ∈ t, φ j = φ i := ⟨i, hi, rfl⟩
      have hj_eq : hex.choose = i := hφ hex.choose_spec.1 hi hex.choose_spec.2
      simp only [h, dif_pos hex, hj_eq]
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (T.independent_maxGenEigenspace) u h hh_mem hsum_u
  intro i hi
  have hμ : φ i ∈ u := Finset.mem_image_of_mem φ hi
  have h0 := hind (φ i) hμ
  have hex : ∃ j ∈ t, φ j = φ i := ⟨i, hi, rfl⟩
  have hj_eq : hex.choose = i := hφ hex.choose_spec.1 hi hex.choose_spec.2
  simpa [h, dif_pos hex, hj_eq] using h0

end GenEigenspace

structure Sl2End (V : Type*) [AddCommGroup V] [Module ℂ V] where
  H : Module.End ℂ V
  E : Module.End ℂ V
  F : Module.End ℂ V
  hEF : E * F - F * E = H
  hHE : H * E - E * H = (2 : ℂ) • E
  hHF : H * F - F * H = -((2 : ℂ) • F)

namespace Sl2End

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (s : Sl2End V)

def symm : Sl2End V where
  H := -s.H
  E := s.F
  F := s.E
  hEF := by
    rw [← neg_eq_iff_eq_neg, neg_sub]
    exact s.hEF
  hHE := by
    calc
      (-s.H) * s.F - s.F * (-s.H) = -(s.H * s.F - s.F * s.H) := by noncomm_ring
      _ = -(-((2 : ℂ) • s.F)) := by rw [s.hHF]
      _ = (2 : ℂ) • s.F := neg_neg _
  hHF := by
    calc
      (-s.H) * s.E - s.E * (-s.H) = -(s.H * s.E - s.E * s.H) := by noncomm_ring
      _ = -((2 : ℂ) • s.E) := by rw [s.hHE]

def restrict (W : Submodule ℂ V)
    (hH : ∀ v ∈ W, s.H v ∈ W)
    (hE : ∀ v ∈ W, s.E v ∈ W)
    (hF : ∀ v ∈ W, s.F v ∈ W) : Sl2End W where
  H := s.H.restrict hH
  E := s.E.restrict hE
  F := s.F.restrict hF
  hEF := by
    ext ⟨v, hv⟩
    have h := congrArg (fun f : Module.End ℂ V => f v) s.hEF
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.restrict_apply] using h
  hHE := by
    ext ⟨v, hv⟩
    have h := congrArg (fun f : Module.End ℂ V => f v) s.hHE
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.restrict_apply] using h
  hHF := by
    ext ⟨v, hv⟩
    have h := congrArg (fun f : Module.End ℂ V => f v) s.hHF
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.restrict_apply] using h

lemma H_mul_E : s.H * s.E = s.E * (s.H + (2 : ℂ) • 1) := by
  calc
    s.H * s.E = s.H * s.E - s.E * s.H + s.E * s.H := by noncomm_ring
    _ = (2 : ℂ) • s.E + s.E * s.H := by rw [s.hHE]
    _ = s.E * (s.H + (2 : ℂ) • 1) := by
      rw [mul_add, mul_smul_comm, mul_one, add_comm]

lemma H_mul_F : s.H * s.F = s.F * (s.H - (2 : ℂ) • 1) := by
  calc
    s.H * s.F = s.H * s.F - s.F * s.H + s.F * s.H := by noncomm_ring
    _ = -((2 : ℂ) • s.F) + s.F * s.H := by rw [s.hHF]
    _ = s.F * (s.H - (2 : ℂ) • 1) := by
      rw [mul_sub, mul_smul_comm, mul_one, sub_eq_neg_add]

lemma H_mul_E_pow (k : ℕ) : s.H * s.E ^ k = s.E ^ k * (s.H + ((2 * k : ℕ) : ℂ) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      s.H * s.E ^ (k + 1) = (s.H * s.E ^ k) * s.E := by rw [pow_succ, ← mul_assoc]
      _ = s.E ^ k * (s.H + ((2 * k : ℕ) : ℂ) • 1) * s.E := by rw [ih]
      _ = s.E ^ k * (s.H * s.E + ((2 * k : ℕ) : ℂ) • s.E) := by
        rw [mul_assoc, add_mul, smul_mul_assoc, one_mul]
      _ = s.E ^ k * (s.E * (s.H + (2 : ℂ) • 1) + ((2 * k : ℕ) : ℂ) • s.E) := by
        rw [s.H_mul_E]
      _ = s.E ^ (k + 1) * (s.H + ((2 * (k + 1) : ℕ) : ℂ) • 1) := by
        rw [mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm, ← pow_succ,
          mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
        push_cast
        module

lemma shift_E_pow_one (μ : ℂ) (k : ℕ) :
    (s.H - (μ + 2 * k) • (1 : Module.End ℂ V)) * s.E ^ k =
      s.E ^ k * (s.H - μ • (1 : Module.End ℂ V)) := by
  calc
    (s.H - (μ + 2 * k) • (1 : Module.End ℂ V)) * s.E ^ k
      = s.H * s.E ^ k - ((μ + 2 * k) • (1 : Module.End ℂ V)) * s.E ^ k := sub_mul _ _ _
    _ = s.E ^ k * (s.H + ((2 * k : ℕ) : ℂ) • 1) - (μ + 2 * k) • s.E ^ k := by
      rw [s.H_mul_E_pow, smul_mul_assoc, one_mul]
    _ = s.E ^ k * (s.H - μ • (1 : Module.End ℂ V)) := by
      rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
      push_cast
      rw [add_smul]
      abel

lemma shift_E_pow (μ : ℂ) (k p : ℕ) :
    ((s.H - (μ + 2 * k) • (1 : Module.End ℂ V)) ^ p) * s.E ^ k =
      s.E ^ k * ((s.H - μ • (1 : Module.End ℂ V)) ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      ((s.H - (μ + 2 * k) • 1) ^ (p + 1)) * s.E ^ k
        = (s.H - (μ + 2 * k) • 1) * ((s.H - (μ + 2 * k) • 1) ^ p * s.E ^ k) := by
          rw [pow_succ', mul_assoc]
      _ = (s.H - (μ + 2 * k) • 1) * (s.E ^ k * (s.H - μ • 1) ^ p) := by rw [ih]
      _ = ((s.H - (μ + 2 * k) • 1) * s.E ^ k) * (s.H - μ • 1) ^ p := by rw [← mul_assoc]
      _ = (s.E ^ k * (s.H - μ • 1)) * (s.H - μ • 1) ^ p := by rw [s.shift_E_pow_one]
      _ = s.E ^ k * ((s.H - μ • 1) ^ (p + 1)) := by rw [mul_assoc, ← pow_succ']

lemma mapsTo_maxGenEigenspace_E_pow {μ : ℂ} {k : ℕ} {v : V}
    (hv : v ∈ s.H.maxGenEigenspace μ) :
    (s.E ^ k) v ∈ s.H.maxGenEigenspace (μ + 2 * k) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  rcases hv with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have h := congrArg (fun f : Module.End ℂ V => f v) (s.shift_E_pow μ k p)
  simp only [Module.End.mul_apply] at h
  rw [h, hp, map_zero]

lemma shift_F_one (μ : ℂ) :
    (s.H - (μ - 2) • (1 : Module.End ℂ V)) * s.F =
      s.F * (s.H - μ • (1 : Module.End ℂ V)) := by
  calc
    (s.H - (μ - 2) • (1 : Module.End ℂ V)) * s.F
      = s.H * s.F - (μ - 2) • s.F := by rw [sub_mul, smul_mul_assoc, one_mul]
    _ = s.F * (s.H - (2 : ℂ) • 1) - (μ - 2) • s.F := by rw [s.H_mul_F]
    _ = s.F * (s.H - μ • (1 : Module.End ℂ V)) := by
      rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, sub_smul]
      abel

lemma shift_F (μ : ℂ) (p : ℕ) :
    ((s.H - (μ - 2) • (1 : Module.End ℂ V)) ^ p) * s.F =
      s.F * ((s.H - μ • (1 : Module.End ℂ V)) ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      ((s.H - (μ - 2) • 1) ^ (p + 1)) * s.F
        = (s.H - (μ - 2) • 1) * ((s.H - (μ - 2) • 1) ^ p * s.F) := by
          rw [pow_succ', mul_assoc]
      _ = (s.H - (μ - 2) • 1) * (s.F * (s.H - μ • 1) ^ p) := by rw [ih]
      _ = ((s.H - (μ - 2) • 1) * s.F) * (s.H - μ • 1) ^ p := by rw [← mul_assoc]
      _ = (s.F * (s.H - μ • 1)) * (s.H - μ • 1) ^ p := by rw [s.shift_F_one]
      _ = s.F * ((s.H - μ • 1) ^ (p + 1)) := by rw [mul_assoc, ← pow_succ']

lemma mapsTo_maxGenEigenspace_F {μ : ℂ} {v : V}
    (hv : v ∈ s.H.maxGenEigenspace μ) :
    s.F v ∈ s.H.maxGenEigenspace (μ - 2) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  rcases hv with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have h := congrArg (fun f : Module.End ℂ V => f v) (s.shift_F μ p)
  simp only [Module.End.mul_apply] at h
  rw [h, hp, map_zero]

lemma mapsTo_maxGenEigenspace_EF {μ : ℂ} {v : V}
    (hv : v ∈ s.H.maxGenEigenspace μ) :
    s.E (s.F v) ∈ s.H.maxGenEigenspace μ := by
  have h := s.mapsTo_maxGenEigenspace_E_pow (k := 1) (s.mapsTo_maxGenEigenspace_F hv)
  simpa using h

lemma E_pow_succ_mul_F (k : ℕ) :
    s.E ^ (k + 1) * s.F - s.F * s.E ^ (k + 1) =
      ((k + 1 : ℕ) : ℂ) • ((s.H - (k : ℂ) • 1) * s.E ^ k) := by
  induction k with
  | zero =>
    simpa using s.hEF
  | succ k ih =>
    have hsplit : s.E ^ (k + 2) * s.F - s.F * s.E ^ (k + 2) =
        s.E * (s.E ^ (k + 1) * s.F - s.F * s.E ^ (k + 1)) +
        (s.E * s.F - s.F * s.E) * s.E ^ (k + 1) := by
      rw [pow_succ']
      noncomm_ring
    rw [hsplit, ih, s.hEF]
    have hEH : s.E * (s.H - (k : ℂ) • 1) = (s.H - ((k + 2 : ℕ) : ℂ) • 1) * s.E := by
      have h1 : s.E * s.H = (s.H - (2 : ℂ) • 1) * s.E := by
        calc
          s.E * s.H = s.H * s.E - (s.H * s.E - s.E * s.H) := by noncomm_ring
          _ = s.H * s.E - (2 : ℂ) • s.E := by rw [s.hHE]
          _ = (s.H - (2 : ℂ) • 1) * s.E := by rw [sub_mul, smul_mul_assoc, one_mul]
      calc
        s.E * (s.H - (k : ℂ) • 1) = s.E * s.H - (k : ℂ) • s.E := by
          rw [mul_sub, mul_smul_comm, mul_one]
        _ = (s.H - (2 : ℂ) • 1) * s.E - (k : ℂ) • s.E := by rw [h1]
        _ = (s.H - ((k + 2 : ℕ) : ℂ) • 1) * s.E := by
          rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
          push_cast
          rw [add_smul]
          abel
    calc
      s.E * ((k + 1 : ℕ) : ℂ) • ((s.H - (k : ℂ) • 1) * s.E ^ k) + s.H * s.E ^ (k + 1)
        = ((k + 1 : ℕ) : ℂ) • ((s.E * (s.H - (k : ℂ) • 1)) * s.E ^ k) + s.H * s.E ^ (k + 1) := by
          rw [mul_smul_comm, mul_assoc]
      _ = ((k + 1 : ℕ) : ℂ) • (((s.H - ((k + 2 : ℕ) : ℂ) • 1) * s.E) * s.E ^ k) +
            s.H * s.E ^ (k + 1) := by rw [hEH]
      _ = ((k + 1 : ℕ) : ℂ) • ((s.H - ((k + 2 : ℕ) : ℂ) • 1) * s.E ^ (k + 1)) +
            s.H * s.E ^ (k + 1) := by
          rw [mul_assoc, ← pow_succ']
      _ = ((k + 2 : ℕ) : ℂ) • ((s.H - ((k + 1 : ℕ) : ℂ) • 1) * s.E ^ (k + 1)) := by
          rw [sub_mul, smul_mul_assoc, one_mul, sub_mul, smul_mul_assoc, one_mul]
          push_cast
          module

lemma mapsTo_ker_E_H {v : V} (hv : s.E v = 0) : s.E (s.H v) = 0 := by
  have h1 : s.E * s.H = (s.H - (2 : ℂ) • 1) * s.E := by
    calc
      s.E * s.H = s.H * s.E - (s.H * s.E - s.E * s.H) := by noncomm_ring
      _ = s.H * s.E - (2 : ℂ) • s.E := by rw [s.hHE]
      _ = (s.H - (2 : ℂ) • 1) * s.E := by rw [sub_mul, smul_mul_assoc, one_mul]
  have h := congrArg (fun g : Module.End ℂ V => g v) h1
  simp only [Module.End.mul_apply, hv, map_zero] at h
  exact h

lemma mapsTo_ker_E_H_sub_pow {v : V} (hv : s.E v = 0) (μ : ℂ) (p : ℕ) :
    s.E (((s.H - μ • 1) ^ p) v) = 0 := by
  induction p with
  | zero => simpa using hv
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, s.mapsTo_ker_E_H ih, ih, smul_zero, sub_zero]

lemma H_pow_F_of_prim {u : V} {μ : ℂ} (hHu : s.H u = μ • u) (k : ℕ) :
    s.H ((s.F ^ k) u) = (μ - 2 * (k : ℂ)) • (s.F ^ k) u := by
  induction k with
  | zero => simpa using hHu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := congrArg (fun f : Module.End ℂ V => f ((s.F ^ k) u)) s.H_mul_F
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h
    rw [h, ih, ← sub_smul, map_smul]
    congr 1
    push_cast
    ring

lemma E_pow_succ_F_of_prim {u : V} {μ : ℂ} (hHu : s.H u = μ • u) (hEu : s.E u = 0) (k : ℕ) :
    s.E ((s.F ^ (k + 1)) u) = (((k + 1 : ℕ) : ℂ) * (μ - (k : ℂ))) • (s.F ^ k) u := by
  induction k with
  | zero =>
    have h := congrArg (fun f : Module.End ℂ V => f u) s.hEF
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hEu, map_zero, sub_zero] at h
    simpa [hHu] using h
  | succ k ih =>
    have h := congrArg (fun f : Module.End ℂ V => f ((s.F ^ (k + 1)) u)) s.hEF
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    have hEF' : s.E ((s.F ^ (k + 2)) u) = s.F (s.E ((s.F ^ (k + 1)) u)) + s.H ((s.F ^ (k + 1)) u) := by
      rw [pow_succ' (s.F) (k + 1), Module.End.mul_apply]
      calc
        s.E (s.F ((s.F ^ (k + 1)) u))
          = (s.E (s.F ((s.F ^ (k + 1)) u)) - s.F (s.E ((s.F ^ (k + 1)) u))) +
            s.F (s.E ((s.F ^ (k + 1)) u)) := by abel
        _ = s.H ((s.F ^ (k + 1)) u) + s.F (s.E ((s.F ^ (k + 1)) u)) := by rw [h]
        _ = _ := add_comm _ _
    have hFk : s.F ((s.F ^ k) u) = (s.F ^ (k + 1)) u := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hEF', ih, map_smul, hFk, s.H_pow_F_of_prim hHu (k + 1), ← add_smul]
    congr 1
    push_cast
    ring

lemma exists_nat_of_prim [Module.Finite ℂ V] {u : V} {μ : ℂ}
    (hu : u ≠ 0) (hHu : s.H u = μ • u) (hEu : s.E u = 0) :
    ∃ n : ℕ, μ = (n : ℂ) := by
  have hex_zero : ∃ k : ℕ, (s.F ^ k) u = 0 := by
    by_contra hne
    push Not at hne
    have h_inj : Function.Injective (fun k : ℕ => μ - 2 * (k : ℂ)) := by
      intro a b hab
      have h1 : (2 : ℂ) * (a : ℂ) = 2 * (b : ℂ) := by linear_combination -hab
      have h2 : (a : ℂ) = (b : ℂ) := mul_left_cancel₀ (by norm_num) h1
      exact Nat.cast_injective h2
    have h_eig : ∀ k : ℕ, s.H.HasEigenvector (μ - 2 * (k : ℂ)) ((s.F ^ k) u) := by
      intro k
      refine ⟨?_, hne k⟩
      rw [Module.End.mem_eigenspace_iff]
      exact s.H_pow_F_of_prim hHu k
    have hli := s.H.eigenvectors_linearIndependent' _ h_inj _ h_eig
    have hle := (hli.comp (Fin.val : Fin (finrank ℂ V + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    exact absurd hle (Nat.not_le_of_gt (Nat.lt_succ_self (finrank ℂ V)))
  obtain ⟨n, hn1, hn2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => (s.F ^ k) u = 0)
    (by simpa using hu) hex_zero
  refine ⟨n, ?_⟩
  have h := s.E_pow_succ_F_of_prim hHu hEu n
  rw [hn2, map_zero, eq_comm, smul_eq_zero] at h
  rcases h with hcoeff | hzero
  · rw [mul_eq_zero] at hcoeff
    rcases hcoeff with hn0 | hsub
    · exact False.elim (Nat.cast_add_one_ne_zero n (by simpa using hn0))
    · exact sub_eq_zero.mp hsub
  · exact False.elim (hn1 hzero)

lemma exists_E_pow_eq_zero [Module.Finite ℂ V] (w : V) :
    ∃ k : ℕ, (s.E ^ k) w = 0 := by
  have h_gen : ∀ (μ : ℂ) (v : V), v ∈ s.H.maxGenEigenspace μ → ∃ k : ℕ, (s.E ^ k) v = 0 := by
    intro μ v hv
    by_contra hne
    push Not at hne
    have h_inj : Function.Injective (fun k : ℕ => μ + 2 * (k : ℂ)) := by
      intro a b hab
      have h1 : (2 : ℂ) * (a : ℂ) = 2 * (b : ℂ) := by linear_combination hab
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h1)
    have h_mem : ∀ k : ℕ, (s.E ^ k) v ∈ s.H.maxGenEigenspace (μ + 2 * (k : ℂ)) :=
      fun k => s.mapsTo_maxGenEigenspace_E_pow hv
    have hli : LinearIndependent ℂ (fun k : ℕ => (s.E ^ k) v) :=
      (s.H.independent_maxGenEigenspace.comp h_inj).linearIndependent _ h_mem hne
    have hle := (hli.comp (Fin.val : Fin (finrank ℂ V + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    exact absurd hle (Nat.not_le_of_gt (Nat.lt_succ_self (finrank ℂ V)))
  obtain ⟨t, f, hf_mem, rfl⟩ := exists_sum_maxGenEigenspace s.H w
  choose ks hks using fun μ (hμ : μ ∈ t) => h_gen μ (f μ) (hf_mem μ hμ)
  let K : ℕ := t.sup (fun μ => if hμ : μ ∈ t then ks μ hμ else 0)
  refine ⟨K, ?_⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hle : ks μ hμ ≤ K := by
    have h1 := Finset.le_sup (f := fun μ => if hμ : μ ∈ t then ks μ hμ else 0) hμ
    simpa [dif_pos hμ] using h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, add_comm, pow_add, Module.End.mul_apply, hks μ hμ, map_zero]

lemma prim_of_mem_maxGenEigenspace_inter_ker [Module.Finite ℂ V] {v : V} {μ : ℂ}
    (hv0 : v ≠ 0) (hv_gen : v ∈ s.H.maxGenEigenspace μ) (hv_ker : s.E v = 0) :
    ∃ p : ℕ,
      let u := ((s.H - μ • 1) ^ p) v
      u ≠ 0 ∧ s.H u = μ • u ∧ s.E u = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hv_gen
  rcases hv_gen with ⟨k, hk⟩
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => ((s.H - μ • 1) ^ k) v = 0) (by simpa using hv0) ⟨k, hk⟩
  refine ⟨p, hp1, ?_, s.mapsTo_ker_E_H_sub_pow hv_ker μ p⟩
  have hsub : (s.H - μ • 1) (((s.H - μ • 1) ^ p) v) = 0 := by
    rwa [← Module.End.mul_apply, ← pow_succ']
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hsub
  exact hsub

lemma disjoint_ker_E_range_F [Module.Finite ℂ V] :
    Disjoint (LinearMap.ker s.E) (LinearMap.range s.F) := by
  rw [Submodule.disjoint_def]
  intro v hv_ker hv_range
  by_contra hv0
  rcases hv_range with ⟨w, hw⟩
  obtain ⟨t, f, hf_mem, rfl⟩ := exists_sum_maxGenEigenspace s.H w
  have hv_sum : v = ∑ μ ∈ t, s.F (f μ) := by rw [← hw, map_sum]
  have hEv_zero : ∑ μ ∈ t, s.E (s.F (f μ)) = 0 := by
    have hEv : s.E v = 0 := hv_ker
    rw [hv_sum, map_sum] at hEv
    exact hEv
  have hEF_mem : ∀ μ ∈ t, s.E (s.F (f μ)) ∈ s.H.maxGenEigenspace μ :=
    fun μ hμ => s.mapsTo_maxGenEigenspace_EF (hf_mem μ hμ)
  have hEF_zero := eq_zero_of_sum_maxGenEigenspace_eq_zero s.H t id (Set.injOn_id _)
    (fun μ => s.E (s.F (f μ))) hEF_mem hEv_zero
  have hex_nz : ∃ μ ∈ t, s.F (f μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    rw [hv_sum]
    exact Finset.sum_eq_zero hall
  rcases hex_nz with ⟨μ, hμ, hv'0⟩
  set w' := f μ
  set v' := s.F w'
  have hw'0 : w' ≠ 0 := by
    intro h0
    apply hv'0
    simp [v', h0]
  have hv'_ker : s.E v' = 0 := hEF_zero μ hμ
  have hv'_gen : v' ∈ s.H.maxGenEigenspace (μ - 2) :=
    s.mapsTo_maxGenEigenspace_F (hf_mem μ hμ)
  obtain ⟨p, hu0, hHu, hEu⟩ := s.prim_of_mem_maxGenEigenspace_inter_ker hv'0 hv'_gen hv'_ker
  obtain ⟨n, hn⟩ := s.exists_nat_of_prim hu0 hHu hEu
  obtain ⟨k, hk⟩ := s.exists_E_pow_eq_zero w'
  obtain ⟨m, hm1, hm2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (s.E ^ k) w' = 0) (by simpa using hw'0) ⟨k, hk⟩
  have hcomm := congrArg (fun g : Module.End ℂ V => g w') (s.E_pow_succ_mul_F m)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hm2, map_zero,
    LinearMap.smul_apply] at hcomm
  have hEmF : (s.E ^ (m + 1)) (s.F w') = 0 := by
    rw [pow_succ, Module.End.mul_apply]
    have h0 : s.E (s.F w') = 0 := hv'_ker
    rw [h0, map_zero]
  rw [hEmF, sub_zero] at hcomm
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hHm : (s.H - (m : ℂ) • 1) ((s.E ^ m) w') = 0 := by
    exact smul_eq_zero.mp hcomm.symm |>.resolve_left hm_ne
  have hHm_mem : (s.E ^ m) w' ∈ s.H.maxGenEigenspace (m : ℂ) := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa using hHm⟩
  have hEm_mem : (s.E ^ m) w' ∈ s.H.maxGenEigenspace (μ + 2 * (m : ℂ)) :=
    s.mapsTo_maxGenEigenspace_E_pow (hf_mem μ hμ)
  have hμ_eq : (m : ℂ) = μ + 2 * (m : ℂ) := by
    by_contra hne
    have hbot := (Submodule.disjoint_def.mp
      (s.H.independent_maxGenEigenspace.pairwiseDisjoint hne)) _ hHm_mem hEm_mem
    exact hm1 hbot
  have hbad : ((n + m + 2 : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination -hn - hμ_eq
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + m + 1)) hbad

lemma isCompl_ker_E_range_F [Module.Finite ℂ V] :
    IsCompl (LinearMap.ker s.E) (LinearMap.range s.F) := by
  have hdisj1 := s.disjoint_ker_E_range_F
  have hdisj2 : Disjoint (LinearMap.ker s.F) (LinearMap.range s.E) := s.symm.disjoint_ker_E_range_F
  have h1 : finrank ℂ (LinearMap.ker s.E) + finrank ℂ (LinearMap.range s.F) ≤ finrank ℂ V := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker s.E) (LinearMap.range s.F)
    rw [hdisj1.eq_bot, finrank_bot, add_zero] at hsup
    rw [← hsup]
    exact Submodule.finrank_le _
  have h2 : finrank ℂ (LinearMap.ker s.F) + finrank ℂ (LinearMap.range s.E) ≤ finrank ℂ V := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker s.F) (LinearMap.range s.E)
    rw [hdisj2.eq_bot, finrank_bot, add_zero] at hsup
    rw [← hsup]
    exact Submodule.finrank_le _
  have hrkE := LinearMap.finrank_range_add_finrank_ker s.E
  have hrkF := LinearMap.finrank_range_add_finrank_ker s.F
  have hsum_eq : finrank ℂ (LinearMap.ker s.E) + finrank ℂ (LinearMap.range s.F) = finrank ℂ V := by
    omega
  refine ⟨hdisj1, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker s.E) (LinearMap.range s.F)
  rw [hdisj1.eq_bot, finrank_bot, add_zero] at hsup
  omega

end Basic

section Casimir

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (s : Sl2End V)

noncomputable def casimir : Module.End ℂ V :=
  (4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2

lemma commute_H_casimir : Commute s.H s.casimir := by
  unfold Commute SemiconjBy casimir
  have hHE : s.H * s.E = s.E * s.H + (2 : ℂ) • s.E := by
    calc
      s.H * s.E = (s.H * s.E - s.E * s.H) + s.E * s.H := by noncomm_ring
      _ = (2 : ℂ) • s.E + s.E * s.H := by rw [s.hHE]
      _ = s.E * s.H + (2 : ℂ) • s.E := add_comm _ _
  have hHF : s.H * s.F = s.F * s.H - (2 : ℂ) • s.F := by
    calc
      s.H * s.F = (s.H * s.F - s.F * s.H) + s.F * s.H := by noncomm_ring
      _ = -((2 : ℂ) • s.F) + s.F * s.H := by rw [s.hHF]
      _ = s.F * s.H - (2 : ℂ) • s.F := (sub_eq_neg_add (s.F * s.H) ((2 : ℂ) • s.F)).symm
  have hHFE : s.H * (s.F * s.E) = (s.F * s.E) * s.H := by
    calc
      s.H * (s.F * s.E) = (s.H * s.F) * s.E := by rw [mul_assoc]
      _ = (s.F * s.H - (2 : ℂ) • s.F) * s.E := by rw [hHF]
      _ = s.F * (s.H * s.E) - (2 : ℂ) • (s.F * s.E) := by
        rw [sub_mul, mul_assoc, smul_mul_assoc]
      _ = s.F * (s.E * s.H + (2 : ℂ) • s.E) - (2 : ℂ) • (s.F * s.E) := by rw [hHE]
      _ = (s.F * s.E) * s.H := by
        rw [mul_add, mul_smul_comm, ← mul_assoc]
        abel
  calc
    s.H * ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2)
      = (4 : ℂ) • (s.H * (s.F * s.E)) + (2 : ℂ) • (s.H * s.H) + s.H * s.H ^ 2 := by
        simp only [mul_add, mul_smul_comm]
    _ = (4 : ℂ) • ((s.F * s.E) * s.H) + (2 : ℂ) • (s.H * s.H) + s.H ^ 2 * s.H := by
        rw [hHFE, sq, mul_assoc, ← mul_assoc s.H s.H s.H]
    _ = ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2) * s.H := by
        simp only [add_mul, smul_mul_assoc, sq]

lemma commute_E_casimir : Commute s.E s.casimir := by
  unfold Commute SemiconjBy casimir
  have hEF : s.E * s.F = s.F * s.E + s.H := by
    calc
      s.E * s.F = (s.E * s.F - s.F * s.E) + s.F * s.E := by noncomm_ring
      _ = s.H + s.F * s.E := by rw [s.hEF]
      _ = s.F * s.E + s.H := add_comm _ _
  have hEH : s.E * s.H = s.H * s.E - (2 : ℂ) • s.E := by
    calc
      s.E * s.H = s.H * s.E - (s.H * s.E - s.E * s.H) := by noncomm_ring
      _ = s.H * s.E - (2 : ℂ) • s.E := by rw [s.hHE]
  have hEH2 : s.E * s.H ^ 2 - s.H ^ 2 * s.E = -((4 : ℂ) • (s.H * s.E)) + (4 : ℂ) • s.E := by
    have h1 : s.E * s.H ^ 2 = (s.E * s.H) * s.H := by rw [sq, mul_assoc]
    have h2 : s.H ^ 2 * s.E = s.H * (s.H * s.E) := by rw [sq, mul_assoc]
    rw [h1, hEH, sub_mul, mul_assoc, hEH, mul_sub, smul_mul_assoc, mul_smul_comm, h2]
    rw [hEH]
    module
  have hE_FE : (4 : ℂ) • (s.E * (s.F * s.E) - (s.F * s.E) * s.E) = (4 : ℂ) • (s.H * s.E) := by
    rw [← mul_assoc, hEF, add_mul]
    congr 1
    abel
  have hE_H : (2 : ℂ) • (s.E * s.H - s.H * s.E) = -((4 : ℂ) • s.E) := by
    rw [hEH]
    have hsmul2 : (2 : ℂ) • ((2 : ℂ) • s.E) = (4 : ℂ) • s.E := by
      rw [smul_smul]; norm_num
    calc
      (2 : ℂ) • (s.H * s.E - (2 : ℂ) • s.E - s.H * s.E)
        = (2 : ℂ) • (-((2 : ℂ) • s.E)) := by congr 1; abel
      _ = -((4 : ℂ) • s.E) := by rw [smul_neg, hsmul2]
  have hdiff : s.E * s.casimir - s.casimir * s.E = 0 := by
    unfold casimir
    calc
      s.E * ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2) -
          ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2) * s.E
        = (4 : ℂ) • (s.E * (s.F * s.E) - (s.F * s.E) * s.E) +
          (2 : ℂ) • (s.E * s.H - s.H * s.E) + (s.E * s.H ^ 2 - s.H ^ 2 * s.E) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
            abel
      _ = (4 : ℂ) • (s.H * s.E) + (-((4 : ℂ) • s.E)) +
            (-((4 : ℂ) • (s.H * s.E)) + (4 : ℂ) • s.E) := by rw [hE_FE, hE_H, hEH2]
      _ = 0 := by abel
  exact sub_eq_zero.mp hdiff

lemma commute_F_casimir : Commute s.F s.casimir := by
  unfold Commute SemiconjBy casimir
  have hEF : s.E * s.F = s.F * s.E + s.H := by
    calc
      s.E * s.F = (s.E * s.F - s.F * s.E) + s.F * s.E := by noncomm_ring
      _ = s.H + s.F * s.E := by rw [s.hEF]
      _ = s.F * s.E + s.H := add_comm _ _
  have hFH : s.F * s.H = s.H * s.F + (2 : ℂ) • s.F := by
    calc
      s.F * s.H = s.H * s.F - (s.H * s.F - s.F * s.H) := by noncomm_ring
      _ = s.H * s.F - (-((2 : ℂ) • s.F)) := by rw [s.hHF]
      _ = s.H * s.F + (2 : ℂ) • s.F := sub_neg_eq_add _ _
  have hFH2 : s.F * s.H ^ 2 - s.H ^ 2 * s.F = (4 : ℂ) • (s.F * s.H) - (4 : ℂ) • s.F := by
    have h1 : s.F * s.H ^ 2 = (s.F * s.H) * s.H := by rw [sq, mul_assoc]
    have h2 : s.H ^ 2 * s.F = s.H * (s.H * s.F) := by rw [sq, mul_assoc]
    have hHF' : s.H * s.F = s.F * s.H - (2 : ℂ) • s.F := by
      calc
        s.H * s.F = (s.H * s.F - s.F * s.H) + s.F * s.H := by noncomm_ring
        _ = -((2 : ℂ) • s.F) + s.F * s.H := by rw [s.hHF]
        _ = s.F * s.H - (2 : ℂ) • s.F := (sub_eq_neg_add (s.F * s.H) ((2 : ℂ) • s.F)).symm
    rw [h1, h2, hHF', mul_sub, mul_smul_comm, mul_assoc, hHF']
    rw [← mul_assoc s.F s.H s.H, ← mul_assoc s.H s.F s.H, hHF', sub_mul, smul_mul_assoc]
    module
  have hF_FE : (4 : ℂ) • (s.F * (s.F * s.E) - (s.F * s.E) * s.F) = -((4 : ℂ) • (s.F * s.H)) := by
    have h_inner : s.F * (s.F * s.E) - (s.F * s.E) * s.F = -(s.F * s.H) := by
      rw [mul_assoc, hEF, mul_add]
      abel
    rw [h_inner, smul_neg]
  have hF_H : (2 : ℂ) • (s.F * s.H - s.H * s.F) = (4 : ℂ) • s.F := by
    rw [hFH]
    have hsmul2 : (2 : ℂ) • ((2 : ℂ) • s.F) = (4 : ℂ) • s.F := by
      rw [smul_smul]; norm_num
    calc
      (2 : ℂ) • (s.H * s.F + (2 : ℂ) • s.F - s.H * s.F)
        = (2 : ℂ) • ((2 : ℂ) • s.F) := by congr 1; abel
      _ = (4 : ℂ) • s.F := hsmul2
  have hdiff : s.F * s.casimir - s.casimir * s.F = 0 := by
    unfold casimir
    calc
      s.F * ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2) -
          ((4 : ℂ) • (s.F * s.E) + (2 : ℂ) • s.H + s.H ^ 2) * s.F
        = (4 : ℂ) • (s.F * (s.F * s.E) - (s.F * s.E) * s.F) +
          (2 : ℂ) • (s.F * s.H - s.H * s.F) + (s.F * s.H ^ 2 - s.H ^ 2 * s.F) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
            abel
      _ = -((4 : ℂ) • (s.F * s.H)) + (4 : ℂ) • s.F +
            ((4 : ℂ) • (s.F * s.H) - (4 : ℂ) • s.F) := by rw [hF_FE, hF_H, hFH2]
      _ = 0 := by abel
  exact sub_eq_zero.mp hdiff

lemma casimir_apply_of_prim {u : V} {μ : ℂ} (hHu : s.H u = μ • u) (hEu : s.E u = 0) :
    s.casimir u = (μ * (μ + 2)) • u := by
  unfold casimir
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, sq, hEu, map_zero,
    smul_zero, zero_add, hHu, map_smul, smul_smul, ← add_smul]
  congr 1
  ring

lemma casimir_eigen_on_prim_block [Module.Finite ℂ V] {c : ℂ}
    (hc : s.casimir.maxGenEigenspace c ≠ ⊥) :
    ∃ n : ℕ, c = ((n * (n + 2) : ℕ) : ℂ) ∧
      ∀ (lam : ℂ) (u : V), u ∈ s.casimir.maxGenEigenspace c →
        s.E u = 0 → s.H u = lam • u → u ≠ 0 → lam = (n : ℂ) := by
  set W := s.casimir.maxGenEigenspace c
  have hH_W : ∀ v ∈ W, s.H v ∈ W := fun v hv =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_H_casimir.symm c hv
  have hE_W : ∀ v ∈ W, s.E v ∈ W := fun v hv =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c hv
  have hF_W : ∀ v ∈ W, s.F v ∈ W := fun v hv =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_F_casimir.symm c hv
  let sW := s.restrict W hH_W hE_W hF_W
  have hW_ne : ∃ v : V, v ∈ W ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    rw [eq_bot_iff]
    intro v hv
    exact h v hv
  rcases hW_ne with ⟨v₀, hv₀_W, hv₀_ne⟩
  obtain ⟨t, f, hf_mem, hsum⟩ := exists_sum_maxGenEigenspace sW.H ⟨v₀, hv₀_W⟩
  have hex_nz : ∃ μ ∈ t, f μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀_ne
    have h0 : (⟨v₀, hv₀_W⟩ : W) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero hall
    exact congrArg Subtype.val h0
  rcases hex_nz with ⟨μ₀, hμ₀, hf_nz⟩
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (sW.E ^ k) (f μ₀) = 0) (by simpa using hf_nz)
    (sW.exists_E_pow_eq_zero (f μ₀))
  set y : W := (sW.E ^ r) (f μ₀)
  have hy_gen : y ∈ sW.H.maxGenEigenspace (μ₀ + 2 * (r : ℂ)) :=
    sW.mapsTo_maxGenEigenspace_E_pow (hf_mem μ₀ hμ₀)
  have hy_ker : sW.E y = 0 := by
    rwa [← Module.End.mul_apply, ← pow_succ']
  obtain ⟨p, hu0, hHu, hEu⟩ := sW.prim_of_mem_maxGenEigenspace_inter_ker hr1 hy_gen hy_ker
  let u0 : W := ((sW.H - (μ₀ + 2 * (r : ℂ)) • 1) ^ p) y
  obtain ⟨n, hn⟩ := sW.exists_nat_of_prim hu0 hHu hEu
  have hc_eq : c = ((n * (n + 2) : ℕ) : ℂ) := by
    have hu0_val : (u0 : V) ≠ 0 := fun h => hu0 (Subtype.ext h)
    have hHu_val : s.H (u0 : V) = (n : ℂ) • (u0 : V) := by
      have := congrArg Subtype.val hHu
      simpa [u0, sW, restrict, hn] using this
    have hEu_val : s.E (u0 : V) = 0 := by
      have := congrArg Subtype.val hEu
      simpa [u0, sW, restrict] using this
    have hΩu : s.casimir (u0 : V) = ((n * (n + 2) : ℕ) : ℂ) • (u0 : V) := by
      simpa [Nat.cast_mul, Nat.cast_add] using s.casimir_apply_of_prim hHu_val hEu_val
    have hu_gen : (u0 : V) ∈ s.casimir.maxGenEigenspace ((n * (n + 2) : ℕ) : ℂ) := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simpa [sub_eq_zero] using hΩu
    have hu_W : (u0 : V) ∈ s.casimir.maxGenEigenspace c := u0.2
    by_contra hne
    have hbot := (Submodule.disjoint_def.mp
      (s.casimir.independent_maxGenEigenspace.pairwiseDisjoint hne)) _ hu_W hu_gen
    exact hu0_val hbot
  refine ⟨n, hc_eq, ?_⟩
  intro lam u huW huE huH hu0
  have huW' : (⟨u, huW⟩ : W) ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hHu' : sW.H ⟨u, huW⟩ = lam • ⟨u, huW⟩ := Subtype.ext huH
  have hEu' : sW.E ⟨u, huW⟩ = 0 := Subtype.ext huE
  obtain ⟨m, hm⟩ := sW.exists_nat_of_prim huW' hHu' hEu'
  have hΩu : s.casimir u = ((m * (m + 2) : ℕ) : ℂ) • u := by
    simpa [Nat.cast_mul, Nat.cast_add] using s.casimir_apply_of_prim (by simpa [hm] using huH) huE
  have hu_gen : u ∈ s.casimir.maxGenEigenspace ((m * (m + 2) : ℕ) : ℂ) := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simpa [sub_eq_zero] using hΩu
  have heq_c : c = ((m * (m + 2) : ℕ) : ℂ) := by
    by_contra hne
    have hbot := (Submodule.disjoint_def.mp
      (s.casimir.independent_maxGenEigenspace.pairwiseDisjoint hne)) _ huW hu_gen
    exact hu0 hbot
  have hmn_C : ((m * (m + 2) : ℕ) : ℂ) = ((n * (n + 2) : ℕ) : ℂ) := by
    rw [← heq_c, hc_eq]
  have hmn : m * (m + 2) = n * (n + 2) := Nat.cast_injective hmn_C
  have hmn_eq : m = n := by nlinarith
  rw [hm, hmn_eq]

lemma weight_in_casimir_block [Module.Finite ℂ V] {c : ℂ} {n : ℕ}
    (_hc_eq : c = ((n * (n + 2) : ℕ) : ℂ))
    (hprim : ∀ (lam : ℂ) (u : V), u ∈ s.casimir.maxGenEigenspace c →
      s.E u = 0 → s.H u = lam • u → u ≠ 0 → lam = (n : ℂ))
    {lam : ℂ} {v : V} (hv0 : v ≠ 0) (hvW : v ∈ s.casimir.maxGenEigenspace c)
    (hvH : v ∈ s.H.maxGenEigenspace lam) :
    ∃ r : ℕ, lam = (n : ℂ) - 2 * (r : ℂ) := by
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (s.E ^ k) v = 0) (by simpa using hv0)
    (s.exists_E_pow_eq_zero v)
  set y := (s.E ^ r) v
  have hyW : y ∈ s.casimir.maxGenEigenspace c := by
    clear hvH hr1 hr2
    induction r with
    | zero => simpa [y] using hvW
    | succ r ih =>
      simp only [y] at ih ⊢
      rw [pow_succ', Module.End.mul_apply]
      exact s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c ih
  have hyH : y ∈ s.H.maxGenEigenspace (lam + 2 * (r : ℂ)) :=
    s.mapsTo_maxGenEigenspace_E_pow hvH
  have hyE : s.E y = 0 := by rwa [← Module.End.mul_apply, ← pow_succ']
  obtain ⟨p, hu0, hHu, hEu⟩ := s.prim_of_mem_maxGenEigenspace_inter_ker hr1 hyH hyE
  set u := ((s.H - (lam + 2 * (r : ℂ)) • 1) ^ p) y
  have huW : u ∈ s.casimir.maxGenEigenspace c := by
    have hp_comm : ∀ q : ℕ, ((s.H - (lam + 2 * (r : ℂ)) • 1) ^ q) y ∈ s.casimir.maxGenEigenspace c := by
      intro q
      induction q with
      | zero => simpa using hyW
      | succ q ih =>
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply]
        exact Submodule.sub_mem _
          (s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_H_casimir.symm c ih)
          (Submodule.smul_mem _ _ ih)
    exact hp_comm p
  have hlam_eq := hprim (lam + 2 * (r : ℂ)) u huW hEu hHu hu0
  refine ⟨r, ?_⟩
  linear_combination hlam_eq

lemma E_pow_eq_zero_of_lt_casimir [Module.Finite ℂ V] {c : ℂ} {n : ℕ}
    (hc_eq : c = ((n * (n + 2) : ℕ) : ℂ))
    (hprim : ∀ (lam : ℂ) (u : V), u ∈ s.casimir.maxGenEigenspace c →
      s.E u = 0 → s.H u = lam • u → u ≠ 0 → lam = (n : ℂ))
    {j k : ℕ} (hjk : j < k) {v : V}
    (hvW : v ∈ s.casimir.maxGenEigenspace c)
    (hvH : v ∈ s.H.maxGenEigenspace ((n : ℂ) - 2 * (j : ℂ))) :
    (s.E ^ k) v = 0 := by
  by_contra hnz
  have hEkW : (s.E ^ k) v ∈ s.casimir.maxGenEigenspace c := by
    induction k with
    | zero => exact False.elim (Nat.not_lt_zero j hjk)
    | succ k ih =>
      by_cases hjk' : j < k
      · rw [pow_succ', Module.End.mul_apply]
        have h0 := ih hjk' (by
          intro h_zero
          apply hnz
          rw [pow_succ', Module.End.mul_apply, h_zero, map_zero])
        exact s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c h0
      · have hj_eq : j = k := by omega
        subst hj_eq
        clear ih hjk hjk'
        have hpow : ∀ m : ℕ, (s.E ^ m) v ∈ s.casimir.maxGenEigenspace c := by
          intro m
          induction m with
          | zero => simpa using hvW
          | succ m ihm =>
            rw [pow_succ', Module.End.mul_apply]
            exact s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c ihm
        exact hpow (j + 1)
  have hEkH : (s.E ^ k) v ∈ s.H.maxGenEigenspace (((n : ℂ) - 2 * (j : ℂ)) + 2 * (k : ℂ)) :=
    s.mapsTo_maxGenEigenspace_E_pow hvH
  obtain ⟨r, hr⟩ := s.weight_in_casimir_block hc_eq hprim hnz hEkW hEkH
  have hbad : ((k + r : ℕ) : ℂ) = (j : ℂ) := by
    have h1 : (2 : ℂ) * ((k + r : ℕ) : ℂ) = 2 * (j : ℂ) := by
      push_cast
      linear_combination hr
    exact mul_left_cancel₀ (by norm_num) h1
  have hbad_nat : k + r = j := Nat.cast_injective hbad
  omega

lemma E_pow_ne_zero_of_le_casimir [Module.Finite ℂ V] {c : ℂ} {n : ℕ}
    (_hc_eq : c = ((n * (n + 2) : ℕ) : ℂ))
    (hprim : ∀ (lam : ℂ) (u : V), u ∈ s.casimir.maxGenEigenspace c →
      s.E u = 0 → s.H u = lam • u → u ≠ 0 → lam = (n : ℂ))
    {j k : ℕ} (hkj : k ≤ j) {v : V} (hv0 : v ≠ 0)
    (hvW : v ∈ s.casimir.maxGenEigenspace c)
    (hvH : v ∈ s.H.maxGenEigenspace ((n : ℂ) - 2 * (j : ℂ))) :
    (s.E ^ k) v ≠ 0 := by
  intro hk0
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun m => (s.E ^ m) v = 0) (by simpa using hv0) ⟨k, hk0⟩
  have hr_lt : r < k := by
    by_contra hge
    push Not at hge
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    apply hr1
    rw [hd, add_comm, pow_add, Module.End.mul_apply, hk0, map_zero]
  have hrW : (s.E ^ r) v ∈ s.casimir.maxGenEigenspace c := by
    have hpow : ∀ m : ℕ, (s.E ^ m) v ∈ s.casimir.maxGenEigenspace c := by
      intro m
      induction m with
      | zero => simpa using hvW
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_apply]
        exact s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c ihm
    exact hpow r
  have hrH : (s.E ^ r) v ∈ s.H.maxGenEigenspace (((n : ℂ) - 2 * (j : ℂ)) + 2 * (r : ℂ)) :=
    s.mapsTo_maxGenEigenspace_E_pow hvH
  have hrE : s.E ((s.E ^ r) v) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ']
  obtain ⟨p, hu0, hHu, hEu⟩ := s.prim_of_mem_maxGenEigenspace_inter_ker hr1 hrH hrE
  set u := ((s.H - (((n : ℂ) - 2 * (j : ℂ)) + 2 * (r : ℂ)) • 1) ^ p) ((s.E ^ r) v)
  have huW : u ∈ s.casimir.maxGenEigenspace c := by
    have hp_comm : ∀ q : ℕ,
        ((s.H - (((n : ℂ) - 2 * (j : ℂ)) + 2 * (r : ℂ)) • 1) ^ q) ((s.E ^ r) v) ∈
          s.casimir.maxGenEigenspace c := by
      intro q
      induction q with
      | zero => simpa using hrW
      | succ q ih =>
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply]
        exact Submodule.sub_mem _
          (s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_H_casimir.symm c ih)
          (Submodule.smul_mem _ _ ih)
    exact hp_comm p
  have heq := hprim (((n : ℂ) - 2 * (j : ℂ)) + 2 * (r : ℂ)) u huW hEu hHu hu0
  have hrj_C : (r : ℂ) = (j : ℂ) := by
    have h1 : (2 : ℂ) * (r : ℂ) = 2 * (j : ℂ) := by linear_combination heq
    exact mul_left_cancel₀ (by norm_num) h1
  have hrj : r = j := Nat.cast_injective hrj_C
  omega

lemma ker_E_pow_succ_le_on_block [Module.Finite ℂ V] (c : ℂ) (k : ℕ) :
    LinearMap.ker (s.E ^ (k + 1)) ⊓ s.casimir.maxGenEigenspace c ≤
      LinearMap.ker s.E ⊔ Submodule.map s.F (LinearMap.ker (s.E ^ k)) := by
  intro v ⟨hv_ker, hv_W⟩
  by_cases hc_bot : s.casimir.maxGenEigenspace c = ⊥
  · have hv_bot : v ∈ (⊥ : Submodule ℂ V) := hc_bot ▸ hv_W
    rw [Submodule.mem_bot] at hv_bot
    subst hv_bot
    exact zero_mem _
  obtain ⟨n, hc_eq, hprim⟩ := s.casimir_eigen_on_prim_block hc_bot
  set W := s.casimir.maxGenEigenspace c
  have hH_W : ∀ u ∈ W, s.H u ∈ W := fun u hu =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_H_casimir.symm c hu
  have hE_W : ∀ u ∈ W, s.E u ∈ W := fun u hu =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c hu
  have hF_W : ∀ u ∈ W, s.F u ∈ W := fun u hu =>
    s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_F_casimir.symm c hu
  let sW := s.restrict W hH_W hE_W hF_W
  have hcompl := sW.isCompl_ker_E_range_F
  have htop : (⟨v, hv_W⟩ : W) ∈ LinearMap.ker sW.E ⊔ LinearMap.range sW.F := by
    rw [hcompl.codisjoint.eq_top]
    trivial
  obtain ⟨aW, haW, bW, hbW, hab⟩ := Submodule.mem_sup.mp htop
  rcases hbW with ⟨wW, rfl⟩
  have ha_ker : (aW : V) ∈ LinearMap.ker s.E := by
    rw [LinearMap.mem_ker] at haW ⊢
    exact congrArg Subtype.val haW
  obtain ⟨t, fW, hfW_mem, hsum_w⟩ := exists_sum_maxGenEigenspace sW.H wW
  let f : ℂ → V := fun μ => (fW μ : V)
  have hf_W : ∀ μ ∈ t, f μ ∈ W := fun μ _ => (fW μ).2
  have hf_H : ∀ μ ∈ t, f μ ∈ s.H.maxGenEigenspace μ := by
    intro μ hμ
    have hmem := hfW_mem μ hμ
    rw [Module.End.mem_maxGenEigenspace] at hmem ⊢
    rcases hmem with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have hval := congrArg Subtype.val hp
    have hpow : ∀ q : ℕ, (((sW.H - μ • 1) ^ q) (fW μ) : V) =
        ((s.H - μ • 1) ^ q) (f μ) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        have hstep : ∀ u : W, (((sW.H - μ • 1) u : V)) = (s.H - μ • 1) (u : V) := fun u => rfl
        rw [pow_succ', Module.End.mul_apply, hstep, ih, ← Module.End.mul_apply, ← pow_succ']
    simpa [hpow p] using hval
  have hw_sum : (wW : V) = ∑ μ ∈ t, f μ := by
    have h := congrArg Subtype.val hsum_w
    simpa [f] using h.symm
  classical
  let t₁ := t.filter (fun μ => ∃ j < k, μ = (n : ℂ) - 2 * (j : ℂ))
  let t₂ := t.filter (fun μ => ¬ ∃ j < k, μ = (n : ℂ) - 2 * (j : ℂ))
  let w₁ : V := ∑ μ ∈ t₁, f μ
  let w₂ : V := ∑ μ ∈ t₂, f μ
  have hw_split : (wW : V) = w₁ + w₂ := by
    rw [hw_sum]
    simpa [w₁, w₂, t₁, t₂] using (Finset.sum_filter_add_sum_filter_not t
      (fun μ => ∃ j < k, μ = (n : ℂ) - 2 * (j : ℂ)) f).symm
  have hw₁_ker : w₁ ∈ LinearMap.ker (s.E ^ k) := by
    rw [LinearMap.mem_ker, map_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    rcases hμ with ⟨hμt, j, hjk, rfl⟩
    exact s.E_pow_eq_zero_of_lt_casimir hc_eq hprim hjk (hf_W _ hμt) (hf_H _ hμt)
  have hFw₁_ker : s.F w₁ ∈ LinearMap.ker (s.E ^ (k + 1)) := by
    rw [LinearMap.mem_ker]
    have hcomm := congrArg (fun g : Module.End ℂ V => g w₁) (s.E_pow_succ_mul_F k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at hcomm
    have h1 : (s.E ^ (k + 1)) w₁ = 0 := by
      rw [pow_succ', Module.End.mul_apply, LinearMap.mem_ker.mp hw₁_ker, map_zero]
    have h2 : (s.E ^ k) w₁ = 0 := LinearMap.mem_ker.mp hw₁_ker
    rw [h1, map_zero, h2, map_zero] at hcomm
    simp only [sub_zero, Module.End.one_apply, smul_zero, sub_self] at hcomm
    exact hcomm
  have hv_eq : v = (aW : V) + s.F (wW : V) := by
    have h := congrArg Subtype.val hab
    simpa [sW, restrict] using h.symm
  have hFw₂_ker : s.F w₂ ∈ LinearMap.ker (s.E ^ (k + 1)) := by
    have ha_ker' : (aW : V) ∈ LinearMap.ker (s.E ^ (k + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, LinearMap.mem_ker.mp ha_ker, map_zero]
    have hFw₂_eq : s.F w₂ = v - (aW : V) - s.F w₁ := by
      rw [hv_eq, hw_split, map_add]
      abel
    rw [hFw₂_eq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hv_ker ha_ker') hFw₁_ker
  have hsum_Fw₂ : ∑ μ ∈ t₂, (s.E ^ (k + 1)) (s.F (f μ)) = 0 := by
    rw [← map_sum, ← map_sum]
    exact LinearMap.mem_ker.mp hFw₂_ker
  have hmem_EFw : ∀ μ ∈ t₂, (s.E ^ (k + 1)) (s.F (f μ)) ∈
      s.H.maxGenEigenspace (μ - 2 + 2 * ((k + 1 : ℕ) : ℂ)) := by
    intro μ hμ
    have hμt : μ ∈ t := (Finset.mem_filter.mp hμ).1
    exact s.mapsTo_maxGenEigenspace_E_pow (s.mapsTo_maxGenEigenspace_F (hf_H μ hμt))
  have hinj_shift : Set.InjOn (fun μ : ℂ => μ - 2 + 2 * ((k + 1 : ℕ) : ℂ)) t₂ := by
    intro μ₁ _ μ₂ _ hEq
    linear_combination hEq
  have hzero_term := eq_zero_of_sum_maxGenEigenspace_eq_zero s.H t₂
    (fun μ => μ - 2 + 2 * ((k + 1 : ℕ) : ℂ)) hinj_shift
    (fun μ => (s.E ^ (k + 1)) (s.F (f μ))) hmem_EFw hsum_Fw₂
  have hFw₂_zero : s.F w₂ = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    by_contra hF_nz
    have hμ_filter := Finset.mem_filter.mp hμ
    have hμt : μ ∈ t := hμ_filter.1
    have hnot_lt : ¬ ∃ j < k, μ = (n : ℂ) - 2 * (j : ℂ) := hμ_filter.2
    have hf_nz' : f μ ≠ 0 := fun h0 => hF_nz (by simp [h0])
    obtain ⟨j, hj⟩ := s.weight_in_casimir_block hc_eq hprim hf_nz' (hf_W μ hμt) (hf_H μ hμt)
    have hkj : k ≤ j := by
      by_contra hlt
      push Not at hlt
      exact hnot_lt ⟨j, hlt, hj⟩
    have hF_W : s.F (f μ) ∈ W := hF_W _ (hf_W μ hμt)
    have hF_H : s.F (f μ) ∈ s.H.maxGenEigenspace ((n : ℂ) - 2 * ((j + 1 : ℕ) : ℂ)) := by
      have h1 := s.mapsTo_maxGenEigenspace_F (hf_H μ hμt)
      have h2 : μ - 2 = (n : ℂ) - 2 * ((j + 1 : ℕ) : ℂ) := by
        push_cast
        linear_combination hj
      rwa [← h2]
    have hne := s.E_pow_ne_zero_of_le_casimir hc_eq hprim (Nat.succ_le_succ hkj) hF_nz hF_W hF_H
    exact hne (hzero_term μ hμ)
  rw [hv_eq, hw_split, map_add, hFw₂_zero, add_zero]
  exact Submodule.add_mem_sup ha_ker ⟨w₁, hw₁_ker, rfl⟩

lemma ker_E_pow_succ_le [Module.Finite ℂ V] (k : ℕ) :
    LinearMap.ker (s.E ^ (k + 1)) ≤
      LinearMap.ker s.E ⊔ Submodule.map s.F (LinearMap.ker (s.E ^ k)) := by
  intro v hv_ker
  obtain ⟨t, f, hf_mem, rfl⟩ := exists_sum_maxGenEigenspace s.casimir v
  have hsum_E : ∑ c ∈ t, (s.E ^ (k + 1)) (f c) = 0 := by
    rw [← map_sum]
    exact LinearMap.mem_ker.mp hv_ker
  have hmem_E : ∀ c ∈ t, (s.E ^ (k + 1)) (f c) ∈ s.casimir.maxGenEigenspace c := by
    intro c hc
    have hpow : ∀ m : ℕ, (s.E ^ m) (f c) ∈ s.casimir.maxGenEigenspace c := by
      intro m
      induction m with
      | zero => simpa using hf_mem c hc
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_apply]
        exact s.casimir.mapsTo_maxGenEigenspace_of_comm s.commute_E_casimir.symm c ihm
    exact hpow (k + 1)
  have hzero := eq_zero_of_sum_maxGenEigenspace_eq_zero s.casimir t id (Set.injOn_id _)
    (fun c => (s.E ^ (k + 1)) (f c)) hmem_E hsum_E
  refine Submodule.sum_mem _ fun c hc => ?_
  exact s.ker_E_pow_succ_le_on_block c k ⟨LinearMap.mem_ker.mpr (hzero c hc), hf_mem c hc⟩

end Casimir

end Sl2End

section Regularity

lemma isCartanSubalgebra_engel_of_isRegular
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
    (y : L) (hy : LieAlgebra.IsRegular ℂ y) :
    (LieSubalgebra.engel ℂ y).IsCartanSubalgebra := by
  refine ⟨?_, LieSubalgebra.normalizer_engel ℂ y⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro z hz
  set Ex : {LieSubalgebra.engel ℂ w | w ∈ LieSubalgebra.engel ℂ y} :=
    ⟨LieSubalgebra.engel ℂ y, y, LieSubalgebra.self_mem_engel ℂ y, rfl⟩
  suffices IsBot Ex from @this ⟨LieSubalgebra.engel ℂ z, z, hz, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin
    (Cardinal.natCast_le_aleph0.trans <| Cardinal.infinite_iff.mp inferInstance)
    (LieSubalgebra.engel ℂ y) Ex le_rfl
  rintro ⟨_, z, hz, rfl⟩ hzy
  suffices finrank ℂ (LieSubalgebra.engel ℂ y) ≤ finrank ℂ (LieSubalgebra.engel ℂ z) by
    suffices LieSubalgebra.engel ℂ z = LieSubalgebra.engel ℂ y from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hzy this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy]
  exact LieAlgebra.rank_le_finrank_engel ℂ z

lemma rank_le_finrank_ker_of_isRegular
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
    [IsSemisimple ℂ L] (y : L) (hy : LieAlgebra.IsRegular ℂ y) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker (ad ℂ L y)) := by
  have : (LieSubalgebra.engel ℂ y).IsCartanSubalgebra :=
    isCartanSubalgebra_engel_of_isRegular y hy
  have : IsLieAbelian (LieSubalgebra.engel ℂ y) :=
    LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ L (LieSubalgebra.engel ℂ y)
  have hle : (LieSubalgebra.engel ℂ y).toSubmodule ≤ LinearMap.ker (ad ℂ L y) := by
    intro u hu
    rw [LinearMap.mem_ker, ad_apply]
    have hy_mem : y ∈ LieSubalgebra.engel ℂ y := LieSubalgebra.self_mem_engel ℂ y
    exact congrArg Subtype.val
      (trivial_lie_zero (LieSubalgebra.engel ℂ y) (LieSubalgebra.engel ℂ y) ⟨y, hy_mem⟩ ⟨u, hu⟩)
  have hdim : finrank ℂ (LieSubalgebra.engel ℂ y) ≤ finrank ℂ (LinearMap.ker (ad ℂ L y)) :=
    Submodule.finrank_mono hle
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy] at hdim
  exact hdim

lemma rank_le_finrank_ker
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
    [IsSemisimple ℂ L] (x : L) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker (ad ℂ L x)) := by
  obtain ⟨y₀, hy₀⟩ := LieAlgebra.exists_isRegular ℂ L
  let n := finrank ℂ L
  let b : Basis (Fin n) ℂ L := Module.finBasis ℂ L
  let A₀ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (ad ℂ L x)
  let A₁ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (ad ℂ L y₀)
  let AT : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    (Polynomial.C (1 : ℂ) - Polynomial.X) • A₀.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • A₁.map Polynomial.C
  let p₁ : Polynomial ℂ := AT.charpoly.coeff (LieAlgebra.rank ℂ L)
  have hp₁_eval : ∀ t : ℂ, p₁.eval t =
      (ad ℂ L ((1 - t) • x + t • y₀)).charpoly.coeff (LieAlgebra.rank ℂ L) := by
    intro t
    have hAT_eval : AT.map (Polynomial.evalRingHom t) =
        LinearMap.toMatrix b b (ad ℂ L ((1 - t) • x + t • y₀)) := by
      ext i j
      simp only [AT, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, map_add, map_smul,
        A₀, A₁]
    rw [← LinearMap.charpoly_toMatrix _ b, ← hAT_eval, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    have h1 := hp₁_eval 1
    rw [h0, Polynomial.eval_zero, sub_self, zero_smul, one_smul, zero_add] at h1
    exact hy₀ h1.symm
  let r := finrank ℂ (LinearMap.range (ad ℂ L x))
  let v : Basis (Fin r) ℂ (LinearMap.range (ad ℂ L x)) :=
    Module.finBasis ℂ (LinearMap.range (ad ℂ L x))
  have hex_u : ∀ j : Fin r, ∃ u : L, (ad ℂ L x) u = (v j : L) :=
    fun j => (v j).2
  choose u hu using hex_u
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (ad ℂ L x))
  let φ : L →ₗ[ℂ] (Fin r → ℂ) :=
    v.equivFun.toLinearMap ∘ₗ Submodule.projectionOnto _ C hC
  let M₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => φ ((ad ℂ L x) (u j)) i
  let M₁ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => φ ((ad ℂ L y₀) (u j)) i
  have hM₀_one : M₀ = 1 := by
    ext i j
    simp only [M₀, Matrix.of_apply, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Basis.equivFun_apply, hu]
    rw [Submodule.projectionOnto_apply_left hC (v j)]
    simp only [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  let MT : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
    (Polynomial.C (1 : ℂ) - Polynomial.X) • M₀.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C
  let p₂ : Polynomial ℂ := MT.det
  have hp₂_eval : ∀ t : ℂ, p₂.eval t =
      (Matrix.of fun i j : Fin r => φ ((ad ℂ L ((1 - t) • x + t • y₀)) (u j)) i).det := by
    intro t
    have hMT_eval : MT.map (Polynomial.evalRingHom t) =
        Matrix.of fun i j : Fin r => φ ((ad ℂ L ((1 - t) • x + t • y₀)) (u j)) i := by
      ext i j
      simp only [MT, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, M₀, M₁]
    simp only [p₂]
    rw [← hMT_eval, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have h0' := hp₂_eval 0
    rw [h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero] at h0'
    have hM : (Matrix.of fun i j : Fin r => φ ((ad ℂ L x) (u j)) i) = M₀ := rfl
    rw [hM, hM₀_one, Matrix.det_one] at h0'
    exact one_ne_zero h0'.symm
  have hprod_ne : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁_ne hp₂_ne
  have hex_t : ∃ t : ℂ, p₁.eval t ≠ 0 ∧ p₂.eval t ≠ 0 := by
    have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    have hfin : (↑(p₁ * p₂).roots.toFinset : Set ℂ).Finite :=
      Finset.finite_toSet (p₁ * p₂).roots.toFinset
    obtain ⟨t, _, ht⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨t, ?_, ?_⟩ <;> intro hzero
    · apply ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne,
        Polynomial.IsRoot.def, Polynomial.eval_mul, hzero, zero_mul]
    · apply ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne,
        Polynomial.IsRoot.def, Polynomial.eval_mul, hzero, mul_zero]
  rcases hex_t with ⟨t, ht1, ht2⟩
  set y : L := (1 - t) • x + t • y₀
  have hy_reg : LieAlgebra.IsRegular ℂ y := by
    rw [LieAlgebra.isRegular_def, ← hp₁_eval t]
    exact ht1
  have hrank_y : LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker (ad ℂ L y)) :=
    rank_le_finrank_ker_of_isRegular y hy_reg
  let M_y : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j : Fin r => φ ((ad ℂ L y) (u j)) i
  have hdet_y : M_y.det ≠ 0 := by
    rw [← hp₂_eval t]
    exact ht2
  have hli_range : LinearIndependent ℂ
      (fun j : Fin r => (⟨(ad ℂ L y) (u j), ⟨u j, rfl⟩⟩ : LinearMap.range (ad ℂ L y))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdet_pi : LinearIndependent ℂ M_y.col :=
      Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det M_y).mpr (isUnit_iff_ne_zero.mpr hdet_y))
    rw [Fintype.linearIndependent_iff] at hdet_pi
    refine hdet_pi c ?_ j
    have hsum_L : (∑ k : Fin r, c k • (ad ℂ L y) (u k)) = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    have hφ_sum : φ (∑ k : Fin r, c k • (ad ℂ L y) (u k)) = 0 := by
      rw [hsum_L, map_zero]
    ext k
    simpa [M_y, Matrix.col_apply, map_sum, map_smul] using congrFun hφ_sum k
  have hr_le : r ≤ finrank ℂ (LinearMap.range (ad ℂ L y)) := by
    simpa using hli_range.fintype_card_le_finrank
  have hrk_x := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
  have hrk_y := LinearMap.finrank_range_add_finrank_ker (ad ℂ L y)
  have hker_le : finrank ℂ (LinearMap.ker (ad ℂ L y)) ≤ finrank ℂ (LinearMap.ker (ad ℂ L x)) := by
    change finrank ℂ (LinearMap.range (ad ℂ L x)) ≤ finrank ℂ (LinearMap.range (ad ℂ L y)) at hr_le
    omega
  exact hrank_y.trans hker_le

end Regularity

end MO300386

open LieAlgebra Module MO300386

theorem OMA.solution : type_of% @OMA.S_mo_300386.main := by
  intro L _ _ _ _ _ h e f ht hreg x hx
  set z := x - f
  have hxz : x = f + z := (add_sub_cancel f x).symm
  have hez : ⁅e, z⁆ = 0 := by
    simpa [OMA.S_mo_300386.centralizerOf] using hx
  let s : Sl2End L :=
    { H := ad ℂ L h
      E := ad ℂ L e
      F := ad ℂ L f
      hEF := by
        ext v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, ad_apply]
        rw [← ht.lie_e_f, lie_lie]
      hHE := by
        ext v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ad_apply]
        rw [← lie_lie, ht.lie_h_e_nsmul, nsmul_lie, two_smul, two_smul]
      hHF := by
        ext v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, ad_apply]
        have h1 : ⁅h, f⁆ = -((2 : ℂ) • f) := ht.lie_lie_smul_f ℂ
        rw [← lie_lie, h1, neg_lie, smul_lie] }
  let Z : Module.End ℂ L := ad ℂ L z
  let X : Module.End ℂ L := ad ℂ L x
  have hX_eq : X = s.F + Z := by
    ext v
    simp [X, s, Z, hxz, map_add]
  have hEZ : Commute s.E Z := by
    unfold Commute SemiconjBy
    ext v
    simp only [Module.End.mul_apply, s, Z, ad_apply]
    have hjac : ⁅e, ⁅z, v⁆⁆ - ⁅z, ⁅e, v⁆⁆ = ⁅⁅e, z⁆, v⁆ := by
      rw [lie_lie]
    rw [hez, zero_lie] at hjac
    exact sub_eq_zero.mp hjac
  have hpow_EZ : ∀ k : ℕ, Commute (s.E ^ k) Z := fun k => Commute.pow_left hEZ k
  have hfilt : ∀ k : ℕ, LinearMap.ker (s.E ^ k) ≤ LinearMap.ker s.E ⊔ LinearMap.range X := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
      exact bot_le
    | succ k ih =>
      refine (s.ker_E_pow_succ_le k).trans ?_
      refine sup_le le_sup_left ?_
      rintro v ⟨w, hw_ker, rfl⟩
      have hZw_ker : Z w ∈ LinearMap.ker (s.E ^ k) := by
        simp only [SetLike.mem_coe, LinearMap.mem_ker] at hw_ker ⊢
        have h := congrArg (fun g : Module.End ℂ L => g w) (hpow_EZ k)
        simp only [Module.End.mul_apply] at h
        rw [h, hw_ker, map_zero]
      have hZw_mem : Z w ∈ LinearMap.ker s.E ⊔ LinearMap.range X := ih hZw_ker
      have hXw_mem : X w ∈ LinearMap.ker s.E ⊔ LinearMap.range X :=
        Submodule.mem_sup_right ⟨w, rfl⟩
      have hFw_eq : s.F w = X w - Z w := by
        rw [hX_eq, LinearMap.add_apply]
        abel
      rw [hFw_eq]
      exact Submodule.sub_mem _ hXw_mem hZw_mem
  have hcodisj : LinearMap.ker s.E ⊔ LinearMap.range X = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨k, hk⟩ := s.exists_E_pow_eq_zero v
    exact hfilt k hk
  have hker_e_eq : finrank ℂ (LinearMap.ker s.E) = LieAlgebra.rank ℂ L := by
    simpa [s, OMA.S_mo_300386.centralizerOf] using hreg
  have hrank_x : LieAlgebra.rank ℂ L ≤ finrank ℂ (LinearMap.ker X) :=
    rank_le_finrank_ker x
  have hsum_le : finrank ℂ (LinearMap.ker s.E) + finrank ℂ (LinearMap.range X) ≤ finrank ℂ L := by
    have hrkX := LinearMap.finrank_range_add_finrank_ker X
    omega
  have hdisj : Disjoint (LinearMap.ker s.E) (LinearMap.range X) := by
    have hinf_add := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker s.E) (LinearMap.range X)
    rw [hcodisj, _root_.finrank_top] at hinf_add
    have hinf_zero : finrank ℂ ↥(LinearMap.ker s.E ⊓ LinearMap.range X) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hinf_zero
    exact disjoint_iff.mpr hinf_zero
  exact ⟨hdisj, codisjoint_iff.mpr hcodisj⟩
