import OMAStatements.S_mo_293457
import Mathlib

open OMA.S_mo_293457
open scoped BigOperators Classical

namespace OMA.S_mo_293457.WalkProof

variable {G : Type} [Group G] [Fintype G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : G →* (V →ₗ[ℂ] V))

lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) :=
  map_sum Complex.ofRealHom f s

lemma ofReal_mass_one (P : G → ℝ) (hP : ∑ g : G, P g = 1) :
    (∑ g : G, (P g : ℂ)) = 1 := by
  rw [← ofReal_finset_sum, hP, Complex.ofReal_one]

lemma trace_fourier (P : G → ℝ) :
    LinearMap.trace ℂ V (fourierOp ρ P) =
      ∑ g : G, character ρ g * (P g : ℂ) := by
  simp only [fourierOp, character, map_sum, map_smul, smul_eq_mul, mul_comm]

lemma eigenvalue_of_scalar [FiniteDimensional ℂ V] [Nontrivial V]
    (Q : G → ℝ) {z : ℂ} (h : fourierOp ρ Q = z • LinearMap.id) :
    fourierEigenvalue ρ Q = z := by
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ V).ne'
  have ht : (∑ g : G, (Q g : ℂ) * character ρ g) =
      z * (Module.finrank ℂ V : ℂ) := by
    calc
      _ = LinearMap.trace ℂ V (fourierOp ρ Q) := by
        simpa only [mul_comm] using (trace_fourier ρ Q).symm
      _ = _ := by rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]
  unfold fourierEigenvalue
  rw [ht, mul_comm z (Module.finrank ℂ V : ℂ), ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

lemma fourier_commutes (Q : G → ℝ) (hQ : IsClassFunction Q) (h : G) :
    ρ h * fourierOp ρ Q = fourierOp ρ Q * ρ h := by
  simp only [fourierOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← ρ.map_mul]
  let e : G ≃ G :=
    { toFun := fun g => h * g * h⁻¹
      invFun := fun g => h⁻¹ * g * h
      left_inv := by intro g; group
      right_inv := by intro g; group }
  refine Fintype.sum_equiv e _ _ ?_
  intro g
  change (Q g : ℂ) • ρ (h * g) =
    (Q (h * g * h⁻¹) : ℂ) • ρ ((h * g * h⁻¹) * h)
  rw [hQ g h, show (h * g * h⁻¹) * h = h * g by group]

lemma fourier_scalar [FiniteDimensional ℂ V] (Q : G → ℝ)
    (hir : IsIrreducible ρ) (hQ : IsClassFunction Q) :
    fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id := by
  letI : Nontrivial V := hir.1
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (fourierOp ρ Q)
  have hinv (g : G) :
      (Module.End.eigenspace (fourierOp ρ Q) z).map (ρ g) ≤
        Module.End.eigenspace (fourierOp ρ Q) z := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    have hu' := Module.End.mem_eigenspace_iff.mp hu
    have hc := congrArg (fun A : V →ₗ[ℂ] V => A u) (fourier_commutes ρ Q hQ g)
    change ρ g (fourierOp ρ Q u) = fourierOp ρ Q (ρ g u) at hc
    rw [← hc, hu', map_smul]
  have htop : Module.End.eigenspace (fourierOp ρ Q) z = ⊤ :=
    (hir.2 _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp hz)
  have hs : fourierOp ρ Q = z • LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ Module.End.eigenspace (fourierOp ρ Q) z := by
      rw [htop]
      exact Submodule.mem_top
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
      (Module.End.mem_eigenspace_iff.mp hv)
  rw [eigenvalue_of_scalar ρ Q hs]
  exact hs

lemma fourier_conv (P Q : G → ℝ) :
    fourierOp ρ (conv P Q) = fourierOp ρ P * fourierOp ρ Q := by
  calc
    fourierOp ρ (conv P Q) =
        ∑ y : G, ∑ x : G, (P y : ℂ) • (Q (y⁻¹ * x) : ℂ) • ρ x := by
      simp only [fourierOp, conv, ofReal_finset_sum, Complex.ofReal_mul,
        Finset.sum_smul, ← smul_smul]
      exact Finset.sum_comm
    _ = ∑ y : G, ∑ z : G, (P y : ℂ) • (Q z : ℂ) • ρ (y * z) := by
      apply Finset.sum_congr rfl
      intro y _
      refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ ?_
      intro x
      change (P y : ℂ) • (Q (y⁻¹ * x) : ℂ) • ρ x =
        (P y : ℂ) • (Q (y⁻¹ * x) : ℂ) • ρ (y * (y⁻¹ * x))
      rw [show y * (y⁻¹ * x) = x by group]
    _ = fourierOp ρ P * fourierOp ρ Q := by
      unfold fourierOp
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_smul_comm, ρ.map_mul]

lemma fourier_power (Q : G → ℝ)
    (hs : fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id) (k : ℕ) :
    fourierOp ρ (convPow Q k) = fourierEigenvalue ρ Q ^ k • LinearMap.id := by
  classical
  induction k with
  | zero =>
      rw [pow_zero, one_smul]
      unfold fourierOp
      calc
        _ = (convPow Q 0 (1 : G) : ℂ) • ρ (1 : G) := by
          apply Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _)
          intro g _ hg
          simp [convPow, hg]
        _ = LinearMap.id := by
          simp [convPow, ρ.map_one, Module.End.one_eq_id]
  | succ k ih =>
      change fourierOp ρ (conv (convPow Q k) Q) =
        fourierEigenvalue ρ Q ^ (k + 1) • LinearMap.id
      rw [fourier_conv ρ, ih, hs, pow_succ]
      apply LinearMap.ext
      intro v
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]

lemma character_power [FiniteDimensional ℂ V] (Q : G → ℝ)
    (hp : ∀ k : ℕ, fourierOp ρ (convPow Q k) =
      fourierEigenvalue ρ Q ^ k • LinearMap.id) (k : ℕ) :
    (∑ g : G, character ρ g * (convPow Q k g : ℂ)) =
      fourierEigenvalue ρ Q ^ k * (Module.finrank ℂ V : ℂ) := by
  rw [← trace_fourier ρ (convPow Q k), hp k, map_smul, LinearMap.trace_id, smul_eq_mul]

lemma centered_character_sum (P R : G → ℝ) :
    (∑ g : G, character ρ g * ((P g - R g : ℝ) : ℂ)) =
      (∑ g : G, character ρ g * (P g : ℂ)) -
        (∑ g : G, character ρ g * (R g : ℂ)) := by
  simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]

lemma uniform_mass (H : Type) [Group H] [Fintype H] :
    (∑ g : H, uniformMeasure H g) = 1 := by
  have hc : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H).ne'
  simp only [uniformMeasure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

lemma trivial_fourier (ht : IsTrivialRep ρ) (P : G → ℝ)
    (hP : ∑ g : G, P g = 1) : fourierOp ρ P = LinearMap.id := by
  have hc := ofReal_mass_one P hP
  have he (g : G) : ρ g = LinearMap.id := ht g
  simp only [fourierOp, he, ← Finset.sum_smul, hc, one_smul]

lemma trivial_character_centered [FiniteDimensional ℂ V] [Nontrivial V]
    (Q : G → ℝ) (hQ : IsProbMeasure Q)
    (hp : ∀ k : ℕ, fourierOp ρ (convPow Q k) =
      fourierEigenvalue ρ Q ^ k • LinearMap.id) (ht : IsTrivialRep ρ) (k : ℕ) :
    (∑ g : G, character ρ g *
      ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)) = 0 := by
  have hs : fourierOp ρ Q = (1 : ℂ) • LinearMap.id := by
    simpa only [one_smul] using trivial_fourier ρ ht Q hQ.2
  have heig : fourierEigenvalue ρ Q = 1 := eigenvalue_of_scalar ρ Q hs
  rw [centered_character_sum ρ (convPow Q k) (uniformMeasure G),
    character_power ρ Q hp k, heig, ← trace_fourier ρ (uniformMeasure G),
    trivial_fourier ρ ht (uniformMeasure G) (uniform_mass G)]
  simp only [one_pow, one_mul, LinearMap.trace_id, sub_self]

lemma uniform_fourier_left (h : G) :
    ρ h * fourierOp ρ (uniformMeasure G) = fourierOp ρ (uniformMeasure G) := by
  simp only [fourierOp, Finset.mul_sum, mul_smul_comm, ← ρ.map_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  rfl

lemma uniform_character_zero [FiniteDimensional ℂ V] (hir : IsIrreducible ρ)
    (ht : ¬ IsTrivialRep ρ) :
    (∑ g : G, character ρ g * (uniformMeasure G g : ℂ)) = 0 := by
  have hs := fourier_scalar ρ (uniformMeasure G) hir (fun _ _ => rfl)
  by_cases hz : fourierEigenvalue ρ (uniformMeasure G) = 0
  · rw [← trace_fourier ρ (uniformMeasure G), hs, hz, zero_smul, map_zero]
  · exfalso
    apply ht
    intro g
    apply LinearMap.ext
    intro v
    have he := congrArg (fun A : V →ₗ[ℂ] V => A v) (uniform_fourier_left ρ g)
    rw [hs] at he
    have hv : fourierEigenvalue ρ (uniformMeasure G) • ρ g v =
        fourierEigenvalue ρ (uniformMeasure G) • v := by
      simpa only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul] using he
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul, LinearMap.id_apply] using
      congrArg (fun x : V => (fourierEigenvalue ρ (uniformMeasure G))⁻¹ • x) hv

lemma eigenvalue_norm_le [FiniteDimensional ℂ V] [Nontrivial V] (Q : G → ℝ)
    (hQ : IsProbMeasure Q)
    (hs : fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id) :
    ‖fourierEigenvalue ρ Q‖ ≤ 1 := by
  let b := Module.finBasis ℂ V
  let i : Fin (Module.finrank ℂ V) := ⟨0, Module.finrank_pos⟩
  let v : V := b i
  let L : V →ₗ[ℂ] ℂ := b.coord i
  let F : G → ℂ := fun g => L (ρ g v)
  have hF : F 1 = 1 := by
    simp [F, L, v, Module.End.one_eq_id]
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun g => ‖F g‖) ⟨1, Finset.mem_univ _⟩
  have hmax : 1 ≤ ‖F t‖ := by
    simpa only [hF, norm_one] using ht 1 (Finset.mem_univ _)
  have hpos : 0 < ‖F t‖ := lt_of_lt_of_le zero_lt_one hmax
  have ha (g : G) : fourierEigenvalue ρ Q * F g =
      ∑ y : G, (Q y : ℂ) * F (y * g) := by
    have he : L (fourierOp ρ Q (ρ g v)) =
        L ((fourierEigenvalue ρ Q • LinearMap.id) (ρ g v)) :=
      congrArg (fun A : V →ₗ[ℂ] V => L (A (ρ g v))) hs
    simpa only [F, fourierOp, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sum, map_smul, smul_eq_mul, ρ.map_mul,
      Module.End.mul_apply] using he.symm
  have hbound : ‖fourierEigenvalue ρ Q‖ * ‖F t‖ ≤ 1 * ‖F t‖ := by
    calc
      ‖fourierEigenvalue ρ Q‖ * ‖F t‖ =
          ‖fourierEigenvalue ρ Q * F t‖ := (norm_mul _ _).symm
      _ = ‖∑ y : G, (Q y : ℂ) * F (y * t)‖ := by rw [ha t]
      _ ≤ ∑ y : G, ‖(Q y : ℂ) * F (y * t)‖ := norm_sum_le _ _
      _ ≤ ∑ y : G, Q y * ‖F t‖ := by
        apply Finset.sum_le_sum
        intro y _
        rw [norm_mul, Complex.norm_of_nonneg (hQ.1 y)]
        exact mul_le_mul_of_nonneg_left (ht (y * t) (Finset.mem_univ _)) (hQ.1 y)
      _ = 1 * ‖F t‖ := by rw [← Finset.sum_mul, hQ.2]
  exact le_of_not_gt fun h =>
    (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right h hpos)

lemma character_conjugate (g h : G) :
    character ρ (h * g * h⁻¹) = character ρ g := by
  have hi : ρ (h⁻¹) * ρ h = (1 : V →ₗ[ℂ] V) := by
    rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
  calc
    _ = LinearMap.trace ℂ V ((ρ h * ρ g) * ρ (h⁻¹)) := by
      simp only [character, ρ.map_mul]
    _ = LinearMap.trace ℂ V (ρ (h⁻¹) * (ρ h * ρ g)) :=
      LinearMap.trace_mul_comm ℂ _ _
    _ = _ := by
      change LinearMap.trace ℂ V (ρ (h⁻¹) * (ρ h * ρ g)) =
        LinearMap.trace ℂ V (ρ g)
      rw [← mul_assoc, hi, one_mul]

lemma mem_conj_class (c g : G) :
    g ∈ conjClass c ↔ ∃ h : G, h * c * h⁻¹ = g := by
  classical
  simp [conjClass]

lemma conj_measure_prob (c : G) : IsProbMeasure (conjClassMeasure c) := by
  classical
  have hm : c ∈ conjClass c := (mem_conj_class c c).mpr ⟨1, by simp⟩
  have hc : ((conjClass c).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨c, hm⟩).ne'
  refine ⟨?_, ?_⟩
  · intro g
    unfold conjClassMeasure
    split_ifs
    · positivity
    · exact le_rfl
  · have hf : (Finset.univ : Finset G).filter (fun g => g ∈ conjClass c) =
        conjClass c := by
      ext g
      simp
    unfold conjClassMeasure
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

lemma conjugate_comp (a b x : G) :
    a * (b * x * b⁻¹) * a⁻¹ = (a * b) * x * (a * b)⁻¹ := by
  group

lemma conj_measure_class (c : G) : IsClassFunction (conjClassMeasure c) := by
  intro g h
  have hm : h * g * h⁻¹ ∈ conjClass c ↔ g ∈ conjClass c := by
    simp only [mem_conj_class]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨h⁻¹ * t, ?_⟩
      calc
        _ = h⁻¹ * (t * c * t⁻¹) * (h⁻¹)⁻¹ := (conjugate_comp h⁻¹ t c).symm
        _ = g := by rw [ht]; group
    · rintro ⟨t, ht⟩
      refine ⟨h * t, ?_⟩
      rw [← ht]
      exact (conjugate_comp h t c).symm
  simp only [conjClassMeasure, hm]

lemma conj_measure_eigenvalue (c : G) :
    fourierEigenvalue ρ (conjClassMeasure c) =
      character ρ c / (Module.finrank ℂ V : ℂ) := by
  classical
  have hp := ofReal_mass_one (conjClassMeasure c) (conj_measure_prob c).2
  have hsum : (∑ g : G, (conjClassMeasure c g : ℂ) * character ρ g) =
      character ρ c := by
    calc
      _ = ∑ g : G, (conjClassMeasure c g : ℂ) * character ρ c := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hg : g ∈ conjClass c
        · obtain ⟨h, rfl⟩ := (mem_conj_class c g).mp hg
          rw [character_conjugate ρ c h]
        · simp [conjClassMeasure, hg]
      _ = _ := by rw [← Finset.sum_mul, hp, one_mul]
  rw [fourierEigenvalue, hsum, div_eq_mul_inv, mul_comm]

end OMA.S_mo_293457.WalkProof

open OMA.S_mo_293457.WalkProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_293457.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ hc V _ _ _ ρ hir
    letI : Nontrivial V := hir.1
    have hs := fourier_scalar ρ Q hir hc
    have hp := fourier_power ρ Q hs
    exact ⟨hs, hp, character_power ρ Q hp, trivial_character_centered ρ Q hQ hp,
      uniform_character_zero ρ hir, eigenvalue_norm_le ρ Q hQ hs⟩
  · intro Q hQ hc I _ V _ _ _ ρ hir a f hf k
    let D : G → ℂ := fun g => ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)
    let S : Finset I := Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i))
    have hsum : (∑ g : G, f g * D g) =
        ∑ i ∈ S, a i * fourierEigenvalue (ρ i) Q ^ k * (Module.finrank ℂ (V i) : ℂ) := by
      calc
        _ = ∑ g : G, ∑ i : I, a i * (character (ρ i) g * D g) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [hf g, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          exact mul_assoc _ _ _
        _ = ∑ i : I, a i * (∑ g : G, character (ρ i) g * D g) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = _ := by
          unfold S
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          letI : Nontrivial (V i) := (hir i).1
          have hp := fourier_power (ρ i) Q (fourier_scalar (ρ i) Q (hir i) hc)
          by_cases ht : IsTrivialRep (ρ i)
          · rw [if_neg (show ¬ (¬ IsTrivialRep (ρ i)) from fun hn => hn ht)]
            change a i * (∑ g : G, character (ρ i) g *
              ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)) = 0
            rw [trivial_character_centered (ρ i) Q hQ hp ht k, mul_zero]
          · rw [if_pos ht]
            change a i * (∑ g : G, character (ρ i) g *
              ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)) = _
            rw [centered_character_sum (ρ i) (convPow Q k) (uniformMeasure G),
              character_power (ρ i) Q hp k, uniform_character_zero (ρ i) (hir i) ht,
              sub_zero, mul_assoc]
    refine ⟨hsum, ?_⟩
    change ‖∑ g : G, f g * D g‖ ≤
      ∑ i ∈ S, ‖a i‖ * ‖fourierEigenvalue (ρ i) Q‖ ^ k * (Module.finrank ℂ (V i) : ℝ)
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ S,
          ‖a i * fourierEigenvalue (ρ i) Q ^ k * (Module.finrank ℂ (V i) : ℂ)‖ :=
        norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
  · intro c V _ _ _ ρ hir
    exact ⟨conj_measure_prob c, conj_measure_class c, conj_measure_eigenvalue ρ c⟩
