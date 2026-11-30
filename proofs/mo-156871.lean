import OMAStatements.S_mo_156871
import Mathlib


namespace MO156871

open Matrix

def Rm : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]
def Sm : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

def f : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => Rm ^ i.val
  | .sr i => Sm * Rm ^ i.val

def rho0 : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := f
  map_one' := by decide
  map_mul' := by decide

lemma rho0_r1 : rho0 (.r 1) = Rm := by decide

lemma Rm_sq : Rm * Rm + Rm + 1 = 0 := by decide

lemma conj_c (g : DihedralGroup 3) :
    g⁻¹ * .r 1 * g = .r 1 ∨ g⁻¹ * .r 1 * g = .r 1 * .r 1 := by
  revert g; decide

lemma Rmap {k : Type*} [Ring k] (v : Fin 2 → k) :
    (Rm.map (Int.cast : ℤ → k)) *ᵥ v = ![-(v 1), v 0 - v 1] := by
  ext i; fin_cases i <;> simp [Rm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> abel

lemma Smap {k : Type*} [Ring k] (v : Fin 2 → k) :
    (Sm.map (Int.cast : ℤ → k)) *ᵥ v = ![v 1, v 0] := by
  ext i; fin_cases i <;> simp [Sm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rho0_s0 : rho0 (.sr 0) = Sm := by decide




lemma key {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ_[3])
    (hM : M * M + M + 1 = 0) :
    ((M - 1).map (PadicInt.toZMod (p := 3))) * ((M - 1).map (PadicInt.toZMod (p := 3))) = 0 ∧
    ∀ v, ((M - 1).map (PadicInt.toZMod (p := 3))) *ᵥ v = 0 →
      ∃ y, ((M - 1).map (PadicInt.toZMod (p := 3))) *ᵥ y = v := by
  set φ := (PadicInt.toZMod (p := 3))
  have hN2 : (M - 1) * (M - 1) = -((3 : ℤ_[3]) • M) := by
    have : (M - 1) * (M - 1) = (M * M + M + 1) - (3 : ℤ_[3]) • M := by
      rw [show (3 : ℤ_[3]) • M = M + M + M by
        rw [show (3 : ℤ_[3]) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
      noncomm_ring
    rw [this, hM, zero_sub]
  have hM3 : M * M * M = 1 := by
    have : M * M * M = M * (M * M + M + 1) - (M * M + M + 1) + 1 := by noncomm_ring
    rw [this, hM]; simp
  have hmap : ∀ A : Matrix ι ι ℤ_[3], A.map φ = φ.mapMatrix A := fun A => rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, ← map_mul, hN2]
    ext i j
    simp [φ]
    left
    rw [map_ofNat]; rfl
  · intro v hv
    set x : ι → ℤ_[3] := fun i => ((v i).val : ℤ_[3]) with hx
    have hφx : (fun i => φ (x i)) = v := by
      funext i; simp [x, φ]
    have hker : ∀ i, φ (((M - 1) *ᵥ x) i) = 0 := by
      intro i
      rw [RingHom.map_mulVec]
      have h2 : (⇑φ ∘ x) = v := hφx
      rw [h2]
      exact congrFun hv i
    have hw : ∀ i, ∃ a : ℤ_[3], a * 3 = ((M - 1) *ᵥ x) i := by
      intro i
      have h1 : ((M - 1) *ᵥ x) i ∈ RingHom.ker φ := hker i
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at h1
      exact Ideal.mem_span_singleton'.mp (by exact_mod_cast h1)
    choose w hw using hw
    have hNx : (M - 1) *ᵥ x = (3 : ℤ_[3]) • w := by
      funext i; simp [← hw i, mul_comm]
    have h3 : (3 : ℤ_[3]) • ((M - 1) *ᵥ w) = (3 : ℤ_[3]) • (-(M *ᵥ x)) := by
      rw [← Matrix.mulVec_smul, ← hNx, Matrix.mulVec_mulVec, hN2]
      simp [Matrix.neg_mulVec, Matrix.smul_mulVec]
    have h3' : (M - 1) *ᵥ w = -(M *ᵥ x) :=
      smul_right_injective _ (by norm_num : (3 : ℤ_[3]) ≠ 0) h3
    refine ⟨fun i => φ ((-((M * M) *ᵥ w)) i), ?_⟩
    have : (M - 1) *ᵥ (-((M * M) *ᵥ w)) = x := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        show (M - 1) * (M * M) = (M * M) * (M - 1) by noncomm_ring,
        ← Matrix.mulVec_mulVec, h3', Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, hM3,
        Matrix.one_mulVec]
    rw [← hφx, ← this]
    funext i
    rw [RingHom.map_mulVec]
    rfl

end MO156871

namespace MO156871

open Matrix

noncomputable def rho : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ_[3] :=
  (Int.castRingHom ℤ_[3]).mapMatrix.toMonoidHom.comp rho0

lemma rho_apply (g : DihedralGroup 3) : rho g = (rho0 g).map (Int.cast : ℤ → ℤ_[3]) := rfl

lemma rat_eq (g : DihedralGroup 3) :
    (rho g).map (algebraMap ℤ_[3] ℚ_[3]) = (rho0 g).map (Int.cast : ℤ → ℚ_[3]) := by
  rw [rho_apply, Matrix.map_map]
  congr 1

lemma abs_eq (g : DihedralGroup 3) :
    ((rho g).map (algebraMap ℤ_[3] ℚ_[3])).map (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) =
      (rho0 g).map (Int.cast : ℤ → AlgebraicClosure ℚ_[3]) := by
  rw [rat_eq, Matrix.map_map]
  congr 1

lemma red_eq (g : DihedralGroup 3) :
    (rho g).map (PadicInt.toZMod (p := 3)) = (rho0 g).map (Int.cast : ℤ → ZMod 3) := by
  rw [rho_apply, Matrix.map_map]
  congr 1
  funext z
  simp

lemma mem_of_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {W : Submodule k V}
    {x y : V} (hx : x ∈ W) (h : x = y) : y ∈ W := h ▸ hx

lemma hirr : ∀ W : Submodule (AlgebraicClosure ℚ_[3]) (Fin 2 → AlgebraicClosure ℚ_[3]),
    OMA.S_mo_156871.preservesSpace
      (fun g => ((rho g).map (algebraMap ℤ_[3] ℚ_[3])).map
        (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]))) W → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hR : ∀ x ∈ W, ![-(x 1), x 0 - x 1] ∈ W := by
    intro x hx
    have := hW (.r 1) x hx
    simp only at this
    rwa [abs_eq, rho0_r1, Rmap] at this
  have hS : ∀ x ∈ W, ![x 1, x 0] ∈ W := by
    intro x hx
    have := hW (.sr 0) x hx
    simp only at this
    rwa [abs_eq, rho0_s0, Smap] at this
  have h11 : ![1, 1] ∈ W → W = ⊤ := by
    intro h
    have h1 := hR _ h
    have e0 : ![1, 0] ∈ W := mem_of_eq (W.neg_mem h1) (by funext i; fin_cases i <;> simp)
    have e1 : ![0, 1] ∈ W := mem_of_eq (hR _ e0) (by funext i; fin_cases i <;> simp)
    rw [Submodule.eq_top_iff']
    intro x
    exact mem_of_eq (W.add_mem (W.smul_mem (x 0) e0) (W.smul_mem (x 1) e1))
      (by funext i; fin_cases i <;> simp)
  by_cases hab : v 0 + v 1 = 0
  · have hab' : v 0 - v 1 ≠ 0 := by
      intro h
      apply hv0
      have h2 : (2 : AlgebraicClosure ℚ_[3]) * v 0 = 0 := by linear_combination hab + h
      have h0 : v 0 = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · norm_num at h3
        · exact h3
      have h1 : v 1 = 0 := by linear_combination hab - h0
      funext i; fin_cases i <;> simp [h0, h1]
    have u : ![1, -1] ∈ W := mem_of_eq (W.smul_mem (v 0 - v 1)⁻¹ (W.sub_mem hv (hS v hv)))
      (by
        funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring)
    have u2 := hR _ u
    have e1 : ![0, 1] ∈ W := mem_of_eq (W.smul_mem (3 : AlgebraicClosure ℚ_[3])⁻¹
      (W.sub_mem u2 u)) (by
        have h3 : (3 : AlgebraicClosure ℚ_[3]) ≠ 0 := by norm_num
        funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring)
    exact h11 (mem_of_eq (W.neg_mem (hR _ e1)) (by funext i; fin_cases i <;> simp))
  · exact h11 (mem_of_eq (W.smul_mem (v 0 + v 1)⁻¹ (W.add_mem hv (hS v hv)))
      (by funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring))

lemma decA : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ α β : ZMod 3,
    α • v + β • ![-(v 1), v 0 - v 1] = ![1, 2] := by decide

lemma decB : ∀ w x : Fin 2 → ZMod 3, (∀ t : ZMod 3, t • ![1, 2] ≠ w) → ∃ α β : ZMod 3,
    α • w + β • ![1, 2] = x := by decide

lemma decC : ∀ g : DihedralGroup 3, ∃ s : ZMod 3,
    s • ![1, 2] = (rho0 g).map (Int.cast : ℤ → ZMod 3) *ᵥ ![1, 2] := by decide

lemma decD : ∀ t : ZMod 3, t • (![1, 2] : Fin 2 → ZMod 3) ≠ ![1, 0] := by decide

lemma huniq : ∃! W : Submodule (ZMod 3) (Fin 2 → ZMod 3),
    OMA.S_mo_156871.preservesSpace (fun g => (rho g).map (PadicInt.toZMod (p := 3))) W ∧
      W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨Submodule.span (ZMod 3) {![1, 2]}, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g v hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    beta_reduce
    rw [Matrix.mulVec_smul, red_eq]
    obtain ⟨s, hs⟩ := decC g
    rw [← hs, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨t * s, rfl⟩
  · intro h
    have : ![(1 : ZMod 3), 2] ∈ Submodule.span (ZMod 3) {![1, 2]} :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at this
    exact absurd this (by decide)
  · intro h
    have : ![(1 : ZMod 3), 0] ∈ Submodule.span (ZMod 3) {![1, 2]} := h ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
    exact decD t ht
  · rintro W ⟨hW, hb, ht⟩
    have hR : ∀ x ∈ W, ![-(x 1), x 0 - x 1] ∈ W := by
      intro x hx
      have := hW (.r 1) x hx
      simp only at this
      rwa [red_eq, rho0_r1, Rmap] at this
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨α, β, hαβ⟩ := decA v hv0
    have hu : ![(1 : ZMod 3), 2] ∈ W :=
      hαβ ▸ W.add_mem (W.smul_mem α hv) (W.smul_mem β (hR v hv))
    have hle : Submodule.span (ZMod 3) {![1, 2]} ≤ W :=
      (Submodule.span_le).mpr (Set.singleton_subset_iff.mpr hu)
    refine le_antisymm ?_ hle
    intro w hw
    by_contra hn
    apply ht
    rw [Submodule.eq_top_iff']
    intro x
    have hn' : ∀ t : ZMod 3, t • ![1, 2] ≠ w := by
      intro t h
      exact hn (Submodule.mem_span_singleton.mpr ⟨t, h⟩)
    obtain ⟨α, β, hαβ⟩ := decB w x hn'
    exact hαβ ▸ W.add_mem (W.smul_mem α hw) (W.smul_mem β hu)

end MO156871

namespace MO156871

open Matrix
open scoped Kronecker

lemma kron_sq {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚ_[3]) (hA : A * A + A + 1 = 0) :
    let B := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) A
    B * B + B + 1 = 0 := by
  intro B
  have h1 : B * B = (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ (A * A) := by
    have := (Matrix.mul_kronecker_mul (1 : Matrix (Fin n) (Fin n) ℚ_[3])
      (1 : Matrix (Fin n) (Fin n) ℚ_[3]) A A).symm
    rw [one_mul] at this
    exact this
  have h2 : (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) =
      (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) :=
    Matrix.one_kronecker_one.symm
  rw [h1, h2]
  change (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ (A * A) + (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ A
    + (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ 1 = 0
  rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, hA, Matrix.kronecker_zero]

lemma conclusion (n : ℕ) (σ : DihedralGroup 3 →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3])
    (P : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3])ˣ)
    (hP : ∀ g : DihedralGroup 3, (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) *
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3])
              ((rho g).map (algebraMap ℤ_[3] ℚ_[3])) =
          (σ g).map (algebraMap ℤ_[3] ℚ_[3]) *
            (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]))
    (W : Fin (n + 1) → Submodule (ZMod 3) ((Fin n × Fin 2) → ZMod 3))
    (hW : ∀ i, OMA.S_mo_156871.simpleSpace
      (fun g : DihedralGroup 3 => (σ g).map (PadicInt.toZMod (p := 3))) (W i))
    (hind : iSupIndep W) : False := by
  set c : DihedralGroup 3 := .r 1
  set M := σ c with hMdef
  set A := (rho c).map (algebraMap ℤ_[3] ℚ_[3]) with hA
  have hA2 : A * A + A + 1 = 0 := by
    rw [hA, rat_eq, rho0_r1]
    have := congrArg (Int.castRingHom ℚ_[3]).mapMatrix Rm_sq
    rw [map_add, map_add, map_mul, map_one, map_zero] at this
    exact this
  have hB := kron_sq (n := n) A hA2
  simp only at hB
  set B := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) A
  set f := (algebraMap ℤ_[3] ℚ_[3]).mapMatrix (m := Fin n × Fin 2)
  have hPc : (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) * B = f M * P := hP c
  have hM' : f M * f M + f M + 1 = 0 := by
    have h1 : (f M * f M + f M + 1) * (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) = 0 := by
      have : (f M * f M + f M + 1) * (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) = P * (B * B + B + 1) := by
        rw [add_mul, add_mul, one_mul, mul_add, mul_add, mul_one, Matrix.mul_assoc, ← hPc,
          ← Matrix.mul_assoc, ← hPc, Matrix.mul_assoc]
      rw [this, hB, mul_zero]
    have h2 := congrArg (· * ((P⁻¹ : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3])ˣ) :
      Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3])) h1
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, zero_mul] at h2
    exact h2
  have hM : M * M + M + 1 = 0 := by
    have hinj : Function.Injective f := by
      intro X Y hXY
      ext i j
      have := congrFun (congrFun hXY i) j
      exact (IsFractionRing.injective ℤ_[3] ℚ_[3]) this
    apply hinj
    rw [map_add, map_add, map_mul, map_one, map_zero]
    exact hM'
  obtain ⟨hN2, hlift⟩ := key M hM
  set N := (M - 1).map (PadicInt.toZMod (p := 3)) with hNdef
  set τ : DihedralGroup 3 →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) (ZMod 3) :=
    (PadicInt.toZMod (p := 3)).mapMatrix.toMonoidHom.comp σ
  have hτ : ∀ g, τ g = (σ g).map (PadicInt.toZMod (p := 3)) := fun g => rfl
  have hNτ : N = τ c - 1 := by
    rw [hNdef, hτ]
    have : (M - 1).map (PadicInt.toZMod (p := 3)) =
      (PadicInt.toZMod (p := 3)).mapMatrix (M - 1) := rfl
    rw [this, map_sub, map_one]
    rfl
  set K := LinearMap.ker (Matrix.mulVecLin N)
  have hKmem : ∀ v, v ∈ K ↔ τ c *ᵥ v = v := by
    intro v
    change N *ᵥ v = 0 ↔ _
    rw [hNτ, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  -- finrank K ≤ n
  have hKle : K ≤ LinearMap.range (Matrix.mulVecLin N) := by
    intro v hv
    obtain ⟨y, hy⟩ := hlift v hv
    exact ⟨y, hy⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin N)
  have hmono := Submodule.finrank_mono hKle
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hdim
  -- each W i ≤ K
  have hWK : ∀ i, W i ≤ K := by
    intro i
    obtain ⟨hne, hpres, hmin⟩ := hW i
    have hpresU : OMA.S_mo_156871.preservesSpace
        (fun g : DihedralGroup 3 => (σ g).map (PadicInt.toZMod (p := 3))) (W i ⊓ K) := by
      intro g v hv
      refine ⟨hpres g v hv.1, ?_⟩
      have hvK := (hKmem v).mp hv.2
      change τ g *ᵥ v ∈ K
      rw [hKmem]
      change τ c *ᵥ (τ g *ᵥ v) = τ g *ᵥ v
      have hg : c * g = g * (g⁻¹ * c * g) := by group
      rw [Matrix.mulVec_mulVec, ← map_mul, hg, map_mul, ← Matrix.mulVec_mulVec]
      congr 1
      rcases conj_c g with h | h
      · rw [h]; exact hvK
      · rw [h, map_mul, ← Matrix.mulVec_mulVec, hvK, hvK]
    rcases hmin (W i ⊓ K) inf_le_left hpresU with h | h
    · exfalso
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      by_cases hNv : N *ᵥ v = 0
      · have : v ∈ W i ⊓ K := ⟨hv, hNv⟩
        rw [h, Submodule.mem_bot] at this
        exact hv0 this
      · have hmem : N *ᵥ v ∈ W i := by
          rw [hNτ, Matrix.sub_mulVec, Matrix.one_mulVec]
          exact (W i).sub_mem (hpres c v hv) hv
        have hK : N *ᵥ v ∈ K := by
          change N *ᵥ (N *ᵥ v) = 0
          rw [Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
        have : N *ᵥ v ∈ W i ⊓ K := ⟨hmem, hK⟩
        rw [h, Submodule.mem_bot] at this
        exact hNv this
    · rw [← h]; exact inf_le_right
  -- independent vectors
  have hex : ∀ i, ∃ v ∈ W i, v ≠ 0 := fun i =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hW i).1
  choose v hv hv0 using hex
  have hli : LinearIndependent (ZMod 3) v := hind.linearIndependent W hv hv0
  have hli' : LinearIndependent (ZMod 3) (fun i => (⟨v i, hWK i (hv i)⟩ : K)) := by
    apply LinearIndependent.of_comp K.subtype
    exact hli
  have hcard := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have hKeq : Module.finrank (ZMod 3) K =
    Module.finrank (ZMod 3) (LinearMap.ker (Matrix.mulVecLin N)) := rfl
  omega

end MO156871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156871.main) := by
  intro h
  have h1 := h 3 (DihedralGroup 3) 2 MO156871.rho
  simp only at h1
  obtain ⟨n, σ, P, -, hP, W, hW, hind⟩ := h1 ⟨by norm_num, MO156871.hirr⟩ MO156871.huniq
  exact MO156871.conclusion n σ P hP W hW hind
