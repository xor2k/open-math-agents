import OMAStatements.S_mo_263935
import Mathlib

open OMA.S_mo_263935

namespace OMAMo263935Proof

private lemma kks_alt {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X : L) : kksForm x X X = 0 := by
  change x ⁅X, X⁆ = 0; simp

private lemma kks_skew {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X Y : L) : kksForm x X Y = -kksForm x Y X := by
  change x ⁅X, Y⁆ = -x ⁅Y, X⁆
  rw [← lie_skew X Y, map_neg]

private lemma kks_rad_iff {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X : L) : (∀ Y : L, kksForm x X Y = 0) ↔ X ∈ coadStab x := by
  constructor
  · intro h; ext Y; change -x ⁅X, Y⁆ = 0
    have hY : x ⁅X, Y⁆ = 0 := h Y
    simp [hY]
  · intro h Y
    have hY : -x ⁅X, Y⁆ = 0 := congr_arg (fun f : L →ₗ[k] k => f Y) h
    change x ⁅X, Y⁆ = 0
    exact neg_eq_zero.mp hY

private lemma kks_quot {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) :
    ∃ ωq : (L ⧸ coadStab x) →ₗ[k] (L ⧸ coadStab x) →ₗ[k] k,
      (∀ X Y : L, ωq (Submodule.Quotient.mk X) (Submodule.Quotient.mk Y) = kksForm x X Y) ∧
      (∀ v : L ⧸ coadStab x, ωq v v = 0) ∧
      (∀ v : L ⧸ coadStab x, (∀ w, ωq v w = 0) → v = 0) := by
  let inner : L →ₗ[k] (L ⧸ coadStab x) →ₗ[k] k :=
    { toFun := fun X =>
        (coadStab x).liftQ (kksForm x X) fun Y hY => by
          have h := (kks_rad_iff x Y).mpr hY X
          change kksForm x X Y = 0
          rw [kks_skew x X Y, h, neg_zero]
      map_add' := fun X₁ X₂ => by
        apply LinearMap.ext; intro w; induction w using Submodule.Quotient.induction_on with
        | H Y => exact congr_arg (fun f : L →ₗ[k] k => f Y) (map_add (kksForm x) X₁ X₂)
      map_smul' := fun c X => by
        apply LinearMap.ext; intro w; induction w using Submodule.Quotient.induction_on with
        | H Y => exact congr_arg (fun f : L →ₗ[k] k => f Y) (map_smul (kksForm x) c X) }
  let ωq : (L ⧸ coadStab x) →ₗ[k] (L ⧸ coadStab x) →ₗ[k] k :=
    (coadStab x).liftQ inner fun X hX => by
      apply LinearMap.ext; intro w; induction w using Submodule.Quotient.induction_on with
      | H Y => exact (kks_rad_iff x X).mpr hX Y
  refine ⟨ωq, fun X Y => rfl, ?_, ?_⟩
  · intro v; induction v using Submodule.Quotient.induction_on with
    | H X => exact kks_alt x X
  · intro v hv; induction v using Submodule.Quotient.induction_on with
    | H X =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact (kks_rad_iff x X).mp fun Y => hv (Submodule.Quotient.mk Y)

private lemma coad_lie_module {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (X Y : L) (φ : L →ₗ[k] k) :
    coad ⁅X, Y⁆ φ = coad X (coad Y φ) - coad Y (coad X φ) := by
  ext Z
  simp only [LinearMap.sub_apply, coad, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.neg_apply, LinearMap.comp_apply]
  have hj : ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 := lie_jacobi X Y Z
  have h1 : ⁅Z, ⁅X, Y⁆⁆ = -⁅⁅X, Y⁆, Z⁆ := by rw [← lie_skew Z ⁅X, Y⁆]
  have h2 : ⁅Y, ⁅Z, X⁆⁆ = -⁅Y, ⁅X, Z⁆⁆ := by rw [← lie_skew Z X, lie_neg]
  rw [h1, h2] at hj
  have hsum := congr_arg φ hj
  simp only [map_add, map_neg, map_zero] at hsum
  linear_combination hsum

private lemma coiso_theorem {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    (b : LieSubalgebra k L) (x : L →ₗ[k] k)
    (hiso : ∀ X ∈ b, ∀ Y ∈ b, x ⁅X, Y⁆ = 0) :
    let W := bPerpPull b x
    let Bq := Submodule.map (coadStab x).mkQ b.toSubmodule
    let Wq := Submodule.map (coadStab x).mkQ W
    coadStab x ≤ W ∧ b.toSubmodule ≤ W ∧
    (∀ v ∈ Bq, ∀ w ∈ Bq, ∀ X Y : L,
      Submodule.Quotient.mk X = v → Submodule.Quotient.mk Y = w → kksForm x X Y = 0) ∧
    (∀ X : L, Submodule.Quotient.mk X ∈ Wq ↔ ∀ Y ∈ b, kksForm x X Y = 0) ∧
    Module.finrank k Wq + Module.finrank k Bq = Module.finrank k (L ⧸ coadStab x) ∧
    ((∀ X ∈ W, ∀ Y ∈ W, kksForm x X Y = 0) ↔ W ≤ b.toSubmodule ⊔ coadStab x) ∧
    (W ≤ b.toSubmodule ⊔ coadStab x → 2 * Module.finrank k Wq = Module.finrank k (L ⧸ coadStab x)) := by
  intro W Bq Wq
  have hSW : coadStab x ≤ W := fun X hX Y _ => (kks_rad_iff x X).mpr hX Y
  have hBW : b.toSubmodule ≤ W := fun X hX Y hY => hiso X hX Y hY
  have hBq_iso : ∀ v ∈ Bq, ∀ w ∈ Bq, ∀ X Y : L,
      Submodule.Quotient.mk X = v → Submodule.Quotient.mk Y = w → kksForm x X Y = 0 := by
    intro v hv w hw X Y hXv hYw
    obtain ⟨X₀, hX₀, hX₀eq⟩ := hv
    obtain ⟨Y₀, hY₀, hY₀eq⟩ := hw
    have hXsub : X - X₀ ∈ coadStab x := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
        Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact sub_eq_zero.mpr (hXv.trans hX₀eq.symm)
    have hYsub : Y - Y₀ ∈ coadStab x := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
        Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact sub_eq_zero.mpr (hYw.trans hY₀eq.symm)
    have h1 : kksForm x (X - X₀) Y = 0 := (kks_rad_iff x _).mpr hXsub Y
    have h2 : kksForm x X₀ (Y - Y₀) = 0 := by
      rw [kks_skew, (kks_rad_iff x _).mpr hYsub X₀, neg_zero]
    have h3 : kksForm x X₀ Y₀ = 0 := hiso X₀ hX₀ Y₀ hY₀
    have h4 : kksForm x X Y = kksForm x (X - X₀) Y + kksForm x X₀ (Y - Y₀) + kksForm x X₀ Y₀ := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    rw [h4, h1, h2, h3]; ring
  have hWq_iff : ∀ X : L, Submodule.Quotient.mk X ∈ Wq ↔ ∀ Y ∈ b, kksForm x X Y = 0 := by
    intro X; constructor
    · rintro ⟨X₀, hX₀, hX₀eq⟩ Y hY
      have hsub : X - X₀ ∈ coadStab x := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          Submodule.mkQ_apply, Submodule.mkQ_apply]
        exact sub_eq_zero.mpr hX₀eq.symm
      have h1 : kksForm x (X - X₀) Y = 0 := (kks_rad_iff x _).mpr hsub Y
      have h2 : kksForm x X₀ Y = 0 := hX₀ Y hY
      have : kksForm x X Y = kksForm x (X - X₀) Y + kksForm x X₀ Y := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [this, h1, h2, add_zero]
    · intro h; exact ⟨X, h, rfl⟩
  obtain ⟨ωq, hωq, _, hωq_nd⟩ := kks_quot x
  -- Nondegenerate map L/S →ₗ (L/S)* gives Bq^⊥ = Wq and finrank Wq + finrank Bq = finrank (L/S)
  let Φ : (L ⧸ coadStab x) →ₗ[k] (Bq →ₗ[k] k) :=
    { toFun := fun v => (ωq v).comp Bq.subtype
      map_add' := fun v₁ v₂ => by ext w; simp
      map_smul' := fun c v => by ext w; simp }
  have hkerΦ : LinearMap.ker Φ = Wq := by
    ext v; induction v using Submodule.Quotient.induction_on with
    | H X =>
      rw [LinearMap.mem_ker, hWq_iff X]
      constructor
      · intro h Y hY
        have := congr_arg (fun f : Bq →ₗ[k] k => f ⟨Submodule.Quotient.mk Y, ⟨Y, hY, rfl⟩⟩) h
        simpa [Φ, hωq] using this
      · intro h; apply LinearMap.ext; rintro ⟨w, ⟨Y, hY, rfl⟩⟩
        simpa [Φ, hωq] using h Y hY
  have hΦ_surj : Function.Surjective Φ := by
    let ψ : (L ⧸ coadStab x) →ₗ[k] Module.Dual k (L ⧸ coadStab x) := ωq
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact hωq_nd v fun w => congr_arg (fun f : Module.Dual k (L ⧸ coadStab x) => f w) hv
    have hψ_bij : Function.Bijective ψ :=
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := k) (V := L ⧸ coadStab x)).symm).mp hψ_inj⟩
    intro g
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl Bq
    let G : Module.Dual k (L ⧸ coadStab x) := g.comp (Submodule.projectionOnto Bq U hU)
    have hG : ∀ (w : Bq), G w = g w := fun w => by
      simp [G, Submodule.projectionOnto_apply_left hU w]
    obtain ⟨v, hv⟩ := hψ_bij.2 G
    refine ⟨v, ?_⟩
    apply LinearMap.ext; rintro ⟨w, hw⟩
    change ωq v w = g ⟨w, hw⟩
    exact (congr_arg (fun f => f w) hv).trans (hG ⟨w, hw⟩)
  have hdim : Module.finrank k Wq + Module.finrank k Bq = Module.finrank k (L ⧸ coadStab x) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hkerΦ,
      Subspace.dual_finrank_eq (K := k) (V := Bq), add_comm] at hrn
    exact hrn
  -- Double orthogonal: Wq^⊥ = Bq since dim Wq + dim Bq = dim (L/S)
  have hWq_orth : ∀ v : L ⧸ coadStab x, (∀ w ∈ Wq, ωq v w = 0) ↔ v ∈ Bq := by
    let Ψ : (L ⧸ coadStab x) →ₗ[k] (Wq →ₗ[k] k) :=
      { toFun := fun v => (ωq v).comp Wq.subtype
        map_add' := fun _ _ => by ext _; simp
        map_smul' := fun _ _ => by ext _; simp }
    have hΨ_surj : Function.Surjective Ψ := by
      have hψ_inj : Function.Injective ωq := by
        rw [injective_iff_map_eq_zero]; intro v hv
        exact hωq_nd v fun w => congr_arg (fun f => f w) hv
      have hψ_bij : Function.Bijective ωq :=
        ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := k) (V := L ⧸ coadStab x)).symm).mp hψ_inj⟩
      intro g
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl Wq
      let G : Module.Dual k (L ⧸ coadStab x) := g.comp (Submodule.projectionOnto Wq U hU)
      have hG : ∀ (w : Wq), G w = g w := fun w => by
        simp [G, Submodule.projectionOnto_apply_left hU w]
      obtain ⟨v, hv⟩ := hψ_bij.2 G
      refine ⟨v, ?_⟩
      apply LinearMap.ext; rintro ⟨w, hw⟩
      exact (congr_arg (fun f => f w) hv).trans (hG ⟨w, hw⟩)
    have hBq_le : Bq ≤ LinearMap.ker Ψ := by
      rintro v ⟨X, hX, rfl⟩
      rw [LinearMap.mem_ker]; apply LinearMap.ext; rintro ⟨w, ⟨Y, hY, rfl⟩⟩
      change ωq (Submodule.Quotient.mk X) (Submodule.Quotient.mk Y) = 0
      rw [hωq, kks_skew]
      have h0 : kksForm x Y X = 0 := hY X hX
      rw [h0, neg_zero]
    have hker_dim : Module.finrank k (LinearMap.ker Ψ) = Module.finrank k Bq := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
      rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top,
        Subspace.dual_finrank_eq (K := k) (V := Wq)] at hrn
      omega
    have hEq : Bq = LinearMap.ker Ψ :=
      Submodule.eq_of_le_of_finrank_eq hBq_le hker_dim.symm
    intro v; rw [hEq, LinearMap.mem_ker]
    constructor
    · intro h; apply LinearMap.ext; rintro ⟨w, hw⟩; exact h w hw
    · intro h w hw; exact congr_arg (fun f => f ⟨w, hw⟩) h
  have hlag_iff : (∀ X ∈ W, ∀ Y ∈ W, kksForm x X Y = 0) ↔ W ≤ b.toSubmodule ⊔ coadStab x := by
    constructor
    · intro h X hX
      have hv : Submodule.Quotient.mk X ∈ Bq := (hWq_orth _).mp fun w hw => by
        obtain ⟨Y, hY, rfl⟩ := hw
        rw [Submodule.mkQ_apply, hωq]; exact h X hX Y hY
      obtain ⟨Y, hY, hYX⟩ := hv
      have hsub : X - Y ∈ coadStab x := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          Submodule.mkQ_apply, Submodule.mkQ_apply]
        exact sub_eq_zero.mpr hYX.symm
      rw [show X = Y + (X - Y) by abel]
      exact Submodule.add_mem_sup hY hsub
    · intro hle X hX Y hY
      have hXB : Submodule.Quotient.mk X ∈ Bq := by
        have hsup := hle hX
        obtain ⟨X₀, hX₀, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hsup
        refine ⟨X₀, hX₀, ?_⟩
        change (coadStab x).mkQ X₀ = (coadStab x).mkQ (X₀ + Z)
        rw [map_add, show (coadStab x).mkQ Z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hZ, add_zero]
      have hYB : Submodule.Quotient.mk Y ∈ Bq := by
        have hsup := hle hY
        obtain ⟨Y₀, hY₀, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hsup
        refine ⟨Y₀, hY₀, ?_⟩
        change (coadStab x).mkQ Y₀ = (coadStab x).mkQ (Y₀ + Z)
        rw [map_add, show (coadStab x).mkQ Z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hZ, add_zero]
      exact hBq_iso _ hXB _ hYB X Y rfl rfl
  refine ⟨hSW, hBW, hBq_iso, hWq_iff, hdim, hlag_iff, fun hle => ?_⟩
  have hWB : Wq ≤ Bq := by
    rintro v ⟨X, hX, rfl⟩
    obtain ⟨X₀, hX₀, Z, hZ, rfl⟩ := Submodule.mem_sup.mp (hle hX)
    exact ⟨X₀, hX₀, by rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hZ, add_zero]⟩
  have hBWq : Bq ≤ Wq := Submodule.map_mono hBW
  have heq : Wq = Bq := le_antisymm hWB hBWq
  rw [← hdim, heq]; ring

private lemma diagFunc_lie {n : ℕ} {k : Type} [Field k] (lam : Fin n → k)
    (A B : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (A * B - B * A) i j = ∑ t : Fin n, (A i t * B t j - B i t * A t j) := by
  simp [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]

private lemma diagFunc_lie_single {n : ℕ} {k : Type} [Field k] (lam : Fin n → k)
    (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
    diagFunc lam ⁅M, Matrix.single j i (1 : k)⁆ = (lam i - lam j) * M i j := by
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  show ∑ r : Fin n, lam r * ((M * Matrix.single j i (1 : k) - Matrix.single j i (1 : k) * M) r r) =
    (lam i - lam j) * M i j
  have h1 : ∀ r : Fin n, (M * Matrix.single j i (1 : k)) r r = if r = i then M i j else 0 := by
    intro r
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hr : r = i
    · subst hr
      rw [if_pos rfl, Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hr]
      exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hr]
  have h2 : ∀ r : Fin n, (Matrix.single j i (1 : k) * M) r r = if r = j then M i j else 0 := by
    intro r
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hr : r = j
    · subst hr
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hr]
      exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hr]
  have hsum : ∑ r : Fin n, lam r * ((M * Matrix.single j i (1 : k) - Matrix.single j i (1 : k) * M) r r) =
      (∑ r : Fin n, lam r * (if r = i then M i j else 0)) -
      (∑ r : Fin n, lam r * (if r = j then M i j else 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.sub_apply, h1 r, h2 r, mul_sub]
  rw [hsum]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private lemma gln_reg_ss {k : Type} [Field k] (n : ℕ) (lam : Fin n → k)
    (hlam : Function.Injective lam) :
    letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
    letI : LieAlgebra k (Matrix (Fin n) (Fin n) k) := LieAlgebra.ofAssociativeAlgebra
    (∀ A ∈ glBorel n k, ∀ B ∈ glBorel n k, diagFunc lam ⁅A, B⁆ = 0) ∧
    bPerpPull (glBorel n k) (diagFunc lam) = (glBorel n k).toSubmodule ∧
    (∀ M : Matrix (Fin n) (Fin n) k,
      M ∈ coadStab (diagFunc lam) ↔ ∀ i j : Fin n, i ≠ j → M i j = 0) ∧
    2 * Module.finrank k (Submodule.map (coadStab (diagFunc lam)).mkQ
      (bPerpPull (glBorel n k) (diagFunc lam))) =
      Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) ∧
    Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) = n * (n - 1) := by
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (Matrix (Fin n) (Fin n) k) := LieAlgebra.ofAssociativeAlgebra
  have hiso : ∀ A ∈ glBorel n k, ∀ B ∈ glBorel n k, diagFunc lam ⁅A, B⁆ = 0 := by
    intro A hA B hB
    have hAB := (glBorel n k).lie_mem hA hB
    change ∑ i : Fin n, lam i * ((A * B - B * A) i i) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdiag : (A * B - B * A) i i = 0 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      have hterm : ∀ t : Fin n, A i t * B t i = B i t * A t i := fun t => by
        by_cases h1 : t < i
        · rw [hA i t h1, hB i t h1, zero_mul, zero_mul]
        · by_cases h2 : i < t
          · rw [hB t i h2, hA t i h2, mul_zero, mul_zero]
          · have heq : t = i := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            subst heq; ring
      rw [Finset.sum_congr rfl fun t _ => hterm t, sub_self]
    rw [hdiag, mul_zero]
  have hW_eq : bPerpPull (glBorel n k) (diagFunc lam) = (glBorel n k).toSubmodule := by
    apply le_antisymm
    · intro M hM i j hij
      have hE_mem : Matrix.single j i (1 : k) ∈ glBorel n k := by
        intro r s hrs; simp only [Matrix.single_apply]
        by_cases h : j = r ∧ i = s
        · exfalso; rcases h with ⟨rfl, rfl⟩; exact lt_asymm hij hrs
        · simp [h]
      have h0 := hM _ hE_mem
      rw [diagFunc_lie_single] at h0
      have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun he => ne_of_gt hij (hlam he))
      exact (mul_eq_zero.mp h0).resolve_left hne
    · intro M hM N hN; exact hiso M hM N hN
  have hstab_iff : ∀ M : Matrix (Fin n) (Fin n) k,
      M ∈ coadStab (diagFunc lam) ↔ ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    intro M; rw [← kks_rad_iff (diagFunc lam) M]
    constructor
    · intro h i j hij
      have h0 := h (Matrix.single j i (1 : k))
      change diagFunc lam ⁅M, Matrix.single j i (1 : k)⁆ = 0 at h0
      rw [diagFunc_lie_single] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr fun he => hij (hlam he))
    · intro hdiag N
      change ∑ i : Fin n, lam i * ((M * N - N * M) i i) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have hd : (M * N - N * M) i i = 0 := by
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        have ht : ∀ t : Fin n, M i t * N t i = N i t * M t i := fun t => by
          by_cases h : i = t
          · subst h; ring
          · rw [hdiag i t h, hdiag t i (Ne.symm h), zero_mul, mul_zero]
        rw [Finset.sum_congr rfl fun t _ => ht t, sub_self]
      rw [hd, mul_zero]
  have hco := coiso_theorem (glBorel n k) (diagFunc lam) hiso
  have hlag : 2 * Module.finrank k (Submodule.map (coadStab (diagFunc lam)).mkQ
      (bPerpPull (glBorel n k) (diagFunc lam))) =
      Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) :=
    hco.2.2.2.2.2.2 (by rw [hW_eq]; exact le_sup_left)
  have hdim_mat : Module.finrank k (Matrix (Fin n) (Fin n) k) = n * n := by
    let em : Matrix (Fin n) (Fin n) k ≃ₗ[k] (Fin n × Fin n → k) :=
      { toFun := fun M p => M p.1 p.2
        invFun := fun f i j => f (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [em.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  have hdim_stab : Module.finrank k (coadStab (diagFunc lam)) = n := by
    let e : coadStab (diagFunc lam) ≃ₗ[k] (Fin n → k) :=
      { toFun := fun M i => M.val i i
        invFun := fun d => ⟨Matrix.diagonal d, (hstab_iff _).mpr fun i j hij =>
          Matrix.diagonal_apply_ne d hij⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun M => Subtype.ext <| by
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [Matrix.diagonal_apply_ne _ h, (hstab_iff M.val).mp M.prop i j h]
        right_inv := fun d => by ext i; simp }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hdim_quot : Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) =
      n * (n - 1) := by
    have hrn := Submodule.finrank_quotient_add_finrank (coadStab (diagFunc lam))
    rw [hdim_stab, hdim_mat] at hrn
    cases n with
    | zero => simp at hrn; omega
    | succ m =>
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      rw [Nat.add_sub_cancel]; omega
  exact ⟨hiso, hW_eq, hstab_iff, hlag, hdim_quot⟩

private lemma kksTrace3_adj {k : Type} [Field k] (A X Y : Matrix (Fin 3) (Fin 3) k) :
    kksTrace3 A X Y = -Matrix.trace (matBracket X A * Y) := by
  simp only [kksTrace3, matBracket, mul_sub, sub_mul, map_sub, map_neg]
  have h1 : (A * (X * Y)).trace = (A * X * Y).trace := by rw [Matrix.mul_assoc]
  have h2 : (A * (Y * X)).trace = (X * A * Y).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Y) X, Matrix.mul_assoc]
  rw [Matrix.trace_sub, Matrix.trace_sub, h1, h2]; ring

private lemma sl3_minimal_orbit {k : Type} [Field k] :
    (∀ A : Matrix (Fin 3) (Fin 3) k,
      (isStrictUpper3 A ∧ A ≠ 0 ∧ A * A = 0) ↔
      ∃ a b c : k, A = !![0, a, c; 0, 0, b; 0, 0, 0] ∧ a * b = 0 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)) ∧
    (∀ a c : k, a ≠ 0 →
      let A : Matrix (Fin 3) (Fin 3) k := !![0, a, c; 0, 0, 0; 0, 0, 0]
      ∀ X Y : Matrix (Fin 3) (Fin 3) k,
        (∃ u v : k, matBracket X A = u • E3 0 1 + v • E3 0 2) →
        (∃ u v : k, matBracket Y A = u • E3 0 1 + v • E3 0 2) →
        kksTrace3 A X Y = 0) ∧
    (∀ b c : k, b ≠ 0 →
      let A : Matrix (Fin 3) (Fin 3) k := !![0, 0, c; 0, 0, b; 0, 0, 0]
      ∀ X Y : Matrix (Fin 3) (Fin 3) k,
        (∃ u v : k, matBracket X A = u • E3 1 2 + v • E3 0 2) →
        (∃ u v : k, matBracket Y A = u • E3 1 2 + v • E3 0 2) →
        kksTrace3 A X Y = 0) ∧
    (∀ X : Matrix (Fin 3) (Fin 3) k, (∀ i j : Fin 3, j < i → X i j = 0) →
      isStrictUpper3 (matBracket X (E3 (k := k) 0 2))) ∧
    kksTrace3 (E3 (k := k) 0 2) (E3 (k := k) 1 0) (E3 (k := k) 2 1) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A; constructor
    · rintro ⟨hsu, hne, hsq⟩
      refine ⟨A 0 1, A 1 2, A 0 2, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [hsu 0 0 (le_refl _), hsu 1 0 (by decide), hsu 1 1 (le_refl _),
            hsu 2 0 (by decide), hsu 2 1 (by decide), hsu 2 2 (le_refl _)]
      · have h02 := congr_fun (congr_fun hsq 0) 2
        simp [Matrix.mul_apply, Fin.sum_univ_three,
          hsu 0 0 (le_refl _), hsu 1 1 (le_refl _), hsu 2 2 (le_refl _),
          hsu 1 0 (by decide), hsu 2 0 (by decide), hsu 2 1 (by decide)] at h02
        exact mul_eq_zero.mpr h02
      · by_contra hall; push Not at hall
        rcases hall with ⟨h1, h2, h3⟩
        apply hne; ext i j; fin_cases i <;> fin_cases j <;>
          simp [h1, h2, h3, hsu 0 0 (le_refl _), hsu 1 0 (by decide), hsu 1 1 (le_refl _),
            hsu 2 0 (by decide), hsu 2 1 (by decide), hsu 2 2 (le_refl _)]
    · rintro ⟨a, b, c, rfl, hab, hne⟩
      refine ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, ?_, ?_⟩
      · intro h0
        rcases hne with ha | hb | hc
        · exact ha (by simpa using congr_fun (congr_fun h0 0) 1)
        · exact hb (by simpa using congr_fun (congr_fun h0 1) 2)
        · exact hc (by simpa using congr_fun (congr_fun h0 0) 2)
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hab]
  · intro a c ha A X Y ⟨u, v, hX⟩ ⟨u', v', hY⟩
    have hY10 : Y 1 0 = 0 := by
      have := congr_fun (congr_fun hY 1) 1
      simp [matBracket, A, E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Matrix.vecMul, dotProduct] at this
      exact this.resolve_right ha
    have hY20 : Y 2 0 = 0 := by
      have := congr_fun (congr_fun hY 2) 1
      simp [matBracket, A, E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Matrix.vecMul, dotProduct] at this
      exact this.resolve_right ha
    rw [kksTrace3_adj, hX]
    simp [E3, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.single_apply, hY10, hY20]
  · intro b c hb A X Y ⟨u, v, hX⟩ ⟨u', v', hY⟩
    have hY20 : Y 2 0 = 0 := by
      have := congr_fun (congr_fun hY 1) 0
      simp [matBracket, A, E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Matrix.vecMul, dotProduct] at this
      exact this.resolve_left hb
    have hY21 : Y 2 1 = 0 := by
      have := congr_fun (congr_fun hY 1) 1
      simp [matBracket, A, E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Matrix.vecMul, dotProduct] at this
      exact this.resolve_left hb
    rw [kksTrace3_adj, hX]
    simp [E3, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.single_apply, hY20, hY21]
  · intro X hX i j hij
    have h10 := hX 1 0 (by decide)
    have h20 := hX 2 0 (by decide)
    have h21 := hX 2 1 (by decide)
    fin_cases i <;> fin_cases j <;>
      simp [matBracket, E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, h10, h20, h21] at hij ⊢
  · simp [kksTrace3, matBracket, E3, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.single_apply]

end OMAMo263935Proof

theorem OMA.solution : type_of% @OMA.S_mo_263935.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k L _ _ _ x
    exact ⟨OMAMo263935Proof.coad_lie_module, OMAMo263935Proof.kks_alt x,
      OMAMo263935Proof.kks_rad_iff x, OMAMo263935Proof.kks_quot x⟩
  · intro k L _ _ _ _ b x hiso
    exact OMAMo263935Proof.coiso_theorem b x hiso
  · intro k _ n lam hlam
    exact OMAMo263935Proof.gln_reg_ss n lam hlam
  · intro k _
    exact OMAMo263935Proof.sl3_minimal_orbit
