import OMAStatements.S_mo_141591
import Mathlib

open OMA.S_mo_141591

namespace OMAMo141591Proof

/-! ### 1. Gauge invariance of the pentagon equation -/

private lemma coboundary_pentagon {G A : Type} [Group G] [CommGroup A] (η : G → G → A) :
    SatisfiesPentagon (coboundary3 η) ∧ (IsNormalized2 η → IsNormalized3 (coboundary3 η)) := by
  constructor
  · intro a b c d
    simp only [coboundary3]
    have h1 : a * (b * c) = a * b * c := (mul_assoc a b c).symm
    have h2 : b * (c * d) = b * c * d := (mul_assoc b c d).symm
    rw [h1, h2]
    calc η b c * (η (a * b) c)⁻¹ * η a (b * c) * (η a b)⁻¹ *
          (η (b * c) d * (η (a * b * c) d)⁻¹ * η a (b * c * d) * (η a (b * c))⁻¹) *
          (η c d * (η (b * c) d)⁻¹ * η b (c * d) * (η b c)⁻¹)
        = (η b c * (η b c)⁻¹) * (η a (b * c) * (η a (b * c))⁻¹) *
          (η (b * c) d * (η (b * c) d)⁻¹) *
          ((η (a * b) c)⁻¹ * (η a b)⁻¹ * (η (a * b * c) d)⁻¹ *
           η a (b * c * d) * η c d * η b (c * d)) := by ac_rfl
      _ = (η (a * b) c)⁻¹ * (η a b)⁻¹ * (η (a * b * c) d)⁻¹ *
          η a (b * c * d) * η c d * η b (c * d) := by simp
      _ = (η (a * b) (c * d) * (η (a * b) (c * d))⁻¹) *
          ((η (a * b) c)⁻¹ * (η a b)⁻¹ * (η (a * b * c) d)⁻¹ *
           η a (b * c * d) * η c d * η b (c * d)) := by simp
      _ = η c d * (η (a * b * c) d)⁻¹ * η (a * b) (c * d) * (η (a * b) c)⁻¹ *
          (η b (c * d) * (η (a * b) (c * d))⁻¹ * η a (b * c * d) * (η a b)⁻¹) := by ac_rfl
  · intro ⟨h1, h2⟩
    refine ⟨fun b c => ?_, fun a c => ?_, fun a b => ?_⟩
    · simp [coboundary3, h1]
    · simp [coboundary3, h1, h2]
    · simp [coboundary3, h2]

private lemma mul_coboundary_pentagon {G A : Type} [Group G] [CommGroup A]
    (ω : G → G → G → A) (η : G → G → A) (hω : SatisfiesPentagon ω) :
    SatisfiesPentagon (fun a b c => ω a b c * coboundary3 η a b c) := by
  intro a b c d
  have h1 := hω a b c d
  have h2 := (coboundary_pentagon η).1 a b c d
  calc (ω a b c * coboundary3 η a b c) * (ω a (b * c) d * coboundary3 η a (b * c) d) *
        (ω b c d * coboundary3 η b c d)
      = (ω a b c * ω a (b * c) d * ω b c d) *
        (coboundary3 η a b c * coboundary3 η a (b * c) d * coboundary3 η b c d) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (ω (a * b) c d * ω a b (c * d)) *
        (coboundary3 η (a * b) c d * coboundary3 η a b (c * d)) := by rw [h1, h2]
    _ = (ω (a * b) c d * coboundary3 η (a * b) c d) *
        (ω a b (c * d) * coboundary3 η a b (c * d)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]

/-! ### 2. Exact classification of `H³(ℤ/2, kˣ)` -/

private lemma z2_pentagon_class {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    (∀ ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → kˣ,
      (SatisfiesPentagon ω ∧ IsNormalized3 ω) ↔ (ω = fun _ _ _ => 1) ∨ ω = z2Anom k) ∧
    (¬ ∃ η : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → kˣ, z2Anom k = coboundary3 η) := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgg : g * g = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
  have hcases (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = g := by
    have hz : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hz x.toAdd with h | h
    · exact Or.inl (Multiplicative.toAdd.injective h)
    · exact Or.inr (Multiplicative.toAdd.injective h)
  have hg_toAdd : g.toAdd = 1 := rfl
  have h1_toAdd : (1 : Multiplicative (ZMod 2)).toAdd = 0 := rfl
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · intro ω
    constructor
    · rintro ⟨hpent, h1, h2n, h3⟩
      have hsq : ω g g g ^ 2 = 1 := by
        have h := hpent g g g g
        simp only [hgg, h1, h2n, h3, mul_one, one_mul] at h
        simpa [sq] using h
      have hsqk : ((ω g g g : k) ^ 2) = 1 := by
        simpa using congr_arg Units.val hsq
      rcases sq_eq_one_iff.mp hsqk with hval | hval
      · left; funext a b c
        rcases hcases a with rfl | rfl
        · exact h1 b c
        · rcases hcases b with rfl | rfl
          · exact h2n g c
          · rcases hcases c with rfl | rfl
            · exact h3 g g
            · exact Units.ext hval
      · right; funext a b c
        rcases hcases a with rfl | rfl
        · simp [z2Anom, h1, h1_toAdd, hne.symm]
        · rcases hcases b with rfl | rfl
          · simp [z2Anom, h2n, h1_toAdd, hne.symm]
          · rcases hcases c with rfl | rfl
            · simp [z2Anom, h3, h1_toAdd, hne.symm]
            · simp [z2Anom, hg_toAdd]; exact Units.ext hval
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      · refine ⟨fun a b c d => ?_, fun b c => ?_, fun a c => ?_, fun a b => ?_⟩
        · rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
            rcases hcases c with rfl | rfl <;> rcases hcases d with rfl | rfl <;>
            simp [z2Anom, hgg, hg_toAdd, h1_toAdd, hne.symm]
        · simp [z2Anom, h1_toAdd, hne.symm]
        · simp [z2Anom, h1_toAdd, hne.symm]
        · simp [z2Anom, h1_toAdd, hne.symm]
  · rintro ⟨η, hη⟩
    have h1 := congr_fun (congr_fun (congr_fun hη 1) 1) 1
    have h2' := congr_fun (congr_fun (congr_fun hη g) g) 1
    have h3' := congr_fun (congr_fun (congr_fun hη 1) g) g
    have h4' := congr_fun (congr_fun (congr_fun hη g) g) g
    simp only [z2Anom, h1_toAdd, hg_toAdd, hne.symm, false_and, and_false, and_self, ite_false,
      ite_true, coboundary3, one_mul, mul_one, hgg] at h1 h2' h3' h4'
    -- From h1: η 1 1 * (η 1 1)⁻¹ = 1 (automatic)
    -- From h2': 1 = η g 1 * (η 1 1)⁻¹ * η g g * (η g g)⁻¹ = η g 1 * (η 1 1)⁻¹ => η g 1 = η 1 1
    -- From h3': 1 = η g g * (η g g)⁻¹ * η 1 1 * (η 1 g)⁻¹ => η 1 g = η 1 1
    -- From h4': -1 = η g g * (η 1 g)⁻¹ * η g 1 * (η g g)⁻¹ = (η 1 g)⁻¹ * η g 1 = 1! Contradiction!
    have hη_g1 : η g 1 = η 1 1 := by
      have : η g 1 * (η 1 1)⁻¹ = 1 := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h2'.symm
      exact eq_of_mul_inv_eq_one this
    have hη_1g : η 1 g = η 1 1 := by
      have : η 1 1 * (η 1 g)⁻¹ = 1 := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h3'.symm
      exact (eq_of_mul_inv_eq_one this).symm
    have hneg : (-1 : kˣ) = 1 := by
      rw [h4', hη_g1, hη_1g]
      simp [mul_assoc, mul_left_comm, mul_comm]
    have hneg_k : (-1 : k) = 1 := congr_arg Units.val hneg
    exact h2 (by linear_combination -hneg_k)

/-! ### 3. Hopf algebra axioms and duality for `k[G]` and `k^G` -/

private lemma group_dual_hopf {k : Type} [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    IsHopfData (groupHopf k G) ∧ IsHopfData (dualGroupHopf k G) ∧
    (∀ a b c : G, (dualGroupHopf k G).mul a b c = (groupHopf k G).comul c a b) ∧
    (∀ a b c : G, (dualGroupHopf k G).comul a b c = (groupHopf k G).mul b c a) ∧
    (∀ a : G, (dualGroupHopf k G).unit a = (groupHopf k G).counit a) ∧
    (∀ a : G, (dualGroupHopf k G).counit a = (groupHopf k G).unit a) ∧
    (∀ a b : G, (dualGroupHopf k G).antipode a b = (groupHopf k G).antipode b a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d
      simp only [groupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single (b * c)]
      · simp [mul_assoc]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (b * c)) h
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (a * b)) h
    · intro a d
      simp only [groupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro a d
      simp only [groupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro a b c d
      simp only [groupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbc : b = c <;> by_cases hbd : b = d <;> simp_all
      · intro t _ hta; simp [Ne.symm hta]
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro t _ hta; simp [Ne.symm hta]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro a c
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro a b
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro a b c d
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (a * b)]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp; split_ifs <;> simp_all
              · intro b₂ _ hb₂; simp [Ne.symm hb₂]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro b₁ _ hb₁; simp [Ne.symm hb₁]
            · intro h; exact absurd (Finset.mem_univ b) h
          · intro a₂ _ ha₂; simp [Ne.symm ha₂]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro a₁ _ ha₁; simp [Ne.symm ha₁]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (a * b)) h
    · intro c d
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single 1]
      · by_cases hc : c = 1 <;> by_cases hd : d = 1 <;> simp [hc, hd, eq_comm]
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro a b; simp [groupHopf]
    · simp [groupHopf]
    · intro a d
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a⁻¹]
          · simp [inv_mul_cancel, eq_comm]
          · intro s _ hs; simp [Ne.symm hs]
          · intro h; exact absurd (Finset.mem_univ a⁻¹) h
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro a d
      simp only [groupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a⁻¹]
          · simp [mul_inv_cancel, eq_comm]
          · intro s _ hs; simp [Ne.symm hs]
          · intro h; exact absurd (Finset.mem_univ a⁻¹) h
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single d, Finset.sum_eq_single d]
      · by_cases ha : a = d <;> by_cases hb : b = d <;> by_cases hc : c = d <;> simp [ha, hb, hc]
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ d) h
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro a d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single d]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro a d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single d]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro a b c d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (b * c), Finset.sum_eq_single (c * d)]
      · simp [mul_assoc]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (c * d)) h
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (b * c)) h
    · intro a c
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single 1]
      · simp [eq_comm]
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro a b
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single 1]
      · simp [eq_comm]
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro a b c d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (c * d)]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single d]
          · rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single d]
              · by_cases h1 : a = c * d <;> by_cases h2 : b = c * d <;> simp [h1, h2] <;> tauto
              · intro b₂ _ hb₂; simp [hb₂]
              · intro h; exact absurd (Finset.mem_univ d) h
            · intro b₁ _ hb₁; simp [hb₁]
            · intro h; exact absurd (Finset.mem_univ c) h
          · intro a₂ _ ha₂; simp [ha₂]
          · intro h; exact absurd (Finset.mem_univ d) h
        · intro a₁ _ ha₁; simp [ha₁]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ (c * d)) h
    · intro c d; simp [dualGroupHopf]
    · intro a b; simp [dualGroupHopf]
      by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
    · simp [dualGroupHopf]
    · intro a d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single d⁻¹]
      · rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single d]
          · simp [inv_mul_cancel, eq_comm]
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ d) h
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ d) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases h1 : b⁻¹ = s
        · subst h1; by_cases h2 : b⁻¹ = d
          · exact absurd (by rw [← h2, inv_inv]) hb
          · simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ d⁻¹) h
    · intro a d
      simp only [dualGroupHopf, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single d⁻¹]
        · rw [Finset.sum_eq_single d]
          · simp [mul_inv_cancel, eq_comm]
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ d) h
        · intro c _ hc; simp [show c⁻¹ ≠ d from fun heq => hc (by rw [← heq, inv_inv])]
        · intro h; exact absurd (Finset.mem_univ d⁻¹) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ d) h
  · intro a b c; simp [dualGroupHopf, groupHopf]
    by_cases h1 : a = c <;> by_cases h2 : b = c <;> simp [h1, h2, eq_comm]
  · intro a b c; simp [dualGroupHopf, groupHopf]
  · intro a; simp [dualGroupHopf, groupHopf]
  · intro a; simp [dualGroupHopf, groupHopf]
  · intro a b; simp [dualGroupHopf, groupHopf]
    congr 1; exact propext ⟨fun h => by rw [← h, inv_inv], fun h => by rw [← h, inv_inv]⟩

/-! ### 4. Equivariance of the canonical tensor associator for `Rep(k[G])` -/

private lemma rep_assoc_equivariant {k : Type} [Field k] (G : Type) [Group G]
    (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (ρU : G →* (U →ₗ[k] U)) (ρV : G →* (V →ₗ[k] V)) (ρW : G →* (W →ₗ[k] W))
    (g : G) (u : U) (v : V) (w : W) :
    TensorProduct.assoc k U V W
      (TensorProduct.map (TensorProduct.map (ρU g) (ρV g)) (ρW g) ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
    TensorProduct.map (ρU g) (TensorProduct.map (ρV g) (ρW g))
      (TensorProduct.assoc k U V W ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) := by
  rfl

/-! ### 5. `Gr(Rep(ℂ[S₃]))` fusion ring and dual `ℤ[S₃]` properties -/

private lemma s3_fpdim (i j : Fin 3) :
    s3FPDim i * s3FPDim j = ∑ m : Fin 3, s3FusionCoeff i j m * s3FPDim m := by
  fin_cases i <;> fin_cases j <;> decide

private lemma s3_comm (i j m : Fin 3) : s3FusionCoeff i j m = s3FusionCoeff j i m := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> decide

private lemma s3_assoc (i j k m : Fin 3) :
    ∑ t : Fin 3, s3FusionCoeff i j t * s3FusionCoeff t k m =
    ∑ t : Fin 3, s3FusionCoeff j k t * s3FusionCoeff i t m := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

private lemma s3_sum_sq : ∑ i : Fin 3, s3FPDim i ^ 2 = Fintype.card (Equiv.Perm (Fin 3)) := by
  decide

private lemma s3_noncomm : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
  intro h
  have := h (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := congr_arg (fun σ : Equiv.Perm (Fin 3) => σ 0) this
  revert h0; decide

end OMAMo141591Proof

theorem OMA.solution : type_of% @OMA.S_mo_141591.main :=
  ⟨fun _ _ _ _ η => OMAMo141591Proof.coboundary_pentagon η,
   fun _ _ _ _ ω η hω => OMAMo141591Proof.mul_coboundary_pentagon ω η hω,
   fun _ _ h2 => OMAMo141591Proof.z2_pentagon_class h2,
   fun _ _ G _ _ _ => OMAMo141591Proof.group_dual_hopf G,
   fun _ _ G _ U V W _ _ _ _ _ _ ρU ρV ρW g u v w =>
     OMAMo141591Proof.rep_assoc_equivariant G U V W ρU ρV ρW g u v w,
   fun i j => OMAMo141591Proof.s3_fpdim i j,
   fun i j m => OMAMo141591Proof.s3_comm i j m,
   fun i j k m => OMAMo141591Proof.s3_assoc i j k m,
   OMAMo141591Proof.s3_sum_sq,
   OMAMo141591Proof.s3_noncomm⟩
