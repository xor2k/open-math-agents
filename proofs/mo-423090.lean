import OMAStatements.S_mo_423090
import Mathlib

namespace P423090
open OMA.S_mo_423090 PermEntries PermTensor PermJoint PermSupport PermModel

section LP
variable {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)

lemma lift_law {x z : Ω → ℝ} {t : ℝ} (h : Lift D b x z t) : Law D b (fun w => x w / t) := by
  obtain ⟨ht, hsum, hD, hz⟩ := h
  have ht0 : 0 < t := by linarith
  refine ⟨fun w => div_nonneg (le_trans (hz w).1 (hz w).2.2) ht0.le, ?_, fun j => ?_⟩
  · rw [← Finset.sum_div, hsum, div_self ht0.ne']
  · have : ∀ w, x w / t * D w j = (x w * D w j) / t := fun w => by ring
    simp_rw [this]
    rw [← Finset.sum_div, hD j]
    field_simp

lemma lift_le [DecidablePred (viable D b)] {x z : Ω → ℝ} {t : ℝ} (h : Lift D b x z t) (w : Ω) :
    z w ≤ if viable D b w then 1 else 0 := by
  split_ifs with hv
  · exact (h.2.2.2 w).2.1
  · by_contra hlt
    rw [not_le] at hlt
    apply hv
    refine ⟨_, lift_law D b h, ?_⟩
    have ht0 : 0 < t := by linarith [h.1]
    exact div_pos (lt_of_lt_of_le hlt (h.2.2.2 w).2.2) ht0

lemma part2 (hlaw : ∃ p, Law D b p) :
    (∃ x z t, Lift D b x z t ∧
        (∀ w, (z w=1 ↔ viable D b w) ∧ (z w=0 ↔ ¬viable D b w)) ∧
        ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
      (∀ x z t, Lift D b x z t →
        (∀ x' z' t', Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
        Law D b (fun w => x w/t) ∧
          ∀ w, (0<x w/t ↔ viable D b w) ∧ (z w=1 ↔ viable D b w)) := by
  classical
  obtain ⟨p0, hp0⟩ := hlaw
  let pw : Ω → Ω → ℝ := fun w => if hv : viable D b w then hv.choose else p0
  have hpw : ∀ w, Law D b (pw w) := by
    intro w
    by_cases hv : viable D b w
    · simp only [pw, dif_pos hv]; exact hv.choose_spec.1
    · simp only [pw, dif_neg hv]; exact hp0
  have hpww : ∀ w, viable D b w → 0 < pw w w := by
    intro w hv
    simp only [pw, dif_pos hv]; exact hv.choose_spec.2
  have hcard : (0 : ℝ) < Fintype.card Ω := by
    have : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hp0.2.1
      simp at this
    exact_mod_cast Fintype.card_pos
  let pbar : Ω → ℝ := fun v => (∑ w, pw w v) / Fintype.card Ω
  have hpbar : Law D b pbar := by
    refine ⟨fun v => div_nonneg (Finset.sum_nonneg fun w _ => (hpw w).1 v) hcard.le, ?_, ?_⟩
    · simp only [pbar]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [(hpw _).2.1]
      simp [hcard.ne']
    · intro j
      simp only [pbar]
      have : ∀ v, (∑ w, pw w v) / Fintype.card Ω * D v j =
          (∑ w, pw w v * D v j) / Fintype.card Ω := fun v => by
        rw [div_mul_eq_mul_div, Finset.sum_mul]
      simp_rw [this]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [(hpw _).2.2 j]
      simp [hcard.ne']
  have hpbarpos : ∀ w, viable D b w → 0 < pbar w := by
    intro w hv
    apply div_pos _ hcard
    calc (0 : ℝ) < pw w w := hpww w hv
      _ ≤ ∑ w', pw w' w := Finset.single_le_sum (fun w' _ => (hpw w').1 w) (Finset.mem_univ w)
  let t : ℝ := 1 + ∑ w, (if viable D b w then 1 / pbar w else 0)
  have hterm : ∀ w, 0 ≤ (if viable D b w then 1 / pbar w else 0) := by
    intro w; split_ifs with hv
    · exact (one_div_pos.2 (hpbarpos w hv)).le
    · exact le_refl 0
  have ht1 : 1 ≤ t := by
    have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => hterm w
    simp only [t]; linarith
  let zs : Ω → ℝ := fun w => if viable D b w then 1 else 0
  have hlift : Lift D b (fun w => t * pbar w) zs t := by
    refine ⟨ht1, ?_, ?_, ?_⟩
    · rw [← Finset.mul_sum, hpbar.2.1, mul_one]
    · intro j
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hpbar.2.2 j]
    · intro w
      simp only [zs]
      split_ifs with hv
      · refine ⟨zero_le_one, le_refl 1, ?_⟩
        have h1 : 1 / pbar w ≤ t := by
          have := Finset.single_le_sum (fun w (_ : w ∈ Finset.univ) => hterm w) (Finset.mem_univ w)
          simp only [hv, if_true] at this
          simp only [t]; linarith
        have hp := hpbarpos w hv
        rw [div_le_iff₀ hp] at h1
        linarith
      · exact ⟨le_refl 0, zero_le_one, mul_nonneg (by linarith) (hpbar.1 w)⟩
  have hmax : ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ zs w := fun x' z' t' h w =>
    lift_le D b h w
  refine ⟨⟨_, zs, t, hlift, fun w => ?_, hmax⟩, ?_⟩
  · simp only [zs]
    split_ifs with hv <;> simp [hv]
  · intro x z t' hl hbest
    have hle : ∀ w, z w ≤ zs w := fun w => lift_le D b hl w
    have hge := hbest _ _ _ hlift
    have heq : ∀ w, z w = zs w := by
      have := (Finset.sum_eq_sum_iff_of_le (fun w (_ : w ∈ Finset.univ) => hle w)).1
        (le_antisymm (Finset.sum_le_sum fun w _ => hle w) hge)
      exact fun w => this w (Finset.mem_univ w)
    refine ⟨lift_law D b hl, fun w => ⟨⟨fun hpos => ⟨_, lift_law D b hl, hpos⟩, fun hv => ?_⟩, ?_⟩⟩
    · have hz1 : z w = 1 := by rw [heq w]; simp [zs, hv]
      have ht0 : 0 < t' := by linarith [hl.1]
      exact div_pos (by linarith [(hl.2.2.2 w).2.2]) ht0
    · rw [heq w]; simp only [zs]; split_ifs with hv <;> simp [hv]

end LP

section PermSums
open Equiv

lemma sum_one {n : ℕ} (φ : Fin n → ℝ) (a : Fin n) :
    (n : ℝ) * ∑ σ : Perm (Fin n), φ (σ a) =
      (Fintype.card (Perm (Fin n)) : ℝ) * ∑ x, φ x := by
  have hconst : ∀ a', ∑ σ : Perm (Fin n), φ (σ a') = ∑ σ : Perm (Fin n), φ (σ a) := by
    intro a'
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a' a))]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h1 : ∑ a' : Fin n, ∑ σ : Perm (Fin n), φ (σ a') = (n : ℝ) * ∑ σ : Perm (Fin n), φ (σ a) := by
    simp_rw [hconst]; simp
  rw [← h1, Finset.sum_comm]
  have : ∀ σ : Perm (Fin n), ∑ a', φ (σ a') = ∑ x, φ x := fun σ => Equiv.sum_comp σ φ
  simp_rw [this]
  simp

lemma pair_trans {n : ℕ} (a c a' c' : Fin n) (hac : a ≠ c) (hac' : a' ≠ c') :
    ∃ π : Perm (Fin n), π a' = a ∧ π c' = c := by
  let π1 := Equiv.swap a' a
  have h1 : π1 a' = a := Equiv.swap_apply_left a' a
  have hc1 : π1 c' ≠ a := by
    intro h; apply hac'; apply π1.injective; rw [h, h1]
  refine ⟨Equiv.swap (π1 c') c * π1, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hc1.symm hac]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma sum_two {n : ℕ} (ψ : Fin n → Fin n → ℝ) (a c : Fin n) (hac : a ≠ c) :
    ((n : ℝ) * n - n) * ∑ σ : Perm (Fin n), ψ (σ a) (σ c) =
      (Fintype.card (Perm (Fin n)) : ℝ) * ∑ x, ∑ y, (if x = y then 0 else ψ x y) := by
  have hconst : ∀ a' c', a' ≠ c' →
      ∑ σ : Perm (Fin n), ψ (σ a') (σ c') = ∑ σ : Perm (Fin n), ψ (σ a) (σ c) := by
    intro a' c' h'
    obtain ⟨π, hπa, hπc⟩ := pair_trans a c a' c' hac h'
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    simp [Equiv.Perm.mul_apply, hπa, hπc]
  have h1 : ∑ a' : Fin n, ∑ c' : Fin n, (if a' = c' then 0 else
      ∑ σ : Perm (Fin n), ψ (σ a') (σ c')) =
      ((n : ℝ) * n - n) * ∑ σ : Perm (Fin n), ψ (σ a) (σ c) := by
    have : ∀ a' c' : Fin n, (if a' = c' then (0 : ℝ) else ∑ σ : Perm (Fin n), ψ (σ a') (σ c')) =
        (if a' = c' then 0 else 1) * ∑ σ : Perm (Fin n), ψ (σ a) (σ c) := by
      intro a' c'
      split_ifs with h
      · simp
      · rw [hconst a' c' h, one_mul]
    simp_rw [this, ← Finset.sum_mul]
    congr 1
    have : ∀ a' c' : Fin n, (if a' = c' then (0 : ℝ) else 1) = 1 - if a' = c' then 1 else 0 := by
      intro a' c'; split_ifs <;> simp
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  rw [← h1]
  have h2 : ∀ a' c' : Fin n, (if a' = c' then (0 : ℝ) else ∑ σ : Perm (Fin n), ψ (σ a') (σ c')) =
      ∑ σ : Perm (Fin n), (if σ a' = σ c' then 0 else ψ (σ a') (σ c')) := by
    intro a' c'
    by_cases h : a' = c'
    · simp [h]
    · rw [if_neg h]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [if_neg (fun h' => h (σ.injective h'))]
  simp_rw [h2]
  conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have h3 : ∀ σ : Perm (Fin n), ∑ a', ∑ c', (if σ a' = σ c' then (0 : ℝ) else ψ (σ a') (σ c')) =
      ∑ x, ∑ y, (if x = y then 0 else ψ x y) := by
    intro σ
    rw [← Equiv.sum_comp σ (fun x => ∑ y, (if x = y then (0 : ℝ) else ψ x y))]
    refine Finset.sum_congr rfl fun a' _ => ?_
    exact Equiv.sum_comp σ (fun y => (if σ a' = y then (0 : ℝ) else ψ (σ a') y))
  simp_rw [h3]
  simp

end PermSums


lemma score_ge {n : ℕ} (H : Fin n → Fin n → ℝ) (ε : ℝ) (h : ∀ i l, -ε ≤ H i l) (σ : Perm n) :
    -((n : ℝ) * ε) ≤ score H σ := by
  unfold score
  have : -((n : ℝ) * ε) = ∑ _j : Fin n, -ε := by simp
  rw [this]
  exact Finset.sum_le_sum fun j _ => h j (σ j)

lemma thin_part (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Balanced (thin n ε) ∧
    PermJoint.density (fun _ => thin n ε) ((1,1) : Perm n × Perm n) = 1-((n:ℝ)-1)*3*n*ε := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨⟨fun i => ?_, fun l => ?_⟩, ?_⟩
  · simp only [thin, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
    field_simp
    ring
  · simp only [thin, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp
    field_simp
    ring
  · simp only [PermJoint.density, PermJoint.channel, score, PermJoint.center, thin]
    simp [Fin.sum_univ_three]
    field_simp
    ring

lemma weight_pos_part {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℝ) (ε : ℝ)
    (h1 : ((n:ℝ)-1)*3*n*ε < 1) (h2 : ∀ c i l, -ε ≤ PermJoint.center A c i l)
    (hn : 2 ≤ n) (u : Perm n × Perm n) : 0 < weight A u := by
  unfold weight
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  unfold PermJoint.density
  have hs : ∀ c, -((n : ℝ) * ε) ≤ score (PermJoint.center A c) (channel c u) :=
    fun c => score_ge _ ε (h2 c) _
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Fin.sum_univ_three]
  have := hs 0
  have := hs 1
  have := hs 2
  nlinarith

lemma net_pos_part {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → Fin n → Fin n → ℝ) (δ : PermNetwork.Edge v → ℝ)
    (hδ : ∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) (h1 : (n:ℝ)*((n:ℝ)-1)*(∑ e ∈ S, δ e) < 1)
    (g : Fin v → Perm n) : 0 < PermNetwork.density S H g := by
  unfold PermNetwork.density
  have hs : -((n : ℝ) * ∑ e ∈ S, δ e) ≤ ∑ e ∈ S, score (H e) (PermNetwork.relative g e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun e he => score_ge _ _ (hδ e he) _
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith


lemma cen_row {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : Balanced A) (i : Fin n) :
    ∑ l, PermTensor.center A i l = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermTensor.center, Finset.sum_sub_distrib, hA.row i, this]

lemma cen_col {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : Balanced A) (l : Fin n) :
    ∑ i, PermTensor.center A i l = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermTensor.center, Finset.sum_sub_distrib, hA.col l, this]

lemma ker_row {n : ℕ} (hn : 2 ≤ n) (l : Fin n) : ∑ b, PermTensor.kernel (n := n) l b = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermTensor.kernel, Finset.sum_sub_distrib, this]

lemma ker_col {n : ℕ} (hn : 2 ≤ n) (b : Fin n) : ∑ l, PermTensor.kernel (n := n) l b = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermTensor.kernel, Finset.sum_sub_distrib, this]

lemma ker_diag {n : ℕ} (hn : 2 ≤ n) : ∑ l, PermTensor.kernel (n := n) l l = (n : ℝ) - 1 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermTensor.kernel, Finset.sum_sub_distrib, this]

lemma margins {n : ℕ} (hn : 2 ≤ n) {A B C : Square n} (hA : Balanced A) (hB : Balanced B)
    (hC : Balanced C) : HasMargins A B C (canonical A B C) := by
  have hn0 : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                   linarith
  refine ⟨fun l j b => ?_, fun i j b => ?_, fun i l b => ?_, fun i l j => ?_, fun i j => ?_⟩
  · simp only [canonical, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      cen_col hn hA, cen_col hn hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [PermTensor.center]
    field_simp
    ring
  · simp only [canonical, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      cen_row hn hA, ker_col hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [PermTensor.center]
    field_simp
    ring
  · simp only [canonical, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      cen_col hn hB, cen_row hn hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [PermTensor.center]
    field_simp
    ring
  · simp only [canonical, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      cen_row hn hB, ker_row hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [PermTensor.center]
    field_simp
    ring
  · simp only [canonical, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      cen_row hn hA, cen_row hn hB, ker_diag hn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [PermTensor.center]
    field_simp
    ring


lemma orth {n : ℕ} (D : Fin n → Fin n → ℝ) (hr : ∀ l, ∑ b, D l b = 0) (hc : ∀ b, ∑ l, D l b = 0)
    (hd : ∑ l, D l l = 0) (α γ x : ℝ) (a β : Fin n → ℝ) :
    ∑ l, ∑ b, (α + a l * x + β b * x + γ * PermTensor.kernel (n := n) l b) * D l b = 0 := by
  have e : ∀ l b, (α + a l * x + β b * x + γ * PermTensor.kernel (n := n) l b) * D l b =
      (α + a l * x - γ * (n : ℝ)⁻¹) * D l b + (β b * x * D l b +
        γ * (if l = b then D l b else 0)) := by
    intro l b; unfold PermTensor.kernel; split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib]
  have h1 : ∑ l, ∑ b, (α + a l * x - γ * (n : ℝ)⁻¹) * D l b = 0 := by
    simp [← Finset.mul_sum, hr]
  have h2 : ∑ l, ∑ b, β b * x * D l b = 0 := by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, hc]
  have h3 : ∑ l, ∑ b, γ * (if l = b then D l b else 0) = 0 := by
    simp [← Finset.mul_sum, Finset.sum_ite_eq, hd]
  rw [h1, h2, h3]; ring

lemma sq4 {n : ℕ} (D : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ b, D i l j b ^ 2 = 0 → ∀ i j l b, D i l j b = 0 := by
  intro h i j l b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun b _ => sq_nonneg (D i l j b))).1 h i
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun b _ => sq_nonneg (D i l j b))).1 h1 j
    (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg (D i l j b))).1 h2 l (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (D i l j b))).1 h3 b
    (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h4

lemma energy_gen {n : ℕ} (Q U : Tensor n)
    (h0 : ∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * (U i l j b - Q i l j b) = 0) :
    energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q) := by
  have key : energy U = energy Q + ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 := by
    have e : ∀ i j l b, U i l j b ^ 2 =
        Q i l j b ^ 2 + (2 * (Q i l j b * (U i l j b - Q i l j b)) + (U i l j b - Q i l j b) ^ 2) := by
      intro i j l b; ring
    unfold energy
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have hz : ∑ i, ∑ j, ∑ l, ∑ b, (U i l j b - Q i l j b) ^ 2 = 0 := by linarith
  have := sq4 (fun i l j b => U i l j b - Q i l j b) hz
  funext i l j b
  have := this i j l b
  linarith

lemma energy_part {n : ℕ} (hn : 2 ≤ n) {A B C : Square n} (hA : Balanced A) (hB : Balanced B)
    (hC : Balanced C) (U : Tensor n) (hU : HasMargins A B C U) :
    energy (canonical A B C) ≤ energy U ∧
      (energy U = energy (canonical A B C) ↔ U = canonical A B C) := by
  apply energy_gen
  have hM := margins hn hA hB hC
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have := orth (fun l b => U i l j b - canonical A B C i l j b)
    (fun l => by rw [Finset.sum_sub_distrib, hU.sum_fourth, hM.sum_fourth, sub_self])
    (fun b => by rw [Finset.sum_sub_distrib, hU.sum_second, hM.sum_second, sub_self])
    (by rw [Finset.sum_sub_distrib, hU.diagonal, hM.diagonal, sub_self])
    (((n:ℝ)⁻¹)^2) (PermTensor.center C i j/(n-1)) ((n:ℝ)⁻¹)
    (fun l => PermTensor.center A i l) (fun b => PermTensor.center B j b)
  simpa only [canonical] using this


lemma sum_score_zero {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Fin n → ℝ) (hr : ∀ i, ∑ l, H i l = 0) :
    ∑ σ : Perm n, score H σ = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := sum_one (fun x => H j x) j
  rw [hr j, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hn0

lemma sum_ind_score {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Fin n → ℝ) (hr : ∀ i, ∑ l, H i l = 0)
    (hc : ∀ l, ∑ i, H i l = 0) (i l : Fin n) :
    ((n : ℝ) - 1) * ∑ σ : Perm n, (if σ i = l then score H σ else 0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * H i l := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have e1 : ∀ σ : Perm n, (if σ i = l then score H σ else 0) =
      ∑ j, (if σ i = l then H j (σ j) else 0) := by
    intro σ; split_ifs <;> simp [score]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have hSi : (n : ℝ) * ∑ σ : Perm n, (if σ i = l then H i (σ i) else 0) = N * H i l := by
    have := sum_one (fun x => if x = l then H i x else 0) i
    simpa [Finset.sum_ite_eq'] using this
  have hSj : ∀ j ∈ Finset.univ.erase i, ((n : ℝ) * n - n) *
      ∑ σ : Perm n, (if σ i = l then H j (σ j) else 0) = - (N * H j l) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have := sum_two (fun x y => if x = l then H j y else 0) i j hij
    rw [this]
    have e : ∀ x y : Fin n, (if x = y then (0 : ℝ) else if x = l then H j y else 0) =
        if x = l then (if l = y then 0 else H j y) else 0 := by
      intro x y
      by_cases hx : x = l
      · subst hx; simp
      · simp [hx]
    simp_rw [e]
    rw [Fintype.sum_eq_single l (fun x hx => by simp [hx])]
    simp only [if_true]
    have : ∑ y : Fin n, (if l = y then (0 : ℝ) else H j y) = - H j l := by
      have h := Finset.sum_ite_eq (Finset.univ : Finset (Fin n)) l (fun y => H j y)
      have h' : ∑ y : Fin n, (if l = y then (0 : ℝ) else H j y) =
          ∑ y, H j y - ∑ y : Fin n, (if l = y then H j y else 0) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [h', h, hr j]; simp
    rw [this]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
  have hcol : ∑ j ∈ Finset.univ.erase i, H j l = - H i l := by
    have := Finset.add_sum_erase Finset.univ (fun j => H j l) (Finset.mem_univ i)
    rw [hc l] at this; linarith
  have hsum : ∑ j ∈ Finset.univ.erase i, ∑ σ : Perm n, (if σ i = l then H j (σ j) else 0) =
      ∑ j ∈ Finset.univ.erase i, - (N * H j l) / ((n : ℝ) * n - n) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnn : (n : ℝ) * n - n ≠ 0 := by
      have : (n : ℝ) * n - n = n * (n - 1) := by ring
      rw [this]; exact mul_ne_zero hn0 hn1
    rw [eq_div_iff hnn, mul_comm]; exact hSj j hj
  rw [hsum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum, hcol]
  have hSi' : ∑ σ : Perm n, (if σ i = l then H i (σ i) else 0) = N * H i l / n := by
    rw [eq_div_iff hn0, mul_comm]; exact hSi
  rw [hSi']
  field_simp
  ring


lemma sum_mulLeft' {n : ℕ} (g : Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ a, F (g * a) = ∑ a, F a := Equiv.sum_comp (Equiv.mulLeft g) F

lemma sum_invMul {n : ℕ} (a : Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ b, F (b⁻¹ * a) = ∑ b, F b := Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulRight a)) F

lemma chan_sum {n : ℕ} (c : Fin 3) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ u : Perm n × Perm n, F (channel c u) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ σ, F σ := by
  rw [Fintype.sum_prod_type]
  fin_cases c
  · simp [channel, Finset.mul_sum]
  · simp only [channel]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  · simp only [channel]
    rw [Finset.sum_comm]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    simp_rw [sum_mulLeft' _ F]
    simp

lemma chan_ind {n : ℕ} (c c' : Fin 3) (h : c ≠ c') (F G : Equiv.Perm (Fin n) → ℝ) :
    ∑ u : Perm n × Perm n, F (channel c u) * G (channel c' u) = (∑ σ, F σ) * ∑ σ, G σ := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> fin_cases c' <;> simp only [Fin.reduceFinMk, ne_eq,
    not_true_eq_false] at h <;> simp only [channel, Fin.reduceFinMk, Matrix.cons_val] <;>
  first
  | (rw [Finset.sum_mul_sum]; done)
  | (rw [Finset.sum_comm, Finset.sum_mul_sum]; done)
  | (simp_rw [← Finset.mul_sum, sum_invMul, ← Finset.sum_mul]; done)
  | (simp_rw [← Finset.sum_mul, sum_invMul, ← Finset.mul_sum]; done)
  | (rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_mulLeft' _ G, ← Finset.sum_mul]; done)
  | (rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_mulLeft' _ F, ← Finset.mul_sum]; done)


lemma cJ_row {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c))
    (c : Fin 3) (i : Fin n) : ∑ l, PermJoint.center A c i l = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermJoint.center, Finset.sum_sub_distrib, (hA c).row i, this]

lemma cJ_col {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c))
    (c : Fin 3) (l : Fin n) : ∑ i, PermJoint.center A c i l = 0 := by
  have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp [PermJoint.center, Finset.sum_sub_distrib, (hA c).col l, this]

lemma card_pp (n : ℕ) : (Fintype.card (Perm n × Perm n) : ℝ) =
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  rw [Fintype.card_prod]; push_cast; rfl

lemma dens_sum {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c)) :
    ∑ u : Perm n × Perm n, PermJoint.density A u =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  simp only [PermJoint.density, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [chan_sum _ (score _), sum_score_zero hn _ (cJ_row hn hA _)]
  simp

lemma dens_feat {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c))
    (c : Fin 3) (i l : Fin n) :
    ∑ u : Perm n × Perm n, PermJoint.density A u * (if channel c u i = l then 1 else 0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (1 / n + PermJoint.center A c i l) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hN
  let f : Equiv.Perm (Fin n) → ℝ := fun σ => if σ i = l then 1 else 0
  have e : ∀ u : Perm n × Perm n, PermJoint.density A u * (if channel c u i = l then 1 else 0) =
      f (channel c u) + ((n : ℝ) - 1) * ∑ c', score (PermJoint.center A c') (channel c' u) *
        f (channel c u) := by
    intro u; simp only [PermJoint.density, f]; split_ifs <;> simp
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm, chan_sum c f]
  have hf : (n : ℝ) * ∑ σ, f σ = N := by
    have := sum_one (fun x => if x = l then (1 : ℝ) else 0) i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this, mul_one]
  rw [Fintype.sum_eq_single c]
  · have : ∑ u : Perm n × Perm n, score (PermJoint.center A c) (channel c u) * f (channel c u) =
        N * ∑ σ, (if σ i = l then score (PermJoint.center A c) σ else 0) := by
      refine (chan_sum c (fun σ => score (PermJoint.center A c) σ * f σ)).trans ?_
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [f]; split_ifs <;> simp
    rw [this]
    have hs := sum_ind_score hn (PermJoint.center A c) (cJ_row hn hA c) (cJ_col hn hA c) i l
    have hsum : ∑ σ : Perm n, (if σ i = l then score (PermJoint.center A c) σ else 0) =
        N * PermJoint.center A c i l / ((n : ℝ) - 1) := by
      rw [eq_div_iff hn1, mul_comm]; exact hs
    have hf' : ∑ σ, f σ = N / n := by rw [eq_div_iff hn0, mul_comm]; exact hf
    rw [hsum, hf']
    field_simp
    rw [← hN]
    ring
  · intro c' hc'
    rw [chan_ind c' c hc', sum_score_zero hn _ (cJ_row hn hA _), zero_mul]

lemma fits_part {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c)) :
    Fits feature (rhs A) (weight A) := by
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  refine ⟨?_, fun s => ?_⟩
  · simp only [weight]
    rw [← Finset.sum_div, dens_sum hn hA, card_pp]
    exact div_self (by positivity)
  · obtain ⟨c, i, l⟩ := s
    simp only [weight, feature, rhs]
    have : ∀ u : Perm n × Perm n, PermJoint.density A u / (Fintype.card (Perm n × Perm n) : ℝ) *
        (if channel c u i = l then 1 else 0) =
        (PermJoint.density A u * (if channel c u i = l then 1 else 0)) /
          (Fintype.card (Perm n × Perm n) : ℝ) := fun u => by ring
    simp_rw [this]
    rw [← Finset.sum_div, dens_feat hn hA c i l, card_pp]
    simp only [PermJoint.center]
    field_simp
    ring


lemma minnorm_gen {Ω : Type*} [Fintype Ω] (w p : Ω → ℝ) (h0 : ∑ u, w u * (p u - w u) = 0) :
    (∑ u, w u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, w u ^ 2) = ∑ u, p u ^ 2 ↔ p = w) := by
  have key : ∑ u, p u ^ 2 = ∑ u, w u ^ 2 + ∑ u, (p u - w u) ^ 2 := by
    have e : ∀ u, p u ^ 2 = w u ^ 2 + (2 * (w u * (p u - w u)) + (p u - w u) ^ 2) := fun u => by ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
    ring
  have hnn : 0 ≤ ∑ u, (p u - w u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  refine ⟨by linarith, fun h => ?_, fun h => by rw [h]⟩
  have hz : ∑ u, (p u - w u) ^ 2 = 0 := by linarith
  funext u
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (p u - w u))).1 hz u
    (Finset.mem_univ u)
  have := pow_eq_zero_iff two_ne_zero |>.1 this
  linarith

lemma minnorm_part {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c))
    (p : Perm n × Perm n → ℝ) (hp : Fits feature (rhs A) p) :
    (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A) := by
  apply minnorm_gen
  have hw := fits_part hn hA
  have hd1 : ∑ u, (p u - weight A u) = 0 := by
    rw [Finset.sum_sub_distrib, hp.1, hw.1, sub_self]
  have hdf : ∀ s, ∑ u, feature u s * (p u - weight A u) = 0 := by
    intro s
    have e : ∀ u, feature u s * (p u - weight A u) = p u * feature u s - weight A u * feature u s :=
      fun u => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, hp.2 s, hw.2 s, sub_self]
  have e : ∀ u : Perm n × Perm n, PermJoint.density A u = 1 + ((n : ℝ) - 1) *
      ∑ c, ∑ j, ∑ m, PermJoint.center A c j m * feature u (c, j, m) := by
    intro u
    simp only [PermJoint.density, score, feature]
    congr 2
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    simp [mul_ite]
  have hTd : ∑ u : Perm n × Perm n, (∑ c, ∑ j, ∑ m, PermJoint.center A c j m * feature u (c, j, m)) *
      (p u - weight A u) = 0 := by
    have : ∀ u : Perm n × Perm n, (∑ c, ∑ j, ∑ m, PermJoint.center A c j m * feature u (c, j, m)) *
        (p u - weight A u) = ∑ c, ∑ j, ∑ m, PermJoint.center A c j m *
          (feature u (c, j, m) * (p u - weight A u)) := by
      intro u; simp only [Finset.sum_mul, mul_assoc]
    simp_rw [this]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.mul_sum, hdf, mul_zero]
  have h0 : ∑ u, PermJoint.density A u * (p u - weight A u) = 0 := by
    rw [Finset.sum_congr rfl (fun u _ => by rw [e u]; ring :
      ∀ u ∈ (Finset.univ : Finset (Perm n × Perm n)), PermJoint.density A u * (p u - weight A u) =
        (p u - weight A u) + ((n : ℝ) - 1) * ((∑ c, ∑ j, ∑ m, PermJoint.center A c j m *
          feature u (c, j, m)) * (p u - weight A u)))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd1, hTd]
    ring
  simp only [weight]
  have e2 : ∀ u, PermJoint.density A u / (Fintype.card (Perm n × Perm n) : ℝ) *
      (p u - PermJoint.density A u / (Fintype.card (Perm n × Perm n) : ℝ)) =
      (PermJoint.density A u * (p u - weight A u)) / (Fintype.card (Perm n × Perm n) : ℝ) :=
    fun u => by simp only [weight]; ring
  simp_rw [e2]
  rw [← Finset.sum_div, h0, zero_div]


lemma ind_one {n : ℕ} (hn : 2 ≤ n) (i l : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), (if σ i = l then (1 : ℝ) else 0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have := sum_one (fun x => if x = l then (1 : ℝ) else 0) i
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one] at this
  rw [eq_div_iff hn0, mul_comm]; exact this

lemma inner2 {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin n)) (i j l b : Fin n) :
    ∑ β : Equiv.Perm (Fin n), (if β (τ i) = l ∧ β j = b then (1 : ℝ) else 0) =
      if τ i = j then (if l = b then (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / n else 0)
      else (if l = b then 0 else (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n : ℝ) * n - n)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnn : (n : ℝ) * n - n ≠ 0 := by
    have : (n : ℝ) * n - n = n * (n - 1) := by ring
    rw [this]; exact mul_ne_zero hn0 (by linarith)
  by_cases hτ : τ i = j
  · rw [if_pos hτ, hτ]
    by_cases hlb : l = b
    · subst hlb; simp only [and_self, if_true]; exact ind_one hn j l
    · rw [if_neg hlb]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [if_neg]; rintro ⟨h1, h2⟩; exact hlb (h1.symm.trans h2)
  · rw [if_neg hτ]
    have := sum_two (fun x y => if x = l ∧ y = b then (1 : ℝ) else 0) (τ i) j hτ
    have e : ∀ x y : Fin n, (if x = y then (0 : ℝ) else if x = l ∧ y = b then 1 else 0) =
        if x = l then (if y = b then (if l = b then 0 else 1) else 0) else 0 := by
      intro x y
      by_cases hx : x = l <;> by_cases hy : y = b <;> simp [hx, hy]
    have hsum : ∑ x : Fin n, ∑ y : Fin n,
        (if x = y then (0 : ℝ) else if x = l ∧ y = b then 1 else 0) = if l = b then 0 else 1 := by
      simp_rw [e]
      simp [Finset.sum_ite_eq']
    rw [hsum] at this
    split_ifs at this ⊢ with hlb
    · rw [mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hnn
    · rw [mul_one] at this
      rw [eq_div_iff hnn, mul_comm]; exact this


lemma marg_part {n : ℕ} (hn : 2 ≤ n) {A : Fin 3 → Fin n → Fin n → ℝ} (hA : ∀ c, Balanced (A c))
    (i l j b : Fin n) :
    (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      canonical (A 0) (A 1) (A 2) i l j b := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnn : (n : ℝ) * n - n ≠ 0 := by
    have : (n : ℝ) * n - n = n * (n - 1) := by ring
    rw [this]; exact mul_ne_zero hn0 hn1
  have hNpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hN
  let S : Fin 3 → Equiv.Perm (Fin n) → ℝ := fun c σ => score (PermJoint.center A c) σ
  let f : Equiv.Perm (Fin n) → ℝ := fun a => if a i = l then 1 else 0
  let h : Equiv.Perm (Fin n) → ℝ := fun β => if β j = b then 1 else 0
  have hf : ∑ a, f a = N / n := ind_one hn i l
  have hh : ∑ β, h β = N / n := ind_one hn j b
  have hfS : ∀ c, ∑ a, f a * S c a = N * PermJoint.center A c i l / ((n : ℝ) - 1) := by
    intro c
    rw [eq_div_iff hn1, mul_comm]
    rw [← sum_ind_score hn (PermJoint.center A c) (cJ_row hn hA c) (cJ_col hn hA c) i l]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    simp only [f, S]; split_ifs <;> simp
  have hhS : ∀ c, ∑ β, h β * S c β = N * PermJoint.center A c j b / ((n : ℝ) - 1) := by
    intro c
    rw [eq_div_iff hn1, mul_comm]
    rw [← sum_ind_score hn (PermJoint.center A c) (cJ_row hn hA c) (cJ_col hn hA c) j b]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    simp only [h, S]; split_ifs <;> simp
  have hS0 : ∀ c, ∑ σ, S c σ = 0 := fun c => sum_score_zero hn _ (cJ_row hn hA c)
  -- the channel-2 term
  have hX3 : ∑ a, ∑ β, S 2 (β⁻¹ * a) * (f a * h β) =
      N * PermJoint.center A 2 i j / ((n : ℝ) - 1) *
        ((if l = b then N / n else 0) - (if l = b then 0 else N / ((n : ℝ) * n - n))) := by
    rw [Finset.sum_comm]
    have e1 : ∀ β : Equiv.Perm (Fin n), ∑ a, S 2 (β⁻¹ * a) * (f a * h β) =
        ∑ τ, S 2 τ * (if β (τ i) = l ∧ β j = b then 1 else 0) := by
      intro β
      rw [← sum_mulLeft' β (fun a => S 2 (β⁻¹ * a) * (f a * h β))]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [inv_mul_cancel_left]
      show S 2 τ * ((if (β * τ) i = l then 1 else 0) * (if β j = b then 1 else 0)) = _
      rw [Equiv.Perm.mul_apply]
      by_cases h1 : β (τ i) = l <;> by_cases h2 : β j = b <;> simp [h1, h2]
    simp_rw [e1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, inner2 hn, ← hN]
    have e2 : ∀ τ : Equiv.Perm (Fin n), S 2 τ * (if τ i = j then (if l = b then N / n else 0)
        else (if l = b then 0 else N / ((n : ℝ) * n - n))) =
        (if l = b then 0 else N / ((n : ℝ) * n - n)) * S 2 τ +
        ((if l = b then N / n else 0) - (if l = b then 0 else N / ((n : ℝ) * n - n))) *
          (if τ i = j then S 2 τ else 0) := by
      intro τ; split_ifs <;> ring
    simp_rw [e2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS0, mul_zero, zero_add]
    have := sum_ind_score hn (PermJoint.center A 2) (cJ_row hn hA 2) (cJ_col hn hA 2) i j
    have hs : ∑ τ : Equiv.Perm (Fin n), (if τ i = j then S 2 τ else 0) =
        N * PermJoint.center A 2 i j / ((n : ℝ) - 1) := by
      rw [eq_div_iff hn1, mul_comm]; exact this
    rw [hs]; ring
  have hdens : ∀ u : Perm n × Perm n, PermJoint.density A u =
      1 + ((n : ℝ) - 1) * (S 0 u.1 + S 1 u.2 + S 2 (u.2⁻¹ * u.1)) := by
    intro u; simp [PermJoint.density, Fin.sum_univ_three, channel, S]
  have hL : (∑ u : Perm n × Perm n, if u.1 i = l ∧ u.2 j = b then weight A u else 0) =
      (∑ a, ∑ β, (1 + ((n : ℝ) - 1) * (S 0 a + S 1 β + S 2 (β⁻¹ * a))) * (f a * h β)) /
        (N * N) := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [weight, f, h]
    rw [hdens (a, β), card_pp]
    split_ifs <;> simp_all
  rw [hL]
  have e3 : ∀ a β, (1 + ((n : ℝ) - 1) * (S 0 a + S 1 β + S 2 (β⁻¹ * a))) * (f a * h β) =
      f a * h β + ((n : ℝ) - 1) * ((f a * S 0 a) * h β + f a * (h β * S 1 β) +
        S 2 (β⁻¹ * a) * (f a * h β)) := by intro a β; ring
  simp_rw [e3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hX3]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  rw [hf, hh, hfS 0, hhS 1]
  simp only [canonical, PermTensor.center, PermTensor.kernel, PermJoint.center]
  split_ifs with hlb
  · field_simp
    ring
  · field_simp
    ring


lemma avg {v n : ℕ} (x : Fin v) (h : (Fin v → Equiv.Perm (Fin n)) → ℝ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ g, h g =
      ∑ g, ∑ τ : Equiv.Perm (Fin n), h (Function.update g x τ) := by
  classical
  have h1 : ∀ τ : Equiv.Perm (Fin n), ∑ g, h g = ∑ g, h (Function.update g x (τ * g x)) := by
    intro τ
    let T : (Fin v → Equiv.Perm (Fin n)) ≃ (Fin v → Equiv.Perm (Fin n)) :=
      { toFun := fun g => Function.update g x (τ * g x)
        invFun := fun g => Function.update g x (τ⁻¹ * g x)
        left_inv := fun g => by
          funext y; by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update_of_ne hy]
        right_inv := fun g => by
          funext y; by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update_of_ne hy] }
    exact (Equiv.sum_comp T h).symm
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Equiv.sum_comp (Equiv.mulRight (g x)) (fun τ => h (Function.update g x τ))

lemma rel_upd_bij {v n : ℕ} (g : Fin v → Equiv.Perm (Fin n)) (e : PermNetwork.Edge v) (x : Fin v)
    (hx : x = e.1.1 ∨ x = e.1.2) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ τ, F (PermNetwork.relative (Function.update g x τ) e) = ∑ τ, F τ := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  unfold PermNetwork.relative
  rcases hx with rfl | rfl
  · simp only [Function.update_self, Function.update_of_ne hne.symm]
    exact sum_mulLeft' _ F
  · simp only [Function.update_self, Function.update_of_ne hne]
    exact sum_invMul _ F

lemma rel_upd_same {v n : ℕ} (g : Fin v → Equiv.Perm (Fin n)) (e : PermNetwork.Edge v) (x : Fin v)
    (h1 : x ≠ e.1.1) (h2 : x ≠ e.1.2) (τ : Equiv.Perm (Fin n)) :
    PermNetwork.relative (Function.update g x τ) e = PermNetwork.relative g e := by
  unfold PermNetwork.relative
  rw [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

lemma exists_sep {v : ℕ} (e e' : PermNetwork.Edge v) (h : e' ≠ e) :
    ∃ x, (x = e'.1.1 ∨ x = e'.1.2) ∧ x ≠ e.1.1 ∧ x ≠ e.1.2 := by
  by_cases h1 : e'.1.1 ≠ e.1.1 ∧ e'.1.1 ≠ e.1.2
  · exact ⟨_, Or.inl rfl, h1⟩
  by_cases h2 : e'.1.2 ≠ e.1.1 ∧ e'.1.2 ≠ e.1.2
  · exact ⟨_, Or.inr rfl, h2⟩
  exfalso; apply h
  have a1 := e.2; have a2 := e'.2
  apply Subtype.ext; apply Prod.ext
  · simp only [not_and_or, not_not] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at a2; exact absurd a2 (lt_irrefl _)
    · exact h1
    · rw [h1, h2] at a2; exact absurd (a2.trans a1) (lt_irrefl _)
    · rw [h1, h2] at a2; exact absurd a2 (lt_irrefl _)
  · simp only [not_and_or, not_not] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at a2; exact absurd a2 (lt_irrefl _)
    · exact h2
    · rw [h1, h2] at a2; exact absurd (a2.trans a1) (lt_irrefl _)
    · rw [h1, h2] at a2; exact absurd a2 (lt_irrefl _)

lemma net_sum_zero {v n : ℕ} (hn : 2 ≤ n) (g0 : PermNetwork.Edge v) (Φ : (Fin v → Equiv.Perm (Fin n)) → ℝ)
    (x : Fin v) (hx : x = g0.1.1 ∨ x = g0.1.2)
    (hΦ : ∀ g τ, Φ (Function.update g x τ) = Φ g) (F : Equiv.Perm (Fin n) → ℝ)
    (hF : ∑ σ, F σ = 0) :
    ∑ g, Φ g * F (PermNetwork.relative g g0) = 0 := by
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have := avg x (fun g => Φ g * F (PermNetwork.relative g g0))
  simp only [hΦ, ← Finset.mul_sum, rel_upd_bij _ g0 x hx F, hF, mul_zero,
    Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hN.ne'

lemma net_mean {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → Fin n → Fin n → ℝ) (hr : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0) :
    mean (PermNetwork.density S H) = 1 := by
  have hc : (0 : ℝ) < (Fintype.card (Fin v → Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold mean PermNetwork.density
  rw [div_eq_one_iff_eq hc.ne', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∀ e ∈ S, ∑ g : Fin v → Equiv.Perm (Fin n), score (H e) (PermNetwork.relative g e) = 0 := by
    intro e he
    have := net_sum_zero hn e (fun _ => 1) e.1.1 (Or.inl rfl) (fun _ _ => rfl) (score (H e))
      (sum_score_zero hn _ (hr e he))
    simpa using this
  rw [Finset.sum_eq_zero this]
  simp

lemma net_cond {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → Fin n → Fin n → ℝ) (hr : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0)
    (hcl : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) (e : PermNetwork.Edge v) (he : e ∈ S) (i l : Fin n) :
    mean (fun g : Fin v → Perm n =>
        if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
      1 / (n : ℝ) + H e i l := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hc : (0 : ℝ) < (Fintype.card (Fin v → Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast Fintype.card_pos
  set M : ℝ := (Fintype.card (Fin v → Equiv.Perm (Fin n)) : ℝ) with hM
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hNdef
  let ind : (Fin v → Equiv.Perm (Fin n)) → ℝ :=
    fun g => if (PermNetwork.relative g e) i = l then 1 else 0
  have hind_upd : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → ∀ g τ, ind (Function.update g x τ) = ind g := by
    intro x h1 h2 g τ; simp only [ind, rel_upd_same g e x h1 h2 τ]
  -- sum of ind
  have hsum_ind : ∑ g, ind g = M / n := by
    have := avg e.1.1 ind
    simp only [ind, rel_upd_bij _ e e.1.1 (Or.inl rfl) (fun σ => if σ i = l then (1 : ℝ) else 0),
      ind_one hn i l, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [eq_div_iff hn0]
    have h' : N * ∑ g, ind g = M * (N / n) := by rw [this]
    have h'' : N * ((∑ g, ind g) * n) = N * M := by
      rw [← mul_assoc, h']; field_simp
    exact mul_left_cancel₀ hN.ne' h''
  have hsame : ∑ g, ind g * score (H e) (PermNetwork.relative g e) = M * H e i l / ((n : ℝ) - 1) := by
    have := avg e.1.1 (fun g => ind g * score (H e) (PermNetwork.relative g e))
    have hs := sum_ind_score hn (H e) (hr e he) (hcl e he) i l
    simp only [ind] at this
    have e4 : ∀ g : Fin v → Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (if (PermNetwork.relative (Function.update g e.1.1 τ) e) i = l then (1 : ℝ) else 0) *
          score (H e) (PermNetwork.relative (Function.update g e.1.1 τ) e) =
        ∑ σ : Equiv.Perm (Fin n), (if σ i = l then score (H e) σ else 0) := by
      intro g
      rw [← rel_upd_bij g e e.1.1 (Or.inl rfl) (fun σ => if σ i = l then score (H e) σ else 0)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp
    simp only [e4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [eq_div_iff hn1]
    have hs' : ∑ σ : Equiv.Perm (Fin n), (if σ i = l then score (H e) σ else 0) =
        N * H e i l / ((n : ℝ) - 1) := by rw [eq_div_iff hn1, mul_comm]; exact hs
    rw [hs'] at this
    have h' : N * ((∑ g, ind g * score (H e) (PermNetwork.relative g e)) * ((n : ℝ) - 1)) =
        N * (M * H e i l) := by
      simp only [ind] at *
      rw [← mul_assoc, this]; field_simp; rw [hM]; ring
    exact mul_left_cancel₀ hN.ne' h'
  have hcross : ∀ e' ∈ S, e' ≠ e →
      ∑ g, ind g * score (H e') (PermNetwork.relative g e') = 0 := by
    intro e' he' hne
    obtain ⟨x, hx, h1, h2⟩ := exists_sep e e' hne
    exact net_sum_zero hn e' ind x hx (hind_upd x h1 h2) _ (sum_score_zero hn _ (hr e' he'))
  unfold mean
  have e5 : ∀ g : Fin v → Perm n, (if (PermNetwork.relative g e) i = l then
      PermNetwork.density S H g else 0) = ind g + ((n : ℝ) - 1) *
        ∑ e' ∈ S, ind g * score (H e') (PermNetwork.relative g e') := by
    intro g; simp only [ind, PermNetwork.density]; split_ifs <;> simp
  simp_rw [e5]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_eq_single_of_mem e he (fun e' he' hne => hcross e' he' hne), hsame, hsum_ind]
  show _ / M = _
  field_simp

end P423090

theorem OMA.solution : type_of% @OMA.S_mo_423090.main := by
  open P423090 OMA.S_mo_423090 PermEntries PermTensor PermJoint PermSupport PermModel in
  refine ⟨fun n hn A hA => ?_, fun n A hlaw => part2 _ _ hlaw, fun v n hn S H hr hc => ?_⟩
  · intro Q
    refine ⟨?_, ?_, ?_, ?_, ?_, fun ε h1 h2 u => weight_pos_part A ε h1 h2 hn u,
      fun ε => thin_part n hn ε⟩
    · exact margins hn (hA 0) (hA 1) (hA 2)
    · exact fun U hU => energy_part hn (hA 0) (hA 1) (hA 2) U hU
    · exact fits_part hn hA
    · exact fun i l j b => marg_part hn hA i l j b
    · exact fun p hp => minnorm_part hn hA p hp
  · exact ⟨net_mean hn S H hr, fun e he i l => net_cond hn S H hr hc e he i l,
      fun δ hδ h1 g => net_pos_part hn S H δ hδ h1 g⟩
