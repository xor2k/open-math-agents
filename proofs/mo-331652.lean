import OMAStatements.S_mo_331652

open Filter OMA.S_mo_331652
open scoped ENNReal Topology RealInnerProductSpace

namespace SupportConvergence

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem proj_mem (P : ProjectionSpace H) (x : H) :
    project H P x ∈ P :=
  Submodule.starProjection_apply_mem P.toSubmodule x

private theorem proj_bound (P : ProjectionSpace H) (x : H) :
    ‖project H P x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (project H P).le_of_opNorm_le (Submodule.starProjection_norm_le P.toSubmodule) x

private theorem proj_residual (P : ProjectionSpace H) (x : H) :
    x - project H P x ∈ complement H P :=
  Submodule.sub_starProjection_mem_orthogonal x

private theorem proj_diff {P Q : ProjectionSpace H} (h : Q ≤ P) (x : H) :
    project H (P ⊓ complement H Q) x = project H P x - project H Q x := by
  have hp := proj_residual P x
  have hq := proj_residual Q x
  have hpq := ClosedSubmodule.orthogonal_le h hp
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨P.sub_mem (proj_mem P x) (h (proj_mem Q x)), ?_⟩
    rw [show project H P x - project H Q x =
      (x - project H Q x) - (x - project H P x) by abel]
    exact (complement H Q).sub_mem hq hpq
  · have h₁ : x - project H P x ∈ complement H (P ⊓ complement H Q) :=
      ClosedSubmodule.orthogonal_le inf_le_left hp
    have h₂ : project H Q x ∈ complement H (P ⊓ complement H Q) := by
      apply ClosedSubmodule.orthogonal_le inf_le_right
      simpa only [complement, ClosedSubmodule.orthogonal_orthogonal_eq] using proj_mem Q x
    convert (complement H (P ⊓ complement H Q)).add_mem h₁ h₂ using 1 <;> abel

private theorem proj_comp {P Q : ProjectionSpace H} (h : P ≤ Q) (x : H) :
    project H P (project H Q x) = project H P x := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (proj_mem P x)
  have h₁ := proj_residual P x
  have h₂ := ClosedSubmodule.orthogonal_le h (proj_residual Q x)
  convert (complement H P).sub_mem h₁ h₂ using 1 <;> abel

private theorem proj_mono_bound {P Q : ProjectionSpace H} (h : P ≤ Q) (x : H) :
    ‖project H P x‖ ≤ ‖project H Q x‖ := by
  rw [← proj_comp h x]
  exact proj_bound P _

private theorem small_trace (T : ProjectionTrace H) (x : H) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ P, T.belongs P → T.trace P ≤ δ → ‖project H P x‖ < η := by
  classical
  by_contra! h
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hr : r < 1 := ENNReal.one_half_lt_one
  have hr₀ : 0 < r := by norm_num [r]
  choose R hm ht hx using fun n : ℕ => h (r ^ n) (pos_iff_ne_zero.mpr (pow_ne_zero n hr₀.ne'))
  let S : ℕ → ProjectionSpace H := fun k => ⨆ j : ℕ, R (k + j)
  have hS (k : ℕ) : T.belongs (S k) := T.iSup_mem _ (fun j => hm (k + j))
  have hs : Antitone S := by
    intro k l hkl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    exact iSup_le fun j => by
      simpa only [Nat.add_assoc] using (le_iSup (fun i : ℕ => R (k + i)) (d + j))
  let C := ∑' j : ℕ, r ^ j
  have hC : C ≠ ∞ := (tsum_geometric_lt_top.2 hr).ne
  have htS (k : ℕ) : T.trace (S k) ≤ r ^ k * C := by
    refine (T.trace_iSup_le _ (fun j => hm (k + j))).trans ?_
    calc
      (∑' j : ℕ, T.trace (R (k + j))) ≤ ∑' j : ℕ, r ^ (k + j) :=
        ENNReal.tsum_le_tsum (fun j => ht (k + j))
      _ = r ^ k * C := by simp only [pow_add, ENNReal.tsum_mul_left, C]
  have hlim : Tendsto (fun k : ℕ => r ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hC)
  have hz : (⨅ k, S k) = ⊥ := by
    have hb := T.iInf_mem S hS
    apply T.faithful _ hb
    refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
    exact (T.monotone _ _ hb (hS k) (iInf_le S k)).trans (htS k)
  let U : ℕ → ProjectionSpace H := fun k => complement H (S k)
  have hU : Monotone U := fun _ _ hkl => ClosedSubmodule.orthogonal_le (hs hkl)
  have hu : (⨆ k, U k).toSubmodule = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    change (complement H (⨆ k, U k)).toSubmodule = ⊥
    suffices he : complement H (⨆ k, U k) = ⊥ by rw [he]; rfl
    apply bot_unique
    rw [← hz]
    apply le_iInf
    intro k
    have hk := ClosedSubmodule.orthogonal_le (le_iSup U k)
    simpa only [U, complement, ClosedSubmodule.orthogonal_orthogonal_eq] using hk
  have htop : (⨆ k, (U k).toSubmodule).topologicalClosure = ⊤ :=
    (ClosedSubmodule.toSubmodule_iSup U).symm.trans hu
  have hconv : Tendsto (fun k => project H (U k) x) atTop (𝓝 x) := by
    have hh := Submodule.starProjection_tendsto_closure_iSup
      (fun k => (U k).toSubmodule) (fun _ _ hkl => hU hkl) x
    have he : (⨆ k, (U k).toSubmodule).topologicalClosure.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
    simpa only [he, project] using hh
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hconv η hη).exists
  have hsub : R k ≤ S k := by simpa using (le_iSup (fun j : ℕ => R (k + j)) 0)
  have he : project H (U k) x = x - project H (S k) x :=
    Submodule.starProjection_orthogonal_val x
  rw [dist_eq_norm, he, sub_right_comm, sub_self, zero_sub, norm_neg] at hk
  exact (not_lt_of_ge (hx k)) ((proj_mono_bound hsub x).trans_lt hk)

omit [CompleteSpace H] in
private theorem mem_kernel (A : PositiveOperator H) (x : H) :
    x ∈ complement H (support H A) ↔ ∃ hx : x ∈ A.domain, A.action ⟨x, hx⟩ = 0 := by
  change x ∈ A.action.range.topologicalClosureᗮ ↔ _
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  constructor
  · intro hx
    apply A.selfAdjoint x 0
    intro u
    rw [inner_zero_right]
    exact hx _ ⟨u, rfl⟩
  · rintro ⟨hx, hzero⟩ _ ⟨u, rfl⟩
    rw [A.symmetric u ⟨x, hx⟩, hzero, inner_zero_right]

omit [CompleteSpace H] in
private theorem action_eq_zero (A : PositiveOperator H) (v : A.domain)
    (hv : ⟪A.action v, (v : H)⟫ = 0) : A.action v = 0 := by
  apply A.dense_domain.eq_zero_of_inner_left ℝ
  intro w hw
  let u : A.domain := ⟨w, hw⟩
  have hs : ⟪A.action u, (v : H)⟫ = ⟪A.action v, w⟫ := by
    rw [A.symmetric u v, real_inner_comm]
  have hd : discrim ⟪A.action u, w⟫ (2 * ⟪A.action v, w⟫) 0 ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hp := A.positive (t • u + v)
    change 0 ≤ ⟪A.action (t • u + v), (t • w + (v : H))⟫ at hp
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hs, hv] at hp
    linarith
  unfold discrim at hd
  nlinarith

private theorem support_le (T : ProjectionTrace H) (A B : PositiveOperator H)
    (hA : Measurable H T A) (hB : Measurable H T B)
    (hle : OperatorLE H B A) :
    support H B ≤ support H A := by
  have hk : complement H (support H A) ≤ complement H (support H B) := by
    let K := complement H (support H A)
    let L := complement H (support H B)
    have hK : T.belongs K := T.complement_mem _ hA.1
    intro x hx
    change x ∈ (L : Set H)
    rw [← L.isClosed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun η hη => ?_
    obtain ⟨δ, hδ, ht⟩ := small_trace T x hη
    obtain ⟨F, hF, htrF, hb⟩ := hB.2 δ hδ
    let Q := K ⊓ F
    have hQ : T.belongs Q := T.inf_mem _ _ hK hF
    have hclose := ht (K ⊓ complement H Q)
      (T.inf_mem _ _ hK (T.complement_mem _ hQ))
      ((T.trace_inf_loss _ _ hK hF).trans htrF)
    rw [proj_diff (show Q ≤ K from inf_le_left)] at hclose
    have hxK : project H K x = x := Submodule.starProjection_eq_self_iff.mpr hx
    rw [hxK] at hclose
    let y := project H Q x
    have hy : y ∈ Q := proj_mem Q _
    obtain ⟨hyA, hz⟩ := (mem_kernel A y).mp hy.1
    have hyB : y ∈ B.domain := hb hy.2
    have hzB : ⟪B.action ⟨y, hyB⟩, y⟫ = 0 := by
      have hh := hle y hyA hyB
      rw [hz, inner_zero_left] at hh
      exact le_antisymm hh (B.positive ⟨y, hyB⟩)
    exact ⟨y, (mem_kernel B y).mpr ⟨hyB, action_eq_zero B _ hzB⟩, by
      rw [dist_eq_norm]
      exact hclose⟩
  simpa only [complement, ClosedSubmodule.orthogonal_orthogonal_eq] using
    ClosedSubmodule.orthogonal_le hk

private theorem proj_action_bound (A : PositiveOperator H) (Q : ProjectionSpace H)
    (hQ : Q.toSubmodule ≤ A.domain) (u : A.domain) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ∀ v : H, ∀ hv : v ∈ Q, ‖A.action ⟨v, hQ hv⟩‖ ≤ ε * ‖v‖) :
    ‖project H Q (A.action u)‖ ≤ ε * ‖(u : H)‖ := by
  let w := project H Q (A.action u)
  have hw : w ∈ Q := proj_mem Q _
  have hi := Submodule.starProjection_inner_eq_zero (K := Q.toSubmodule) (A.action u) w hw
  change ⟪A.action u - w, w⟫ = 0 at hi
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at hi
  rw [A.symmetric u ⟨w, hQ hw⟩] at hi
  have hb : ‖w‖ ^ 2 ≤ (ε * ‖(u : H)‖) * ‖w‖ := calc
    ‖w‖ ^ 2 = ⟪(u : H), A.action ⟨w, hQ hw⟩⟫ := hi.symm
    _ ≤ |⟪(u : H), A.action ⟨w, hQ hw⟩⟫| := le_abs_self _
    _ ≤ ‖(u : H)‖ * ‖A.action ⟨w, hQ hw⟩‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(u : H)‖ * (ε * ‖w‖) := mul_le_mul_of_nonneg_left (hsmall w hw) (norm_nonneg _)
    _ = (ε * ‖(u : H)‖) * ‖w‖ := by ring
  change ‖w‖ ≤ ε * ‖(u : H)‖
  by_cases hw₀ : ‖w‖ = 0
  · rw [hw₀]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hb)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw₀))

end

end SupportConvergence

open SupportConvergence in
theorem OMA.solution : type_of% @OMA.S_mo_331652.main := by
  intro H _ _ _ T A B hA hB hle hconv
  let P := support H A
  let D : ℕ → ProjectionSpace H := fun n => P ⊓ complement H (support H (B n))
  have hd (n : ℕ) : T.belongs (D n) := T.inf_mem _ _ hA.1 (T.complement_mem _ (hB n).1)
  have hDP (n : ℕ) : D n ≤ P := inf_le_left
  have hsub (n : ℕ) : support H (B n) ≤ P := support_le T A (B n) hA (hB n) (hle n)
  have hrange (u : A.domain) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ‖project H (D n) (A.action u)‖ < η := by
    obtain ⟨δ, hδ, ht⟩ := small_trace T (A.action u) (half_pos hη)
    let ε := (η / 2) / (‖(u : H)‖ + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hconv ε hε δ hδ] with n hn
    obtain ⟨E, ha, hb, hE, htr, hdiff⟩ := hn
    let Q := D n ⊓ E
    let R := D n ⊓ complement H Q
    have hQ : T.belongs Q := T.inf_mem _ _ (hd n) hE
    have hR : T.belongs R := T.inf_mem _ _ (hd n) (T.complement_mem _ hQ)
    have hsmallR := ht R hR ((T.trace_inf_loss _ _ (hd n) hE).trans htr)
    have haQ : Q.toSubmodule ≤ A.domain := fun v hv => ha hv.2
    have hsmallQ : ‖project H Q (A.action u)‖ ≤ η / 2 := by
      refine (proj_action_bound A Q haQ u hε.le ?_).trans ?_
      · intro v hv
        obtain ⟨hvB, hz⟩ := (mem_kernel (B n) v).mp hv.1.2
        have h := hdiff v hv.2
        rw [show (B n).action ⟨v, hb hv.2⟩ = 0 from hz, sub_zero] at h
        exact h
      · dsimp [ε]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < ‖(u : H)‖ + 1)).2
        nlinarith
    have he := proj_diff (show Q ≤ D n from inf_le_left) (A.action u)
    change project H R (A.action u) =
      project H (D n) (A.action u) - project H Q (A.action u) at he
    calc
      ‖project H (D n) (A.action u)‖ =
          ‖project H R (A.action u) + project H Q (A.action u)‖ := by rw [he, sub_add_cancel]
      _ ≤ ‖project H R (A.action u)‖ + ‖project H Q (A.action u)‖ := norm_add_le _ _
      _ < η := by linarith
  have hvzero (v : H) : Tendsto (fun n => project H (D n) v) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have hv : project H P v ∈ closure (A.action.range : Set H) := proj_mem P v
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hv (η / 2) (half_pos hη)
    rw [dist_eq_norm] at hy
    filter_upwards [hrange u (η / 2) (half_pos hη)] with n hn
    rw [dist_zero_right, ← proj_comp (hDP n) v]
    calc
      ‖project H (D n) (project H P v)‖ =
          ‖project H (D n) (project H P v - A.action u) +
            project H (D n) (A.action u)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖project H (D n) (project H P v - A.action u)‖ +
          ‖project H (D n) (A.action u)‖ := norm_add_le _ _
      _ < η := by linarith [proj_bound (D n) (project H P v - A.action u)]
  have he (n : ℕ) (v : H) : project H (D n) v =
      project H P v - project H (support H (B n)) v := proj_diff (hsub n) v
  have hstrong (v : H) : Tendsto (fun n => project H (support H (B n)) v) atTop
      (𝓝 (project H P v)) := by
    have hh := (tendsto_const_nhds (x := project H P v)).sub (hvzero v)
    simpa only [he, sub_sub_cancel, sub_zero] using hh
  refine ⟨hstrong, ?_, ?_⟩
  · intro v w
    exact (continuous_inner.tendsto (project H P v, w)).comp
      ((hstrong v).prodMk_nhds tendsto_const_nhds)
  · intro v hv
    have hh (n j : ℕ) : ‖project H (support H (B n)) (v j) - project H P (v j)‖ =
        ‖project H (D n) (v j)‖ := by rw [he, norm_sub_rev]
    change Tendsto (fun n => ∑' j, ‖project H (support H (B n)) (v j) -
      project H P (v j)‖ ^ 2) atTop (𝓝 0)
    simp only [hh]
    have ht := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) hv
      (f := fun n j => ‖project H (D n) (v j)‖ ^ 2)
      (fun j => by simpa using ((hvzero (v j)).norm.pow 2))
      (Eventually.of_forall fun n j => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (proj_bound (D n) (v j)) 2)
    simpa only [tsum_zero] using ht
