import OMAStatements.S_mo_436689
import Mathlib

namespace OMA.P436689

open Set

section comb
variable {I : Type} [LinearOrder I] [WellFoundedLT I] (a : I → ℕ → I)
  (ha : ∀ β ξ, ξ < β → ∃ n, a β n = ξ)

include ha in
theorem ex (β ξ : I) (h : ξ < β) : ∃ n, ξ ≤ a β n ∧ a β n < β := by
  obtain ⟨n, hn⟩ := ha β ξ h
  exact ⟨n, hn ▸ le_rfl, hn ▸ h⟩

open Classical in
/-- index of the first listed element of the initial segment below `β` that is at least `ξ` -/
noncomputable def nn (β ξ : I) (h : ξ < β) : ℕ := Nat.find (ex a ha β ξ h)

theorem nn_spec (β ξ : I) (h : ξ < β) :
    ξ ≤ a β (nn a ha β ξ h) ∧ a β (nn a ha β ξ h) < β := by
  classical
  exact Nat.find_spec (ex a ha β ξ h)

theorem nn_le (β ξ : I) (h : ξ < β) (m : ℕ) (h1 : ξ ≤ a β m) (h2 : a β m < β) :
    nn a ha β ξ h ≤ m := by
  classical
  exact Nat.find_min' (ex a ha β ξ h) ⟨h1, h2⟩

/-- a coherent finite-to-one family (a variant of the rho_1 function of Todorcevic) -/
noncomputable def e (β : I) : I → ℕ :=
  WellFoundedLT.fix (motive := fun _ => I → ℕ) (fun β ih ξ =>
    if h : ξ < β then
      max (nn a ha β ξ h) (ih (a β (nn a ha β ξ h)) (nn_spec a ha β ξ h).2 ξ)
    else 0) β

theorem e_lt (β ξ : I) (h : ξ < β) :
    e a ha β ξ = max (nn a ha β ξ h) (e a ha (a β (nn a ha β ξ h)) ξ) := by
  unfold e
  rw [WellFoundedLT.fix_eq]
  simp only [h, dif_pos]

theorem fin1 (m : ℕ) : ∀ β : I, {ξ | ξ ≤ β ∧ e a ha β ξ ≤ m}.Finite := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    have hfin : ({β} ∪ ⋃ n ∈ {n : ℕ | n ≤ m ∧ a β n < β},
        {ξ | ξ ≤ a β n ∧ e a ha (a β n) ξ ≤ m}).Finite := by
      refine (finite_singleton β).union (Set.Finite.biUnion ?_ ?_)
      · exact (finite_Iic m).subset (fun n hn => hn.1)
      · intro n hn
        exact ih _ hn.2
    refine hfin.subset ?_
    rintro ξ ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · left; exact h
    · right
      rw [e_lt a ha β ξ h] at h2
      have hs := nn_spec a ha β ξ h
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨nn a ha β ξ h, ⟨(le_max_left _ _).trans h2, hs.2⟩, hs.1,
        (le_max_right _ _).trans h2⟩

theorem coh : ∀ β α : I, α ≤ β →
    ∃ C : ℕ, ∀ ξ, ξ ≤ α → e a ha α ξ ≤ e a ha β ξ + C ∧ e a ha β ξ ≤ e a ha α ξ + C := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro α hαβ
    rcases eq_or_lt_of_le hαβ with h | h
    · subst h
      exact ⟨0, fun ξ _ => ⟨le_rfl, le_rfl⟩⟩
    · have key : ∀ n, a β n < β → ∃ C : ℕ, ∀ ξ, ξ ≤ α → ξ ≤ a β n →
          e a ha α ξ ≤ e a ha (a β n) ξ + C ∧ e a ha (a β n) ξ ≤ e a ha α ξ + C := by
        intro n hn
        rcases le_total α (a β n) with hle | hle
        · obtain ⟨C, hC⟩ := ih (a β n) hn α hle
          exact ⟨C, fun ξ h1 _ => hC ξ h1⟩
        · obtain ⟨C, hC⟩ := ih α h (a β n) hle
          exact ⟨C, fun ξ _ h2 => ⟨(hC ξ h2).2, (hC ξ h2).1⟩⟩
      choose! C hC using key
      set m := nn a ha β α h with hm
      have hms := nn_spec a ha β α h
      refine ⟨m + ∑ n ∈ Finset.range (m + 1), C n, ?_⟩
      intro ξ hξ
      have hξβ : ξ < β := lt_of_le_of_lt hξ h
      have hs := nn_spec a ha β ξ hξβ
      have hnm : nn a ha β ξ hξβ ≤ m := nn_le a ha β ξ hξβ m (hξ.trans hms.1) hms.2
      have hCn : C (nn a ha β ξ hξβ) ≤ ∑ n ∈ Finset.range (m + 1), C n :=
        Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hnm))
      have h3 := hC _ hs.2 ξ hξ hs.1
      rw [e_lt a ha β ξ hξβ]
      omega

variable (hc : ∀ β : I, (Iic β).Countable) (hu : ¬ (univ : Set I).Countable)

include hc hu in
theorem no_u (u : I → ℝ) (c : I → ℝ) (hc0 : ∀ β, 0 < c β)
    (h : ∀ β ξ, ξ ≤ β → c β * ((e a ha β ξ : ℝ) + 1) ≤ u ξ) : False := by
  have hA : ∃ N : ℕ, ¬ {β : I | 1 / c β ≤ N}.Countable := by
    by_contra hcon
    push Not at hcon
    apply hu
    refine (countable_iUnion hcon).mono ?_
    intro β _
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / c β)
    exact mem_iUnion.2 ⟨N, hN⟩
  have hB : ∃ n : ℕ, ¬ {ξ : I | u ξ ≤ n}.Countable := by
    by_contra hcon
    push Not at hcon
    apply hu
    refine (countable_iUnion hcon).mono ?_
    intro ξ _
    obtain ⟨N, hN⟩ := exists_nat_ge (u ξ)
    exact mem_iUnion.2 ⟨N, hN⟩
  obtain ⟨N, hN⟩ := hA
  obtain ⟨n, hn⟩ := hB
  have hinf : {ξ : I | u ξ ≤ n}.Infinite := fun hf => hn hf.countable
  let g := hinf.natEmbedding
  let B0 : Set I := range (fun k => (g k : I))
  have hB0inf : B0.Infinite :=
    infinite_range_of_injective (fun x y hxy => g.injective (Subtype.ext hxy))
  have hB0c : B0.Countable := countable_range _
  have hD : (⋃ b ∈ B0, Iic b).Countable := hB0c.biUnion (fun b _ => hc b)
  have hex : ∃ β, β ∈ {β : I | 1 / c β ≤ N} ∧ β ∉ ⋃ b ∈ B0, Iic b := by
    by_contra hcon
    push Not at hcon
    exact hN (hD.mono hcon)
  obtain ⟨β, hβ1, hβ2⟩ := hex
  simp only [mem_iUnion, mem_Iic, not_exists, not_le] at hβ2
  apply hB0inf
  refine (fin1 a ha (n * N) β).subset ?_
  rintro ξ hξ
  have hlt : ξ < β := hβ2 ξ hξ
  have hun : u ξ ≤ n := by
    obtain ⟨k, rfl⟩ := hξ
    exact (g k).2
  refine ⟨hlt.le, ?_⟩
  have h1 := h β ξ hlt.le
  have hcβ := hc0 β
  have h2 : (1 : ℝ) / c β ≤ N := hβ1
  have h3 : (e a ha β ξ : ℝ) + 1 ≤ u ξ * (1 / c β) := by
    rw [mul_one_div, le_div_iff₀ hcβ]; linarith
  have hu0 : 0 ≤ u ξ := le_trans (by positivity) h1
  have h4 : u ξ * (1 / c β) ≤ n * N :=
    mul_le_mul hun h2 (by positivity) (by positivity)
  have h5 : (e a ha β ξ : ℝ) ≤ ((n * N : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h5

end comb

section banach
variable {I : Type} [LinearOrder I] [WellFoundedLT I] (a : I → ℕ → I)
  (ha : ∀ β ξ, ξ < β → ∃ n, a β n = ξ)

/-- the weight -/
noncomputable def w (β ξ : I) : ℝ := (e a ha β ξ : ℝ) + 1

theorem w_pos (β ξ : I) : 0 < w a ha β ξ := by unfold w; positivity

theorem w_coh (α β : I) (h : α ≤ β) : ∃ C : ℕ, ∀ ξ, ξ ≤ α →
    w a ha β ξ / w a ha α ξ ≤ (C : ℝ) + 1 ∧ w a ha α ξ / w a ha β ξ ≤ (C : ℝ) + 1 := by
  obtain ⟨C, hC⟩ := coh a ha β α h
  refine ⟨C, fun ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := hC ξ hξ
  have h1' : (e a ha α ξ : ℝ) ≤ e a ha β ξ + C := by exact_mod_cast h1
  have h2' : (e a ha β ξ : ℝ) ≤ e a ha α ξ + C := by exact_mod_cast h2
  have e1 : (0 : ℝ) ≤ e a ha α ξ := by positivity
  have e2 : (0 : ℝ) ≤ e a ha β ξ := by positivity
  have c0 : (0 : ℝ) ≤ C := by positivity
  rw [div_le_iff₀ (w_pos a ha α ξ), div_le_iff₀ (w_pos a ha β ξ)]
  unfold w
  constructor <;> nlinarith

/-- the Banach space attached to `β`: bounded families on the closed initial segment -/
abbrev E (β : I) : Type := lp (fun _ : Iic β => ℝ) ⊤

/-- the realisation of `E β` inside the functions on `I`, dividing by the weight -/
noncomputable def j (β : I) : E β →ₗ[ℝ] (I → ℝ) where
  toFun x ξ := if h : ξ ≤ β then x ⟨ξ, h⟩ / w a ha β ξ else 0
  map_add' x y := by
    funext ξ
    by_cases h : ξ ≤ β <;> simp [h, add_div]
  map_smul' r x := by
    funext ξ
    by_cases h : ξ ≤ β <;> simp [h, mul_div_assoc]

theorem j_apply (β : I) (x : E β) (ξ : I) :
    j a ha β x ξ = if h : ξ ≤ β then x ⟨ξ, h⟩ / w a ha β ξ else 0 := rfl

theorem j_inj (β : I) : Function.Injective (j a ha β) := by
  intro x y hxy
  apply lp.ext
  funext i
  have h := congrFun hxy i.1
  have hi : i.1 ≤ β := i.2
  rw [j_apply, j_apply, dif_pos hi, dif_pos hi] at h
  have hw := (w_pos a ha β i.1).ne'
  field_simp at h
  exact h

/-- the raw inclusion -/
noncomputable def g (α β : I) (x : E α) (i : Iic β) : ℝ :=
  if h : i.1 ≤ α then x ⟨i.1, h⟩ * (w a ha β i.1 / w a ha α i.1) else 0

theorem g_bound (α β : I) (hαβ : α ≤ β) : ∃ C : ℕ, ∀ (x : E α) (i : Iic β),
    ‖g a ha α β x i‖ ≤ ((C : ℝ) + 1) * ‖x‖ := by
  obtain ⟨C, hC⟩ := w_coh a ha α β hαβ
  refine ⟨C, fun x i => ?_⟩
  unfold g
  by_cases h : i.1 ≤ α
  · rw [dif_pos h, norm_mul, mul_comm]
    have h1 : ‖x ⟨i.1, h⟩‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x ⟨i.1, h⟩
    have h2 : ‖w a ha β i.1 / w a ha α i.1‖ ≤ (C : ℝ) + 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (w_pos a ha β i.1).le (w_pos a ha α i.1).le)]
      exact (hC i.1 h).1
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  · rw [dif_neg h, norm_zero]
    positivity

theorem g_mem (α β : I) (hαβ : α ≤ β) (x : E α) : Memℓp (g a ha α β x) ⊤ := by
  obtain ⟨C, hC⟩ := g_bound a ha α β hαβ
  rw [memℓp_infty_iff]
  refine ⟨((C : ℝ) + 1) * ‖x‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hC x i

/-- the inclusion of `E α` into `E β` -/
noncomputable def f (α β : I) (hαβ : α ≤ β) : E α →ₗ[ℝ] E β where
  toFun x := ⟨g a ha α β x, g_mem a ha α β hαβ x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    show g a ha α β (x + y) i = g a ha α β x i + g a ha α β y i
    by_cases h : i.1 ≤ α <;> simp [g, h, add_mul]
  map_smul' r x := by
    apply lp.ext
    funext i
    show g a ha α β (r • x) i = r * g a ha α β x i
    by_cases h : i.1 ≤ α <;> simp [g, h, mul_assoc]

theorem f_apply (α β : I) (hαβ : α ≤ β) (x : E α) (i : Iic β) :
    f a ha α β hαβ x i = g a ha α β x i := rfl

theorem j_f (α β : I) (hαβ : α ≤ β) (x : E α) :
    j a ha β (f a ha α β hαβ x) = j a ha α x := by
  funext ξ
  rw [j_apply, j_apply]
  by_cases h : ξ ≤ α
  · rw [dif_pos (h.trans hαβ), dif_pos h, f_apply, g, dif_pos h]
    have h1 := (w_pos a ha β ξ).ne'
    have h2 := (w_pos a ha α ξ).ne'
    field_simp
  · rw [dif_neg h]
    by_cases h' : ξ ≤ β
    · rw [dif_pos h', f_apply, g, dif_neg h, zero_div]
    · rw [dif_neg h']

theorem f_emb (α β : I) (hαβ : α ≤ β) : Topology.IsEmbedding (f a ha α β hαβ) := by
  obtain ⟨C, hC⟩ := g_bound a ha α β hαβ
  obtain ⟨C', hC'⟩ := w_coh a ha α β hαβ
  have hlip : LipschitzWith (Real.toNNReal ((C : ℝ) + 1)) (f a ha α β hαβ) := by
    refine AddMonoidHomClass.lipschitz_of_bound (f a ha α β hαβ) ((C : ℝ) + 1) (fun x => ?_)
    exact lp.norm_le_of_forall_le (by positivity) (fun i => hC x i)
  have hanti : AntilipschitzWith ((C' : NNReal) + 1) (f a ha α β hαβ) := by
    refine AddMonoidHomClass.antilipschitz_of_bound (f a ha α β hαβ) (fun x => ?_)
    refine lp.norm_le_of_forall_le (by positivity) (fun i => ?_)
    have hi : i.1 ≤ α := i.2
    have h1 : ‖f a ha α β hαβ x ⟨i.1, hi.trans hαβ⟩‖ ≤ ‖f a ha α β hαβ x‖ :=
      lp.norm_apply_le_norm (by simp) _ _
    rw [f_apply, g, dif_pos hi, norm_mul] at h1
    have hwβ := w_pos a ha β i.1
    have hwα := w_pos a ha α i.1
    rw [Real.norm_of_nonneg (div_nonneg hwβ.le hwα.le)] at h1
    have h2 := (hC' i.1 hi).2
    have h3 : ‖x i‖ = ‖x i‖ * (w a ha β i.1 / w a ha α i.1) * (w a ha α i.1 / w a ha β i.1) := by
      field_simp
    rw [h3]
    push_cast
    calc ‖x i‖ * (w a ha β i.1 / w a ha α i.1) * (w a ha α i.1 / w a ha β i.1)
        ≤ ‖f a ha α β hαβ x‖ * ((C' : ℝ) + 1) :=
          mul_le_mul h1 h2 (div_nonneg hwα.le hwβ.le) (norm_nonneg _)
      _ = ((C' : ℝ) + 1) * ‖f a ha α β hαβ x‖ := mul_comm _ _
  exact (hanti.isUniformEmbedding hlip.uniformContinuous).isEmbedding

end banach

section final
variable {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I] (a : I → ℕ → I)
  (ha : ∀ β ξ, ξ < β → ∃ n, a β n = ξ)

/-- the ambient vector space: the union of the realised subspaces -/
noncomputable abbrev VS : Submodule ℝ (I → ℝ) := ⨆ β, LinearMap.range (j a ha β)

/-- the realisation of `E β` inside the union -/
noncomputable def ι (β : I) : E β →ₗ[ℝ] VS a ha :=
  (j a ha β).codRestrict (VS a ha)
    (fun x => (le_iSup (fun β => LinearMap.range (j a ha β)) β) ⟨x, rfl⟩)

theorem ι_val (β : I) (x : E β) : (ι a ha β x : I → ℝ) = j a ha β x := rfl

theorem range_mono : Monotone (fun β => LinearMap.range (j a ha β)) := by
  intro α β h
  rintro _ ⟨x, rfl⟩
  exact ⟨f a ha α β h x, j_f a ha α β h x⟩

theorem cover (v : VS a ha) : ∃ β, v ∈ LinearMap.range (ι a ha β) := by
  obtain ⟨β, x, hx⟩ :=
    (Submodule.mem_iSup_of_directed _ (range_mono a ha).directed_le).1 v.2
  exact ⟨β, x, Subtype.ext hx⟩

open Classical in
/-- the element of `E β` realising the indicator of the point `ξ` -/
noncomputable def δ (β ξ : I) (h : ξ ≤ β) : E β := lp.single ⊤ ⟨ξ, h⟩ (w a ha β ξ)

theorem norm_δ (β ξ : I) (h : ξ ≤ β) : ‖δ a ha β ξ h‖ = w a ha β ξ := by
  unfold δ
  rw [lp.norm_single (by simp), Real.norm_of_nonneg (w_pos a ha β ξ).le]

theorem j_δ (β ξ : I) (h : ξ ≤ β) :
    j a ha β (δ a ha β ξ h) = fun ζ => if ζ = ξ then 1 else 0 := by
  funext ζ
  rw [j_apply]
  by_cases hζ : ζ ≤ β
  · rw [dif_pos hζ]
    unfold δ
    rw [lp.single_apply]
    by_cases hz : ζ = ξ
    · subst hz
      simp [(w_pos a ha β ζ).ne']
    · rw [Pi.single_eq_of_ne (fun hh => hz (congrArg Subtype.val hh))]
      simp [hz]
  · rw [dif_neg hζ]
    have hz : ζ ≠ ξ := by
      rintro rfl
      exact hζ h
    simp [hz]

include a ha in
theorem refute (hc : ∀ β : I, (Iic β).Countable) (hu : ¬ (univ : Set I).Countable) :
    ¬ (type_of% @OMA.S_mo_436689.main) := by
  intro hmain
  obtain ⟨p, hp1, hp2⟩ := hmain I (VS a ha) (fun β => E β) (ι a ha)
    (fun β x y h => j_inj a ha β (congrArg Subtype.val h)) (cover a ha)
    (fun α β h => ⟨f a ha α β h, fun x => Subtype.ext (j_f a ha α β h x), f_emb a ha α β h⟩)
  choose c hc0 C hC0 hpc using hp1
  refine no_u a ha hc hu (fun ξ => p ξ (δ a ha ξ ξ le_rfl)) c hc0 ?_
  intro β ξ hξ
  have h1 := (hpc β (δ a ha β ξ hξ)).1
  rw [norm_δ] at h1
  have h2 : p ξ (δ a ha ξ ξ le_rfl) = p β (δ a ha β ξ hξ) := by
    refine hp2 ξ β hξ _ _ (Subtype.ext ?_)
    rw [ι_val, ι_val, j_δ, j_δ]
  show c β * ((e a ha β ξ : ℝ) + 1) ≤ p ξ (δ a ha ξ ξ le_rfl)
  rw [h2]
  exact h1

end final

/-- the first uncountable ordinal as a type -/
abbrev I0 : Type := (Cardinal.aleph 1).ord.ToType

theorem I0_Iio (β : I0) : (Iio β).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  exact Cardinal.mk_Iio_toType_ord_lt β

theorem I0_unc : ¬ (univ : Set I0).Countable := by
  intro h
  rw [Set.countable_univ_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_ord_toType] at h
  exact absurd h (not_le.2 Cardinal.aleph0_lt_aleph_one)

end OMA.P436689

open Set OMA.P436689 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436689.main) := by
  haveI : Nonempty I0 := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact I0_unc (Set.countable_univ_iff.2 inferInstance)
  have hex : ∀ β : I0, ∃ fn : ℕ → I0, Iio β ⊆ range fn :=
    fun β => countable_iff_exists_subset_range.1 (I0_Iio β)
  choose a ha using hex
  refine refute a (fun β ξ h => ha β h) (fun β => ?_) I0_unc
  rw [← Iio_insert]
  exact (I0_Iio β).insert β
