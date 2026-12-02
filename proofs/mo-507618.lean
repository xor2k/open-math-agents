import OMAStatements.S_mo_507618
import Mathlib

namespace H507618
open OMA.S_mo_507618

theorem noprod (𝕜 : Type) [RCLike 𝕜] : ¬ (∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
            (p q : L →L[𝕜] 𝕜),
          IsContraction p ∧ IsContraction q ∧
          ∀ (f g : 𝕜 →L[𝕜] 𝕜), IsContraction f → IsContraction g →
            ∃ u : 𝕜 →L[𝕜] L, IsContraction u ∧ ∀ x, p (u x) = f x ∧ q (u x) = g x) := by
  rintro ⟨L, _, _, p, q, hp, hq, h⟩
  have c1 : IsContraction (ContinuousLinearMap.id 𝕜 𝕜) := fun x => le_rfl
  have c2 : IsContraction (-ContinuousLinearMap.id 𝕜 𝕜) := fun x => by simp
  obtain ⟨u1, hu1, e1⟩ := h _ _ c1 c1
  obtain ⟨u2, hu2, e2⟩ := h _ _ c1 c2
  set y1 := u1 1
  set y2 := u2 1
  have n1 : ‖y1‖ ≤ 1 := by simpa using hu1 1
  have n2 : ‖y2‖ ≤ 1 := by simpa using hu2 1
  have p1 : p y1 = 1 := by simpa using (e1 1).1
  have p2 : p y2 = 1 := by simpa using (e2 1).1
  have q1 : q y1 = 1 := by simpa using (e1 1).2
  have q2 : q y2 = -1 := by simpa using (e2 1).2
  have hs : ‖y1 + y2‖ ≥ 2 := by
    have := hp (y1 + y2)
    rw [map_add, p1, p2] at this
    have h2 : ‖(1:𝕜) + 1‖ = 2 := by
      rw [show (1:𝕜) + 1 = ((2:ℝ):𝕜) by push_cast; ring, RCLike.norm_ofReal]; norm_num
    linarith
  have par := parallelogram_law_with_norm 𝕜 y1 y2
  have hd : ‖y1 - y2‖ = 0 := by
    have h0 : ‖y1 - y2‖ * ‖y1 - y2‖ ≤ 0 := by nlinarith [norm_nonneg y1, norm_nonneg y2, norm_nonneg (y1+y2)]
    nlinarith [norm_nonneg (y1 - y2)]
  have : y1 = y2 := sub_eq_zero.mp (norm_eq_zero.mp hd)
  have : q y1 = q y2 := by rw [this]
  rw [q1, q2] at this
  have h3 : (2:𝕜) = 0 := by linear_combination this
  exact two_ne_zero h3


theorem normlim {ι : Type} [Preorder ι] (g : ι → ℝ) (hm : Monotone g) (hb : BddAbove (Set.range g)) :
    Filter.Tendsto g Filter.atTop (nhds (⨆ i, g i)) := tendsto_atTop_ciSup hm hb

theorem norm_mono (𝕜 : Type) [RCLike 𝕜] {ι : Type} [Preorder ι] (H : ι → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) (hT : ∀ i j h, IsContraction (T i j h))
    (x : ∀ i, H i) (hx : ∀ i j h, T i j h (x j) = x i) : Monotone (fun i => ‖x i‖) := by
  intro i j h
  simpa [hx] using hT i j h (x j)

theorem inner_conv (𝕜 : Type) [RCLike 𝕜] {ι : Type} [Preorder ι] (H : ι → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) (hT : ∀ i j h, IsContraction (T i j h))
    (x y : ∀ i, H i) (hx : ∀ i j h, T i j h (x j) = x i) (hy : ∀ i j h, T i j h (y j) = y i)
    (bx : BddAbove (Set.range fun i => ‖x i‖)) (byy : BddAbove (Set.range fun i => ‖y i‖)) :
    ∃ c : 𝕜, Filter.Tendsto (fun i => (inner 𝕜 (x i) (y i) : 𝕜)) Filter.atTop (nhds c) := by
  have key : ∀ c : 𝕜, ∃ r : ℝ, Filter.Tendsto (fun i => ‖x i + c • y i‖) Filter.atTop (nhds r) := by
    intro c
    refine ⟨_, normlim _ (norm_mono 𝕜 H T hT (fun i => x i + c • y i) ?_) ?_⟩
    · intro i j h; simp [map_add, map_smul, hx, hy]
    · obtain ⟨a, ha⟩ := bx; obtain ⟨b, hb⟩ := byy
      refine ⟨a + ‖c‖ * b, ?_⟩
      rintro _ ⟨i, rfl⟩
      have h1 := ha ⟨i, rfl⟩; have h2 := hb ⟨i, rfl⟩
      calc ‖x i + c • y i‖ ≤ ‖x i‖ + ‖c‖ * ‖y i‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_smul]
        _ ≤ a + ‖c‖ * b := by simp only at h1 h2; gcongr
  obtain ⟨r1, h1⟩ := key 1
  obtain ⟨r2, h2⟩ := key (-1)
  obtain ⟨r3, h3⟩ := key (-RCLike.I)
  obtain ⟨r4, h4⟩ := key RCLike.I
  refine ⟨(((r1:𝕜))^2 - (r2:𝕜)^2 + ((r3:𝕜)^2 - (r4:𝕜)^2) * RCLike.I) / 4, ?_⟩
  have e : (fun i => (inner 𝕜 (x i) (y i) : 𝕜)) = fun i =>
      (((‖x i + (1:𝕜) • y i‖ : 𝕜))^2 - (‖x i + (-1:𝕜) • y i‖ : 𝕜)^2 +
        ((‖x i + (-RCLike.I:𝕜) • y i‖ : 𝕜)^2 - (‖x i + (RCLike.I:𝕜) • y i‖ : 𝕜)^2) * RCLike.I) / 4 := by
    funext i
    rw [inner_eq_sum_norm_sq_div_four]
    simp [sub_eq_add_neg, neg_smul]
  rw [e]
  have c : ∀ {f : ι → ℝ} {r : ℝ}, Filter.Tendsto f Filter.atTop (nhds r) →
      Filter.Tendsto (fun i => ((f i : ℝ) : 𝕜)) Filter.atTop (nhds (r:𝕜)) :=
    fun h => (RCLike.continuous_ofReal.tendsto _).comp h
  exact ((((c h1).pow 2).sub ((c h2).pow 2)).add ((((c h3).pow 2).sub ((c h4).pow 2)).mul_const _)).div_const _


section Lim
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {H : ι → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)

def S : Submodule 𝕜 (∀ i, H i) where
  carrier := {x | (∀ i j h, T i j h (x j) = x i) ∧ BddAbove (Set.range fun i => ‖x i‖)}
  add_mem' := by
    rintro x y ⟨hx1, a, ha⟩ ⟨hy1, b, hb⟩
    refine ⟨fun i j h => by simp [hx1, hy1], a + b, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (ha ⟨i, rfl⟩) (hb ⟨i, rfl⟩))
  zero_mem' := ⟨fun i j h => by simp, 0, by rintro _ ⟨i, rfl⟩; simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, a, ha⟩
    refine ⟨fun i j h => by simp [hx1], ‖c‖ * a, ?_⟩
    rintro _ ⟨i, rfl⟩
    simp only [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha ⟨i, rfl⟩) (norm_nonneg _)

def Lt (_hT : ∀ i j h, IsContraction (T i j h)) : Type := S T

variable (hT : ∀ i j h, IsContraction (T i j h))

instance : AddCommGroup (Lt T hT) := inferInstanceAs (AddCommGroup (S T))
instance : Module 𝕜 (Lt T hT) := inferInstanceAs (Module 𝕜 (S T))

def cmp {T hT} (x : Lt (𝕜 := 𝕜) (H := H) T hT) (i : ι) : H i := (show S T from x).1 i

theorem cmp_compat {T hT} (x : Lt (𝕜 := 𝕜) (H := H) T hT) (i j : ι) (h : i ≤ j) :
    T i j h (cmp x j) = cmp x i := (show S T from x).2.1 i j h

theorem cmp_bdd {T hT} (x : Lt (𝕜 := 𝕜) (H := H) T hT) :
    BddAbove (Set.range fun i => ‖cmp x i‖) := (show S T from x).2.2

theorem cmp_add {T hT} (x y : Lt (𝕜 := 𝕜) (H := H) T hT) (i : ι) :
    cmp (x + y) i = cmp x i + cmp y i := rfl
theorem cmp_sub {T hT} (x y : Lt (𝕜 := 𝕜) (H := H) T hT) (i : ι) :
    cmp (x - y) i = cmp x i - cmp y i := rfl
theorem cmp_smul {T hT} (c : 𝕜) (x : Lt (𝕜 := 𝕜) (H := H) T hT) (i : ι) :
    cmp (c • x) i = c • cmp x i := rfl
theorem cmp_zero {T hT} (i : ι) : cmp (0 : Lt (𝕜 := 𝕜) (H := H) T hT) i = 0 := rfl

theorem Lt_ext {T hT} {x y : Lt (𝕜 := 𝕜) (H := H) T hT} (h : ∀ i, cmp x i = cmp y i) : x = y :=
  Subtype.ext (funext h)

def mk (x : ∀ i, H i) (h1 : ∀ i j h, T i j h (x j) = x i)
    (h2 : BddAbove (Set.range fun i => ‖x i‖)) : Lt T hT := (⟨x, h1, h2⟩ : S T)

theorem cmp_mk (x : ∀ i, H i) h1 h2 (i : ι) : cmp (mk T hT x h1 h2) i = x i := rfl

noncomputable def inr (x y : Lt T hT) : 𝕜 :=
  Filter.limUnder Filter.atTop (fun i => (inner 𝕜 (cmp x i) (cmp y i) : 𝕜))

theorem hconv (x y : Lt T hT) :
    Filter.Tendsto (fun i => (inner 𝕜 (cmp x i) (cmp y i) : 𝕜)) Filter.atTop (nhds (inr T hT x y)) := by
  obtain ⟨c, hc⟩ := inner_conv 𝕜 H T hT (cmp x) (cmp y) (cmp_compat x) (cmp_compat y) (cmp_bdd x) (cmp_bdd y)
  exact tendsto_nhds_limUnder ⟨c, hc⟩

theorem hsq (x : Lt T hT) :
    Filter.Tendsto (fun i => ‖cmp x i‖ ^ 2) Filter.atTop (nhds (RCLike.re (inr T hT x x))) := by
  have := (RCLike.continuous_re.tendsto _).comp (hconv T hT x x)
  refine this.congr fun i => ?_
  simp only [Function.comp_apply]
  exact inner_self_eq_norm_sq (𝕜 := 𝕜) _

theorem sq_mono (x : Lt T hT) : Monotone (fun i => ‖cmp x i‖ ^ 2) := by
  intro i j h
  have := norm_mono 𝕜 H T hT (cmp x) (cmp_compat x) h
  simp only at this ⊢
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem nsq (x : Lt T hT) (i : ι) : ‖cmp x i‖ ^ 2 ≤ RCLike.re (inr T hT x x) :=
  (sq_mono T hT x).ge_of_tendsto (hsq T hT x) i

theorem usq (x : Lt T hT) (c : ℝ) (h : ∀ i, ‖cmp x i‖ ≤ c) : RCLike.re (inr T hT x x) ≤ c ^ 2 :=
  le_of_tendsto' (hsq T hT x) fun i => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

noncomputable instance cd : InnerProductSpace.Core 𝕜 (Lt T hT) where
  inner := inr T hT
  conj_inner_symm x y := by
    refine tendsto_nhds_unique ((RCLike.continuous_conj.tendsto _).comp (hconv T hT y x)) ?_
    refine (hconv T hT x y).congr fun i => ?_
    simp only [Function.comp_apply, inner_conj_symm]
  re_inner_nonneg x := le_trans (sq_nonneg _) (nsq T hT x (Classical.arbitrary ι))
  add_left x y z := by
    refine tendsto_nhds_unique (hconv T hT (x + y) z) ?_
    refine ((hconv T hT x z).add (hconv T hT y z)).congr fun i => ?_
    simp only [cmp_add, inner_add_left]
  smul_left x y r := by
    refine tendsto_nhds_unique (hconv T hT (r • x) y) ?_
    refine ((hconv T hT x y).const_mul _).congr fun i => ?_
    simp only [cmp_smul, inner_smul_left]
  definite x hx := by
    apply Lt_ext
    intro i
    have := nsq T hT x i
    have h0 : RCLike.re (inr T hT x x) = 0 := by
      simp [show inr T hT x x = 0 from hx]
    rw [h0] at this
    rw [cmp_zero]
    have : ‖cmp x i‖ = 0 := by nlinarith [norm_nonneg (cmp x i)]
    exact norm_eq_zero.mp this

noncomputable instance : NormedAddCommGroup (Lt T hT) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := cd T hT)

noncomputable instance : InnerProductSpace 𝕜 (Lt T hT) :=
  InnerProductSpace.ofCore (cd T hT).toCore

theorem norm_def (x : Lt T hT) : ‖x‖ = Real.sqrt (RCLike.re (inr T hT x x)) := rfl

theorem lower (x : Lt T hT) (i : ι) : ‖cmp x i‖ ≤ ‖x‖ := by
  rw [norm_def, Real.le_sqrt (norm_nonneg _) (le_trans (sq_nonneg _) (nsq T hT x i))]
  exact nsq T hT x i

theorem upper (x : Lt T hT) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖cmp x i‖ ≤ c) : ‖x‖ ≤ c := by
  rw [norm_def, Real.sqrt_le_left]
  · exact usq T hT x c h
  · exact hc

end Lim
end H507618

theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  intro 𝕜 _
  refine ⟨?_, H507618.noprod 𝕜⟩
  intro ι _ _ _ H _ _ T hT hid hcomp
  open H507618 in
  let π : ∀ i, Lt T hT →L[𝕜] H i := fun i =>
    LinearMap.mkContinuous
      { toFun := fun x => cmp x i, map_add' := fun x y => rfl, map_smul' := fun c x => rfl } 1
      (fun x => by rw [one_mul]; exact lower T hT x i)
  have hπ : ∀ i x, π i x = cmp x i := fun i x => rfl
  refine ⟨Lt T hT, inferInstance, inferInstance, π, ?_, ?_, ?_, ?_⟩
  · intro hc
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    rw [Metric.cauchySeq_iff] at hu
    have hci : ∀ i, CauchySeq (fun n => cmp (u n) i) := by
      intro i
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← cmp_sub]
      exact lt_of_le_of_lt (lower T hT _ i) (by rw [← dist_eq_norm]; exact hN m hm n hn)
    choose z hz using fun i => cauchySeq_tendsto_of_complete (hci i)
    have zc : ∀ i j h, T i j h (z j) = z i := by
      intro i j h
      refine tendsto_nhds_unique (((T i j h).continuous.tendsto _).comp (hz j)) ?_
      exact (hz i).congr fun n => (cmp_compat (u n) i j h).symm
    obtain ⟨N1, hN1⟩ := hu 1 one_pos
    have zb : BddAbove (Set.range fun i => ‖z i‖) := by
      refine ⟨‖u N1‖ + 1, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine le_of_tendsto ((continuous_norm.tendsto _).comp (hz i)) ?_
      rw [Filter.eventually_atTop]
      refine ⟨N1, fun n hn => ?_⟩
      have h1 := lower T hT (u n) i
      have h2 := hN1 n hn N1 le_rfl
      rw [dist_eq_norm] at h2
      have h3 := norm_le_insert' (u n) (u N1)
      simp only [Function.comp_apply]
      linarith
    refine ⟨mk T hT z zc zb, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (upper T hT _ (ε / 2) (by linarith) fun i => ?_) (by linarith)
    rw [cmp_sub]
    show ‖cmp (u n) i - z i‖ ≤ ε / 2
    refine le_of_tendsto (((continuous_const.sub continuous_id).norm.tendsto _).comp (hz i)) ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun m hm => ?_⟩
    simp only [Function.comp_apply, id]
    have := hN n hn m hm
    rw [dist_eq_norm] at this
    exact le_trans (show ‖cmp (u n) i - cmp (u m) i‖ ≤ ‖u n - u m‖ by rw [← cmp_sub]; exact lower T hT _ i) this.le
  · intro i x; rw [hπ]; exact lower T hT x i
  · intro i j h x; rw [hπ, hπ]; exact cmp_compat x i j h
  · intro X _ _ f hf hfc
    let u0 : X →ₗ[𝕜] Lt T hT :=
      { toFun := fun x => mk T hT (fun i => f i x) (fun i j h => hfc i j h x)
          ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact hf i x⟩
        map_add' := fun x y => Lt_ext fun i => by exact map_add (f i) x y
        map_smul' := fun c x => Lt_ext fun i => by exact map_smul (f i) c x }
    have hu0 : ∀ x, ‖u0 x‖ ≤ ‖x‖ := fun x =>
      upper T hT _ _ (norm_nonneg _) fun i => by
        exact hf i x
    refine ⟨LinearMap.mkContinuous u0 1 (fun x => by rw [one_mul]; exact hu0 x), ⟨hu0, fun i x => rfl⟩, ?_⟩
    rintro v ⟨-, hv⟩
    ext x
    apply Lt_ext
    intro i
    rw [← hπ, hv]
    rfl

