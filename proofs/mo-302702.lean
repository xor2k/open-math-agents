import OMAStatements.S_mo_302702
import Mathlib

open OMA.S_mo_302702 Filter Topology
namespace SolenoidProof

abbrev T := AddCircle (1 : ℝ)
abbrev S := ↥dyadicSolenoid

theorem rel (x : S) (n : ℕ) : x.val (n+1) + x.val (n+1) = x.val n :=
  x.property n

theorem compact : CompactSpace S := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : ℕ → T | ∀ n, x (n+1) + x (n+1) = x n}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    ((continuous_apply _).add (continuous_apply _)) (continuous_apply _)

theorem half (r : ℝ) (n : ℕ) :
    r / 2^(n+1) + r / 2^(n+1) = r / 2^n := by
  rw [pow_succ]
  field_simp
  ring

noncomputable def line (r : ℝ) : S :=
  ⟨fun n => ↑(r / 2^n), fun n => by
    change (↑(r / 2^(n+1)) : T) + ↑(r / 2^(n+1)) = ↑(r / 2^n)
    rw [← AddCircle.coe_add, half]⟩

theorem cov : IsCoveringMap ((↑) : ℝ → T) :=
  AddCircle.isCoveringMap_coe 1

theorem connected : ConnectedSpace S := by
  have hc : Continuous line := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => cov.continuous.comp (continuous_id.div_const _)
  have hd : DenseRange line := by
    intro x
    have hex (n : ℕ) : ∃ r : ℝ, (line r).val n = x.val n := by
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.val n)
      refine ⟨y * 2^n, ?_⟩
      change (↑(y * 2^n / 2^n) : T) = _
      rw [mul_div_cancel_right₀ _ (by positivity)]
      exact hy
    choose r hr using hex
    refine mem_closure_of_tendsto (f := fun n => line (r n)) (b := atTop) ?_
      (.of_forall fun n => ⟨_, rfl⟩)
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    induction hn using Nat.decreasingInduction with
    | self => exact (hr n).symm
    | of_succ i hi ih => rw [← rel x i, ← rel (line (r n)) i, ih]
  exact { hd.preconnectedSpace hc with toNonempty := inferInstance }

theorem limit (x : S) (hx : Joined (0 : S) x) :
    Tendsto x.val atTop (𝓝 (0 : T)) := by
  obtain ⟨p⟩ := hx
  have lift (n : ℕ) : ∃ f : C(unitInterval, ℝ),
      (∀ t, (↑(f t) : T) = (p t).val n) ∧ f 0 = 0 := by
    let q : C(unitInterval, T) :=
      ⟨fun t => (p t).val n, (continuous_apply n).comp p.continuous.subtype_val⟩
    have hq : q 0 = (↑(0 : ℝ) : T) := by
      change (p 0).val n = _
      rw [p.source, AddCircle.coe_zero]
      rfl
    obtain ⟨f, hf, h0⟩ := cov.exists_path_lifts q 0 hq
    exact ⟨f, fun t => congrFun hf t, h0⟩
  choose f hf hz using lift
  have step (n : ℕ) : f (n+1) 1 + f (n+1) 1 = f n 1 := by
    have e : (fun t => f (n+1) t + f (n+1) t) = (fun t => f n t) := by
      apply cov.eq_of_comp_eq ((f _).continuous.add (f _).continuous) (f n).continuous _ 0
      · simp [hz]
      · funext t
        simp only [Function.comp_apply, Pi.add_apply, AddCircle.coe_add, hf, rel]
    exact congrFun e 1
  have formula (n : ℕ) : f n 1 = f 0 1 / 2^n := by
    induction n with
    | zero => simp
    | succ n ih => linarith [step n, half (f 0 1) n]
  have h : Tendsto (fun n : ℕ => f 0 1 / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [← AddCircle.coe_zero]
  apply (cov.continuous.continuousAt.tendsto.comp h).congr
  intro n
  change (↑(f 0 1 / 2^n) : T) = x.val n
  rw [← formula, hf, p.target]

theorem missing : ∃ a : S, ¬ Joined (0 : S) a := by
  let c : T := ↑((1 : ℝ) / 3)
  have hc : c ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have h₁ : (0 : ℝ) < k := by linarith
    have h₂ : (k : ℝ) < 1 := by linarith
    norm_cast at h₁ h₂
    omega
  have he : c + c = -c := by
    apply eq_neg_iff_add_eq_zero.mpr
    dsimp [c]
    rw [← AddCircle.coe_add, ← AddCircle.coe_add,
      show (1 : ℝ)/3 + 1/3 + 1/3 = 1 by norm_num, AddCircle.coe_period]
  let u : ℕ → T := Nat.rec c (fun _ z => -z)
  have hu (n : ℕ) : u (n+1) = -u n := rfl
  have hm (n : ℕ) : u n = c ∨ u n = -c := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [hu]
      rcases ih with h | h <;> simp [h]
  have hs : u ∈ dyadicSolenoid := by
    intro n
    rw [hu]
    rcases hm n with h | h
    · rw [h, ← neg_add, he, neg_neg]
    · rw [h, neg_neg, he]
  refine ⟨⟨u, hs⟩, fun hj => ?_⟩
  have hclosed : IsClosed ({c, -c} : Set T) := (Set.finite_singleton _).insert c |>.isClosed
  have hmem : (0 : T) ∈ ({c, -c} : Set T) :=
    hclosed.mem_of_tendsto (limit _ hj) (.of_forall hm)
  simp [hc.symm, hc] at hmem

end SolenoidProof

theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  classical
  constructor
  · intro G _ _ _
    constructor
    · constructor
      intro x hx g
      change Joined (1 : G) x at hx
      change Joined (1 : G) (g * x * g⁻¹)
      simpa using hx.map (f := fun y => g * y * g⁻¹) (by fun_prop)
    intro X _ _ _
    have act (g h : G) (j : Joined g h) :
        ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h) := by
      obtain ⟨p⟩ := j
      exact ⟨{
        toFun := fun z => p z.1 • z.2
        continuous_toFun := (p.continuous.comp continuous_fst).smul continuous_snd
        map_zero_left := fun x => by rw [p.source]; rfl
        map_one_left := fun x => by rw [p.target]; rfl
      }⟩
    refine ⟨act, ?_⟩
    intro M ρ hρ
    constructor
    · intro g h hj
      change Joined (1 : G) (g⁻¹ * h) at hj
      apply hρ
      apply act
      simpa using hj.map (f := fun y => g * y) (by fun_prop)
    · intro hp g
      have e : leftActionMap (X := X) (1 : G) = ContinuousMap.id X := by
        ext x
        exact one_smul G x
      rw [← e]
      exact hρ _ _ (act g 1 (PathConnectedSpace.joined _ _))
  · obtain ⟨a, ha⟩ := SolenoidProof.missing
    refine ⟨SolenoidProof.compact, inferInstance, SolenoidProof.connected,
      fun hp => ha (PathConnectedSpace.joined _ _), a, ha, ?_, ?_⟩
    · rintro ⟨H⟩
      apply ha
      apply Joined.symm
      exact ⟨{
        toFun := fun t => H (t, 0)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := (H.map_zero_left 0).trans (add_zero a)
        target' := H.map_one_left 0
      }⟩
    · refine ⟨fun x => if Joined (0 : SolenoidProof.S) x then 1 else 0, ?_, ?_⟩
      · intro x y h
        have e : Joined 0 x ↔ Joined 0 y :=
          ⟨fun j => j.trans h, fun j => j.trans h.symm⟩
        simp only [e]
      · simp [ha, Joined.refl]
