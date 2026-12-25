import OMAStatements.S_mo_98633

open OMA.S_mo_98633 IsNilpotent

lemma nil986 {B W : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup W] [Module B W] [Module ℚ W] [IsScalarTower ℚ B W] {n : ℕ}
    (h : Fin n → B) (M : Fin n → Module.End ℚ W) (hh : ∀ i, IsNilpotent (h i))
    (hM : ∀ i j, Commute (M i) (M j)) (hhM : ∀ i j v, M i (h j • v) = h j • M i v) :
    IsNilpotent (∑ i, (DistribSMul.toLinearMap ℚ W (h i)).comp (M i)) := by
  let A : Fin n → Module.End ℚ W := fun i => (DistribSMul.toLinearMap ℚ W (h i)).comp (M i)
  have hA : ∀ i, IsNilpotent (A i) := by
    intro i
    obtain ⟨k, hk⟩ := hh i
    have comm : ∀ (m : ℕ) v, (M i ^ m) (h i • v) = h i • (M i ^ m) v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro v
        rw [_root_.pow_succ, Module.End.mul_apply, Module.End.mul_apply, hhM, ih]
    have : ∀ m v, (A i ^ m) v = h i ^ m • (M i ^ m) v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro v
        rw [_root_.pow_succ, Module.End.mul_apply, ih]
        change h i ^ m • (M i ^ m) (h i • M i v) = _
        rw [comm, smul_smul, ← _root_.pow_succ, _root_.pow_succ (M i), Module.End.mul_apply]
    exact ⟨k, LinearMap.ext fun v => by rw [this, hk, zero_smul, LinearMap.zero_apply]⟩
  have hAA : ∀ i j, Commute (A i) (A j) := by
    intro i j
    ext v
    change h i • M i (h j • M j v) = h j • M j (h i • M i v)
    rw [hhM, hhM, smul_comm]
    congr 2
    exact LinearMap.congr_fun (hM i j) v
  exact Commute.isNilpotent_sum (fun i _ => hA i) (fun i j _ _ => hAA i j)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_98633.main := by
  intro B V _ _ _ _ _ _ n D N hL hD
  have hfield : ∀ (h : Fin n → B) (M : Fin n → Module.End ℚ V) v, field h M v = ∑ i, h i • M i v := by
    intro h M v
    simp [field, LinearMap.sum_apply, DistribSMul.toLinearMap_apply]
  have hpull : ∀ (h : Fin n → B) (f : B), pullback D h f = ∑ i, h i * D i f := by
    intro h f
    simp [pullback, LinearMap.sum_apply]
  have hconst : ∀ (h : Fin n → B), (∀ i j, D i (h j) = 0) → ∀ i j v, N i (h j • v) = h j • N i v := by
    intro h hh i j v
    rw [hL, hh, zero_smul, zero_add]
  have hcomm : (∀ i j, Commute (N i) (N j)) → ∀ h k : Fin n → B, (∀ i j, D i (h j) = 0) →
      (∀ i j, D i (k j) = 0) → Commute (field h N) (field k N) := by
    intro hN h k hh hk
    ext v
    have nat : ∀ (a b : Fin n → B), (∀ i j, D i (b j) = 0) → ∀ v,
        field a N (field b N v) = ∑ i, ∑ j, (a i * b j) • N i (N j v) := by
      intro a b hb v
      rw [hfield, hfield]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hconst b hb, smul_smul]
    change field h N (field k N v) = field k N (field h N v)
    rw [nat h k hk, nat k h hh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    exact LinearMap.congr_fun (hN j i) v
  have hsingle : ∀ (e : B) (i : Fin n) (w : V), field (Pi.single i e) N w = e • N i w := by
    intro e i w
    rw [hfield, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  have htr1 : ∀ (e : B) (i : Fin n) (v : V), e * e = 0 → transport (Pi.single i e) N v = v + e • N i v := by
    intro e i v he
    have h2 : field (Pi.single i e) N ^ 2 = 0 := by
      ext w
      rw [pow_two, Module.End.mul_apply, hsingle, hsingle, hL, smul_add, smul_smul, smul_smul]
      have h1 : e * D i e = 0 := by
        have h3 := congrArg (D i) he
        rw [(D i).leibniz, map_zero, smul_eq_mul, ← two_mul] at h3
        have h4 := congrArg (fun x : B => (2 : ℚ)⁻¹ • x) h3
        have two : (2 : B) * (e * D i e) = (2 : ℚ) • (e * D i e) := by
          rw [Algebra.smul_def, map_ofNat]
        simpa [two, smul_smul] using h4
      rw [h1, he, zero_smul, zero_smul, add_zero, LinearMap.zero_apply]
    unfold transport
    rw [exp_eq_sum h2]
    simp [Finset.sum_range_succ, hsingle]
  refine ⟨?_, htr1, ?_, ?_⟩
  · intro hN
    refine ⟨?_, ?_, ?_⟩
    · intro h k hh hk
      have e : field (h + k) N = field h N + field k N := by
        ext v
        rw [LinearMap.add_apply, hfield, hfield, hfield, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, add_smul]
      unfold transport
      rw [e]
      exact exp_add_of_commute (hcomm hN h k hh.2 hk.2) (nil986 h N hh.1 hN (hconst h hh.2))
        (nil986 k N hk.1 hN (hconst k hk.2))
    · have : field (0 : Fin n → B) N = 0 := by
        ext v; rw [hfield]; simp
      unfold transport
      rw [this, exp_zero]
    · intro h hh f v
      let _ : Module Bᵐᵒᵖ V := Module.compHom V ((RingHom.id B).fromOpposite mul_comm)
      have _ : IsCentralScalar B V := ⟨fun _ _ => rfl⟩
      let il : B →ₗ[ℚ] (TrivSqZeroExt B V) :=
        { toFun := TrivSqZeroExt.inl
          map_add' := fun _ _ => TrivSqZeroExt.inl_add _ _ _
          map_smul' := fun c g => TrivSqZeroExt.inl_smul _ c g }
      let ir : V →ₗ[ℚ] (TrivSqZeroExt B V) :=
        { toFun := TrivSqZeroExt.inr
          map_add' := fun _ _ => TrivSqZeroExt.inr_add _ _ _
          map_smul' := fun c g => TrivSqZeroExt.inr_smul _ c g }
      let pl : (TrivSqZeroExt B V) →ₗ[ℚ] B :=
        { toFun := TrivSqZeroExt.fst
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let pr : (TrivSqZeroExt B V) →ₗ[ℚ] V :=
        { toFun := TrivSqZeroExt.snd
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Δ : (TrivSqZeroExt B V) →ₗ[ℚ] (TrivSqZeroExt B V) := il ∘ₗ pullback D h ∘ₗ pl + ir ∘ₗ field h N ∘ₗ pr
      have Δfst : ∀ x, (Δ x).fst = pullback D h x.fst := fun x => by
        change (TrivSqZeroExt.inl (pullback D h x.fst) + TrivSqZeroExt.inr (field h N x.snd) : (TrivSqZeroExt B V)).fst = _
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      have Δsnd : ∀ x, (Δ x).snd = field h N x.snd := fun x => by
        change (TrivSqZeroExt.inl (pullback D h x.fst) + TrivSqZeroExt.inr (field h N x.snd) : (TrivSqZeroExt B V)).snd = _
        rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      have nP : IsNilpotent (pullback D h) := by
        refine nil986 h (fun i => (D i).toLinearMap) hh.1 hD ?_
        intro i j g
        change D i (h j * g) = h j * D i g
        rw [(D i).leibniz, hh.2, smul_zero, add_zero, smul_eq_mul]
      have nF : IsNilpotent (field h N) := nil986 h N hh.1 hN (hconst h hh.2)
      have nΔ : IsNilpotent Δ := by
        obtain ⟨a, ha⟩ := nP
        obtain ⟨b, hb⟩ := nF
        have pw : ∀ m x, ((Δ ^ m) x).fst = (pullback D h ^ m) x.fst ∧ ((Δ ^ m) x).snd = (field h N ^ m) x.snd := by
          intro m
          induction m with
          | zero => intro x; simp
          | succ m ih =>
            intro x
            simp only [_root_.pow_succ, Module.End.mul_apply]
            rw [(ih (Δ x)).1, (ih (Δ x)).2, Δfst, Δsnd]
            exact ⟨rfl, rfl⟩
        refine ⟨a + b, LinearMap.ext fun x => ?_⟩
        apply TrivSqZeroExt.ext
        · rw [(pw _ x).1, pow_eq_zero_of_le (Nat.le_add_right _ _) ha]; rfl
        · rw [(pw _ x).2, pow_eq_zero_of_le (Nat.le_add_left _ _) hb]; rfl
      have der : ∀ x y : (TrivSqZeroExt B V), Δ (x * y) = x * Δ y + Δ x * y := by
        intro x y
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, Δfst, Δfst, Δfst,
            TrivSqZeroExt.fst_mul, hpull, hpull, hpull, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(D i).leibniz, smul_eq_mul, smul_eq_mul]; ring
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, Δfst, Δsnd,
            op_smul_eq_smul]
          simp only [hfield, hpull, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, hL, hL]
          module
      have el : exp Δ (il f) = il (exp (pullback D h) f) := by
        have := Module.End.commute_exp_left_of_commute (fM := pullback D h) (fN := Δ) (g := il) nP nΔ (by
          refine LinearMap.ext fun g => TrivSqZeroExt.ext ?_ ?_
          · change (Δ (TrivSqZeroExt.inl g)).fst = pullback D h g
            rw [Δfst, TrivSqZeroExt.fst_inl]
          · change (Δ (TrivSqZeroExt.inl g)).snd = 0
            rw [Δsnd, TrivSqZeroExt.snd_inl, map_zero])
        exact LinearMap.congr_fun this f
      have er : ∀ w : V, exp Δ (ir w) = ir (exp (field h N) w) := by
        intro w
        have := Module.End.commute_exp_left_of_commute (fM := field h N) (fN := Δ) (g := ir) nF nΔ (by
          refine LinearMap.ext fun g => TrivSqZeroExt.ext ?_ ?_
          · change (Δ (TrivSqZeroExt.inr g)).fst = 0
            rw [Δfst, TrivSqZeroExt.fst_inr, map_zero]
          · change (Δ (TrivSqZeroExt.inr g)).snd = field h N g
            rw [Δsnd, TrivSqZeroExt.snd_inr])
        exact LinearMap.congr_fun this w
      have mul := Module.End.exp_mul_of_derivation ℚ (TrivSqZeroExt B V) Δ der nΔ (il f) (ir v)
      have e1 : il f * ir v = ir (f • v) := TrivSqZeroExt.inl_mul_inr f v
      rw [e1, el, er, er] at mul
      have e2 : il (exp (pullback D h) f) * ir (exp (field h N) v)
          = ir (exp (pullback D h) f • exp (field h N) v) := TrivSqZeroExt.inl_mul_inr _ _
      rw [e2] at mul
      exact TrivSqZeroExt.inr_injective mul
  · intro e d i j v he hd hDe hDd
    have c1 : ∀ w, N i (d • w) = d • N i w := fun w => by rw [hL, hDd, zero_smul, zero_add]
    have c2 : ∀ w, N j (e • w) = e • N j w := fun w => by rw [hL, hDe, zero_smul, zero_add]
    simp only [htr1 _ _ _ he, htr1 _ _ _ hd, map_add, c1, c2, smul_add, smul_smul, smul_sub]
    rw [mul_comm d e]
    abel
  · intro M φ hN hM hφ h hh h1 h2 h3 h4 v
    have nN : IsNilpotent (field h N) := nil986 h N hh hN h3
    have nM : IsNilpotent (field h M) := nil986 h M hh hM h4
    have key : (φ.restrictScalars ℚ).comp (field h N) = (field h M).comp (φ.restrictScalars ℚ) := by
      ext w
      change φ (field h N w) = field h M (φ w)
      rw [hfield, hfield, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hφ]
    have hk : ∀ m : ℕ, ∀ w, φ ((field h N ^ m) w) = (field h M ^ m) (φ w) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro w
        rw [_root_.pow_succ, _root_.pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        congr 1
        exact LinearMap.congr_fun key w
    obtain ⟨a, ha⟩ := nN
    obtain ⟨b, hb⟩ := nM
    have ha' : field h N ^ (a + b) = 0 := pow_eq_zero_of_le (Nat.le_add_right _ _) ha
    have hb' : field h M ^ (a + b) = 0 := pow_eq_zero_of_le (Nat.le_add_left _ _) hb
    unfold transport
    rw [exp_eq_sum ha', exp_eq_sum hb', LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← hk]
    exact map_rat_smul φ.toAddMonoidHom _ _
