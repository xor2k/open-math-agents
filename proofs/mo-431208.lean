import OMAStatements.S_mo_431208

open OMA.S_mo_431208

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {x d : Module.End k V}

theorem comm1 (h : Supported x d) (v : V) : x (d v) = d (x v) - v := by
  have := LinearMap.congr_fun h.1 v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
  have h2 : d (x v) - v = x (d v) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', this]
  exact h2.symm

theorem xd (h : Supported x d) (u : V) (hu : x u = 0) (n : ℕ) :
    x ((d ^ (n+1)) u) = -((n+1 : ℕ) : k) • (d ^ n) u := by
  induction n with
  | zero => simp [comm1 h, hu]
  | succ n ih =>
    have e : (d ^ (n+1+1)) u = d ((d ^ (n+1)) u) := by
      rw [pow_succ', Module.End.mul_apply]
    have e' : d ((d ^ n) u) = (d ^ (n+1)) u := by
      rw [pow_succ', Module.End.mul_apply]
    rw [e, comm1 h, ih, map_smul, e']
    push_cast
    module

theorem top (h : Supported x d) (u : V) (hu : x u = 0) (n : ℕ) :
    (x ^ n) ((d ^ n) u) = ((-1 : k) ^ n * (n.factorial : k)) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, Module.End.mul_apply, xd h u hu, map_smul, ih, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem low (h : Supported x d) (u : V) (hu : x u = 0) (n m : ℕ) (hnm : n < m) :
    (x ^ m) ((d ^ n) u) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 + n := ⟨m - n - 1, by omega⟩
  rw [pow_add, Module.End.mul_apply, top h u hu, map_smul, pow_succ x, Module.End.mul_apply, hu,
    map_zero, smul_zero]

noncomputable def Phi (x d : Module.End k V) : (ℕ →₀ LinearMap.ker x) →ₗ[k] V :=
  Finsupp.lsum k fun n => (d ^ n).comp (LinearMap.ker x).subtype

theorem Phi_single (n : ℕ) (u : LinearMap.ker x) : Phi x d (Finsupp.single n u) = (d ^ n) u.1 := by
  simp [Phi]

theorem Phi_inj [CharZero k] (h : Supported x d) : Function.Injective (Phi x d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  by_contra hne
  have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  set N := c.support.max' hs with hN
  have hNm : N ∈ c.support := c.support.max'_mem hs
  have h1 := congrArg (x ^ N) hc
  have h2 : Phi x d c = ∑ n ∈ c.support, (d ^ n) (c n).1 := by
    simp [Phi, Finsupp.lsum_apply, Finsupp.sum]
  rw [h2, map_sum, map_zero, Finset.sum_eq_single N] at h1
  · rw [top h _ (LinearMap.mem_ker.1 (c N).2)] at h1
    have : ((-1 : k) ^ N * (N.factorial : k)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
    have h3 := (smul_eq_zero.1 h1).resolve_left this
    exact Finsupp.mem_support_iff.1 hNm (Subtype.ext h3)
  · intro n hn hnN
    exact low h _ (LinearMap.mem_ker.1 (c n).2) n N (lt_of_le_of_ne (c.support.le_max' n hn) hnN)
  · intro hh
    exact absurd hNm hh

theorem Phi_surj [CharZero k] (h : Supported x d) : Function.Surjective (Phi x d) := by
  have key : ∀ (n : ℕ) (v : V), (x ^ n) v = 0 → v ∈ LinearMap.range (Phi x d) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [pow_zero, Module.End.one_apply] at hv
      rw [hv]
      exact zero_mem _
    | succ n ih =>
      intro v hv
      have hu : x ((x ^ n) v) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ']
        exact hv
      set c : k := (-1 : k) ^ n * (n.factorial : k) with hc
      have hc0 : c ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
          (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
      set u : LinearMap.ker x := ⟨(x ^ n) v, LinearMap.mem_ker.2 hu⟩ with hudef
      have hw : (x ^ n) (v - c⁻¹ • (d ^ n) u.1) = 0 := by
        rw [map_sub, map_smul, top h _ (LinearMap.mem_ker.1 u.2), ← hc, smul_smul,
          inv_mul_cancel₀ hc0, one_smul]
        simp [hudef]
      have h1 := ih _ hw
      have h2 : c⁻¹ • (d ^ n) u.1 ∈ LinearMap.range (Phi x d) :=
        Submodule.smul_mem _ _ ⟨Finsupp.single n u, Phi_single n u⟩
      simpa using add_mem h1 h2
  intro v
  obtain ⟨n, hn⟩ := h.2 v
  exact key n v hn

theorem x_surj [CharZero k] (h : Supported x d) : Function.Surjective x := by
  have : LinearMap.range (Phi x d) ≤ LinearMap.range x := by
    rintro _ ⟨c, rfl⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | single n u =>
      have hn : ((n+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      refine ⟨(-((n+1 : ℕ) : k))⁻¹ • (d ^ (n+1)) u.1, ?_⟩
      rw [map_smul, xd h _ (LinearMap.mem_ker.1 u.2), smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.2 hn), one_smul, Phi_single]
  intro v
  exact this (Phi_surj h v)

end

theorem natural {k U V : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {xU dU : Module.End k U} {xV dV : Module.End k V} (f : U →ₗ[k] V)
    (hx : ∀ u, f (xU u) = xV (f u)) (hd : ∀ u, f (dU u) = dV (f u))
    (F : LinearMap.ker xU →ₗ[k] LinearMap.ker xV) (hF : ∀ u, (F u).1 = f u.1)
    (c : ℕ →₀ LinearMap.ker xU) :
    f (Phi xU dU c) = Phi xV dV (c.mapRange F (map_zero F)) := by
  have hpow : ∀ (n : ℕ) (u : U), f ((dU ^ n) u) = (dV ^ n) (f u) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hd, ih]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add F), map_add, map_add, map_add, ha, hb]
  | single n u =>
    rw [Finsupp.mapRange_single, Phi_single, Phi_single, hpow, hF]

theorem OMA.solution : type_of% @OMA.S_mo_431208.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ V _ _ x d h
    refine ⟨x_surj h, LinearEquiv.ofBijective (Phi x d) ⟨Phi_inj h, Phi_surj h⟩, ?_⟩
    intro n u
    exact Phi_single n u
  · intro k _ _ U V W _ _ _ _ _ _ xU dU xV dV xW dW hU hV hW f g fx fd gx gd gf
    let F : LinearMap.ker xU →ₗ[k] LinearMap.ker xV := f.restrict (fun u hu => by
      rw [LinearMap.mem_ker] at hu ⊢
      rw [← fx, hu, map_zero])
    let G : LinearMap.ker xV →ₗ[k] LinearMap.ker xW := g.restrict (fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← gx, hv, map_zero])
    have natF := natural (dU := dU) (dV := dV) f fx fd F (fun _ => rfl)
    have natG := natural (dU := dV) (dV := dW) g gx gd G (fun _ => rfl)
    constructor
    · intro H v hv hgv
      obtain ⟨u, hu⟩ := H v hgv
      obtain ⟨c, hc⟩ := Phi_surj hU u
      have e : Phi xV dV (c.mapRange F (map_zero F))
          = Phi xV dV (Finsupp.single 0 ⟨v, LinearMap.mem_ker.2 hv⟩) := by
        rw [← natF, hc, hu, Phi_single]
        simp
      have e0 := congrArg (fun z => (z 0).1) (Phi_inj hV e)
      simp only [Finsupp.mapRange_apply, Finsupp.single_eq_same] at e0
      exact ⟨(c 0).1, LinearMap.mem_ker.1 (c 0).2, e0⟩
    · intro H v hgv
      obtain ⟨c, hc⟩ := Phi_surj hV v
      have e : Phi xW dW (c.mapRange G (map_zero G)) = Phi xW dW 0 := by
        rw [← natG, hc, hgv, map_zero]
      have e0 := Phi_inj hW e
      have each : ∀ n, ∃ u : LinearMap.ker xU, F u = c n := by
        intro n
        have h1 := congrArg (fun z => (z n).1) e0
        simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
          ZeroMemClass.coe_zero] at h1
        obtain ⟨u, hu, hfu⟩ := H (c n).1 (LinearMap.mem_ker.1 (c n).2) h1
        exact ⟨⟨u, LinearMap.mem_ker.2 hu⟩, Subtype.ext hfu⟩
      choose s hs using each
      have lift : ∀ c' : ℕ →₀ LinearMap.ker xV, (∀ n, ∃ u, F u = c' n) →
          ∃ a : ℕ →₀ LinearMap.ker xU, a.mapRange F (map_zero F) = c' := by
        intro c' hc'
        have : c' ∈ LinearMap.range (Finsupp.mapRange.linearMap (α := ℕ) F) := by
          rw [← Finsupp.sum_single c']
          refine sum_mem (fun n _ => ?_)
          obtain ⟨u, hu⟩ := hc' n
          exact ⟨Finsupp.single n u, by simp [hu]⟩
        obtain ⟨a, ha⟩ := this
        exact ⟨a, ha⟩
      obtain ⟨a, ha⟩ := lift c (fun n => ⟨s n, hs n⟩)
      exact ⟨Phi xU dU a, by rw [natF, ha, hc]⟩
  · intro R M _ _ _ s hs hM
    classical
    have key : ∀ t : Finset R, t ⊆ s → ∃ m : M, m ≠ 0 ∧ ∀ r ∈ t, r • m = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨m, hm⟩ := hM
        exact ⟨m, hm, by simp⟩
      | insert a t _ ih =>
        intro hsub
        obtain ⟨m, hm, hann⟩ := ih (fun r hr => hsub (Finset.mem_insert_of_mem hr))
        have hex := hs a (hsub (Finset.mem_insert_self a t)) m
        have hpos : Nat.find hex ≠ 0 := by
          intro h0
          have := Nat.find_spec hex
          rw [h0, pow_zero, one_smul] at this
          exact hm this
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        refine ⟨a ^ j • m, Nat.find_min hex (by omega), fun r hr => ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        · rw [smul_smul, ← pow_succ']
          have := Nat.find_spec hex
          rwa [hj] at this
        · rw [smul_comm, hann r hr, smul_zero]
    obtain ⟨m, hm, hann⟩ := key s (le_refl s)
    refine ⟨m, hm, fun r hr => ?_⟩
    induction hr using Submodule.span_induction with
    | mem r hr => exact hann r hr
    | zero => exact zero_smul R m
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
