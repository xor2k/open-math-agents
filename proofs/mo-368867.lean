import OMAStatements.S_mo_368867

open OMA.S_mo_368867

namespace OMA.P_mo_368867

open Function

variable {p : ℕ} [hp : Fact p.Prime]

theorem qinj {e q : ℕ} (hq : q = p ^ e) : Injective fun x : Fbar p => x ^ q := by
  subst hq
  have := iterateFrobenius_inj (Fbar p) p e
  intro x y h
  exact this (by simpa [iterateFrobenius_def] using h)

theorem elt_period {e q : ℕ} (hq : q = p ^ e) (x : Fbar p) : ∃ m, 0 < m ∧ (fun x : Fbar p => x ^ q)^[m] x = x := by
  have hint : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.adjoin (ZMod p) {x}
  haveI : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite L := Module.finite_of_finite (ZMod p)
  have hmem : ∀ n, (fun x : Fbar p => x ^ q)^[n] x ∈ L := by
    intro n
    induction n with
    | zero => exact IntermediateField.mem_adjoin_simple_self _ x
    | succ n ih => rw [iterate_succ_apply']; exact pow_mem ih q
  have hni : ¬ Injective fun n : ℕ => (⟨_, hmem n⟩ : L) := not_injective_infinite_finite _
  simp only [Injective, not_forall] at hni
  obtain ⟨a, b, h0, hab⟩ := hni
  have h : (fun x : Fbar p => x ^ q)^[a] x = (fun x : Fbar p => x ^ q)^[b] x := congrArg Subtype.val h0
  clear h0
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hab) h.symm (by omega)
  refine ⟨b - a, by omega, ?_⟩
  apply (qinj hq).iterate a
  rw [← iterate_add_apply, h]
  congr 2
  omega

theorem msg_period {e q : ℕ} (hq : q = p ^ e) (s : Message p) : ∃ m, 0 < m ∧ (frob q)^[m] s = s := by
  have hit : ∀ (m : ℕ) (s : Message p), (frob q)^[m] s = s.map ((fun x : Fbar p => x ^ q)^[m]) := by
    intro m
    induction m with
    | zero => intro s; simp
    | succ m ih => intro s; rw [iterate_succ_apply, ih, iterate_succ]; simp [frob]
  induction s with
  | nil => exact ⟨1, one_pos, rfl⟩
  | cons x s ih =>
    obtain ⟨m, hm, h1⟩ := ih
    obtain ⟨n, hn, h2⟩ := elt_period hq x
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have h1' : (frob q)^[m * n] s = s := by
      rw [iterate_mul]; exact iterate_fixed h1 n
    have h2' : (fun x : Fbar p => x ^ q)^[m * n] x = x := by
      rw [mul_comm, iterate_mul]; exact iterate_fixed h2 m
    rw [hit] at h1' ⊢
    rw [List.map_cons, h1', h2']

theorem nat_iter {q : ℕ} {M : Type} {G : M → M} {rule : Message p → Option M} (h : Natural q G rule)
    (m : ℕ) (s : Message p) : rule ((frob q)^[m] s) = (rule s).map G^[m] := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', h, ih, Option.map_map, ← iterate_succ']

theorem exists_elt {e q : ℕ} (he : 0 < e) (hq : q = p ^ e) {m : ℕ} (hm : 0 < m) :
    ∃ x : Fbar p, (fun x : Fbar p => x ^ q)^[m] x = x ∧
      ∀ i j, (fun x : Fbar p => x ^ q)^[i] x = (fun x : Fbar p => x ^ q)^[j] x → i % m = j % m := by
  have hq2 : 2 ≤ q := by
    rw [hq]; exact hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  have hN : 0 < q ^ m - 1 := by
    have : 2 ^ 1 ≤ q ^ m := (Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_left hq2 m)
    omega
  haveI : NeZero ((q ^ m - 1 : ℕ) : Fbar p) := by
    refine ⟨fun h => ?_⟩
    rw [CharP.cast_eq_zero_iff (Fbar p) p] at h
    have h1 : p ∣ q ^ m := by
      rw [hq, ← pow_mul]; exact dvd_pow_self p (Nat.mul_pos he hm).ne'
    have h2 : p ∣ 1 := by
      have := (Nat.dvd_sub h1 h)
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)
  haveI : NeZero (q ^ m - 1) := ⟨hN.ne'⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Fbar p) (q ^ m - 1)
  have hit : ∀ i, (fun x : Fbar p => x ^ q)^[i] x = x ^ q ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
  have hfix : (fun x : Fbar p => x ^ q)^[m] x = x := by
    rw [hit]
    have : q ^ m = (q ^ m - 1) + 1 := by omega
    rw [this, pow_succ, hx.pow_eq_one, one_mul]
  have hmod : ∀ i, (fun x : Fbar p => x ^ q)^[i] x = (fun x : Fbar p => x ^ q)^[i % m] x := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i m, iterate_add_apply, iterate_mul]
    rw [iterate_fixed hfix]
  refine ⟨x, hfix, fun i j h => ?_⟩
  rw [hmod i, hmod j, hit, hit] at h
  have hi := Nat.mod_lt i hm
  have hj := Nat.mod_lt j hm
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · omega
  · have hb : ∀ i, i < m → q ^ i < q ^ m - 1 := by
      intro i hi
      have h2 : q ^ i ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ]; congr 1; omega
      have h4 : 2 ^ 1 ≤ q ^ (m - 1) :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left hq2 (m - 1))
      have h5 := Nat.mul_le_mul_left (q ^ (m - 1)) hq2
      rw [← h3] at h5
      omega
    exact Nat.pow_right_injective hq2 (hx.pow_inj (hb _ hi) (hb _ hj) h)

theorem describe {e q : ℕ} (he : 0 < e) (hq : q = p ^ e) {M : Type} (G : M → M) (S : Set M) (hS : S.Finite) :
    Describable p q G S ↔ ∀ v ∈ S, ∃ m, 0 < m ∧ G^[m] v = v := by
  constructor
  · rintro ⟨rule, hr, h⟩ v hv
    obtain ⟨s, hs⟩ := h v hv
    obtain ⟨m, hm, h1⟩ := msg_period hq s
    refine ⟨m, hm, ?_⟩
    have := nat_iter hr m s
    rw [h1, hs] at this
    simpa using this.symm
  · intro h
    choose! per hper hfix using h
    let P := ∏ v ∈ hS.toFinset, per v
    have hP : 0 < P := Finset.prod_pos fun v hv => hper v (hS.mem_toFinset.1 hv)
    have hPf : ∀ v ∈ S, G^[P] v = v := by
      intro v hv
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem per (hS.mem_toFinset.2 hv)
      change G^[∏ v ∈ hS.toFinset, per v] v = v
      rw [hc, iterate_mul]; exact iterate_fixed (hfix v hv) c
    obtain ⟨x, hx, hxi⟩ := exists_elt (p := p) he hq hP
    haveI := hS.to_subtype
    haveI : Countable S := Finite.to_countable
    obtain ⟨ix, hix⟩ := Set.countable_iff_exists_injOn.1 hS.countable
    let fx := fun x : Fbar p => x ^ q
    let msg : ℕ → M → Message p := fun i v => fx^[i] x :: List.replicate (ix v) 0
    have hGm : ∀ v ∈ S, ∀ i, G^[i] v = G^[i % P] v := by
      intro v hv i
      conv_lhs => rw [← Nat.mod_add_div i P, iterate_add_apply, iterate_mul]
      rw [iterate_fixed (hPf v hv)]
    have huniq : ∀ i j v w, v ∈ S → w ∈ S → msg i v = msg j w → G^[i] v = G^[j] w := by
      intro i j v w hv hw h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have h3 := congrArg List.length h2
      rw [List.length_replicate, List.length_replicate] at h3
      obtain rfl := hix hv hw h3
      rw [hGm v hv i, hGm v hv j, hxi i j h1]
    have hfm : ∀ i v, frob q (msg i v) = msg (i + 1) v := by
      intro i v
      have h0 : (0 : Fbar p) ^ q = 0 := zero_pow (by rw [hq]; exact (pow_pos hp.out.pos e).ne')
      simp only [msg, frob, List.map_cons, List.map_replicate, h0, iterate_succ_apply', fx]
    have hfinj : Injective (frob q : Message p → Message p) := List.map_injective_iff.2 (qinj hq)
    classical
    let rule : Message p → Option M := fun s =>
      if h : ∃ i v, v ∈ S ∧ s = msg i v then some (G^[h.choose] h.choose_spec.choose) else none
    have hrule : ∀ i v, v ∈ S → rule (msg i v) = some (G^[i] v) := by
      intro i v hv
      have h : ∃ j w, w ∈ S ∧ msg i v = msg j w := ⟨i, v, hv, rfl⟩
      have hs := h.choose_spec.choose_spec
      change (if h : ∃ j w, w ∈ S ∧ msg i v = msg j w then
        some (G^[h.choose] h.choose_spec.choose) else none) = _
      rw [dif_pos h]
      exact congrArg some (huniq _ _ _ _ hs.1 hv hs.2.symm)
    refine ⟨rule, ?_, fun v hv => ⟨msg 0 v, by rw [hrule 0 v hv]; rfl⟩⟩
    intro s
    by_cases hs : ∃ i v, v ∈ S ∧ s = msg i v
    · obtain ⟨i, v, hv, rfl⟩ := hs
      rw [hfm, hrule _ _ hv, hrule _ _ hv, Option.map_some, iterate_succ_apply']
    · have hs' : ¬ ∃ i v, v ∈ S ∧ frob q s = msg i v := by
        rintro ⟨i, v, hv, h⟩
        refine hs ⟨i + (P - 1), v, hv, hfinj ?_⟩
        rw [h, hfm]
        have : i + (P - 1) + 1 = i + P := by omega
        simp only [msg, this, iterate_add_apply]
        rw [show fx^[P] x = x from hx]
      change (if h : _ then _ else none) = Option.map G (if h : _ then _ else none)
      rw [dif_neg hs', dif_neg hs]; rfl

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem tw_iter {q : ℕ} (j : ℕ) (F : Module.End K V) (m : ℕ) (v : V) :
    (twist q j F)^[m] v = ((q : K) ^ (j * m))⁻¹ • (F ^ m) v := by
  rw [← Module.End.pow_apply, twist, smul_pow, LinearMap.smul_apply, inv_pow, pow_mul]

theorem fix_iff {q : ℕ} (hq : 0 < q) (j : ℕ) (F : Module.End K V) (m : ℕ) (v : V) :
    (twist q j F)^[m] v = v ↔ (F ^ m) v = (q : K) ^ (j * m) • v := by
  have h0 : ((q : K) ^ (j * m)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  rw [tw_iter, inv_smul_eq_iff₀ h0]

theorem weight_zero {q w j m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) {F : Module.End K V} (hF : Weight q w F)
    (hw : w ≠ 2 * j) {v : V} (h : (F ^ m) v = (q : K) ^ (j * m) • v) : v = 0 := by
  obtain ⟨P, hP, hz⟩ := hF
  let P' : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  let Q : Polynomial ℚ := Polynomial.X ^ m - Polynomial.C ((q : ℚ) ^ (j * m))
  have hco : IsCoprime P' Q := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro z
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : Polynomial.aeval z P = 0 := by
      rw [← h1]
      simp only [P', Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    have h3 := hz z h1'
    have h4 : z ^ m = (q : ℂ) ^ (j * m) := by
      have : z ^ m - (q : ℂ) ^ (j * m) = 0 := by simpa [Q] using h2
      exact sub_eq_zero.1 this
    have h5 : ‖z‖ ^ m = (q : ℝ) ^ (j * m) := by
      rw [← norm_pow, h4, norm_pow, Complex.norm_natCast]
    have h6 : (q : ℝ) ^ (w * m) = (q : ℝ) ^ (2 * j * m) := by
      rw [pow_mul, ← h3, ← pow_mul, mul_comm 2 m, pow_mul, h5, ← pow_mul]; congr 1; ring
    have h7 : w * m = 2 * j * m := Nat.pow_right_injective hq (by exact_mod_cast h6)
    exact hw (Nat.eq_of_mul_eq_mul_right hm h7)
  obtain ⟨a, b, hab⟩ := hco
  letI : Algebra ℚ K := DivisionRing.toRatAlgebra
  have h1 := congrArg (fun R : Polynomial ℚ => Polynomial.aeval F (R.map (algebraMap ℚ K)) v) hab
  have hP' : P'.map (algebraMap ℚ K) = F.charpoly := by
    rw [← hP]; simp only [P', Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hQ : Polynomial.aeval F (Q.map (algebraMap ℚ K)) v = 0 := by
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_natCast, map_sub, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, h, map_natCast]
    rw [← map_natCast (algebraMap K (Module.End K V)), ← map_pow, Module.algebraMap_end_apply, sub_self]
  simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hP', LinearMap.aeval_self_charpoly,
    mul_zero, LinearMap.add_apply, LinearMap.zero_apply, zero_add, Module.End.mul_apply, hQ, map_zero,
    Polynomial.map_one, map_one, Module.End.one_apply] at h1
  exact h1.symm

theorem main : ∀ (p : ℕ) [Fact p.Prime] (e q : ℕ), 0 < e → q = p ^ e →
    -- one natural rule describes the elements of a finite set S if and only if their Frobenius orbits are finite
    (∀ (M : Type) (G : M → M) (S : Set M), S.Finite →
      (Describable p q G S ↔ ∀ v ∈ S, ∃ m, 0 < m ∧ G^[m] v = v)) ∧
    -- cohomology with finite coefficients: everything can be described
    (∀ (M : Type) [Finite M] (G : M → M), Function.Bijective G → Describable p q G Set.univ) ∧
    -- cohomology with coefficients in a field of characteristic zero, in degree w
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : Module.End K V) (w : ℕ), Weight q w F →
      -- away from the middle twist only the zero class can be described
      (∀ (j : ℕ) (v : V), w ≠ 2 * j → Describable p q (twist q j F) {v} → v = 0) ∧
      -- a basis can be described if and only if a power of Frobenius is the scalar by which it acts on algebraic cycles
      (∀ j : ℕ, (∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
          Describable p q (twist q j F) (Set.range b)) ↔
        ∃ m, 0 < m ∧ F ^ m = (q : K) ^ (j * m) • (1 : Module.End K V))) := by
  intro p _ e q he hq
  have hq2 : 2 ≤ q := by
    rw [hq]; exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  refine ⟨fun M G S hS => describe he hq G S hS, ?_, ?_⟩
  · intro M _ G hG
    rw [describe he hq G _ Set.finite_univ]
    intro v _
    have := hG.injective.mem_periodicPts v
    obtain ⟨m, hm, h⟩ := this
    exact ⟨m, hm, h⟩
  · intro K V _ _ _ _ _ F w hF
    refine ⟨fun j v hw hd => ?_, fun j => ⟨?_, ?_⟩⟩
    · obtain ⟨m, hm, h⟩ := (describe he hq _ _ (Set.finite_singleton v)).1 hd v rfl
      exact weight_zero hq2 hm hF hw ((fix_iff (by omega) j F m v).1 h)
    · rintro ⟨b, hb⟩
      have h := (describe he hq _ _ (Set.finite_range b)).1 hb
      have h' : ∀ i, ∃ m, 0 < m ∧ (twist q j F)^[m] (b i) = b i := fun i => h _ ⟨i, rfl⟩
      choose per hper hfix using h'
      refine ⟨∏ i, per i, Finset.prod_pos fun i _ => hper i, b.ext fun i => ?_⟩
      rw [LinearMap.smul_apply, Module.End.one_apply, ← fix_iff (by omega)]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem per (Finset.mem_univ i)
      rw [hc, iterate_mul]; exact iterate_fixed (hfix i) c
    · rintro ⟨m, hm, h⟩
      refine ⟨Module.finBasis K V, (describe he hq _ _ (Set.finite_range _)).2 ?_⟩
      intro v _
      refine ⟨m, hm, (fix_iff (by omega) j F m v).2 ?_⟩
      rw [h, LinearMap.smul_apply, Module.End.one_apply]

end OMA.P_mo_368867

theorem OMA.solution : type_of% @OMA.S_mo_368867.main := by
  exact OMA.P_mo_368867.main
