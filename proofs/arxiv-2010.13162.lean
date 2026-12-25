import OMAStatements.S_arxiv_2010_13162

open OMA.S_arxiv_2010_13162

namespace OMA.P_arxiv_2010_13162

open Equiv Equiv.Perm

theorem writhe_append {n} (u v : BraidWord n) :
    writhe (u ++ v) = writhe u + writhe v := by simp [writhe]

theorem writhe_bound {n} (w : BraidWord n) :
    writhe w ≤ (w.length : ℤ) ∧ (writhe w = (w.length : ℤ) ↔ isPositive w) := by
  induction w with
  | nil => simp [writhe, isPositive]
  | cons e w ih =>
    have he : writhe (e :: w) = (if e.2 then 1 else -1) + writhe w := rfl
    rw [he, List.length_cons, Nat.cast_succ]
    have hp : isPositive (e :: w) ↔ e.2 = true ∧ isPositive w := by
      simp [isPositive, or_imp, forall_and]
    rw [hp, ← ih.2]
    cases h : e.2 <;> simp [h] <;> omega

theorem perm_append {n} (u v : BraidWord n) :
    braidPerm n (u ++ v) = braidPerm n u * braidPerm n v := by
  induction u with
  | nil => simp [braidPerm]
  | cons e u ih =>
    change adjSwap e.1 * braidPerm n (u ++ v) =
      (adjSwap e.1 * braidPerm n u) * braidPerm n v
    rw [ih, mul_assoc]

theorem orbit_setoid {α : Type} (σ : Perm α) :
    MulAction.orbitRel (Subgroup.zpowers σ) α = SameCycle.setoid σ := by
  ext x y
  change (∃ g : Subgroup.zpowers σ, (g.val : Perm α) y = x) ↔ σ.SameCycle x y
  rw [sameCycle_comm]
  constructor
  · rintro ⟨⟨g, ⟨k, rfl⟩⟩, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨⟨σ ^ k, ⟨k, rfl⟩⟩, h⟩

theorem components_comm {n} (u v : BraidWord n) :
    numComponents n (u ++ v) = numComponents n (v ++ u) := by
  classical
  unfold numComponents
  rw [perm_append, perm_append, orbit_setoid, orbit_setoid]
  let a := braidPerm n u
  let b := braidPerm n v
  change Nat.card (Quotient (SameCycle.setoid (a * b))) =
    Nat.card (Quotient (SameCycle.setoid (b * a)))
  refine Nat.card_congr (Quotient.congr b fun x y => ?_)
  change (a * b).SameCycle x y ↔ (b * a).SameCycle (b x) (b y)
  have h : b * (a * b) * b⁻¹ = b * a := by simp [mul_assoc]
  rw [← h, sameCycle_conj]
  simp

theorem lift_apply {n} (w : BraidWord n) (x : Fin n) :
    braidPerm (n + 1) (liftWord n w) x.castSucc = (braidPerm n w x).castSucc := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change adjSwap (n := n + 1) ⟨e.1.val, by have := e.1.isLt; omega⟩
        (braidPerm (n + 1) (liftWord n w) x.castSucc) =
      (adjSwap e.1 (braidPerm n w x)).castSucc
    rw [ih]
    symm
    exact Fin.castSucc_injective _ |>.map_swap _ _ _

theorem lift_last {n} (w : BraidWord n) :
    braidPerm (n + 1) (liftWord n w) (Fin.last n) = Fin.last n := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change adjSwap (n := n + 1) ⟨e.1.val, by have := e.1.isLt; omega⟩
      (braidPerm (n + 1) (liftWord n w) (Fin.last n)) = Fin.last n
    rw [ih]
    apply swap_apply_of_ne_of_ne <;> intro h <;>
      have hh := congrArg Fin.val h <;> have := e.1.isLt <;> simp at hh <;> omega

theorem map_cycles {α β : Type} [Finite α] (σ : Perm α) (f : α → β)
    (h : ∀ x, f (σ x) = f x) {x y} (hxy : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  rw [← hk]
  clear hk hxy y
  induction k with
  | zero => rfl
  | succ k ih => simpa only [pow_succ', mul_apply, h] using ih

theorem components_stab {n} (hn : 1 ≤ n) (w : BraidWord n) (s : Bool) :
    numComponents (n + 1) ((⟨n - 1, by omega⟩, s) :: liftWord n w) =
    numComponents n w := by
  classical
  let a : Fin n := ⟨n - 1, by omega⟩
  let σ := braidPerm n w
  let τ := swap a.castSucc (Fin.last n) * braidPerm (n + 1) (liftWord n w)
  have hs : adjSwap (n := n+1) ⟨n-1, by omega⟩ = swap a.castSucc (Fin.last n) := by
    unfold adjSwap
    congr 1
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  unfold numComponents
  change Nat.card (Quotient (MulAction.orbitRel
    (Subgroup.zpowers (adjSwap (n := n+1) ⟨n-1, by omega⟩ * braidPerm (n+1) (liftWord n w)))
    (Fin (n+1)))) = Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)))
  rw [hs, orbit_setoid, orbit_setoid]
  change Nat.card (Quotient (SameCycle.setoid τ)) = Nat.card (Quotient (SameCycle.setoid σ))
  let g : Fin (n + 1) → Fin n := Fin.lastCases a id
  have ht : τ (Fin.last n) = a.castSucc := by
    simp [τ, mul_apply, lift_last]
  have hstep (x : Fin n) : τ x.castSucc =
      if σ x = a then Fin.last n else (σ x).castSucc := by
    simp only [τ, mul_apply, lift_apply, σ]
    split_ifs with h
    · rw [h, swap_apply_left]
    · exact swap_apply_of_ne_of_ne (fun he => h (Fin.castSucc_injective _ he))
        (Fin.castSucc_lt_last _).ne
  let A := SameCycle.setoid σ
  let B := SameCycle.setoid τ
  let f₁ : Quotient B → Quotient A := Quotient.lift (fun x => Quotient.mk A (g x))
    (fun x y h => map_cycles τ (fun u => Quotient.mk A (g u)) (fun z => by
      refine Fin.lastCases ?_ (fun t => ?_) z
      · simp [ht, g]
      · rw [hstep]
        split_ifs with h
        · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
          apply Quotient.sound
          change σ.SameCycle a t
          rw [← h]
          exact ((SameCycle.rfl (f := σ) (x := t)).apply_right).symm
        · simp only [g, Fin.lastCases_castSucc, id_eq]
          apply Quotient.sound
          exact ((SameCycle.rfl (f := σ) (x := t)).apply_right).symm) h)
  let f₂ : Quotient A → Quotient B := Quotient.lift (fun x => Quotient.mk B x.castSucc)
    (fun x y h => map_cycles σ (fun u => Quotient.mk B u.castSucc) (fun z => by
      have hz : τ.SameCycle z.castSucc (τ z.castSucc) := SameCycle.rfl.apply_right
      rw [hstep] at hz
      apply Quotient.sound
      split_ifs at hz with he
      · rw [he, ← ht]
        exact hz.apply_right.symm
      · exact hz.symm) h)
  refine Nat.card_congr ⟨f₁, f₂, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
      refine Fin.lastCases ?_ (fun t => ?_) z
      · change Quotient.mk B (g (Fin.last n)).castSucc = Quotient.mk B (Fin.last n)
        apply Quotient.sound
        change τ.SameCycle (g (Fin.last n)).castSucc (Fin.last n)
        rw [show g (Fin.last n) = a by simp [g], ← ht]
        exact SameCycle.rfl.apply_left
      · change Quotient.mk B (g t.castSucc).castSucc = Quotient.mk B t.castSucc
        simp [g]
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
      change Quotient.mk A (g z.castSucc) = Quotient.mk A z
      simp [g]

theorem cycleRange_step {n k : ℕ} (hk : k + 1 < n) :
    Fin.cycleRange (⟨k, by omega⟩ : Fin n) *
        swap (⟨k, by omega⟩ : Fin n) ⟨k+1, hk⟩ =
      Fin.cycleRange (⟨k+1, hk⟩ : Fin n) := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := ⟨k+1, hk⟩
  haveI : NeZero n := ⟨by omega⟩
  have hij : i < j := by exact Nat.lt_succ_self k
  apply Equiv.ext
  intro x
  change Fin.cycleRange i (swap i j x) = Fin.cycleRange j x
  by_cases hxi : x = i
  · subst x
    rw [swap_apply_left, Fin.cycleRange_of_gt hij, Fin.cycleRange_of_lt hij]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' hk]
  by_cases hxj : x = j
  · subst x
    simp
  rw [swap_apply_of_ne_of_ne hxi hxj]
  by_cases hx : x < i
  · rw [Fin.cycleRange_of_lt hx, Fin.cycleRange_of_lt (hx.trans hij)]
  · have hx' : j < x := by
      simp only [Fin.lt_def, i, j] at hx ⊢
      have h1 : x.val ≠ k := fun he => hxi (Fin.ext he)
      have h2 : x.val ≠ k + 1 := fun he => hxj (Fin.ext he)
      omega
    rw [Fin.cycleRange_of_gt (hij.trans hx'), Fin.cycleRange_of_gt hx']

theorem prefix_perm {n k : ℕ} (hk : k < n) (hb : k ≤ n - 1) :
    braidPerm n ((List.finRange k).map (fun i => (⟨i.val, by have := i.isLt; omega⟩, true))) =
      Fin.cycleRange (⟨k, hk⟩ : Fin n) := by
  induction k with
  | zero => simp [braidPerm]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, perm_append]
    rw [List.map_map]
    change braidPerm n ((List.finRange k).map (fun i => (⟨i.val, by have := i.isLt; omega⟩, true))) *
        (swap (⟨k, by omega⟩ : Fin n) ⟨k+1,hk⟩ * 1) = _
    rw [ih (by omega) (by omega), mul_one, cycleRange_step]

theorem torus_rotate {p : ℕ} (hp : 1 ≤ p) :
    braidPerm p (torusStep p) = finRotate p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [← Fin.cycleRange_last n]
  exact prefix_perm (n := n+1) (k := n) (Nat.lt_succ_self n) (by omega)

theorem torus_power {p q : ℕ} (hp : 1 ≤ p) :
    braidPerm p (torusBraid p q) = finRotate p ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change braidPerm p (torusStep p ++ torusBraid p q) = _
    rw [perm_append, ih, torus_rotate hp, pow_succ']

theorem rotate_pow {p : ℕ} [NeZero p] (k : ℕ) (x : Fin p) :
    (finRotate p ^ k) x = x + Fin.ofNat p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply, finRotate_apply, ih, add_assoc]
    congr 1
    change Fin.ofNat p k + Fin.ofNat p 1 = Fin.ofNat p (k+1)
    apply Fin.ext
    simp [Fin.add_def]

theorem rotate_order {p : ℕ} [NeZero p] : orderOf (finRotate p) = p := by
  refine (orderOf_eq_iff (NeZero.pos p)).2 ⟨?_, ?_⟩
  · ext x
    simp [rotate_pow]
  · intro m hmp hm he
    have h := congrArg (fun f : Perm (Fin p) => (f 0).val) he
    simp [rotate_pow, Nat.mod_eq_of_lt hmp] at h
    omega

theorem torus_components {p q : ℕ} (hp : 1 ≤ p) :
    numComponents p (torusBraid p q) = Nat.gcd p q := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  unfold numComponents
  rw [torus_power hp]
  let σ := finRotate p ^ q
  let G := Subgroup.zpowers σ
  let Q := MulAction.orbitRel.Quotient G (Fin p)
  have free (x : Fin p) (g h : G) (he : g • x = h • x) : g = h := by
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr g.prop
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr h.prop
    change σ ^ i = (g : Perm (Fin p)) at hi
    change σ ^ j = (h : Perm (Fin p)) at hj
    rw [show σ = finRotate p ^ q by rfl, ← pow_mul] at hi hj
    change (g : Perm (Fin p)) x = (h : Perm (Fin p)) x at he
    rw [← hi, ← hj, rotate_pow, rotate_pow, add_right_inj] at he
    apply Subtype.ext
    rw [← hi, ← hj]
    apply Equiv.ext
    intro y
    rw [rotate_pow, rotate_pow, he]
  let e (o : Q) : G ≃ o.orbit := by
    let f : G → o.orbit := fun g => ⟨g • o.out, by
      rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq']
      exact MulAction.mem_orbit _ _⟩
    refine Equiv.ofBijective f ⟨fun g h he => free _ g h (congrArg Subtype.val he), ?_⟩
    intro x
    have hx : x.val ∈ MulAction.orbit G o.out :=
      (MulAction.orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq') ▸ x.prop
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, Subtype.ext hg⟩
  have hc := Nat.card_congr ((MulAction.selfEquivSigmaOrbits' G (Fin p)).trans
    ((Equiv.sigmaCongrRight fun o => (e o).symm).trans (Equiv.sigmaEquivProd Q G)))
  rw [Nat.card_fin, Nat.card_prod] at hc
  change Nat.card Q = Nat.gcd p q
  have hg : Nat.card G = p / Nat.gcd p q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_pow, rotate_order]
  have hG : 0 < Nat.card G := by rw [Nat.card_zpowers]; exact orderOf_pos σ
  apply Nat.eq_of_mul_eq_mul_right hG
  rw [← hc, hg, Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)]

end OMA.P_arxiv_2010_13162

open OMA.P_arxiv_2010_13162

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13162.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n w
    have h := writhe_bound w
    unfold selfLinking canonicalSeifertChi
    exact ⟨by omega, (show writhe w - (n : ℤ) = -((n : ℤ) - w.length) ↔
      writhe w = (w.length : ℤ) by omega).trans h.2⟩
  · intro n hn w
    have hl : writhe (liftWord n w) = writhe w := by simp [liftWord, writhe, List.map_map, Function.comp_def]
    refine ⟨?_, ?_, ?_, components_stab hn w true, components_stab hn w false⟩
    · unfold selfLinking posStabilize
      change 1 + writhe (liftWord n w) - (↑(n+1) : ℤ) = _
      omega
    · unfold selfLinking negStabilize
      change -1 + writhe (liftWord n w) - (↑(n+1) : ℤ) = _
      omega
    · simp [canonicalSeifertChi, posStabilize, liftWord]
  · intro n u v
    exact ⟨by simp [selfLinking, writhe_append, add_comm], components_comm u v⟩
  · intro n m hn hm u v
    have h : writhe (braidConnectSum n m hn hm u v) = writhe u + writhe v := by
      simp [braidConnectSum, writhe_append, writhe, List.map_map, Function.comp_def]
    constructor
    · unfold selfLinking
      rw [h]
      omega
    · simp only [canonicalSeifertChi, braidConnectSum, List.length_append, List.length_map]
      omega
  · intro p q hp
    have hpos : isPositive (torusBraid p q) := by
      intro e he
      simp only [torusBraid, List.mem_flatten, List.mem_replicate] at he
      obtain ⟨_, ⟨_, rfl⟩, he⟩ := he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      rfl
    have hlen : (torusBraid p q).length = q * (p - 1) := by
      simp [torusBraid, torusStep]
    have hw := (writhe_bound (torusBraid p q)).2.mpr hpos
    have hc : ((torusBraid p q).length : ℤ) = q * ((p : ℤ) - 1) := by
      rw [hlen, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
    have hsl : selfLinking p (torusBraid p q) = (p : ℤ) * q - p - q := by
      rw [selfLinking, hw, hc]
      ring
    have hchi : canonicalSeifertChi p (torusBraid p q) = (p : ℤ) + q - p * q := by
      rw [canonicalSeifertChi, hc]
      ring
    refine ⟨hpos, hsl, hchi, torus_components hp, ?_, ?_⟩
    · rw [hsl, hchi]
      omega
    · intro g hq h
      rw [hsl] at h
      zify [hp, hq]
      nlinarith
