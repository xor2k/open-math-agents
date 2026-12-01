import OMAStatements.S_mo_365003

/-!
For $t = 2$, label each vertex by a word over an alphabet of size 16 and forbid an
edge whenever both endpoint labels are zero in some shared coordinate. An exponential
moment shows that any sufficiently large balanced pair has a coordinate with many
zeros on both sides. A union bound for uniform samples of a prescribed number of
allowed edges makes every smaller balanced pair above a fixed size too sparse.
-/

open Finset
open scoped BigOperators

namespace OMA_mo_365003

open OMA.S_mo_365003 (crossEdges)

private lemma choose_bound (n k : ℕ) (hk : k ≠ 0) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (show 0 ≤ (k : ℝ) by positivity) k
  rw [← mul_one (k : ℝ), Real.exp_nat_mul, mul_one] at h
  calc
    (n.choose k : ℝ) ≤ (n : ℝ)^k / k.factorial := Nat.choose_le_pow_div k n
    _ ≤ (Real.exp 1 * n / k)^k := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hf (pow_pos hp _)]
      rw [div_le_iff₀ hf] at h
      nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg n) k)]

private lemma choose_ratio (s m r : ℕ) (hr : r ≤ m) (hm : m ≤ s) :
    ((s-r).choose (m-r) : ℝ) ≤ (s.choose m : ℝ) * ((m : ℝ) / s)^r := by
  induction r generalizing s m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases s with
      | zero => omega
      | succ s =>
        have hrs : r ≤ m := by omega
        have hms : m ≤ s := by omega
        have hs : (0 : ℝ) < (s+1 : ℕ) := by positivity
        have hm' : (0 : ℝ) < (m+1 : ℕ) := by positivity
        have hratio : (m : ℝ) / s ≤ ((m+1 : ℕ) : ℝ) / (s+1 : ℕ) := by
          by_cases h : s = 0
          · simp [h]; positivity
          · rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h) hs]
            push_cast
            have : (m : ℝ) ≤ s := by exact_mod_cast hms
            nlinarith
        have hchoose : (s.choose m : ℝ) =
            ((s+1).choose (m+1) : ℝ) * (((m+1 : ℕ) : ℝ) / (s+1 : ℕ)) := by
          rw [← mul_div_assoc]
          apply (eq_div_iff (ne_of_gt hs)).2
          exact_mod_cast (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq s m)
        simp only [Nat.succ_sub_succ_eq_sub]
        calc
          _ ≤ (s.choose m : ℝ) * ((m : ℝ) / s)^r := ih s m hrs hms
          _ ≤ (s.choose m : ℝ) * (((m+1 : ℕ) : ℝ) / (s+1 : ℕ))^r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
          _ = _ := by rw [hchoose, pow_succ']; ring

private lemma containing_bound {E : Type*} [DecidableEq E] (S T : Finset E)
    (m : ℕ) (hm : m ≤ S.card) (hT : T ⊆ S) :
    ((S.powersetCard m).filter (T ⊆ ·)).card ≤
      (S.card.choose m : ℝ) * ((m : ℝ) / S.card)^T.card := by
  by_cases hr : T.card ≤ m
  · rw [card_filter_powersetCard_subset T S m hT hr]
    exact choose_ratio _ _ _ hr hm
  · have h : (S.powersetCard m).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro U hU
      have hh := card_le_card (mem_filter.1 hU).2
      rw [(mem_powersetCard.1 (mem_filter.1 hU).1).2] at hh
      exact hr hh
    rw [h, card_empty, Nat.cast_zero]
    positivity


/-- A union bound over rectangles and sets of prescribed edges. -/
private lemma sparse_sample {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (S : Finset E) (m : ℕ) (hm : m ≤ S.card)
    (I : Finset ℕ) (hI : I ⊆ Ico 1 (Fintype.card V + 1)) (r : ℕ → ℕ)
    (W : Finset V → Finset V → Finset E)
    (hWS : ∀ A B, W A B ⊆ S)
    (hWcard : ∀ A B, (W A B).card ≤ 2 * A.card * B.card)
    (hprob : ∀ k ∈ I, ((Fintype.card V).choose k : ℝ)^2 *
      ((2*k*k).choose (r k) : ℝ) * ((m : ℝ) / S.card)^(r k) ≤ (1/4 : ℝ)^k) :
    ∃ U ∈ S.powersetCard m, ∀ k ∈ I, ∀ A B : Finset V,
      A.card = k → B.card = k → (U ∩ W A B).card < r k := by
  classical
  let R (k : ℕ) := (univ : Finset V).powersetCard k
  let H (T : Finset E) := (S.powersetCard m).filter (T ⊆ ·)
  let BadAB (k : ℕ) (AB : Finset V × Finset V) :=
    ((W AB.1 AB.2).powersetCard (r k)).biUnion H
  let Bad (k : ℕ) := ((R k) ×ˢ (R k)).biUnion (BadAB k)
  let AllBad := I.biUnion Bad
  let M : ℝ := S.card.choose m
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let p : ℝ := (m : ℝ) / S.card
  have hAB (k : ℕ) (AB : Finset V × Finset V) (hk : AB ∈ R k ×ˢ R k) :
      ((BadAB k AB).card : ℝ) ≤ ((2*k*k).choose (r k) : ℝ) * (M * p^(r k)) := by
    have ha := (mem_powersetCard.1 (mem_product.1 hk).1).2
    have hb := (mem_powersetCard.1 (mem_product.1 hk).2).2
    have hw := hWcard AB.1 AB.2
    rw [ha, hb] at hw
    calc
      _ ≤ ∑ T ∈ (W AB.1 AB.2).powersetCard (r k), ((H T).card : ℝ) := by
        exact_mod_cast (card_biUnion_le : (BadAB k AB).card ≤ _)
      _ ≤ ∑ _T ∈ (W AB.1 AB.2).powersetCard (r k), M * p^(r k) := by
        apply sum_le_sum
        intro T hT
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hT
        simpa [H, M, p, hcard] using containing_bound S T m hm (hsub.trans (hWS _ _))
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, card_powersetCard]
        gcongr
  have hBad (k : ℕ) (hk : k ∈ I) : ((Bad k).card : ℝ) ≤ M * (1/4 : ℝ)^k := by
    calc
      _ ≤ ∑ AB ∈ R k ×ˢ R k, ((BadAB k AB).card : ℝ) := by
        exact_mod_cast (card_biUnion_le : (Bad k).card ≤ _)
      _ ≤ ∑ _AB ∈ R k ×ˢ R k, ((2*k*k).choose (r k) : ℝ) * (M * p^(r k)) :=
        sum_le_sum (hAB k)
      _ = M * (((Fintype.card V).choose k : ℝ)^2 *
          ((2*k*k).choose (r k) : ℝ) * p^(r k)) := by
        simp only [sum_const, nsmul_eq_mul, card_product, R, card_powersetCard, card_univ,
          Nat.cast_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprob k hk) hM.le
  have hsum : ∑ k ∈ I, (1/4 : ℝ)^k ≤ 1/3 := by
    calc
      _ ≤ ∑ k ∈ Ico 1 (Fintype.card V + 1), (1/4 : ℝ)^k :=
        sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)
      _ ≤ _ := by
        have hh := (geom_sum_Ico_le_of_lt_one (m := 1) (n := Fintype.card V + 1)
          (x := (1/4 : ℝ)) (by norm_num) (by norm_num))
        norm_num at hh ⊢
        exact hh
  have hAll : (AllBad.card : ℝ) < M := by
    calc
      _ ≤ ∑ k ∈ I, ((Bad k).card : ℝ) := by
        exact_mod_cast (card_biUnion_le : AllBad.card ≤ _)
      _ ≤ ∑ k ∈ I, M * (1/4 : ℝ)^k := sum_le_sum hBad
      _ = M * (∑ k ∈ I, (1/4 : ℝ)^k) := by rw [mul_sum]
      _ ≤ M * (1/3) := mul_le_mul_of_nonneg_left hsum hM.le
      _ < M := by linarith
  have hc : AllBad.card < (S.powersetCard m).card := by
    rw [card_powersetCard]
    exact Nat.cast_lt.mp hAll
  obtain ⟨U, hU, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨U, hU, ?_⟩
  intro k hk A B ha hb
  by_contra! h
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
  apply hnot
  apply mem_biUnion.2
  refine ⟨k, hk, mem_biUnion.2 ⟨(A,B), ?_, mem_biUnion.2 ⟨T, ?_, ?_⟩⟩⟩
  · simp [R, ha, hb]
  · exact mem_powersetCard.2 ⟨hT.trans inter_subset_right, hTc⟩
  · exact mem_filter.2 ⟨hU, hT.trans inter_subset_left⟩


private lemma rectangle_bound (n k r L : ℕ) {D H u p : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hD : 0 < D) (_hH : 0 ≤ H) (hu : 0 < u)
    (hp : 0 ≤ p) (hpn : p ≤ H / Real.sqrt n)
    (hsize : (k : ℝ) ≤ u^2 * n)
    (hscale : 2 * Real.exp 1 * H * u ≤ D / 2)
    (hL : (Real.exp 1 / u^2)^2 * (1/2 : ℝ)^L ≤ 1/4)
    (hr : D * k * Real.sqrt k ≤ r) (hrL : (4+L)*k ≤ r) :
    (n.choose k : ℝ)^2 * ((2*k*k).choose r : ℝ) * p^r ≤ (1/4 : ℝ)^k := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr' : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hr)
  have hsn := Real.sqrt_pos.2 hn'
  have hsk := Real.sqrt_pos.2 hk'
  let x := Real.sqrt (k : ℝ) / (u * Real.sqrt n)
  let a := Real.exp 1 * n / k
  let b := Real.exp 1 * (2*k*k : ℕ) / r * p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hu hsn)).2
    rw [one_mul, ← Real.sqrt_sq hu.le, ← Real.sqrt_mul (sq_nonneg u)]
    exact Real.sqrt_le_sqrt hsize
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbs : b ≤ x/2 := by
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr'
    have h₁ : b ≤ Real.exp 1 * ((2 : ℝ)*k*k) / (D*k*Real.sqrt k) *
        (H / Real.sqrt n) := by
      dsimp [b]
      push_cast
      gcongr
    have h₂ : Real.exp 1 * ((2 : ℝ)*k*k) / (D*k*Real.sqrt k) *
        (H / Real.sqrt n) = (2 * Real.exp 1 * H * u / D) * x := by
      dsimp [x]
      field_simp
      rw [Real.sq_sqrt hk'.le]
    calc
      b ≤ _ := h₁
      _ = _ := h₂
      _ ≤ (1/2 : ℝ) * x := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hD).2 (by linarith only [hscale])) hx
      _ = _ := by ring
  have hb1 : b ≤ 1/2 := hbs.trans (by linarith only [hx1])
  have hcancel : a^2 * x^4 = (Real.exp 1 / u^2)^2 := by
    have hx2 : x^2 = (k : ℝ) / (u^2 * n) := by
      dsimp [x]
      rw [div_pow, mul_pow, Real.sq_sqrt hk'.le, Real.sq_sqrt hn'.le]
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul x, hx2]
    dsimp [a]
    field_simp
  have hpow : b^r ≤ (x^4 * (1/2 : ℝ)^L)^k := by
    calc
      _ ≤ b^((4+L)*k) := pow_le_pow_of_le_one hb (by linarith only [hb1]) hrL
      _ = (b^4 * b^L)^k := by rw [pow_mul, pow_add]
      _ ≤ _ := by
        gcongr
        · exact hbs.trans (by linarith only [hx])
  calc
    _ ≤ (a^k)^2 * (Real.exp 1 * (2*k*k : ℕ) / r)^r * p^r := by
      gcongr
      · exact choose_bound n k hk.ne'
      · exact choose_bound _ r hr'.ne'
    _ = (a^2)^k * b^r := by
      dsimp [b]
      rw [mul_pow, ← mul_assoc, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    _ ≤ (a^2)^k * (x^4 * (1/2 : ℝ)^L)^k := by gcongr
    _ = ((Real.exp 1/u^2)^2 * (1/2 : ℝ)^L)^k := by
      rw [← mul_pow, ← mul_assoc, hcancel]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hL _


private abbrev Vertex (d m : ℕ) := (Fin (2*d) → Fin 16) × (Bool × Fin m)

private def marked {d m : ℕ} (A : Finset (Vertex d m)) (i : Fin (2*d)) :=
  A.filter fun v => v.1 i = 0

private lemma card_vertices (d m : ℕ) :
    Fintype.card (Vertex d m) = 16^(2*d) * (2*m) := by
  simp [Vertex]

private lemma total_weight (d m : ℕ) (J : Finset (Fin (2*d))) :
    ∑ v : Vertex d m, Real.exp (∑ i ∈ J, if v.1 i = 0 then -1 else 0) ≤
      (Fintype.card (Vertex d m) : ℝ) * (31/32 : ℝ)^J.card := by
  classical
  let f (i : Fin (2*d)) (a : Fin 16) : ℝ :=
    if i ∈ J then Real.exp (if a = 0 then -1 else 0) else 1
  have hexp : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : ∑ a : Fin 16, Real.exp (if a = 0 then -1 else 0) ≤ 16 * (31/32 : ℝ) := by
    have hc : ((univ : Finset (Fin 16)).erase 0).card = 15 := by simp
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin 16))]
    have hsum : ∑ x ∈ (univ : Finset (Fin 16)).erase 0,
        Real.exp (if x = 0 then -1 else 0) = 15 := by
      rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun x hx => by
        simp [(mem_erase.1 hx).1])]
      simp [hc]
    rw [hsum]
    simp only [ite_true]
    linarith
  have hp (i : Fin (2*d)) :
      ∑ a : Fin 16, f i a ≤ 16 * (if i ∈ J then (31/32 : ℝ) else 1) := by
    by_cases h : i ∈ J
    · simpa [f, h] using hs
    · simp [f, h]
  calc
    _ = ∑ v : Vertex d m, ∏ i : Fin (2*d), f i (v.1 i) := by
      apply sum_congr rfl
      intro v _
      rw [Real.exp_sum]
      symm
      simp [f, prod_ite_mem]
    _ = (2 * (m : ℝ)) * ∏ i : Fin (2*d), ∑ a : Fin 16, f i a := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum]
      simp [Fintype.card_prod, nsmul_eq_mul, mul_comm, Finset.mul_sum]
    _ ≤ (2 * (m : ℝ)) * ∏ i : Fin (2*d), (16 * (if i ∈ J then (31/32 : ℝ) else 1)) := by
      gcongr with i hi
      exact hp i
    _ = _ := by
      rw [prod_mul_distrib]
      simp [prod_ite_mem, div_pow, mul_comm, mul_assoc]

/-- A set with few marked vertices in each of several coordinates is exponentially small. -/
private lemma rare_coordinates {d m : ℕ} (A : Finset (Vertex d m)) (hA : 0 < A.card)
    (J : Finset (Fin (2*d)))
    (hJ : ∀ i ∈ J, ((marked A i).card : ℝ) ≤ (A.card : ℝ) / 256) :
    (A.card : ℝ) ≤ (Fintype.card (Vertex d m) : ℝ) * (248/255 : ℝ)^J.card := by
  classical
  let g (v : Vertex d m) : ℝ := ∑ i ∈ J, if v.1 i = 0 then -1 else 0
  let a : ℝ := A.card
  have ha : 0 < a := Nat.cast_pos.mpr hA
  have hsum : -(J.card : ℝ) * (a / 256) ≤ ∑ v ∈ A, g v := by
    change _ ≤ ∑ v ∈ A, ∑ i ∈ J, if v.1 i = 0 then (-1 : ℝ) else 0
    rw [sum_comm]
    have hinner (i : Fin (2*d)) :
        ∑ v ∈ A, (if v.1 i = 0 then (-1 : ℝ) else 0) = -((marked A i).card : ℝ) := by
      rw [sum_ite]
      simp [marked]
    simp_rw [hinner]
    calc
      _ = ∑ _i ∈ J, -(a / 256) := by simp
      _ ≤ _ := sum_le_sum fun i hi => neg_le_neg (hJ i hi)
  have hjensen := ConvexOn.map_sum_le convexOn_exp
    (t := A) (w := fun _ => a⁻¹) (p := g)
    (fun _ _ => inv_nonneg.mpr ha.le)
    (by rw [sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ ha.ne')
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at hjensen
  have he : (255/256 : ℝ) ≤ Real.exp (-(1/256 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1/256 : ℝ))]
  have hlower : a * (255/256 : ℝ)^J.card ≤ ∑ v ∈ A, Real.exp (g v) := by
    apply (le_inv_mul_iff₀ ha).mp
    calc
      _ ≤ Real.exp (-(1/256 : ℝ))^J.card :=
        pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (-(J.card : ℝ) / 256) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (a⁻¹ * ∑ v ∈ A, g v) := by
        apply Real.exp_le_exp.mpr
        apply (le_inv_mul_iff₀ ha).2
        nlinarith only [hsum]
      _ ≤ _ := hjensen
  have htotal := total_weight d m J
  have hle : a * (255/256 : ℝ)^J.card ≤
      (Fintype.card (Vertex d m) : ℝ) * (31/32 : ℝ)^J.card :=
    hlower.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => Real.exp_nonneg _)).trans htotal)
  have hh := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 255/256) J.card)).2 hle
  rw [mul_div_assoc, ← div_pow] at hh
  rw [show (31/32 : ℝ) / (255/256) = (248/255 : ℝ) by norm_num] at hh
  exact hh

private lemma common_coordinate {d m : ℕ} (A B : Finset (Vertex d m)) (k : ℕ)
    (hk : 0 < k) (ha : A.card = k) (hb : B.card = k)
    (hlarge : (253/256 : ℝ)^(2*d) * Fintype.card (Vertex d m) < k) :
    ∃ i, (k : ℝ)/256 ≤ (marked A i).card ∧ (k : ℝ)/256 ≤ (marked B i).card := by
  classical
  by_contra! h
  let J := (univ : Finset (Fin (2*d))).filter fun i => (k : ℝ)/256 > (marked A i).card
  let L := (univ : Finset (Fin (2*d))).filter fun i => ¬ (k : ℝ)/256 > (marked A i).card
  have hcard : J.card + L.card = 2*d := by
    simpa [J, L] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*d))))
        (fun i => (k : ℝ)/256 > (marked A i).card)
  have hd : d ≤ J.card ∨ d ≤ L.card := by omega
  have hbound {s : ℕ} (hs : d ≤ s) :
      (248/255 : ℝ)^s ≤ (253/256 : ℝ)^(2*d) := by
    calc
      _ ≤ (248/255 : ℝ)^d := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ ≤ ((253/256 : ℝ)^2)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by rw [pow_mul]
  rcases hd with hJ | hL
  · have hsmall := rare_coordinates A (ha ▸ hk) J (fun i hi => by
      rw [ha]
      exact (mem_filter.1 hi).2.le)
    rw [ha] at hsmall
    exact hlarge.not_ge (hsmall.trans (by rw [mul_comm]; gcongr; exact hbound hJ))
  · have hsmall := rare_coordinates B (hb ▸ hk) L (fun i hi => by
      rw [hb]
      exact (h i (le_of_not_gt (mem_filter.1 hi).2)).le)
    rw [hb] at hsmall
    exact hlarge.not_ge (hsmall.trans (by rw [mul_comm]; gcongr; exact hbound hL))


private def supported {d m : ℕ} (p : Vertex d m × Vertex d m) : Prop :=
  p.1.2.1 = false ∧ p.2.2.1 = true ∧ ∀ i, ¬ (p.1.1 i = 0 ∧ p.2.1 i = 0)

private noncomputable def support (d m : ℕ) : Finset (Vertex d m × Vertex d m) :=
  open Classical in univ.filter supported

private lemma mem_support {d m : ℕ} {p : Vertex d m × Vertex d m} :
    p ∈ support d m ↔ supported p := by
  classical
  simp [support]

private lemma support_card (d m : ℕ) : (support d m).card = 255^(2*d) * m^2 := by
  classical
  let P := {p : Fin 16 × Fin 16 // p ≠ (0,0)}
  have hP : Fintype.card P = 255 := by
    change Fintype.card {p : Fin 16 × Fin 16 // ¬ p = (0,0)} = _
    rw [Fintype.card_subtype_compl]
    simp
  let e : {p // p ∈ support d m} ≃ (Fin (2*d) → P) × (Fin m × Fin m) :=
    { toFun := fun p => (fun i => ⟨(p.1.1.1 i, p.1.2.1 i), by
          intro h
          exact (mem_support.1 p.2).2.2 i
            ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩,
        (p.1.1.2.2, p.1.2.2.2))
      invFun := fun p => ⟨((fun i => (p.1 i).1.1, (false,p.2.1)),
          (fun i => (p.1 i).1.2, (true,p.2.2))), mem_support.2 ⟨rfl,rfl,fun i h =>
            (p.1 i).2 (Prod.ext h.1 h.2)⟩⟩
      left_inv := fun p => by
        obtain ⟨ha,hb,_⟩ := mem_support.1 p.2
        apply Subtype.ext
        exact Prod.ext (Prod.ext rfl (Prod.ext ha.symm rfl))
          (Prod.ext rfl (Prod.ext hb.symm rfl))
      right_inv := fun p => by
        apply Prod.ext _ rfl
        funext i
        exact Subtype.ext (Prod.ext rfl rfl) }
  simpa [Fintype.card_prod, Fintype.card_pi_const, hP, pow_two] using Fintype.card_congr e

private noncomputable def rectangle {d m : ℕ} (A B : Finset (Vertex d m)) :=
  open Classical in (support d m).filter fun p =>
    (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)

private lemma rectangle_card {d m : ℕ} (A B : Finset (Vertex d m)) :
    (rectangle A B).card ≤ 2 * A.card * B.card := by
  classical
  have h : rectangle A B ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    intro p hp
    simpa only [mem_union, mem_product] using (mem_filter.1 hp).2
  calc
    _ ≤ _ := card_le_card h
    _ ≤ (A ×ˢ B).card + (B ×ˢ A).card := card_union_le _ _
    _ = _ := by simp only [card_product]; ring

private def sampledGraph {d m n : ℕ} (e : Fin n ≃ Vertex d m)
    (U : Finset (Vertex d m × Vertex d m)) (hU : U ⊆ support d m) :
    SimpleGraph (Fin n) where
  Adj x y := (e x, e y) ∈ U ∨ (e y, e x) ∈ U
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    have hh := mem_support.1 (hU (h.elim id id))
    have hfalse := hh.1
    have htrue := hh.2.1
    rw [hfalse] at htrue
    cases htrue⟩

private lemma sampled_edges {d m n : ℕ} (e : Fin n ≃ Vertex d m)
    (U : Finset (Vertex d m × Vertex d m)) (hU : U ⊆ support d m) :
    U.card ≤ (sampledGraph e U hU).edgeSet.ncard := by
  classical
  have hf : (sampledGraph e U hU).edgeSet.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply card_le_card_of_injOn (fun p => s(e.symm p.1, e.symm p.2))
  · intro p hp
    apply hf.mem_toFinset.2
    exact (SimpleGraph.mem_edgeSet _).2 (Or.inl (by simpa using hp))
  · intro p hp q hq h
    rcases Sym2.eq_iff.1 h with h | h
    · exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
    · have hnot := (mem_support.1 (hU hp)).1
      rw [e.symm.injective h.1, (mem_support.1 (hU hq)).2.1] at hnot
      cases hnot

private lemma cross_filter {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    OMA.S_mo_365003.crossEdges G A B =
      open Classical in ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card := by
  classical
  rw [OMA.S_mo_365003.crossEdges, Set.ncard_eq_toFinset_card]
  congr 1
  ext p
  simp [and_assoc]

private lemma sampled_cross {d m n : ℕ} (e : Fin n ≃ Vertex d m)
    (U : Finset (Vertex d m × Vertex d m)) (hU : U ⊆ support d m)
    (A B : Finset (Fin n)) :
    OMA.S_mo_365003.crossEdges (sampledGraph e U hU) A B ≤
      2 * (U ∩ rectangle (A.map e.toEmbedding) (B.map e.toEmbedding)).card := by
  classical
  let E := U ∩ rectangle (A.map e.toEmbedding) (B.map e.toEmbedding)
  let F := (A ×ˢ B).filter fun p => (e p.1, e p.2) ∈ U
  let R := (A ×ˢ B).filter fun p => (e p.2, e p.1) ∈ U
  have hF : F.card ≤ E.card := by
    refine card_le_card_of_injOn (fun p => (e p.1, e p.2)) ?_ ?_
    · intro p hp
      obtain ⟨hm, hu⟩ := mem_filter.1 hp
      obtain ⟨hA,hB⟩ := mem_product.1 hm
      exact mem_inter.2 ⟨hu, mem_filter.2 ⟨hU hu, Or.inl (by simpa using And.intro hA hB)⟩⟩
    · intro p _ q _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  have hR : R.card ≤ E.card := by
    refine card_le_card_of_injOn (fun p => (e p.2, e p.1)) ?_ ?_
    · intro p hp
      obtain ⟨hm, hu⟩ := mem_filter.1 hp
      obtain ⟨hA,hB⟩ := mem_product.1 hm
      exact mem_inter.2 ⟨hu, mem_filter.2 ⟨hU hu, Or.inr (by simpa using And.intro hB hA)⟩⟩
    · intro p _ q _ h
      exact Prod.ext (e.injective (congrArg Prod.snd h)) (e.injective (congrArg Prod.fst h))
  rw [cross_filter]
  have hsubset : ((A ×ˢ B).filter fun p => (sampledGraph e U hU).Adj p.1 p.2) ⊆ F ∪ R := by
    intro p hp
    obtain ⟨hm, hu⟩ := mem_filter.1 hp
    exact mem_union.2 (hu.imp (fun h => mem_filter.2 ⟨hm,h⟩) (fun h => mem_filter.2 ⟨hm,h⟩))
  have h := (card_le_card hsubset).trans (card_union_le F R)
  change _ ≤ 2 * E.card
  omega


private lemma support_card_real (d m : ℕ) :
    ((support d m).card : ℝ) =
      (255/256 : ℝ)^(2*d) * (Fintype.card (Vertex d m) : ℝ)^2 / 4 := by
  rw [support_card, card_vertices]
  push_cast
  have h : ((16 : ℝ)^(2*d))^2 = (16^2)^(2*d) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*d) 2]
  calc
    _ = (255/256 : ℝ)^(2*d) * ((16 : ℝ)^(2*d))^2 * (m : ℝ)^2 := by
      rw [h, ← mul_pow]
      norm_num
    _ = _ := by ring

private lemma sqrt_power {x : ℝ} (hx : 0 < x) :
    x ^ (2 - 1 / (2 : ℝ)) = x * Real.sqrt x := by
  rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma no_cross_of_marked {d m n : ℕ} (e : Fin n ≃ Vertex d m)
    (U : Finset (Vertex d m × Vertex d m)) (hU : U ⊆ support d m)
    (A B : Finset (Fin n)) (i : Fin (2*d))
    (hA : ∀ a ∈ A, (e a).1 i = 0) (hB : ∀ b ∈ B, (e b).1 i = 0) :
    OMA.S_mo_365003.crossEdges (sampledGraph e U hU) A B = 0 := by
  classical
  rw [cross_filter]
  apply card_eq_zero.2
  apply eq_empty_iff_forall_notMem.2
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.1 hp
  obtain ⟨ha,hb⟩ := mem_product.1 hm
  rcases he with he | he
  · exact (mem_support.1 (hU he)).2.2 i ⟨hA _ ha, hB _ hb⟩
  · exact (mem_support.1 (hU he)).2.2 i ⟨hB _ hb, hA _ ha⟩

private lemma counterexample (C : ℝ) (hC : 0 < C) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n),
        (1/16 : ℝ) * (n : ℝ) ^ (2 - 1 / (2 : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
        ∀ (k : ℕ) (A B : Finset (Fin n)), K ≤ k → A.card = k → B.card = k →
          (crossEdges G A B : ℝ) < C * (k : ℝ) ^ (2 - 1 / (2 : ℝ)) ∨
          ∃ A' ⊆ A, ∃ B' ⊆ B, (1/256 : ℝ) * k ≤ (A'.card : ℝ) ∧
            (1/256 : ℝ) * k ≤ (B'.card : ℝ) ∧ crossEdges G A' B' = 0 := by
  classical
  let D := C/2
  have hD : 0 < D := by dsimp [D]; positivity
  let decay : ℝ := (253/256) * (256/255)^2
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (x := D / (2 * Real.exp 1)) (y := decay) (by positivity) (by norm_num [decay])
  let u := (253/256 : ℝ)^d
  let H := (256/255 : ℝ)^(2*d) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hscale : 2 * Real.exp 1 * H * u ≤ D / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * Real.exp 1 by positivity)).1 hd
    have h_eq : decay^d * (2 * Real.exp 1) = 2 * (2 * Real.exp 1 * H * u) := by
      dsimp [decay, H, u]
      rw [mul_pow, pow_mul]
      ring
    rw [h_eq] at hh
    linarith
  let b := (Real.exp 1/u^2)^2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (x := 1/4/b) (y := (1/2 : ℝ))
    (by positivity) (by norm_num)
  have hL' : b * (1/2 : ℝ)^L ≤ 1/4 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hb).1 hL |>.le
  let a : ℝ := ((4+L : ℕ) : ℝ) / D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let K := ⌈a^2⌉₊ + 1
  have hK : 0 < K := by dsimp [K]; omega
  refine ⟨K, hK, ?_⟩
  intro N
  let m := N + ⌈H^2⌉₊ + 16
  let V := Vertex d m
  let n := Fintype.card V
  have hmn : m ≤ n := by
    change m ≤ Fintype.card (Vertex d m)
    rw [card_vertices]
    have hpow : 0 < (16 : ℕ)^(2*d) := by positivity
    calc
      m ≤ 2*m := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ hpow
  have hNn : N ≤ n := by dsimp [m] at hmn; omega
  have hn16 : 16 ≤ n := by dsimp [m] at hmn; omega
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn := Real.sqrt_pos.2 hn'
  have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hsqrtH : H ≤ Real.sqrt n := by
    rw [Real.le_sqrt hH.le hn'.le]
    apply (Nat.ceil_le.1 _)
    dsimp [m] at hmn
    omega
  let S := support d m
  let M := ⌈(n : ℝ) * Real.sqrt n / 16⌉₊
  have hMlower : (n : ℝ) * Real.sqrt n / 16 ≤ (M : ℝ) := Nat.le_ceil _
  have hMupper : (M : ℝ) ≤ (n : ℝ) * Real.sqrt n / 8 := by
    have h₁ := Nat.ceil_lt_add_one (a := (n : ℝ) * Real.sqrt n / 16) (by positivity)
    have h₂ : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
    have h₃ : (n : ℝ) ≤ (n : ℝ) * Real.sqrt n := by
      simpa using mul_le_mul_of_nonneg_left h₂ hn'.le
    change (↑⌈(n : ℝ) * Real.sqrt n / 16⌉₊ : ℝ) ≤ _
    linarith
  have hS : (S.card : ℝ) = (255/256 : ℝ)^(2*d) * (n : ℝ)^2 / 4 :=
    support_card_real d m
  have hSpos : 0 < (S.card : ℝ) := by rw [hS]; positivity
  have hp : (M : ℝ) / S.card ≤ H / Real.sqrt n := by
    apply (div_le_div_iff₀ hSpos hsn).2
    have hprod : H * (255/256 : ℝ)^(2*d) = 1/2 := by
      dsimp [H]
      rw [div_mul_eq_mul_div, ← mul_pow]
      norm_num
    have hupper := mul_le_mul_of_nonneg_right hMupper hsn.le
    calc
      _ ≤ (n : ℝ) * Real.sqrt n / 8 * Real.sqrt n := hupper
      _ = H * (S.card : ℝ) := by
        rw [hS, ← mul_div_assoc, ← mul_assoc, hprod]
        rw [div_mul_eq_mul_div, mul_assoc (n : ℝ), Real.mul_self_sqrt hn'.le]
        ring
  have hMS : M ≤ S.card := Nat.cast_le.mp <|
    (div_le_iff₀ hSpos).1 (hp.trans ((div_le_iff₀ hsn).2 (by simpa using hsqrtH))) |>.trans_eq
      (one_mul _)
  let I := (Ico 1 (n+1)).filter fun k : ℕ => K ≤ k ∧ (k : ℝ) ≤ u^2 * n
  let r (k : ℕ) := ⌈D * (k : ℝ) * Real.sqrt k⌉₊
  have hprob (k : ℕ) (hk : k ∈ I) :
      (n.choose k : ℝ)^2 * ((2*k*k).choose (r k) : ℝ) *
        ((M : ℝ) / S.card)^(r k) ≤ (1/4 : ℝ)^k := by
    obtain ⟨hkI, hkK, hsize⟩ := mem_filter.1 hk
    have hkp : 0 < k := (mem_Ico.1 hkI).1
    have hr : D * (k : ℝ) * Real.sqrt k ≤ (r k : ℝ) := Nat.le_ceil _
    have hak : a ≤ Real.sqrt k := by
      apply (Real.le_sqrt ha (Nat.cast_nonneg k)).2
      apply Nat.ceil_le.1
      dsimp [K] at hkK
      omega
    have hrs : (4+L)*k ≤ r k := by
      have hh := (div_le_iff₀ hD).1 hak
      have hreal : (((4+L : ℕ) : ℝ) * (k : ℝ)) ≤ (r k : ℝ) := by
        calc
          _ ≤ (Real.sqrt k * D) * k :=
            mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k)
          _ = _ := by ring
          _ ≤ _ := hr
      exact_mod_cast hreal
    exact rectangle_bound n k (r k) L hn hkp hD hH.le hu (by positivity) hp hsize
      hscale hL' hr hrs
  obtain ⟨U, hU, hsmall⟩ := sparse_sample (V := V) S M hMS I (filter_subset _ _) r rectangle
    (fun _ _ => filter_subset _ _) rectangle_card hprob
  obtain ⟨hUS,hUM⟩ := mem_powersetCard.1 hU
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G := sampledGraph e U hUS
  refine ⟨n, hNn, G, ?_, ?_⟩
  · rw [sqrt_power hn']
    have h : (U.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) :=
      Nat.cast_le.mpr (sampled_edges e U hUS)
    rw [hUM] at h
    linarith only [h, hMlower]
  intro k A B hk hA hB
  have hkp := hK.trans_le hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hkp
  by_cases hs : (k : ℝ) ≤ u^2 * n
  · left
    have hkn : k ≤ n := by simpa [hA] using card_le_univ A
    have hi : k ∈ I := mem_filter.2 ⟨mem_Ico.2 ⟨hkp, by omega⟩, hk, hs⟩
    have hh := hsmall k hi (A.map e.toEmbedding) (B.map e.toEmbedding)
      (by simpa using hA) (by simpa using hB)
    let j := (U ∩ rectangle (A.map e.toEmbedding) (B.map e.toEmbedding)).card
    have hrk : (j : ℝ) < D * (k : ℝ) * Real.sqrt k := Nat.lt_ceil.1 hh
    have hcross : (crossEdges G A B : ℝ) ≤ ((2 * j : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sampled_cross e U hUS A B)
    push_cast at hcross
    rw [sqrt_power hk']
    dsimp [D] at hrk
    linarith only [hrk, hcross]
  · right
    have hl : (253/256 : ℝ)^(2*d) * (Fintype.card (Vertex d m) : ℝ) < k := by
      change ¬ (k : ℝ) ≤ ((253/256 : ℝ)^d)^2 * Fintype.card (Vertex d m) at hs
      rw [← pow_mul, Nat.mul_comm d 2] at hs
      exact lt_of_not_ge hs
    obtain ⟨i, hiA, hiB⟩ := common_coordinate (A.map e.toEmbedding) (B.map e.toEmbedding) k hkp
      (by simpa using hA) (by simpa using hB) hl
    let A' := (marked (A.map e.toEmbedding) i).map e.symm.toEmbedding
    let B' := (marked (B.map e.toEmbedding) i).map e.symm.toEmbedding
    have hmark (X : Finset (Fin n)) :
        ∀ x ∈ (marked (X.map e.toEmbedding) i).map e.symm.toEmbedding,
          x ∈ X ∧ (e x).1 i = 0 := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.1 hx
      obtain ⟨hvX,hvi⟩ := mem_filter.1 hv
      obtain ⟨y,hy,rfl⟩ := mem_map.1 hvX
      simpa using And.intro hy hvi
    refine ⟨A', fun x hx => (hmark A x hx).1, B', fun x hx => (hmark B x hx).1, ?_, ?_, ?_⟩
    · simpa [A', div_eq_mul_inv, mul_comm] using hiA
    · simpa [B', div_eq_mul_inv, mul_comm] using hiB
    · exact no_cross_of_marked e U hUS A' B' i (fun x hx => (hmark A x hx).2)
        (fun x hx => (hmark B x hx).2)

end OMA_mo_365003

open OMA_mo_365003 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365003.main) := by
  intro h
  obtain ⟨C,hC,h⟩ := h 2 (by omega) (1/256) (1/16) (by norm_num) (by norm_num)
  obtain ⟨K,hK,hbad⟩ := counterexample C hC
  obtain ⟨N,hN⟩ := h K hK
  obtain ⟨n,hn,G,hG,hpair⟩ := hbad N
  have hG' : (1/16 : ℝ) * (n : ℝ) ^ (2 - 1 / ((2 : ℕ) : ℝ)) ≤ (G.edgeSet.ncard : ℝ) := by
    simpa using hG
  obtain ⟨k,A,B,hk,_,hA,hB,hdense,hreg⟩ := hN n hn G hG'
  norm_num only [Nat.cast_ofNat] at hdense hreg
  rcases hpair k A B hk hA hB with hs | ⟨A',ha,B',hb,hsa,hsb,hzero⟩
  · norm_num at hs
    exact hs.not_ge hdense
  · have hh := hreg A' B' ha hb hsa hsb
    rw [hzero, Nat.cast_zero] at hh
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (hK.trans_le hk)
    exact (show 0 < C * (k : ℝ) ^ (3 / 2 : ℝ) by positivity).not_ge hh
