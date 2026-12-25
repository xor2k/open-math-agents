import OMAStatements.S_mo_285761

/-!
# Finite generation of the orthogonal group of the lattice I(1,n), 3 <= n <= 7

Source: https://mathoverflow.net/questions/285761
Credit: @Kay0k1

Descent on the absolute value of the top left entry, using reflections in the roots
e0 +- ei +- ej +- ek.
-/

open Matrix

private lemma descent_ineq (a x y z R : ℤ) (ha : 2 ≤ a) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyx : y ≤ x) (hR : R ≤ 4 * z^2) (hR0 : 0 ≤ R)
    (h : a^2 - x^2 - y^2 - z^2 - R = 1) :
    a < x + y + z ∧ x + y + z < 2 * a := by
  have hy : 0 ≤ y := le_trans hz hzy
  have hx : 0 ≤ x := le_trans hy hyx
  have h1 : z^2 ≤ x * y := by nlinarith [mul_le_mul (le_trans hzy hyx) hzy hz hx]
  have h2 : z^2 ≤ x * z := by nlinarith [mul_le_mul_of_nonneg_right (le_trans hzy hyx) hz]
  have h3 : z^2 ≤ y * z := by nlinarith [mul_le_mul_of_nonneg_right hzy hz]
  constructor
  · by_contra hc
    have hc' : x + y + z ≤ a := le_of_not_gt hc
    rcases eq_or_lt_of_le hc' with he | hlt
    · have e : 2 * (x*y + x*z + y*z) - R = 1 := by
        rw [← h, ← he]; ring
      have hz0 : z = 0 := by
        by_contra hz0
        have : 1 ≤ z := by omega
        nlinarith
      subst hz0
      have hR' : R = 0 := by omega
      subst hR'
      have : 2 * (x * y) = 1 := by linear_combination e
      omega
    · have hs : x + y + z + 1 ≤ a := by omega
      have : (x + y + z + 1)^2 ≤ a^2 := pow_le_pow_left₀ (by omega) hs 2
      have hs0 : x + y + z = 0 := by nlinarith
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      have hz0 : z = 0 := by omega
      subst hx0 hy0 hz0
      have hR' : R = 0 := by
        have : R ≤ 0 := by simpa using hR
        omega
      subst hR'
      nlinarith
  · have hs : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    have : (x + y + z)^2 < (2 * a)^2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by omega) this

private lemma main_aux (n : ℕ) (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    (q : Fin (n+1) → ℤ) (hq : q = fun i => if i = 0 then 1 else -1)
    (G : Subgroup (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ)
    (hG : ∀ g, g ∈ G ↔ g.val.transpose * diagonal q * g.val = diagonal q) :
    ∀ g ∈ G, g ∈ Subgroup.closure {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} := by
  have hq0 : q 0 = 1 := by simp [hq]
  have hq1 : ∀ i, i ≠ 0 → q i = -1 := fun i hi => by simp [hq, hi]
  have entry : ∀ (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j),
      (A.transpose * diagonal q * A) i j = ∑ l, q l * (A l i * A l j) := by
    intro A i j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have split : ∀ f : Fin (n+1) → ℤ,
      ∑ l, q l * f l = f 0 - ∑ l ∈ Finset.univ.erase 0, f l := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1))), hq0, one_mul,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hq1 l (Finset.ne_of_mem_erase hl)]
    ring
  suffices H : ∀ N : ℕ, ∀ g ∈ G, (g.val 0 0).natAbs = N →
      g ∈ Subgroup.closure {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} by
    intro g hg
    exact H _ g hg rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hg hN
    have hform := (hG g).1 hg
    have hcol : ∀ j, g.val 0 j * g.val 0 j - ∑ l ∈ Finset.univ.erase 0, g.val l j * g.val l j
        = q j := by
      intro j
      have h := congrFun (congrFun hform j) j
      rw [entry, split, Matrix.diagonal_apply_eq] at h
      exact h
    have h00 := hcol 0
    rw [hq0] at h00
    by_cases hbase : |g.val 0 0| ≤ 1
    · apply Subgroup.subset_closure
      refine ⟨hg, ?_⟩
      have hnonneg : 0 ≤ ∑ l ∈ Finset.univ.erase 0, g.val l 0 * g.val l 0 :=
        Finset.sum_nonneg fun l _ => mul_self_nonneg _
      have hsq : g.val 0 0 * g.val 0 0 = 1 := by
        have h1 : g.val 0 0 * g.val 0 0 ≤ 1 := by
          have := abs_le.1 hbase
          nlinarith [this.1, this.2]
        linarith
      have hsum : ∑ l ∈ Finset.univ.erase 0, g.val l 0 * g.val l 0 = 0 := by linarith
      have hb : ∀ l, l ≠ 0 → g.val l 0 = 0 := by
        intro l hl
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg _)).1 hsum l
          (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
        exact mul_self_eq_zero.1 this
      have hrow : ∀ j, j ≠ 0 → g.val 0 j = 0 := by
        intro j hj
        have h := congrFun (congrFun hform 0) j
        rw [entry, split, Matrix.diagonal_apply_ne _ (Ne.symm hj)] at h
        have : ∑ l ∈ Finset.univ.erase 0, g.val l 0 * g.val l j = 0 :=
          Finset.sum_eq_zero fun l hl => by
            rw [hb l (Finset.ne_of_mem_erase hl), zero_mul]
        rw [this, sub_zero] at h
        rcases mul_eq_zero.1 h with h' | h'
        · rw [h'] at hsq; simp at hsq
        · exact h'
      intro i j
      by_cases hj : j = 0
      · subst hj
        by_cases hi : i = 0
        · subst hi; omega
        · rw [hb i hi]; simp
      · by_cases hi : i = 0
        · subst hi; rw [hrow j hj]; simp
        · have h := hcol j
          rw [hrow j hj, hq1 j hj] at h
          have hle : g.val i j * g.val i j ≤ ∑ l ∈ Finset.univ.erase 0, g.val l j * g.val l j :=
            Finset.single_le_sum (f := fun l => g.val l j * g.val l j)
              (fun l _ => mul_self_nonneg _) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
          have h1 : g.val i j * g.val i j ≤ 1 := by linarith
          rw [abs_le]
          constructor <;> nlinarith
    · have ha : 2 ≤ |g.val 0 0| := by omega
      set v : Fin (n+1) → ℤ := fun l => g.val l 0 with hv
      set T : Finset (Fin (n+1)) := Finset.univ.erase 0 with hT
      have hTc : T.card = n := by
        rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi, himax⟩ := Finset.exists_max_image T (fun l => |v l|)
        (Finset.card_pos.1 (by omega))
      have hTi : (T.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem hi, hTc]
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (T.erase i) (fun l => |v l|)
        (Finset.card_pos.1 (by omega))
      have hTj : ((T.erase i).erase j).card = n - 2 := by
        rw [Finset.card_erase_of_mem hj, hTi]; omega
      obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image ((T.erase i).erase j) (fun l => |v l|)
        (Finset.card_pos.1 (by omega))
      have hTk : (((T.erase i).erase j).erase k).card = n - 3 := by
        rw [Finset.card_erase_of_mem hk, hTj]; omega
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hk0 : k ≠ 0 :=
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
      set R := ∑ l ∈ ((T.erase i).erase j).erase k, v l * v l with hRdef
      have hsum : ∑ l ∈ T, v l * v l = v i * v i + (v j * v j + (v k * v k + R)) := by
        rw [hRdef, Finset.add_sum_erase _ (fun l => v l * v l) hk,
          Finset.add_sum_erase _ (fun l => v l * v l) hj,
          Finset.add_sum_erase _ (fun l => v l * v l) hi]
      have hR0 : 0 ≤ R := Finset.sum_nonneg fun l _ => mul_self_nonneg _
      have hR : R ≤ 4 * |v k|^2 := by
        have h1 : ∀ l ∈ ((T.erase i).erase j).erase k, v l * v l ≤ |v k|^2 := by
          intro l hl
          have := hkmax l (Finset.mem_of_mem_erase hl)
          rw [← abs_mul_abs_self (v l), sq]
          exact mul_le_mul this this (abs_nonneg _) (abs_nonneg _)
        have h2 := Finset.sum_le_card_nsmul _ _ _ h1
        rw [hTk, nsmul_eq_mul] at h2
        refine le_trans h2 ?_
        have : ((n - 3 : ℕ) : ℤ) ≤ 4 := by omega
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hineq := descent_ineq |v 0| |v i| |v j| |v k| R ha (abs_nonneg _)
        (hjmax k (Finset.mem_of_mem_erase hk)) (himax j (Finset.mem_of_mem_erase hj)) hR hR0 (by
          simp only [sq_abs]
          have : v 0 * v 0 - ∑ l ∈ T, v l * v l = 1 := h00
          rw [hsum] at this
          linear_combination this)
      -- signs of the root
      obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * v 0 = |v 0| := by
        rcases le_total 0 (v 0) with h | h
        · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
      have sgn : ∀ x : ℤ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε * x = |x| := by
        intro x
        rcases le_total 0 x with h | h
        · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
      obtain ⟨εi, hεi, hεiv⟩ := sgn (v i)
      obtain ⟨εj, hεj, hεjv⟩ := sgn (v j)
      obtain ⟨εk, hεk, hεkv⟩ := sgn (v k)
      set r : Fin (n+1) → ℤ := fun l =>
        if l = 0 then 1 else if l = i then σ * εi else if l = j then σ * εj
        else if l = k then σ * εk else 0 with hr
      have r0 : r 0 = 1 := by simp [hr]
      have ri : r i = σ * εi := by simp [hr, hi0]
      have rj : r j = σ * εj := by simp [hr, hj0, hji]
      have rk : r k = σ * εk := by simp [hr, hk0, hki, hkj]
      have rsupp : ∀ l, l ∉ ({0, i, j, k} : Finset (Fin (n+1))) → r l = 0 := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hr, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
      have rsum : ∀ f : Fin (n+1) → ℤ,
          ∑ l, q l * r l * f l = f 0 - r i * f i - r j * f j - r k * f k := by
        intro f
        rw [← Finset.sum_subset (Finset.subset_univ ({0, i, j, k} : Finset (Fin (n+1))))
          (fun l _ hl => by rw [rsupp l hl]; ring)]
        rw [Finset.sum_insert (by simp [Ne.symm hi0, Ne.symm hj0, Ne.symm hk0]),
          Finset.sum_insert (by simp [Ne.symm hji, Ne.symm hki]),
          Finset.sum_insert (by simp [Ne.symm hkj]), Finset.sum_singleton,
          hq0, hq1 i hi0, hq1 j hj0, hq1 k hk0, r0]
        ring
      have sq1 : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → (σ * ε) * (σ * ε) = 1 := by
        rintro ε (rfl | rfl) <;> rcases hσ with rfl | rfl <;> norm_num
      have rr : (fun l => q l * r l) ⬝ᵥ r = -2 := by
        change ∑ l, q l * r l * r l = -2
        rw [rsum, r0, ri, rj, rk, sq1 εi hεi, sq1 εj hεj, sq1 εk hεk]
        norm_num
      set M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := 1 + vecMulVec r (fun l => q l * r l) with hM
      have hMM : M * M = 1 := by
        have h1 : vecMulVec r (fun l => q l * r l) * vecMulVec r (fun l => q l * r l)
            = (-2 : ℤ) • vecMulVec r (fun l => q l * r l) := by
          rw [vecMulVec_mul_vecMulVec, rr]
          ext a b
          simp [vecMulVec_apply]
          ring
        rw [hM, add_mul, mul_add, mul_add, h1]
        simp only [one_mul, mul_one]
        module
      have hMQ : M.transpose * diagonal q = diagonal q * M := by
        ext a b
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
        simp only [hM, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab, Ne.symm hab]; ring
      let m : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ := ⟨M, M, hMM, hMM⟩
      have hmG : m ∈ G := by
        rw [hG]
        change M.transpose * diagonal q * M = diagonal q
        rw [hMQ, Matrix.mul_assoc, hMM, Matrix.mul_one]
      have rbound : ∀ l, |r l| ≤ 1 := by
        intro l
        have key : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → |σ * ε| ≤ 1 := by
          rintro ε (rfl | rfl) <;> rcases hσ with rfl | rfl <;> norm_num
        simp only [hr]
        split_ifs
        · norm_num
        · exact key _ hεi
        · exact key _ hεj
        · exact key _ hεk
        · norm_num
      have qbound : ∀ l, |q l| ≤ 1 := by
        intro l
        by_cases h : l = 0
        · rw [h, hq0]; norm_num
        · rw [hq1 l h]; norm_num
      have hmS : m ∈ {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} := by
        refine ⟨hmG, fun a b => ?_⟩
        change |M a b| ≤ 2
        rw [hM, Matrix.add_apply, vecMulVec_apply]
        refine le_trans (abs_add_le _ _) ?_
        have h1 : |(1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) a b| ≤ 1 := by
          rw [Matrix.one_apply]; split_ifs <;> norm_num
        have h2 : |r a * (q b * r b)| ≤ 1 := by
          rw [abs_mul, abs_mul]
          exact mul_le_one₀ (rbound a) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_le_one₀ (qbound b) (abs_nonneg _) (rbound b))
        omega
      have hnew : (M * g.val) 0 0 = σ * (2 * |v 0| - (|v i| + |v j| + |v k|)) := by
        have h1 : (M * g.val) 0 0 = v 0 + ∑ l, q l * r l * v l := by
          rw [hM, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [vecMulVec_apply, r0, one_mul]
        rw [h1, rsum, ri, rj, rk, ← hσv, ← hεiv, ← hεjv, ← hεkv]
        rcases hσ with rfl | rfl <;> ring
      have hlt : ((m * g).val 0 0).natAbs < N := by
        change ((M * g.val) 0 0).natAbs < N
        rw [hnew, Int.natAbs_mul]
        have hs1 : σ.natAbs = 1 := by rcases hσ with rfl | rfl <;> rfl
        rw [hs1, one_mul]
        have hN' : (v 0).natAbs = N := hN
        have habs : |v 0| = (N : ℤ) := by rw [Int.abs_eq_natAbs, hN']
        obtain ⟨h1, h2⟩ := hineq
        omega
      have hrec := ih _ hlt (m * g) (G.mul_mem hmG hg) rfl
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hmS)) hrec
      rwa [inv_mul_cancel_left] at this

theorem OMA.solution : type_of% @OMA.S_mo_285761.main := by
  intro n hn3 hn7 Q
  constructor
  · refine ⟨
      { carrier := {g | g.val.transpose * Q * g.val = Q}
        one_mem' := by simp
        mul_mem' := ?_
        inv_mem' := ?_ }, fun g => Iff.rfl⟩
    · intro a b ha hb
      change (a.val * b.val).transpose * Q * (a.val * b.val) = Q
      have e : (a.val * b.val).transpose * Q * (a.val * b.val)
          = b.val.transpose * (a.val.transpose * Q * a.val) * b.val := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [e, show a.val.transpose * Q * a.val = Q from ha]
      exact hb
    · intro a ha
      change (a⁻¹).val.transpose * Q * (a⁻¹).val = Q
      have e : (a⁻¹).val.transpose * (a.val.transpose * Q * a.val) * (a⁻¹).val
          = (a.val * (a⁻¹).val).transpose * Q * (a.val * (a⁻¹).val) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [show a.val.transpose * Q * a.val = Q from ha, Units.mul_inv,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at e
      exact e
  · intro G hG
    have heq : G = Subgroup.closure {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} := by
      apply le_antisymm
      · exact fun g hg => main_aux n hn3 hn7 _ rfl G hG g hg
      · rw [Subgroup.closure_le]
        exact fun g hg => hg.1
    refine ⟨heq, ?_⟩
    have hfin : {g : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ |
        g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2}.Finite := by
      have hbox : {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ | ∀ i j, |A i j| ≤ 2}.Finite := by
        have h := Set.Finite.pi (fun _ : Fin (n+1) =>
          Set.Finite.pi (fun _ : Fin (n+1) => Set.finite_Icc (-2 : ℤ) 2))
        refine Set.Finite.subset h fun A hA => ?_
        intro i _ j _
        exact abs_le.1 (hA i j)
      refine Set.Finite.subset (hbox.preimage (f := Units.val) Units.val_injective.injOn) ?_
      exact fun g hg => hg.2
    exact (Subgroup.fg_iff G).2 ⟨_, heq.symm, hfin⟩
