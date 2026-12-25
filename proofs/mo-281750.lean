import OMAStatements.S_mo_281750

open OMA.S_mo_281750

namespace OMA.P_mo_281750

lemma dot_neg {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) :
    intRealDot (-v) x = -intRealDot v x := by
  simp [intRealDot, Finset.sum_neg_distrib]

lemma dot_neg_right {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) :
    intRealDot v (-x) = -intRealDot v x := by
  simp [intRealDot, Finset.sum_neg_distrib]

lemma dot_smul {d : ℕ} (v : Fin d → ℤ) (t : ℝ) (x : Fin d → ℝ) :
    intRealDot v (t • x) = t * intRealDot v x := by
  simp only [intRealDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma dot_add {d : ℕ} (v : Fin d → ℤ) (x y : Fin d → ℝ) :
    intRealDot v (x + y) = intRealDot v x + intRealDot v y := by
  simp [intRealDot, mul_add, Finset.sum_add_distrib]

lemma norm_ge {d : ℕ} {V : Finset (Fin d → ℤ)} {hV : V.Nonempty}
    {v : Fin d → ℤ} (hv : v ∈ V) (x : Fin d → ℝ) : intRealDot v x ≤ thurstonNorm V hV x :=
  Finset.le_sup' (fun u => intRealDot u x) hv

lemma norm_le {d : ℕ} {V : Finset (Fin d → ℤ)} {hV : V.Nonempty}
    {x : Fin d → ℝ} {r : ℝ} (h : ∀ v ∈ V, intRealDot v x ≤ r) :
    thurstonNorm V hV x ≤ r :=
  Finset.sup'_le hV (fun u => intRealDot u x) h

lemma norm_neg_le {d : ℕ} {V : Finset (Fin d → ℤ)} {hV : V.Nonempty}
    (hs : isSymmetricVerts V) (x : Fin d → ℝ) :
    thurstonNorm V hV (-x) ≤ thurstonNorm V hV x := by
  apply norm_le
  intro v hv
  rw [dot_neg_right, ← dot_neg]
  exact norm_ge (hs v hv) x

lemma white_norm (x : Fin 2 → ℝ) :
    thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) x = |x 0| + |x 1| := by
  apply le_antisymm
  · apply norm_le
    intro v hv
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      simp [intRealDot, Fin.sum_univ_two] <;>
      linarith [le_abs_self (x 0), le_abs_self (x 1), neg_le_abs (x 0), neg_le_abs (x 1)]
  · have bound (v : Fin 2 → ℤ) (hv : v ∈ whiteheadDualVerts) := norm_ge
      (hV := by simp [whiteheadDualVerts]) hv x
    rcases le_total 0 (x 0) with h₀ | h₀ <;> rcases le_total 0 (x 1) with h₁ | h₁
    · simpa [intRealDot, Fin.sum_univ_two, abs_of_nonneg, h₀, h₁] using
        bound ![1, 1] (by simp [whiteheadDualVerts])
    · simpa [intRealDot, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos, h₀, h₁] using
        bound ![1, -1] (by simp [whiteheadDualVerts])
    · simpa [intRealDot, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos, h₀, h₁] using
        bound ![-1, 1] (by simp [whiteheadDualVerts])
    · simpa [intRealDot, Fin.sum_univ_two, abs_of_nonpos, h₀, h₁] using
        bound ![-1, -1] (by simp [whiteheadDualVerts])

lemma white_cone (x : Fin 2 → ℝ) :
    x ∈ faceCone whiteheadDualVerts ![1, 1] ↔ 0 < x 0 ∧ 0 < x 1 := by
  constructor
  · intro h
    have h₀ := h ![-1, 1] (by simp [whiteheadDualVerts]) (by decide)
    have h₁ := h ![1, -1] (by simp [whiteheadDualVerts]) (by decide)
    simp [intRealDot, Fin.sum_univ_two] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩ v hv hne
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    all_goals simp [intRealDot, Fin.sum_univ_two] <;> linarith

def torusMap (a b c d : ℤ) : Torus2 → Torus2 :=
  Quotient.lift (fun p => Quotient.mk torusSetoid (matAct a b c d p)) (by
    intro p q ⟨m, n, hm, hn⟩
    apply Quotient.sound
    refine ⟨a * m + b * n, c * m + d * n, ?_, ?_⟩ <;> dsimp [matAct] <;> push_cast
    · linear_combination (a : ℝ) * hm + (b : ℝ) * hn
    · linear_combination (c : ℝ) * hm + (d : ℝ) * hn)

lemma torus_left (a b c d : ℤ) (h : a * d - b * c = 1) (q : Torus2) :
    torusMap d (-b) (-c) a (torusMap a b c d q) = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk torusSetoid (matAct d (-b) (-c) a (matAct a b c d p)) = _
    congr 1
    have hr : (a : ℝ) * d - (b : ℝ) * c = 1 := by exact_mod_cast h
    apply Prod.ext <;> dsimp [matAct] <;> push_cast
    · linear_combination p.1 * hr
    · linear_combination p.2 * hr

def torusPerm (a b c d : ℤ) (h : a * d - b * c = 1) : Equiv.Perm Torus2 where
  toFun := torusMap a b c d
  invFun := torusMap d (-b) (-c) a
  left_inv := torus_left a b c d h
  right_inv := by
    intro q
    have hd : d * a - (-b) * (-c) = 1 := by linear_combination h
    have hq := torus_left d (-b) (-c) a hd q
    rw [neg_neg, neg_neg] at hq
    exact hq

lemma torus_zero (a b c d : ℤ) (h : a * d - b * c = 1) :
    torusPerm a b c d h torusOrigin = torusOrigin := by
  change Quotient.mk torusSetoid (matAct a b c d (0, 0)) = _
  simp [matAct, torusOrigin]

lemma eigen (a b c d : ℤ) (r : ℝ) (h : ((a : ℝ) - r) * ((d : ℝ) - r) = (b : ℝ) * c) :
    ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ matAct a b c d v = (r * v.1, r * v.2) := by
  by_cases hu : ((b : ℝ), r - (a : ℝ)) = (0, 0)
  · by_cases hv : (r - (d : ℝ), (c : ℝ)) = (0, 0)
    · have ha := congrArg Prod.snd hu
      have hc := congrArg Prod.snd hv
      refine ⟨(1, 0), by simp, Prod.ext ?_ ?_⟩ <;> dsimp [matAct] at * <;> simp_all <;> linarith
    · refine ⟨(r - (d : ℝ), (c : ℝ)), hv, Prod.ext ?_ ?_⟩ <;> dsimp [matAct]
      · linear_combination -h
      · ring
  · refine ⟨((b : ℝ), r - (a : ℝ)), hu, Prod.ext ?_ ?_⟩ <;> dsimp [matAct]
    · ring
    · linear_combination -h

end OMA.P_mo_281750

open OMA.P_mo_281750

theorem OMA.solution : type_of% @OMA.S_mo_281750.main := by
  refine ⟨?_, ⟨white_norm, white_cone⟩, ?_, ?_, ?_⟩
  · intro d V hV hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hV' := hV
      obtain ⟨v, hv⟩ := hV'
      have hp := norm_ge (hV := hV) hv x
      have hm := norm_ge (hV := hV) (hs v hv) x
      rw [dot_neg] at hm
      linarith
    · intro x
      exact le_antisymm (norm_neg_le hs x) (by simpa using norm_neg_le (hV := hV) hs (-x))
    · intro t x ht
      obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup' (H := hV) (intRealDot · x)
      change thurstonNorm V hV x = intRealDot v x at he
      refine le_antisymm (norm_le fun u hu => ?_) ?_
      · rw [dot_smul]
        exact mul_le_mul_of_nonneg_left (norm_ge hu x) ht
      · rw [he, ← dot_smul]
        exact norm_ge hv _
    · intro x y
      exact norm_le (fun v hv => dot_add v x y ▸ add_le_add (norm_ge hv x) (norm_ge hv y))
    · intro v hv
      refine ⟨?_, fun x hx => le_antisymm (norm_le fun u hu => ?_) (norm_ge hv x)⟩
      · intro x hx y hy a b ha hb hab u hu hne
        rw [dot_add, dot_add, dot_smul, dot_smul, dot_smul, dot_smul]
        rcases lt_or_eq_of_le ha with h | rfl
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx u hu hne) h)
            (mul_le_mul_of_nonneg_left (hy u hu hne).le hb)
        · have : b = 1 := by linarith
          simpa [this] using hy u hu hne
      · by_cases h : u = v
        · simp [h]
        · exact (hx u hu h).le
  · intro S φ
    refine ⟨?_, ?_, ?_⟩
    · intro p
      induction p using Quotient.inductionOn with
      | _ p =>
        obtain ⟨x,t⟩ := p
        change Quotient.mk _ (x, t + 0) = Quotient.mk _ (x, t)
        rw [add_zero]
    · intro s₁ s₂ p
      induction p using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk _ (p.1, p.2 + s₂ + s₁) = Quotient.mk _ (p.1, p.2 + (s₁ + s₂))
        rw [add_assoc, add_comm s₂ s₁]
    · intro k x
      apply Quotient.sound
      exact ⟨k, rfl, by simp⟩
  · intro a b c d hd ht
    let e := torusPerm a b c d hd
    have ez : e torusOrigin = torusOrigin := torus_zero a b c d hd
    have ep (q : Torus2) : e q ≠ torusOrigin ↔ q ≠ torusOrigin := by
      exact not_congr (show e q = torusOrigin ↔ q = torusOrigin from
        ⟨fun h => e.injective (h.trans ez.symm), fun h => h ▸ ez⟩)
    have hdet : (a : ℝ) * d - (b : ℝ) * c = 1 := by exact_mod_cast hd
    let T : ℝ := ((a + d : ℤ) : ℝ)
    let L := stretchFactor a d
    have hT : 2 < T := by
      change (2 : ℝ) < ((a + d : ℤ) : ℝ)
      exact_mod_cast ht
    have hs : 0 ≤ T ^ 2 - 4 := by nlinarith
    have hs₂ := Real.sq_sqrt hs
    have hL : 1 < L := by
      change 1 < (T + Real.sqrt (T ^ 2 - 4)) / 2
      linarith [Real.sqrt_nonneg (T ^ 2 - 4)]
    have hq : L ^ 2 - T * L + 1 = 0 := by
      change ((T + Real.sqrt (T ^ 2 - 4)) / 2) ^ 2 -
        T * ((T + Real.sqrt (T ^ 2 - 4)) / 2) + 1 = 0
      linear_combination hs₂ / 4
    have hn : L ≠ 0 := by linarith
    have ht' : L + L⁻¹ = T := by
      field_simp [hn]
      nlinarith
    have he (r s : ℝ) (h : r + s = T) (hm : r * s = 1) :
        ((a : ℝ) - r) * ((d : ℝ) - r) = (b : ℝ) * c := by
      change r + s = ((a + d : ℤ) : ℝ) at h
      push_cast at h
      linear_combination hdet - hm + r * h
    exact ⟨⟨e.subtypePerm ep, fun p _ => rfl⟩, hL, ht',
      eigen a b c d L (he L L⁻¹ ht' (mul_inv_cancel₀ hn)),
      eigen a b c d L⁻¹ (he L⁻¹ L (by rw [add_comm, ht']) (inv_mul_cancel₀ hn))⟩
  · have hc (w : Fin 4 → ℕ) : carriedClassReal w ∈ faceCone whiteheadDualVerts ![1, 1] ↔
        0 < w 0 ∧ 0 < w 1 := by
      rw [white_cone]
      simp [carriedClassReal, carriedClass]
    have hn (w : Fin 4 → ℕ) (hw : switchConsistent w) :
        -(carriedEulerChar w : ℝ) =
          thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) (carriedClassReal w) := by
      rw [white_norm]
      simp [carriedClassReal, carriedClass, carriedEulerChar, ← Nat.cast_add, hw.1]
    refine ⟨fun w hw => ⟨hn w hw, ?_⟩, ?_⟩
    · rw [hc]
      refine ⟨fun h => ⟨h 0, h 1⟩, ?_⟩
      rintro ⟨h₀, h₁⟩ i
      have hs₁ := hw.1
      have hs₂ := hw.2
      fin_cases i
      · exact h₀
      · exact h₁
      · change 0 < w 2
        omega
      · change 0 < w 3
        omega
    · intro x hx
      rw [white_cone] at hx
      have hp : ∀ i : Fin 2, 0 < x i := by
        intro i
        fin_cases i
        · exact_mod_cast hx.1
        · exact_mod_cast hx.2
      have he (i : Fin 2) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (hp i).le
      let w : Fin 4 → ℕ := ![(x 0).toNat, (x 1).toNat, (x 0).toNat + (x 1).toNat, (x 1).toNat]
      have hw : switchConsistent w := ⟨rfl, rfl⟩
      have hclass : carriedClass w = x := by
        funext i
        fin_cases i <;> first | exact he 0 | exact he 1
      have hreal : carriedClassReal w = fun i => (x i : ℝ) := by
        unfold carriedClassReal
        rw [hclass]
      refine ⟨w, hw, ?_, hclass, ?_⟩
      · intro i
        fin_cases i <;> simp [w, hp 0, hp 1]
      · rw [← hreal]
        exact hn w hw
