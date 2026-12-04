import OMAStatements.S_mo_202096
import Mathlib

open OMA.S_mo_202096

lemma bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

lemma part1 (s : Fin 3 → Bool) : (matrix s).det = 0 ∧ ∀ i, matrix s i i = 1 := by
  refine ⟨?_, fun i => by simp [matrix]⟩
  rw [Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rcases bool_cases (s 0) with h0 | h0 <;>
    rcases bool_cases (s 1) with h1 | h1 <;>
    rcases bool_cases (s 2) with h2 | h2 <;>
    (simp [matrix, h0, h1, h2, h01, h02, h10, h12, h20, h21] <;> norm_num)

lemma part2 (s : Fin 3 → Bool) (i j : Fin 3) (hij : i ≠ j) :
    -1 < matrix s i j ∧ matrix s i j < 1 := by
  dsimp [matrix]
  rw [if_neg hij]
  by_cases h : s i = s j
  · rw [if_pos h]
    norm_num
  · rw [if_neg h]
    norm_num

def flipAtFun (i : Fin 3) (s : Fin 3 → Bool) (x : Fin 3) : Bool :=
  if x = i then !(s x) else s x

def flipAt (i : Fin 3) : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun := flipAtFun i
  invFun := flipAtFun i
  left_inv s := by
    funext x
    dsimp [flipAtFun]
    by_cases h : x = i
    · rw [if_pos h, if_pos h]
      cases s x <;> rfl
    · rw [if_neg h, if_neg h]
  right_inv s := by
    funext x
    dsimp [flipAtFun]
    by_cases h : x = i
    · rw [if_pos h, if_pos h]
      cases s x <;> rfl
    · rw [if_neg h, if_neg h]

lemma flipAt_same (i : Fin 3) (s : Fin 3 → Bool) :
    flipAt i s i = !(s i) := by
  change (if i = i then !(s i) else s i) = !(s i)
  rw [if_pos rfl]

lemma flipAt_ne (i : Fin 3) (s : Fin 3 → Bool) {j : Fin 3} (hji : j ≠ i) :
    flipAt i s j = s j := by
  change (if j = i then !(s j) else s j) = s j
  rw [if_neg hji]

lemma bool_ite_neg (a b : Bool) :
    (if (!a) = b then (-1 / 2 : ℚ) else 1 / 2) = - (if a = b then (-1 / 2 : ℚ) else 1 / 2) := by
  cases a <;> cases b <;> (simp <;> norm_num)

lemma matrix_flipAt (s : Fin 3 → Bool) {i j : Fin 3} (hij : i ≠ j) :
    matrix (flipAt i s) i j = - matrix s i j := by
  have h1 : matrix (flipAt i s) i j =
      (if flipAt i s i = flipAt i s j then (-1 / 2 : ℚ) else 1 / 2) := by
    dsimp [matrix]
    rw [if_neg hij]
  have h2 : matrix s i j = (if s i = s j then (-1 / 2 : ℚ) else 1 / 2) := by
    dsimp [matrix]
    rw [if_neg hij]
  rw [h1, h2, flipAt_same i s, flipAt_ne i s hij.symm]
  exact bool_ite_neg (s i) (s j)

lemma part3 (i j : Fin 3) (hij : i ≠ j) :
    ∑ s : Fin 3 → Bool, matrix s i j = 0 := by
  have h1 : (∑ s : Fin 3 → Bool, matrix (flipAt i s) i j) =
      ∑ s : Fin 3 → Bool, matrix s i j :=
    Equiv.sum_comp (flipAt i) (fun s => matrix s i j)
  have h2 : (∑ s : Fin 3 → Bool, matrix (flipAt i s) i j) =
      - ∑ s : Fin 3 → Bool, matrix s i j := by
    have hfn : (fun s => matrix (flipAt i s) i j) = (fun s => - matrix s i j) := by
      funext s
      exact matrix_flipAt s hij
    rw [hfn, Finset.sum_neg_distrib]
  linarith

lemma fin_eq_val {a b : Fin 3} : a = b ↔ a.1 = b.1 :=
  ⟨congrArg Fin.val, fun h => by cases a; cases b; simp_all⟩

lemma fin3_pair_cases (i j k l : Fin 3)
    (hij : i ≠ j) (hkl : k ≠ l)
    (hsame : ¬ (i = k ∧ j = l)) (hrev : ¬ (i = l ∧ j = k)) :
    (k = i ∧ l ≠ i ∧ l ≠ j) ∨
    (k = j ∧ l ≠ i ∧ l ≠ j) ∨
    (l = i ∧ k ≠ i ∧ k ≠ j) ∨
    (l = j ∧ k ≠ i ∧ k ≠ j) := by
  have hi : i.1 < 3 := i.2
  have hj : j.1 < 3 := j.2
  have hk : k.1 < 3 := k.2
  have hl : l.1 < 3 := l.2
  simp only [ne_eq, fin_eq_val] at hij hkl hsame hrev ⊢
  omega

lemma fin3_exhaust (a b c x : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    x = a ∨ x = b ∨ x = c := by
  have ha : a.1 < 3 := a.2
  have hb : b.1 < 3 := b.2
  have hc : c.1 < 3 := c.2
  have hx : x.1 < 3 := x.2
  simp only [ne_eq, fin_eq_val] at hab hca hcb ⊢
  omega

lemma bool_eq_of_decide_eq {a₁ b₁ a₂ b₂ : Bool}
    (ha : a₁ = a₂) (h : decide (a₁ = b₁) = decide (a₂ = b₂)) : b₁ = b₂ := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all

lemma bool_eq_of_decide_eq_right {a₁ b₁ a₂ b₂ : Bool}
    (hb : b₁ = b₂) (h : decide (a₁ = b₁) = decide (a₂ = b₂)) : a₁ = a₂ := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all

lemma sol_unique {i j k l : Fin 3}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hsame : ¬ (i = k ∧ j = l)) (hrev : ¬ (i = l ∧ j = k))
    {s₁ s₂ : Fin 3 → Bool}
    (hij_eq : decide (s₁ i = s₁ j) = decide (s₂ i = s₂ j))
    (hkl_eq : decide (s₁ k = s₁ l) = decide (s₂ k = s₂ l))
    (hi : s₁ i = s₂ i) : s₁ = s₂ := by
  have hj : s₁ j = s₂ j := bool_eq_of_decide_eq hi hij_eq
  funext x
  rcases fin3_pair_cases i j k l hij hkl hsame hrev with
    ⟨hki, hli, hlj⟩ | ⟨hkj, hli, hlj⟩ | ⟨hli, hki, hkj⟩ | ⟨hlj, hki, hkj⟩
  · have hk : s₁ k = s₂ k := by rw [hki]; exact hi
    have hl : s₁ l = s₂ l := bool_eq_of_decide_eq hk hkl_eq
    rcases fin3_exhaust i j l x hij hli hlj with hx | hx | hx
    · rw [hx]; exact hi
    · rw [hx]; exact hj
    · rw [hx]; exact hl
  · have hk : s₁ k = s₂ k := by rw [hkj]; exact hj
    have hl : s₁ l = s₂ l := bool_eq_of_decide_eq hk hkl_eq
    rcases fin3_exhaust i j l x hij hli hlj with hx | hx | hx
    · rw [hx]; exact hi
    · rw [hx]; exact hj
    · rw [hx]; exact hl
  · have hl : s₁ l = s₂ l := by rw [hli]; exact hi
    have hk : s₁ k = s₂ k := bool_eq_of_decide_eq_right hl hkl_eq
    rcases fin3_exhaust i j k x hij hki hkj with hx | hx | hx
    · rw [hx]; exact hi
    · rw [hx]; exact hj
    · rw [hx]; exact hk
  · have hl : s₁ l = s₂ l := by rw [hlj]; exact hj
    have hk : s₁ k = s₂ k := bool_eq_of_decide_eq_right hl hkl_eq
    rcases fin3_exhaust i j k x hij hki hkj with hx | hx | hx
    · rw [hx]; exact hi
    · rw [hx]; exact hj
    · rw [hx]; exact hk

def baseSol (i j k l : Fin 3) (u v : Bool) (x : Fin 3) : Bool :=
  if x = i then false
  else if x = j then !u
  else if k = i ∨ l = i then !v
  else if v then !u else u

lemma baseSol_i (i j k l : Fin 3) (u v : Bool) :
    baseSol i j k l u v i = false := by
  simp [baseSol]

lemma baseSol_j (i j k l : Fin 3) (u v : Bool) (hij : i ≠ j) :
    baseSol i j k l u v j = !u := by
  have hji : j ≠ i := hij.symm
  simp [baseSol, hji]

lemma baseSol_decide_ij (i j k l : Fin 3) (u v : Bool) (hij : i ≠ j) :
    decide (baseSol i j k l u v i = baseSol i j k l u v j) = u := by
  rw [baseSol_i, baseSol_j i j k l u v hij]
  cases u <;> rfl

lemma baseSol_decide_kl (i j k l : Fin 3) (u v : Bool)
    (hij : i ≠ j) (hkl : k ≠ l)
    (hsame : ¬ (i = k ∧ j = l)) (hrev : ¬ (i = l ∧ j = k)) :
    decide (baseSol i j k l u v k = baseSol i j k l u v l) = v := by
  have hji : j ≠ i := hij.symm
  rcases fin3_pair_cases i j k l hij hkl hsame hrev with
    ⟨hki, hli, hlj⟩ | ⟨hkj, hli, hlj⟩ | ⟨hli, hki, hkj⟩ | ⟨hlj, hki, hkj⟩
  · have hk : baseSol i j k l u v k = false := by
      dsimp [baseSol]
      rw [if_pos hki]
    have hl : baseSol i j k l u v l = !v := by
      dsimp [baseSol]
      rw [if_neg hli, if_neg hlj, if_pos (Or.inl hki)]
    rw [hk, hl]
    cases v <;> rfl
  · have hk : baseSol i j k l u v k = !u := by
      have hki : k ≠ i := by rw [hkj]; exact hji
      dsimp [baseSol]
      rw [if_neg hki, if_pos hkj]
    have hnot : ¬ (k = i ∨ l = i) := by
      rintro (h | h)
      · exact hji (hkj.symm.trans h)
      · exact hli h
    have hl : baseSol i j k l u v l = (if v then !u else u) := by
      dsimp [baseSol]
      rw [if_neg hli, if_neg hlj, if_neg hnot]
    rw [hk, hl]
    cases u <;> cases v <;> rfl
  · have hl : baseSol i j k l u v l = false := by
      dsimp [baseSol]
      rw [if_pos hli]
    have hk : baseSol i j k l u v k = !v := by
      dsimp [baseSol]
      rw [if_neg hki, if_neg hkj, if_pos (Or.inr hli)]
    rw [hk, hl]
    cases v <;> rfl
  · have hl : baseSol i j k l u v l = !u := by
      have hli : l ≠ i := by rw [hlj]; exact hji
      dsimp [baseSol]
      rw [if_neg hli, if_pos hlj]
    have hnot : ¬ (k = i ∨ l = i) := by
      rintro (h | h)
      · exact hki h
      · exact hji (hlj.symm.trans h)
    have hk : baseSol i j k l u v k = (if v then !u else u) := by
      dsimp [baseSol]
      rw [if_neg hki, if_neg hkj, if_neg hnot]
    rw [hk, hl]
    cases u <;> cases v <;> rfl

def negSign (s : Fin 3 → Bool) (x : Fin 3) : Bool := !(s x)

lemma negSign_apply (s : Fin 3 → Bool) (x : Fin 3) :
    negSign s x = !(s x) := rfl

lemma decide_not_eq_not (x y : Bool) :
    decide ((!x) = (!y)) = decide (x = y) := by
  cases x <;> cases y <;> rfl

lemma decide_negSign_eq (s : Fin 3 → Bool) (a b : Fin 3) :
    decide (negSign s a = negSign s b) = decide (s a = s b) := by
  rw [negSign_apply, negSign_apply]
  exact decide_not_eq_not (s a) (s b)

lemma ne_negSign (s : Fin 3 → Bool) (i : Fin 3) : s ≠ negSign s := by
  intro h
  have hi : s i = !(s i) := congrFun h i
  rcases bool_cases (s i) with hsi | hsi <;> rw [hsi] at hi <;> simp at hi

lemma card_pair_eq_two {α : Type*} {A : Finset α} {x y : α}
    (hxy : x ≠ y) (hA : ∀ z, z ∈ A ↔ z = x ∨ z = y) : A.card = 2 := by
  classical
  have h : A = {x, y} := by
    apply Finset.ext
    intro z
    simp [hA z]
  rw [h, Finset.card_pair hxy]

lemma part4 (i j k l : Fin 3)
    (hij : i ≠ j) (hkl : k ≠ l)
    (hsame : ¬ (i = k ∧ j = l)) (hrev : ¬ (i = l ∧ j = k))
    (u v : Bool) :
    (Finset.univ.filter (fun s : Fin 3 → Bool =>
      decide (s i = s j) = u ∧ decide (s k = s l) = v)).card = 2 := by
  let s₀ := baseSol i j k l u v
  have hs₀_i : s₀ i = false := baseSol_i i j k l u v
  have hs₀_ij : decide (s₀ i = s₀ j) = u := baseSol_decide_ij i j k l u v hij
  have hs₀_kl : decide (s₀ k = s₀ l) = v := baseSol_decide_kl i j k l u v hij hkl hsame hrev
  apply card_pair_eq_two (ne_negSign s₀ i)
  intro s
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu, hv⟩
    rcases bool_cases (s i) with hsi | hsi
    · left
      apply sol_unique hij hkl hsame hrev
      · rw [hu, hs₀_ij]
      · rw [hv, hs₀_kl]
      · rw [hsi, hs₀_i]
    · right
      apply sol_unique hij hkl hsame hrev
      · rw [hu, decide_negSign_eq, hs₀_ij]
      · rw [hv, decide_negSign_eq, hs₀_kl]
      · dsimp [negSign]
        rw [hsi, hs₀_i]
        rfl
  · rintro (hs | hs)
    · rw [hs]
      exact ⟨hs₀_ij, hs₀_kl⟩
    · rw [hs, decide_negSign_eq, decide_negSign_eq]
      exact ⟨hs₀_ij, hs₀_kl⟩

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  exact ⟨part1, part2, part3, part4⟩
