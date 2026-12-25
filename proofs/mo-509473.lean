import OMAStatements.S_mo_509473
import Mathlib

open OMA.S_mo_509473

private lemma barEquiv_face_apply {G : Type u} [Group G] {n : ℕ}
    (i : Fin (n + 2)) (f : BarObj G (n + 1)) (j : Fin n) :
    barEquiv G n (barFace i f) j =
      (f.1 (i.succAbove j.castSucc))⁻¹ * f.1 (i.succAbove j.succ) := by
  change (((f.1 (i.succAbove 0))⁻¹ * f.1 (i.succAbove j.castSucc))⁻¹ *
      ((f.1 (i.succAbove 0))⁻¹ * f.1 (i.succAbove j.succ))) = _
  simp [mul_assoc]

private lemma prefixProd_step {G : Type u} [Group G] {n : ℕ} (g : Fin n → G)
    (k : ℕ) (hk : k < n) :
    (prefixProd g ⟨k, by omega⟩)⁻¹ * prefixProd g ⟨k + 1, by omega⟩ = g ⟨k, hk⟩ := by
  show (prefixProdAux g k)⁻¹ * prefixProdAux g (k + 1) = g ⟨k, hk⟩
  dsimp only [prefixProdAux]
  rw [dif_pos hk]
  simp

private lemma prefixProd_step2 {G : Type u} [Group G] {n : ℕ} (g : Fin n → G)
    (k : ℕ) (hk : k + 1 < n) :
    (prefixProd g ⟨k, by omega⟩)⁻¹ * prefixProd g ⟨k + 2, by omega⟩ =
      g ⟨k, by omega⟩ * g ⟨k + 1, hk⟩ := by
  show (prefixProdAux g k)⁻¹ * prefixProdAux g (k + 2) = _
  dsimp only [prefixProdAux]
  rw [dif_pos hk, dif_pos (by omega)]
  simp [mul_assoc]

private lemma barFace_eq_iff {G : Type u} [Group G] {n : ℕ}
    (i : Fin (n + 2)) (σ : BarObj G (n + 1)) (f : BarObj G n) :
    barFace i σ = f ↔ ∀ j : Fin n, barEquiv G n (barFace i σ) j = barEquiv G n f j := by
  constructor
  · intro h j; rw [h]
  · intro h; exact (barEquiv G n).injective (funext h)

private lemma horn_filler_unique {G : Type u} [Group G] (n : ℕ)
    (k : Fin (n + 2)) (faces : ∀ i : Fin (n + 2), i ≠ k → BarObj G n)
    (hn : 1 ≤ n) (hH : IsBarHorn k faces) :
    ∃! σ : BarObj G (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k), barFace i σ = faces i hi := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- n = 1: Λ^2_k unique filler (3 explicit cases)
      fin_cases k
      · -- k = 0: faces 1 gives (0,2)=c, faces 2 gives (0,1)=a
        let a : G := (faces 2 (by decide)).1 1
        let c : G := (faces 1 (by decide)).1 1
        let σ : BarObj G 2 := ⟨![1, a, c], rfl⟩
        have h1 : barFace 1 σ = faces 1 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change (1 : G)⁻¹ * 1 = (faces 1 (by decide)).1 0; rw [inv_one, one_mul]; exact (faces 1 (by decide)).2.symm
          · change (1 : G)⁻¹ * c = c; simp
        have h2 : barFace 2 σ = faces 2 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change (1 : G)⁻¹ * 1 = (faces 2 (by decide)).1 0; rw [inv_one, one_mul]; exact (faces 2 (by decide)).2.symm
          · change (1 : G)⁻¹ * a = a; simp
        refine ⟨σ, ?_, ?_⟩
        · intro i hi; fin_cases i
          · exact (hi rfl).elim
          · exact h1
          · exact h2
        · intro τ hτ
          have ht1 := congrArg (fun x => x.1 1) (hτ 1 (by decide))
          have ht2 := congrArg (fun x => x.1 1) (hτ 2 (by decide))
          apply Subtype.ext; funext j; fin_cases j
          · exact τ.2
          · change (τ.1 0)⁻¹ * τ.1 1 = a at ht2; rw [τ.2, inv_one, one_mul] at ht2; exact ht2
          · change (τ.1 0)⁻¹ * τ.1 2 = c at ht1; rw [τ.2, inv_one, one_mul] at ht1; exact ht1
      · -- k = 1: faces 2 gives (0,1)=a, faces 0 gives (1,2)=b
        let a : G := (faces 2 (by decide)).1 1
        let b : G := (faces 0 (by decide)).1 1
        let σ : BarObj G 2 := ⟨![1, a, a * b], rfl⟩
        have h0 : barFace 0 σ = faces 0 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change a⁻¹ * a = (faces 0 (by decide)).1 0; rw [inv_mul_cancel]; exact (faces 0 (by decide)).2.symm
          · change a⁻¹ * (a * b) = b; simp
        have h2 : barFace 2 σ = faces 2 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change (1 : G)⁻¹ * 1 = (faces 2 (by decide)).1 0; rw [inv_one, one_mul]; exact (faces 2 (by decide)).2.symm
          · change (1 : G)⁻¹ * a = a; simp
        refine ⟨σ, ?_, ?_⟩
        · intro i hi; fin_cases i
          · exact h0
          · exact (hi rfl).elim
          · exact h2
        · intro τ hτ
          have ht0 := congrArg (fun x => x.1 1) (hτ 0 (by decide))
          have ht2 := congrArg (fun x => x.1 1) (hτ 2 (by decide))
          apply Subtype.ext; funext j; fin_cases j
          · exact τ.2
          · change (τ.1 0)⁻¹ * τ.1 1 = a at ht2; rw [τ.2, inv_one, one_mul] at ht2; exact ht2
          · change (τ.1 1)⁻¹ * τ.1 2 = b at ht0
            change (τ.1 0)⁻¹ * τ.1 1 = a at ht2; rw [τ.2, inv_one, one_mul] at ht2
            calc τ.1 2 = τ.1 1 * ((τ.1 1)⁻¹ * τ.1 2) := by simp
              _ = a * b := by rw [ht2] at ht0; rw [ht2]; exact congrArg (a * ·) ht0
      · -- k = 2: faces 0 gives (1,2)=b, faces 1 gives (0,2)=c
        let b : G := (faces 0 (by decide)).1 1
        let c : G := (faces 1 (by decide)).1 1
        let σ : BarObj G 2 := ⟨![1, c * b⁻¹, c], rfl⟩
        have h0 : barFace 0 σ = faces 0 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change (c * b⁻¹)⁻¹ * (c * b⁻¹) = (faces 0 (by decide)).1 0; rw [inv_mul_cancel]; exact (faces 0 (by decide)).2.symm
          · change (c * b⁻¹)⁻¹ * c = b; simp
        have h1 : barFace 1 σ = faces 1 (by decide) := by
          apply Subtype.ext; funext j; fin_cases j
          · change (1 : G)⁻¹ * 1 = (faces 1 (by decide)).1 0; rw [inv_one, one_mul]; exact (faces 1 (by decide)).2.symm
          · change (1 : G)⁻¹ * c = c; simp
        refine ⟨σ, ?_, ?_⟩
        · intro i hi; fin_cases i
          · exact h0
          · exact h1
          · exact (hi rfl).elim
        · intro τ hτ
          have ht0 := congrArg (fun x => x.1 1) (hτ 0 (by decide))
          have ht1 := congrArg (fun x => x.1 1) (hτ 1 (by decide))
          apply Subtype.ext; funext j; fin_cases j
          · exact τ.2
          · change (τ.1 1)⁻¹ * τ.1 2 = b at ht0
            change (τ.1 0)⁻¹ * τ.1 2 = c at ht1; rw [τ.2, inv_one, one_mul] at ht1
            calc τ.1 1 = τ.1 2 * ((τ.1 1)⁻¹ * τ.1 2)⁻¹ := by simp
              _ = c * b⁻¹ := by rw [ht1] at ht0; rw [ht1]; exact congrArg (fun x => c * x⁻¹) ht0
          · change (τ.1 0)⁻¹ * τ.1 2 = c at ht1; rw [τ.2, inv_one, one_mul] at ht1; exact ht1
    | succ r =>
      -- n = r + 2 ≥ 2, so n + 2 = r + 4 ≥ 4 vertices
      -- Helper: for any vertex u ∈ Fin (r + 4) and face j ≠ u, its preimage under j.succAbove
      let pre (j u : Fin (r + 4)) (hu : u ≠ j) : Fin (r + 3) :=
        if h : u.1 < j.1 then ⟨u.1, by have := j.2; omega⟩
        else ⟨u.1 - 1, by have := u.2; have : u.1 ≠ j.1 := fun he => hu (Fin.ext he); omega⟩
      have hpre : ∀ (j u : Fin (r + 4)) (hu : u ≠ j), j.succAbove (pre j u hu) = u := by
        intro j u hu; dsimp only [pre]
        by_cases h : u.1 < j.1
        · simp only [h, ↓reduceDIte]
          rw [Fin.succAbove_of_castSucc_lt j ⟨u.1, by have := j.2; omega⟩ (Fin.lt_def.mpr h)]; rfl
        · simp only [h, ↓reduceDIte]
          have hne : u.1 ≠ j.1 := fun he => hu (Fin.ext he)
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
          exact Fin.ext (by dsimp; omega)
      -- Helper: edge value in a face j missing both a and b is independent of j
      have h_edge_indep : ∀ (j₁ j₂ : Fin (r + 4)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
          (a b : Fin (r + 4)) (ha₁ : a ≠ j₁) (hb₁ : b ≠ j₁) (ha₂ : a ≠ j₂) (hb₂ : b ≠ j₂),
          ((faces j₁ hj₁).1 (pre j₁ a ha₁))⁻¹ * (faces j₁ hj₁).1 (pre j₁ b hb₁) =
          ((faces j₂ hj₂).1 (pre j₂ a ha₂))⁻¹ * (faces j₂ hj₂).1 (pre j₂ b hb₂) := by
        have hlt_case : ∀ (i j : Fin (r + 4)) (hi : i ≠ k) (hj : j ≠ k) (hij : i < j)
            (a b : Fin (r + 4)) (ha₁ : a ≠ i) (hb₁ : b ≠ i) (ha₂ : a ≠ j) (hb₂ : b ≠ j),
            ((faces i hi).1 (pre i a ha₁))⁻¹ * (faces i hi).1 (pre i b hb₁) =
            ((faces j hj).1 (pre j a ha₂))⁻¹ * (faces j hj).1 (pre j b hb₂) := by
          intro i j hi hj hij a b ha₁ hb₁ ha₂ hb₂
          have hEq : barFace ⟨i.1, by have := j.2; omega⟩ (faces j hj) =
              barFace ⟨j.1 - 1, by have := j.2; omega⟩ (faces i hi) := hH i j hi hj hij
          let pre2 (u : Fin (r + 4)) (hu1 : u ≠ i) (hu2 : u ≠ j) : Fin (r + 2) :=
            if h1 : u.1 < i.1 then ⟨u.1, by have := i.2; have := j.2; omega⟩
            else if h2 : u.1 < j.1 then ⟨u.1 - 1, by have := j.2; omega⟩
            else ⟨u.1 - 2, by have := u.2; have : u.1 ≠ j.1 := fun he => hu2 (Fin.ext he); have : i.1 < j.1 := hij; omega⟩
          have hcomm1 : ∀ (u : Fin (r + 4)) (hu1 : u ≠ i) (hu2 : u ≠ j),
              (⟨i.1, by have := j.2; omega⟩ : Fin (r + 3)).succAbove (pre2 u hu1 hu2) = pre j u hu2 := by
            intro u hu1 hu2
            have hi_lt_j : i.1 < j.1 := hij
            have h1ne : u.1 ≠ i.1 := fun he => hu1 (Fin.ext he)
            have h2ne : u.1 ≠ j.1 := fun he => hu2 (Fin.ext he)
            dsimp only [pre2, pre]
            by_cases h1 : u.1 < i.1
            · have h2 : u.1 < j.1 := by omega
              simp only [h1, h2, ↓reduceDIte]
              exact Fin.succAbove_of_castSucc_lt (⟨i.1, by have := j.2; omega⟩ : Fin (r + 3))
                ⟨u.1, by have := i.2; have := j.2; omega⟩ (Fin.lt_def.mpr h1)
            · by_cases h2 : u.1 < j.1
              · simp only [h1, h2, ↓reduceDIte]
                rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
                exact Fin.ext (by dsimp; omega)
              · simp only [h1, h2, ↓reduceDIte]
                rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
                exact Fin.ext (by dsimp; omega)
          have hcomm2 : ∀ (u : Fin (r + 4)) (hu1 : u ≠ i) (hu2 : u ≠ j),
              (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (r + 3)).succAbove (pre2 u hu1 hu2) = pre i u hu1 := by
            intro u hu1 hu2
            have hi_lt_j : i.1 < j.1 := hij
            have h1ne : u.1 ≠ i.1 := fun he => hu1 (Fin.ext he)
            have h2ne : u.1 ≠ j.1 := fun he => hu2 (Fin.ext he)
            dsimp only [pre2, pre]
            by_cases h1 : u.1 < i.1
            · have h2 : u.1 < j.1 := by omega
              simp only [h1, h2, ↓reduceDIte]
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
            · by_cases h2 : u.1 < j.1
              · simp only [h1, h2, ↓reduceDIte]
                rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
                exact Fin.ext (by simp)
              · simp only [h1, h2, ↓reduceDIte]
                rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
                exact Fin.ext (by dsimp; omega)
          let pa := pre2 a ha₁ ha₂
          let pb := pre2 b hb₁ hb₂
          have hL := congrArg (fun x => x.1 pa) hEq
          have hR := congrArg (fun x => x.1 pb) hEq
          have hd : ∀ (f : BarObj G (r + 2)) (p : Fin (r + 3)) (u v : Fin (r + 2)),
              ((barFace p f).1 u)⁻¹ * (barFace p f).1 v =
              (f.1 (p.succAbove u))⁻¹ * f.1 (p.succAbove v) := by
            intro f p u v
            change ((f.1 (p.succAbove 0))⁻¹ * f.1 (p.succAbove u))⁻¹ *
              ((f.1 (p.succAbove 0))⁻¹ * f.1 (p.succAbove v)) = _
            simp [mul_assoc]
          have hstep := congrArg₂ (fun x y => x⁻¹ * y) hL hR
          rw [hd, hd, hcomm1 a ha₁ ha₂, hcomm1 b hb₁ hb₂, hcomm2 a ha₁ ha₂, hcomm2 b hb₁ hb₂] at hstep
          exact hstep.symm
        intro j₁ j₂ hj₁ hj₂ a b ha₁ hb₁ ha₂ hb₂
        rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
        · exact hlt_case j₁ j₂ hj₁ hj₂ hlt a b ha₁ hb₁ ha₂ hb₂
        · subst heq; rfl
        · exact (hlt_case j₂ j₁ hj₂ hj₁ hgt a b ha₂ hb₂ ha₁ hb₁).symm
      -- Pick a face avoiding k, a, b (always exists since r + 4 ≥ 4 > 3)
      have hex_avoid3 : ∀ (x y z : Fin (r + 4)), ∃ j : Fin (r + 4), j ≠ x ∧ j ≠ y ∧ j ≠ z := by
        intro x y z
        have hcard : ({x, y, z} : Finset (Fin (r + 4))).card ≤ 3 := by
          calc ({x, y, z} : Finset (Fin (r + 4))).card
              ≤ ({y, z} : Finset (Fin (r + 4))).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({z} : Finset (Fin (r + 4))).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hlt : ({x, y, z} : Finset (Fin (r + 4))).card < (Finset.univ : Finset (Fin (r + 4))).card := by
          simp only [Finset.card_univ, Fintype.card_fin]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨j, _, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact ⟨j, hj.1, hj.2.1, hj.2.2⟩
      -- Define g : Fin (r + 3) → G as edge (t, t+1) read from a face avoiding k, t, t+1
      let g : Fin (r + 3) → G := fun t =>
        let j := Classical.choose (hex_avoid3 k t.castSucc t.succ)
        let hj := Classical.choose_spec (hex_avoid3 k t.castSucc t.succ)
        ((faces j hj.1).1 (pre j t.castSucc hj.2.1.symm))⁻¹ *
        (faces j hj.1).1 (pre j t.succ hj.2.2.symm)
      have hg_eq : ∀ (t : Fin (r + 3)) (j : Fin (r + 4)) (hj : j ≠ k)
          (h1 : t.castSucc ≠ j) (h2 : t.succ ≠ j),
          g t = ((faces j hj).1 (pre j t.castSucc h1))⁻¹ * (faces j hj).1 (pre j t.succ h2) := by
        intro t j hj h1 h2
        exact h_edge_indep _ j (Classical.choose_spec (hex_avoid3 k t.castSucc t.succ)).1 hj
          t.castSucc t.succ
          (Classical.choose_spec (hex_avoid3 k t.castSucc t.succ)).2.1.symm
          (Classical.choose_spec (hex_avoid3 k t.castSucc t.succ)).2.2.symm h1 h2
      let σ : BarObj G (r + 3) := (barEquiv G (r + 3)).symm g
      -- Verify every face agrees with faces i
      have hface_match : ∀ (i : Fin (r + 4)) (hi : i ≠ k), barFace i σ = faces i hi := by
        intro i hi
        rw [barFace_eq_iff]
        intro w
        have heq_f : barEquiv G (r + 2) (faces i hi) w =
            ((faces i hi).1 w.castSucc)⁻¹ * (faces i hi).1 w.succ := rfl
        have hpre_l : pre i (i.succAbove w.castSucc) (Fin.succAbove_ne i w.castSucc) = w.castSucc :=
          Fin.succAbove_right_injective (hpre i _ (Fin.succAbove_ne i w.castSucc))
        have hpre_r : pre i (i.succAbove w.succ) (Fin.succAbove_ne i w.succ) = w.succ :=
          Fin.succAbove_right_injective (hpre i _ (Fin.succAbove_ne i w.succ))
        rw [barEquiv_face_apply, heq_f]
        have hσ_step : ∀ (t : Fin (r + 3)), (σ.1 t.castSucc)⁻¹ * σ.1 t.succ = g t := fun t => by
          exact congrFun ((barEquiv G (r + 3)).apply_symm_apply g) t
        by_cases hw1 : w.1 + 1 < i.1
        · have hl : i.succAbove w.castSucc = ⟨w.1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt i w.castSucc (Fin.lt_def.mpr (by dsimp; omega))
          have hr : i.succAbove w.succ = ⟨w.1 + 1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt i w.succ (Fin.lt_def.mpr (by dsimp; omega))
          rw [hl, hr]
          have := hσ_step ⟨w.1, by omega⟩
          change (σ.1 ⟨w.1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 1, by omega⟩ = g ⟨w.1, by omega⟩ at this
          have hne1 : (⟨w.1, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hl]; exact Fin.succAbove_ne i w.castSucc
          have hne2 : (⟨w.1 + 1, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hr]; exact Fin.succAbove_ne i w.succ
          rw [this, hg_eq ⟨w.1, by omega⟩ i hi hne1 hne2]
          have hpa : pre i (⟨w.1, by omega⟩ : Fin (r + 4)) hne1 = w.castSucc :=
            Fin.succAbove_right_injective (by rw [hpre i _ hne1, hl])
          have hpb : pre i (⟨w.1 + 1, by omega⟩ : Fin (r + 4)) hne2 = w.succ :=
            Fin.succAbove_right_injective (by rw [hpre i _ hne2, hr])
          congr 2
          · exact congrArg (faces i hi).1 hpa
          · exact congrArg (faces i hi).1 hpb
        · by_cases hw2 : w.1 + 1 = i.1
          · -- Triangle (w, w+1, w+2) with i = w + 1
            have hl : i.succAbove w.castSucc = ⟨w.1, by omega⟩ :=
              Fin.succAbove_of_castSucc_lt i w.castSucc (Fin.lt_def.mpr (by dsimp; omega))
            have hr : i.succAbove w.succ = ⟨w.1 + 2, by omega⟩ :=
              Fin.succAbove_of_le_castSucc i w.succ (Fin.le_def.mpr (by dsimp; omega))
            rw [hl, hr]
            have hmul : (σ.1 ⟨w.1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 2, by omega⟩ =
                g ⟨w.1, by omega⟩ * g ⟨w.1 + 1, by omega⟩ := by
              calc (σ.1 ⟨w.1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 2, by omega⟩
                  = ((σ.1 ⟨w.1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 1, by omega⟩) *
                    ((σ.1 ⟨w.1 + 1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 2, by omega⟩) := by simp [mul_assoc]
                _ = g ⟨w.1, by omega⟩ * g ⟨w.1 + 1, by omega⟩ := by
                    rw [show (σ.1 ⟨w.1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 1, by omega⟩ = g ⟨w.1, by omega⟩
                      from hσ_step ⟨w.1, by omega⟩,
                      show (σ.1 ⟨w.1 + 1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 2, by omega⟩ = g ⟨w.1 + 1, by omega⟩
                      from hσ_step ⟨w.1 + 1, by omega⟩]
            rw [hmul]
            -- If there is a vertex j ∉ {k, w, w+1, w+2}, read both edges and the diagonal from j!
            by_cases hex : ∃ j : Fin (r + 4), j ≠ k ∧ j ≠ ⟨w.1, by omega⟩ ∧
                j ≠ ⟨w.1 + 1, by omega⟩ ∧ j ≠ ⟨w.1 + 2, by omega⟩
            · rcases hex with ⟨j, hjk, hjw, hjw1, hjw2⟩
              have hg0 := hg_eq ⟨w.1, by omega⟩ j hjk hjw.symm hjw1.symm
              have hg1 := hg_eq ⟨w.1 + 1, by omega⟩ j hjk hjw1.symm hjw2.symm
              rw [hg0, hg1]
              have hmid : (faces j hjk).1 (pre j (⟨w.1, by omega⟩ : Fin (r + 3)).succ hjw1.symm) =
                  (faces j hjk).1 (pre j (⟨w.1 + 1, by omega⟩ : Fin (r + 3)).castSucc hjw1.symm) := rfl
              have hcancel : ∀ x y z : G, (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := fun x y z => by simp [mul_assoc]
              have hdiag : ((faces j hjk).1 (pre j (⟨w.1, by omega⟩ : Fin (r + 3)).castSucc hjw.symm))⁻¹ *
                  (faces j hjk).1 (pre j (⟨w.1, by omega⟩ : Fin (r + 3)).succ hjw1.symm) *
                  (((faces j hjk).1 (pre j (⟨w.1 + 1, by omega⟩ : Fin (r + 3)).castSucc hjw1.symm))⁻¹ *
                  (faces j hjk).1 (pre j (⟨w.1 + 1, by omega⟩ : Fin (r + 3)).succ hjw2.symm)) =
                ((faces j hjk).1 (pre j ⟨w.1, by omega⟩ hjw.symm))⁻¹ *
                  (faces j hjk).1 (pre j ⟨w.1 + 2, by omega⟩ hjw2.symm) := by
                rw [hmid]; exact hcancel _ _ _
              rw [hdiag]
              have hne1 : (⟨w.1, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hl]; exact Fin.succAbove_ne i w.castSucc
              have hne2 : (⟨w.1 + 2, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hr]; exact Fin.succAbove_ne i w.succ
              have hind := h_edge_indep j i hjk hi ⟨w.1, by omega⟩ ⟨w.1 + 2, by omega⟩
                hjw.symm hjw2.symm hne1 hne2
              rw [hind]
              have hpa : pre i (⟨w.1, by omega⟩ : Fin (r + 4)) hne1 = w.castSucc :=
                Fin.succAbove_right_injective (by rw [hpre i _ hne1, hl])
              have hpb : pre i (⟨w.1 + 2, by omega⟩ : Fin (r + 4)) hne2 = w.succ :=
                Fin.succAbove_right_injective (by rw [hpre i _ hne2, hr])
              congr 2
              · exact congrArg (faces i hi).1 hpa
              · exact congrArg (faces i hi).1 hpb
            · -- Otherwise r = 0 (n + 2 = 4) and {k, w, w+1, w+2} = Fin 4
              have hr0 : r = 0 := by
                by_contra hne
                let a0 : Fin (r + 4) := ⟨w.1, by omega⟩
                let a1 : Fin (r + 4) := ⟨w.1 + 1, by omega⟩
                let a2 : Fin (r + 4) := ⟨w.1 + 2, by omega⟩
                let s4 : Finset (Fin (r + 4)) := {k, a0, a1, a2}
                have hcard : s4.card ≤ 4 := by
                  have h1 : ({a1, a2} : Finset (Fin (r + 4))).card ≤ 2 :=
                    le_trans (Finset.card_insert_le a1 {a2}) (by simp)
                  have h2 : ({a0, a1, a2} : Finset (Fin (r + 4))).card ≤ 3 :=
                    le_trans (Finset.card_insert_le a0 {a1, a2}) (by omega)
                  exact le_trans (Finset.card_insert_le k {a0, a1, a2}) (by omega)
                have hlt : s4.card < (Finset.univ : Finset (Fin (r + 4))).card := by
                  rw [Finset.card_univ, Fintype.card_fin]; omega
                rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨j, _, hj⟩
                have hjk : j ≠ k := fun h => hj (by simp [s4, h])
                have hj0 : j ≠ a0 := fun h => hj (by simp [s4, h])
                have hj1 : j ≠ a1 := fun h => hj (by simp [s4, h])
                have hj2 : j ≠ a2 := fun h => hj (by simp [s4, h])
                exact hex ⟨j, hjk, hj0, hj1, hj2⟩
              subst hr0
              -- Only 4 possibilities for (w, k) in Fin 2 × Fin 4:
              -- (w=0, i=1, k=3) and (w=1, i=2, k=0)
              have hk_cases : (w.1 = 0 ∧ i = 1 ∧ k = 3) ∨ (w.1 = 1 ∧ i = 2 ∧ k = 0) := by
                have hwlt : w.1 < 2 := w.2
                by_cases hw0 : w.1 = 0
                · left; refine ⟨hw0, Fin.ext (by show i.1 = 1; omega), ?_⟩
                  by_contra hk3
                  exact hex ⟨3, Ne.symm hk3,
                    by intro he; have := congrArg Fin.val he; simp [hw0] at this,
                    by intro he; have := congrArg Fin.val he; simp [hw0] at this,
                    by intro he; have := congrArg Fin.val he; simp [hw0] at this⟩
                · right; refine ⟨by omega, Fin.ext (by show i.1 = 2; omega), ?_⟩
                  by_contra hk0
                  exact hex ⟨0, Ne.symm hk0,
                    by intro he; have := congrArg Fin.val he; simp at this; omega,
                    by intro he; have := congrArg Fin.val he; simp at this,
                    by intro he; have := congrArg Fin.val he; simp at this⟩
              rcases hk_cases with ⟨hw0, hi1, hk3⟩ | ⟨hw1', hi2, hk0⟩
              · subst hi1; subst hk3
                have hw_eq : w = 0 := Fin.ext hw0
                subst hw_eq
                -- edges (0,1) from face 2, (1,2) from face 0, diagonal (0,2) from face 1
                have hg0 : g 0 = (faces 2 (by decide)).1 1 := by
                  rw [hg_eq 0 2 (by decide) (by decide) (by decide)]
                  have h0 : (faces 2 (by decide)).1 0 = 1 := (faces 2 (by decide)).2
                  change ((faces 2 (by decide)).1 0)⁻¹ * (faces 2 (by decide)).1 1 = _
                  rw [h0, inv_one, one_mul]
                have hg1 : g 1 = (faces 0 (by decide)).1 1 := by
                  rw [hg_eq 1 0 (by decide) (by decide) (by decide)]
                  have h0 : (faces 0 (by decide)).1 0 = 1 := (faces 0 (by decide)).2
                  change ((faces 0 (by decide)).1 0)⁻¹ * (faces 0 (by decide)).1 1 = _
                  rw [h0, inv_one, one_mul]
                have h01 := hH 0 1 (by decide) (by decide) (by decide)
                have h02 := hH 0 2 (by decide) (by decide) (by decide)
                have h12 := hH 1 2 (by decide) (by decide) (by decide)
                have e1 := congrArg (fun x => x.1 1) h01
                have e2 := congrArg (fun x => x.1 1) h02
                have e3 := congrArg (fun x => x.1 1) h12
                -- Unfold barFace at index 1 in each equation
                change ((faces 1 (by decide)).1 1)⁻¹ * (faces 1 (by decide)).1 2 =
                  ((faces 0 (by decide)).1 1)⁻¹ * (faces 0 (by decide)).1 2 at e1
                change ((faces 2 (by decide)).1 1)⁻¹ * (faces 2 (by decide)).1 2 =
                  ((faces 0 (by decide)).1 0)⁻¹ * (faces 0 (by decide)).1 2 at e2
                change ((faces 2 (by decide)).1 0)⁻¹ * (faces 2 (by decide)).1 2 =
                  ((faces 1 (by decide)).1 0)⁻¹ * (faces 1 (by decide)).1 2 at e3
                rw [(faces 0 (by decide)).2, inv_one, one_mul] at e2
                rw [(faces 2 (by decide)).2, (faces 1 (by decide)).2, inv_one, one_mul, one_mul] at e3
                change g 0 * g 1 = ((faces 1 (by decide)).1 0)⁻¹ * (faces 1 (by decide)).1 1
                rw [hg0, hg1]
                change (faces 2 (by decide)).1 1 * (faces 0 (by decide)).1 1 =
                  ((faces 1 (by decide)).1 0)⁻¹ * (faces 1 (by decide)).1 1
                rw [(faces 1 (by decide)).2, inv_one, one_mul]
                have hb : (faces 2 (by decide)).1 2 = (faces 1 (by decide)).1 2 := e3
                rw [hb] at e2
                rw [← e2] at e1
                have hinv : ((faces 1 (by decide)).1 1)⁻¹ =
                    ((faces 0 (by decide)).1 1)⁻¹ * ((faces 2 (by decide)).1 1)⁻¹ := by
                  have := congrArg (fun x => x * ((faces 1 (by decide)).1 2)⁻¹) e1
                  simp only [mul_assoc, mul_inv_cancel, mul_one] at this
                  rw [this]
                have := congrArg Inv.inv hinv
                simp only [inv_inv, mul_inv_rev] at this
                exact this.symm
              · subst hi2; subst hk0
                have hw_eq : w = 1 := Fin.ext hw1'
                subst hw_eq
                -- edges (1,2) from face 3, (2,3) from face 1, diagonal (1,3) from face 2
                have hg1 : g 1 = ((faces 3 (by decide)).1 1)⁻¹ * (faces 3 (by decide)).1 2 := by
                  rw [hg_eq 1 3 (by decide) (by decide) (by decide)]; rfl
                have hg2 : g 2 = ((faces 1 (by decide)).1 1)⁻¹ * (faces 1 (by decide)).1 2 := by
                  rw [hg_eq 2 1 (by decide) (by decide) (by decide)]; rfl
                have h12 := hH 1 2 (by decide) (by decide) (by decide)
                have h13 := hH 1 3 (by decide) (by decide) (by decide)
                have h23 := hH 2 3 (by decide) (by decide) (by decide)
                have e1 := congrArg (fun x => x.1 1) h12
                have e2 := congrArg (fun x => x.1 1) h13
                have e3 := congrArg (fun x => x.1 1) h23
                change ((faces 2 (by decide)).1 0)⁻¹ * (faces 2 (by decide)).1 2 =
                  ((faces 1 (by decide)).1 0)⁻¹ * (faces 1 (by decide)).1 2 at e1
                change ((faces 3 (by decide)).1 0)⁻¹ * (faces 3 (by decide)).1 2 =
                  ((faces 1 (by decide)).1 0)⁻¹ * (faces 1 (by decide)).1 1 at e2
                change ((faces 3 (by decide)).1 0)⁻¹ * (faces 3 (by decide)).1 1 =
                  ((faces 2 (by decide)).1 0)⁻¹ * (faces 2 (by decide)).1 1 at e3
                rw [(faces 2 (by decide)).2, (faces 1 (by decide)).2, inv_one, one_mul, one_mul] at e1
                rw [(faces 3 (by decide)).2, (faces 1 (by decide)).2, inv_one, one_mul, one_mul] at e2
                rw [(faces 3 (by decide)).2, (faces 2 (by decide)).2, inv_one, one_mul, one_mul] at e3
                change g 1 * g 2 = ((faces 2 (by decide)).1 1)⁻¹ * (faces 2 (by decide)).1 2
                rw [hg1, hg2]
                change (((faces 3 (by decide)).1 1)⁻¹ * (faces 3 (by decide)).1 2) *
                    (((faces 1 (by decide)).1 1)⁻¹ * (faces 1 (by decide)).1 2) =
                  ((faces 2 (by decide)).1 1)⁻¹ * (faces 2 (by decide)).1 2
                rw [e1, e2, e3, mul_assoc, mul_inv_cancel_left]
          · -- w.1 + 1 > i.1: edge (w+1, w+2) read from face i
            have hl : i.succAbove w.castSucc = ⟨w.1 + 1, by omega⟩ :=
              Fin.succAbove_of_le_castSucc i w.castSucc (Fin.le_def.mpr (by dsimp; omega))
            have hr : i.succAbove w.succ = ⟨w.1 + 2, by omega⟩ :=
              Fin.succAbove_of_le_castSucc i w.succ (Fin.le_def.mpr (by dsimp; omega))
            rw [hl, hr]
            have := hσ_step ⟨w.1 + 1, by omega⟩
            change (σ.1 ⟨w.1 + 1, by omega⟩)⁻¹ * σ.1 ⟨w.1 + 2, by omega⟩ = g ⟨w.1 + 1, by omega⟩ at this
            have hne1 : (⟨w.1 + 1, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hl]; exact Fin.succAbove_ne i w.castSucc
            have hne2 : (⟨w.1 + 2, by omega⟩ : Fin (r + 4)) ≠ i := by rw [← hr]; exact Fin.succAbove_ne i w.succ
            rw [this, hg_eq ⟨w.1 + 1, by omega⟩ i hi hne1 hne2]
            have hpa : pre i (⟨w.1 + 1, by omega⟩ : Fin (r + 4)) hne1 = w.castSucc :=
              Fin.succAbove_right_injective (by rw [hpre i _ hne1, hl])
            have hpb : pre i (⟨w.1 + 2, by omega⟩ : Fin (r + 4)) hne2 = w.succ :=
              Fin.succAbove_right_injective (by rw [hpre i _ hne2, hr])
            congr 2
            · exact congrArg (faces i hi).1 hpa
            · exact congrArg (faces i hi).1 hpb
      refine ⟨σ, hface_match, ?_⟩
      intro τ hτ
      apply (barEquiv G (r + 3)).injective
      funext t
      rcases hex_avoid3 k t.castSucc t.succ with ⟨j, hjk, hjt, hjt1⟩
      have hface := hτ j hjk
      have h1 : barEquiv G (r + 3) τ t = (τ.1 t.castSucc)⁻¹ * τ.1 t.succ := rfl
      have h2 : barEquiv G (r + 3) σ t = g t :=
        congrFun ((barEquiv G (r + 3)).apply_symm_apply g) t
      rw [h1, h2, hg_eq t j hjk hjt.symm hjt1.symm]
      have hL := congrArg (fun x => x.1 (pre j t.castSucc hjt.symm)) hface
      have hR := congrArg (fun x => x.1 (pre j t.succ hjt1.symm)) hface
      change (τ.1 (j.succAbove 0))⁻¹ * τ.1 (j.succAbove (pre j t.castSucc hjt.symm)) = _ at hL
      change (τ.1 (j.succAbove 0))⁻¹ * τ.1 (j.succAbove (pre j t.succ hjt1.symm)) = _ at hR
      rw [hpre j t.castSucc hjt.symm] at hL
      rw [hpre j t.succ hjt1.symm] at hR
      rw [← hL, ← hR]
      simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_509473.main := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_, ?_, horn_filler_unique, ?_, ?_⟩
  · -- d_0 formula
    intro n g j
    rw [barEquiv_face_apply]
    have h0 : (0 : Fin (n + 2)).succAbove j.castSucc = ⟨j.1 + 1, by omega⟩ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
    have h1 : (0 : Fin (n + 2)).succAbove j.succ = ⟨j.1 + 2, by omega⟩ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
    change (prefixProd g ((0 : Fin (n + 2)).succAbove j.castSucc))⁻¹ *
      prefixProd g ((0 : Fin (n + 2)).succAbove j.succ) = g j.succ
    rw [h0, h1]
    exact prefixProd_step g (j.1 + 1) (by omega)
  · -- d_{n+1} formula
    intro n g j
    rw [barEquiv_face_apply]
    have h0 : (Fin.last (n + 1)).succAbove j.castSucc = ⟨j.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
    have h1 : (Fin.last (n + 1)).succAbove j.succ = ⟨j.1 + 1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
    change (prefixProd g ((Fin.last (n + 1)).succAbove j.castSucc))⁻¹ *
      prefixProd g ((Fin.last (n + 1)).succAbove j.succ) = g j.castSucc
    rw [h0, h1]
    exact prefixProd_step g j.1 (by omega)
  · -- d_i formula (0 < i < n + 1)
    intro n i g j hi0 hin
    rw [barEquiv_face_apply]
    change (prefixProd g (i.succAbove j.castSucc))⁻¹ * prefixProd g (i.succAbove j.succ) = _
    by_cases h1 : j.1 + 1 < i.1
    · simp only [h1, ↓reduceIte]
      have ha : i.succAbove j.castSucc = ⟨j.1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
      have hb : i.succAbove j.succ = ⟨j.1 + 1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
      rw [ha, hb]; exact prefixProd_step g j.1 (by omega)
    · by_cases h2 : j.1 + 1 = i.1
      · have hnot : ¬ (j.1 + 1 < i.1) := h1
        rw [if_neg hnot, if_pos h2]
        have ha : i.succAbove j.castSucc = ⟨j.1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
        have hb : i.succAbove j.succ = ⟨j.1 + 2, by omega⟩ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
        rw [ha, hb]; exact prefixProd_step2 g j.1 (by omega)
      · rw [if_neg h1, if_neg h2]
        have ha : i.succAbove j.castSucc = ⟨j.1 + 1, by omega⟩ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
        have hb : i.succAbove j.succ = ⟨j.1 + 2, by omega⟩ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
        rw [ha, hb]; exact prefixProd_step g (j.1 + 1) (by omega)
  · -- s_i formula
    intro n i g j
    change (((prefixProd g (i.predAbove 0))⁻¹ * prefixProd g (i.predAbove j.castSucc))⁻¹ *
      ((prefixProd g (i.predAbove 0))⁻¹ * prefixProd g (i.predAbove j.succ))) = _
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    by_cases h1 : j.1 < i.1
    · rw [dif_pos h1]
      have ha : i.predAbove j.castSucc = ⟨j.1, by omega⟩ := by
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]; rfl
      have hb : i.predAbove j.succ = ⟨j.1 + 1, by omega⟩ := by
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]; rfl
      rw [ha, hb]; exact prefixProd_step g j.1 (by omega)
    · by_cases h2 : j.1 = i.1
      · rw [dif_neg h1, dif_pos h2]
        have ha : i.predAbove j.castSucc = ⟨j.1, by omega⟩ := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]; rfl
        have hb : i.predAbove j.succ = ⟨j.1, by omega⟩ := by
          rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
          exact Fin.ext (by dsimp)
        rw [ha, hb, inv_mul_cancel]
      · rw [dif_neg h1, dif_neg h2]
        have ha : i.predAbove j.castSucc = ⟨j.1 - 1, by omega⟩ := by
          rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
          exact Fin.ext (by dsimp)
        have hb : i.predAbove j.succ = ⟨j.1 - 1 + 1, by omega⟩ := by
          rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
          exact Fin.ext (by dsimp; omega)
        rw [ha, hb]; exact prefixProd_step g (j.1 - 1) (by omega)
  · -- BG_0 is a singleton
    intro x y; apply Subtype.ext; funext i; fin_cases i; exact x.2.trans y.2.symm
  · -- π_1(BG, *) ≃* G
    let e : BarObj G 1 ≃ G :=
      { toFun := fun x => x.1 1
        invFun := fun g => ⟨![1, g], rfl⟩
        left_inv := fun x => by
          apply Subtype.ext; funext i; fin_cases i
          · exact x.2.symm
          · rfl
        right_inv := fun _ => rfl }
    refine ⟨e, ?_, ?_, rfl⟩
    · intro x y; constructor
      · rintro ⟨σ, h2, h1, h0⟩
        have h2' := congrArg (fun z => z.1 1) h2
        have h1' := congrArg (fun z => z.1 1) h1
        have h0' := congrArg (fun z => z.1 1) h0
        change (σ.1 0)⁻¹ * σ.1 1 = x.1 1 at h2'
        change (σ.1 0)⁻¹ * σ.1 2 = y.1 1 at h1'
        change (σ.1 1)⁻¹ * σ.1 2 = 1 at h0'
        have hσ12 : σ.1 1 = σ.1 2 := inv_mul_eq_one.mp h0'
        apply e.injective
        change x.1 1 = y.1 1
        rw [← h2', ← h1', hσ12]
      · intro hxy; subst hxy
        refine ⟨⟨![1, x.1 1, x.1 1], rfl⟩, ?_, ?_, ?_⟩
        · apply Subtype.ext; funext i; fin_cases i
          · change (1 : G)⁻¹ * 1 = x.1 0; rw [inv_one, one_mul]; exact x.2.symm
          · change (1 : G)⁻¹ * x.1 1 = x.1 1; simp
        · apply Subtype.ext; funext i; fin_cases i
          · change (1 : G)⁻¹ * 1 = x.1 0; rw [inv_one, one_mul]; exact x.2.symm
          · change (1 : G)⁻¹ * x.1 1 = x.1 1; simp
        · apply Subtype.ext; funext i; fin_cases i
          · change (x.1 1)⁻¹ * x.1 1 = 1; simp
          · change (x.1 1)⁻¹ * x.1 1 = 1; simp
    · intro x y z; constructor
      · rintro ⟨σ, h2, h0, h1⟩
        have h2' := congrArg (fun w => w.1 1) h2
        have h0' := congrArg (fun w => w.1 1) h0
        have h1' := congrArg (fun w => w.1 1) h1
        change (σ.1 0)⁻¹ * σ.1 1 = x.1 1 at h2'
        change (σ.1 1)⁻¹ * σ.1 2 = y.1 1 at h0'
        change (σ.1 0)⁻¹ * σ.1 2 = z.1 1 at h1'
        change z.1 1 = x.1 1 * y.1 1
        rw [← h1', ← h2', ← h0']
        simp [mul_assoc]
      · intro hmul
        refine ⟨⟨![1, x.1 1, z.1 1], rfl⟩, ?_, ?_, ?_⟩
        · apply Subtype.ext; funext i; fin_cases i
          · change (1 : G)⁻¹ * 1 = x.1 0; rw [inv_one, one_mul]; exact x.2.symm
          · change (1 : G)⁻¹ * x.1 1 = x.1 1; simp
        · apply Subtype.ext; funext i; fin_cases i
          · change (x.1 1)⁻¹ * x.1 1 = y.1 0; rw [inv_mul_cancel]; exact y.2.symm
          · change (x.1 1)⁻¹ * z.1 1 = y.1 1
            change z.1 1 = x.1 1 * y.1 1 at hmul
            rw [hmul]; simp
        · apply Subtype.ext; funext i; fin_cases i
          · change (1 : G)⁻¹ * 1 = z.1 0; rw [inv_one, one_mul]; exact z.2.symm
          · change (1 : G)⁻¹ * z.1 1 = z.1 1; simp
  · -- π_n(BG, *) is trivial for n ≥ 2 (BarSphere G n is a singleton for n ≥ 1)
    intro n hn x y
    have htriv : ∀ z : BarSphere G n, z.1 = barBase G (n + 1) := by
      rintro ⟨z, hz⟩
      apply Subtype.ext
      funext k
      have hk_eq : z.1 k = 1 := by
        by_cases hk0 : k.1 = 0
        · have : k = 0 := Fin.ext hk0
          rw [this]; exact z.2
        · -- Pick a face i : Fin (n + 2) avoiding 0 and k (exists since n + 2 ≥ 3)
          have hcard : ({(0 : Fin (n + 2)), k} : Finset (Fin (n + 2))).card ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          have hlt : ({(0 : Fin (n + 2)), k} : Finset (Fin (n + 2))).card <
              (Finset.univ : Finset (Fin (n + 2))).card := by
            simp only [Finset.card_univ, Fintype.card_fin]; omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨i, _, hi⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hki : k.1 ≠ i.1 := fun he => hi.2 (Fin.ext he.symm)
          let p : Fin (n + 1) :=
            if h : k.1 < i.1 then ⟨k.1, by have := i.2; omega⟩
            else ⟨k.1 - 1, by have := k.2; omega⟩
          have hp : i.succAbove p = k := by
            dsimp only [p]
            by_cases h : k.1 < i.1
            · simp only [h, ↓reduceDIte]
              rw [Fin.succAbove_of_castSucc_lt i ⟨k.1, by have := i.2; omega⟩ (Fin.lt_def.mpr h)]; rfl
            · simp only [h, ↓reduceDIte]
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
              exact Fin.ext (by dsimp; omega)
          have hi0 : i.succAbove 0 = 0 := by
            rw [Fin.succAbove_of_castSucc_lt i 0 (Fin.lt_def.mpr (Fin.pos_of_ne_zero hi.1))]
            rfl
          have hf := congrArg (fun w => w.1 p) (hz i)
          change (z.1 (i.succAbove 0))⁻¹ * z.1 (i.succAbove p) = 1 at hf
          rw [hi0, z.2, inv_one, one_mul, hp] at hf
          exact hf
      exact hk_eq
    exact Subtype.ext ((htriv x).trans (htriv y).symm)
