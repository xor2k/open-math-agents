import OMAStatements.S_mo_509613
import Mathlib

open OMA.S_mo_509613

theorem OMA.solution : type_of% @OMA.S_mo_509613.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C k
    let inc : FreeZGMap C (elemExpand C k) :=
      { f := fun n =>
          { toFun := fun v i => if hi : i.1 < C.rank n then v ⟨i.1, hi⟩ else 0
            map_add' := fun u v => funext fun i => by dsimp; split_ifs <;> simp
            map_smul' := fun r v => funext fun i => by dsimp; split_ifs <;> simp }
        comm := fun n => LinearMap.ext fun v => funext fun i => by
          change (if hi : i.1 < C.rank n then _ else if hn : n = k then _ else 0) =
            (if hi : i.1 < C.rank n then C.d n v ⟨i.1, hi⟩ else 0)
          by_cases hi : i.1 < C.rank n
          · simp only [hi, ↓reduceDIte]
            refine congrArg (fun w => C.d n w ⟨i.1, hi⟩) (funext fun j => ?_)
            change (if hj : j.1 < C.rank (n + 1) then v ⟨j.1, hj⟩ else 0) = v j
            simp [j.isLt]
          · simp only [hi, ↓reduceDIte]
            by_cases hn : n = k
            · simp only [hn, ↓reduceDIte]
              change (if hlt : C.rank (k + 1) < C.rank (k + 1) then _ else (0 : ZG G)) = 0
              simp
            · simp only [hn, ↓reduceDIte] }
    let proj : FreeZGMap (elemExpand C k) C :=
      { f := fun n =>
          { toFun := fun v i => v ⟨i.1, by dsimp [elemExpand]; omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        comm := fun n => LinearMap.ext fun v => funext fun i => by
          change C.d n (fun j => v ⟨j.1, by dsimp [elemExpand]; omega⟩) i =
            (if hi : i.1 < C.rank n then C.d n (fun j => v ⟨j.1, by dsimp [elemExpand]; omega⟩) ⟨i.1, hi⟩ else _)
          simp [i.isLt] }
    refine ⟨inc, proj, fun n x => funext fun i => by simp [inc, proj, i.isLt], ?_⟩
    let h : ∀ n : ℕ, (Fin ((elemExpand C k).rank n) → ZG G) →ₗ[ZG G] (Fin ((elemExpand C k).rank (n + 1)) → ZG G) :=
      fun n =>
        { toFun := fun v i =>
            if hn : n = k then
              if hi : i.1 = C.rank (n + 1) then
                -v ⟨C.rank n, by dsimp [elemExpand]; split_ifs <;> omega⟩
              else 0
            else 0
          map_add' := fun u v => funext fun i => by
            dsimp; split_ifs <;> simp [add_comm]
          map_smul' := fun r v => funext fun i => by
            dsimp; split_ifs <;> simp }
    refine ⟨h, ?_, ?_⟩
    · intro x; funext i
      change (if hi : i.1 < C.rank 0 then x ⟨i.1, by dsimp [elemExpand]; omega⟩ else 0) - x i =
        (elemExpand C k).d 0 (h 0 x) i
      by_cases hi : i.1 < C.rank 0
      · simp only [hi, ↓reduceDIte, sub_self]
        change 0 = (if hi' : i.1 < C.rank 0 then C.d 0 (fun j => h 0 x ⟨j.1, by dsimp [elemExpand]; omega⟩) ⟨i.1, hi'⟩ else _)
        rw [dif_pos hi]
        have hzero : (fun j : Fin (C.rank 1) => h 0 x ⟨j.1, by dsimp [elemExpand]; omega⟩) = 0 :=
          funext fun j => by
            dsimp [h]
            have hne : j.1 ≠ C.rank 1 := Nat.ne_of_lt j.isLt
            split_ifs <;> first | exact absurd ‹_› hne | rfl
        rw [hzero, map_zero]; rfl
      · simp only [hi, ↓reduceDIte, zero_sub]
        have hk0 : 0 = k := by
          by_contra hne
          have hlt : i.1 < C.rank 0 + if 0 = k ∨ 0 = k + 1 then 1 else 0 := i.isLt
          have hcond : ¬ (0 = k ∨ 0 = k + 1) := by omega
          simp only [hcond, ↓reduceIte, add_zero] at hlt
          exact hi hlt
        have hi_eq : i.1 = C.rank 0 := by
          have hlt : i.1 < C.rank 0 + if 0 = k ∨ 0 = k + 1 then 1 else 0 := i.isLt
          simp only [Or.inl hk0, ↓reduceIte] at hlt
          omega
        change -x i = (if hi' : i.1 < C.rank 0 then _ else if h' : 0 = k then h 0 x ⟨C.rank 1, by dsimp [elemExpand]; split_ifs <;> omega⟩ else 0)
        rw [dif_neg hi, dif_pos hk0]; dsimp [h]; rw [dif_pos hk0, if_pos rfl]
        have hi_fin : i = ⟨C.rank 0, by
            have hlt : C.rank 0 < C.rank 0 + if 0 = k ∨ 0 = k + 1 then 1 else 0 := by
              simp only [Or.inl hk0, ↓reduceIte]; omega
            exact hlt⟩ := Fin.ext hi_eq
        rw [hi_fin]
    · intro n x; funext i
      change (if hi : i.1 < C.rank (n + 1) then x ⟨i.1, by dsimp [elemExpand]; omega⟩ else 0) - x i =
        (elemExpand C k).d (n + 1) (h (n + 1) x) i + h n ((elemExpand C k).d n x) i
      by_cases hi : i.1 < C.rank (n + 1)
      · simp only [hi, ↓reduceDIte, sub_self]
        have hd1 : (elemExpand C k).d (n + 1) (h (n + 1) x) i = 0 := by
          change (if hi' : i.1 < C.rank (n + 1) then C.d (n + 1) (fun j => h (n + 1) x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) ⟨i.1, hi'⟩ else _) = 0
          rw [dif_pos hi]
          have hzero : (fun j : Fin (C.rank (n + 2)) => h (n + 1) x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = 0 :=
            funext fun j => by
              dsimp [h]
              have hne : j.1 ≠ C.rank (n + 2) := Nat.ne_of_lt j.isLt
              split_ifs <;> first | exact absurd ‹_› hne | rfl
          rw [hzero, map_zero]; rfl
        have hh1 : h n ((elemExpand C k).d n x) i = 0 := by
          dsimp [h]
          have hne : i.1 ≠ C.rank (n + 1) := Nat.ne_of_lt hi
          split_ifs <;> first | exact absurd ‹_› hne | rfl
        rw [hd1, hh1, add_zero]
      · simp only [hi, ↓reduceDIte, zero_sub]
        have hi_eq : i.1 = C.rank (n + 1) := by
          have := i.isLt; dsimp [elemExpand] at this; split_ifs at this <;> omega
        have hcase : n + 1 = k ∨ n = k := by
          have := i.isLt; dsimp [elemExpand] at this; split_ifs at this with hc
          · rcases hc with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by omega)
          · omega
        rcases hcase with hk1 | hk0
        · have hne : n ≠ k := by omega
          have hh0 : h n ((elemExpand C k).d n x) i = 0 := by dsimp [h]; rw [dif_neg hne]
          rw [hh0, add_zero]
          have hlt2 : C.rank (n + 2) < (elemExpand C k).rank (n + 2) := by
            dsimp [elemExpand]; rw [if_pos (Or.inr (by omega))]; omega
          change -x i = if hi' : i.1 < C.rank (n + 1) then _ else if hn' : n + 1 = k then h (n + 1) x ⟨C.rank (n + 2), hlt2⟩ else 0
          rw [dif_neg hi, dif_pos hk1]; dsimp [h]; rw [dif_pos hk1, if_pos rfl]
          have hi_fin : i = ⟨C.rank (n + 1), by
              have hlt : C.rank (n + 1) < C.rank (n + 1) + if n + 1 = k ∨ n + 1 = k + 1 then 1 else 0 := by
                simp only [Or.inl hk1, ↓reduceIte]; omega
              exact hlt⟩ := Fin.ext hi_eq
          rw [hi_fin]
        · have hne : n + 1 ≠ k := by omega
          have hd0 : (elemExpand C k).d (n + 1) (h (n + 1) x) i = 0 := by
            change (if hi' : i.1 < C.rank (n + 1) then _ else if hn' : n + 1 = k then _ else 0) = 0
            rw [dif_neg hi, dif_neg hne]
          rw [hd0, zero_add]
          dsimp [h]; rw [dif_pos hk0, if_pos hi_eq]
          congr 1
          change x i = if hi' : C.rank n < C.rank n then _ else if hn' : n = k then x ⟨C.rank (n + 1), by dsimp [elemExpand]; rw [if_pos (Or.inr (by omega))]; omega⟩ else 0
          rw [dif_neg (lt_irrefl _), dif_pos hk0]
          exact congrArg x (Fin.ext hi_eq)
  · intro G _ C k N hkN
    dsimp only [eulerChar, elemExpand]
    have hsplit : ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * ↑(C.rank n + if n = k ∨ n = k + 1 then 1 else 0) =
        (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * ↑(C.rank n)) +
        (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * ↑(if n = k ∨ n = k + 1 then (1 : ℕ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [hsplit]
    have hzero : ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * ↑(if n = k ∨ n = k + 1 then (1 : ℕ) else 0) = 0 := by
      have hk1 : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hk2 : k + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun n _ hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2])]
      rw [Finset.sum_pair (by omega : k ≠ k + 1)]
      simp [pow_succ]
    rw [hzero, add_zero]
  · intro G _ s₁ s₂ g₁ g₂
    apply Units.ext
    cases s₁ <;> cases s₂ <;> simp [trivUnit, MonoidAlgebra.single_mul_single]
  · intro G S _ act ⟨h1, hmul, hfree⟩
    let sS : Setoid S := ⟨fun s t => ∃ g : G, act g s = t,
      ⟨fun s => ⟨1, by simp [h1]⟩,
       fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hmul, inv_mul_cancel, h1]⟩,
       fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [hmul, hg, hh]⟩⟩⟩
    let rep (q : @Quotient S sS) : S := @Quotient.out S sS q
    refine ⟨{
      toFun := fun p => act p.1 (rep p.2)
      invFun := fun s =>
        let q : @Quotient S sS := @Quotient.mk S sS s
        let hg : ∃ g : G, act g (rep q) = s := @Quotient.exact S sS (rep q) s (@Quotient.out_eq S sS q)
        (Classical.choose hg, q)
      left_inv := fun ⟨g, q⟩ => by
        have hq : @Quotient.mk S sS (act g (rep q)) = q :=
          (@Quotient.sound S sS (act g (rep q)) (rep q) ⟨g⁻¹, by rw [← hmul, inv_mul_cancel, h1]⟩).trans (@Quotient.out_eq S sS q)
        have hgen : ∀ (q' : @Quotient S sS) (hq' : q' = q)
            (hg : ∃ h : G, act h (rep q') = act g (rep q)),
            (Classical.choose hg, q') = (g, q) := by
          rintro q' rfl hg
          congr 1
          have hspec := Classical.choose_spec hg
          have : act (g⁻¹ * Classical.choose hg) (rep q') = rep q' := by
            rw [hmul, hspec, ← hmul, inv_mul_cancel, h1]
          exact (eq_of_inv_mul_eq_one (hfree _ _ this)).symm
        exact hgen _ hq _
      right_inv := fun s => Classical.choose_spec (@Quotient.exact S sS (rep (@Quotient.mk S sS s)) s (@Quotient.out_eq S sS (@Quotient.mk S sS s))) }⟩
