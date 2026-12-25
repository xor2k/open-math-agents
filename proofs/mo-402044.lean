import OMAStatements.S_mo_402044
import Mathlib

open OMA.S_mo_402044

private lemma finPtHom_ext {n m : ℕ} {f g : FinPtHom n m}
    (h : ∀ i : Fin n, f.toFun (some i) = g.toFun (some i)) : f = g := by
  cases f with | mk ft fn =>
  cases g with | mk gt gn =>
  congr 1; funext x
  cases x with
  | none => exact fn.trans gn.symm
  | some i => exact h i

private lemma special_iff_segal (X : GammaSet.{u}) :
    IsSpecial X ↔ (∀ x y : X.obj 0, x = y) ∧ ∀ n : ℕ, Function.Bijective (segalMap X n) := by
  constructor
  · intro hS
    have h0 : ∀ x y : X.obj 0, x = y := by
      have hinj := (hS 0 0).1
      intro x y
      apply hinj
      have hL : wedgeLeft 0 0 = FinPtHom.id 0 := finPtHom_ext fun i => i.elim0
      have hR : wedgeRight 0 0 = FinPtHom.id 0 := finPtHom_ext fun i => i.elim0
      have hx : wedgeMap X 0 0 x = (x, x) := by
        simp [wedgeMap, hL, hR, X.map_id]
      have hy : wedgeMap X 0 0 y = (y, y) := by
        simp [wedgeMap, hL, hR, X.map_id]
      -- Use hS 0 0 surjectivity on (x, y)
      rcases (hS 0 0).2 (x, y) with ⟨z, hz⟩
      have hz' : (z, z) = (x, y) := by
        have : wedgeMap X 0 0 z = (z, z) := by simp [wedgeMap, hL, hR, X.map_id]
        exact this.symm.trans hz
      have hxy : x = y := (congrArg Prod.fst hz').symm.trans (congrArg Prod.snd hz')
      rw [hx, hy, hxy]
    have hseg : ∀ n : ℕ, Function.Bijective (segalMap X n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun x y _ => h0 x y, fun f => ⟨X.pt 0, funext fun i => i.elim0⟩⟩
      | succ n ih =>
        have hcompL : ∀ i : Fin n,
            (inertProj n i).comp (wedgeLeft n 1) = inertProj (n + 1) i.castSucc := fun i =>
          finPtHom_ext fun k => by
            dsimp only [FinPtHom.comp, inertProj, wedgeLeft]
            by_cases hk : k.1 < n
            · simp only [hk, ↓reduceDIte]
              have : (⟨k.1, hk⟩ : Fin n) = i ↔ k = i.castSucc := by
                simp [Fin.ext_iff]
              simp [this]
            · simp only [hk, ↓reduceDIte]
              have : k ≠ i.castSucc := by intro he; exact hk (he ▸ i.2)
              simp [this]
        have hcompR : wedgeRight n 1 = inertProj (n + 1) (Fin.last n) :=
          finPtHom_ext fun k => by
            dsimp only [inertProj, wedgeRight]
            by_cases hk : n ≤ k.1
            · simp only [hk, ↓reduceDIte]
              have hkl : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
              simp only [hkl, ↓reduceIte]
              congr 1; exact Fin.ext (by simp)
            · simp only [hk, ↓reduceDIte]
              have : k ≠ Fin.last n := by intro he; exact hk (by simp [he])
              simp [this]
        constructor
        · intro x y hxy
          apply (hS n 1).1
          apply Prod.ext
          · apply ih.1
            funext i
            have hi := congrFun hxy i.castSucc
            dsimp only [segalMap, wedgeMap] at hi ⊢
            rw [← X.map_comp, hcompL i, ← X.map_comp, hcompL i]
            exact hi
          · dsimp only [wedgeMap]
            rw [hcompR]
            exact congrFun hxy (Fin.last n)
        · intro f
          rcases ih.2 (fun i => f i.castSucc) with ⟨a, ha⟩
          rcases (hS n 1).2 (a, f (Fin.last n)) with ⟨x, hx⟩
          have hxL : X.map (wedgeLeft n 1) x = a := congrArg Prod.fst hx
          have hxR : X.map (wedgeRight n 1) x = f (Fin.last n) := congrArg Prod.snd hx
          refine ⟨x, funext fun k => ?_⟩
          refine Fin.lastCases ?_ ?_ k
          · dsimp only [segalMap]
            rw [← hcompR, hxR]
          · intro i
            dsimp only [segalMap]
            rw [← hcompL i, X.map_comp, hxL]
            exact congrFun ha i
    exact ⟨h0, hseg⟩
  · rintro ⟨h0, hseg⟩ n m
    have hcompL : ∀ i : Fin n,
        (inertProj n i).comp (wedgeLeft n m) = inertProj (n + m) ⟨i.1, by omega⟩ := fun i =>
      finPtHom_ext fun k => by
        dsimp only [FinPtHom.comp, inertProj, wedgeLeft]
        by_cases hk : k.1 < n
        · simp only [hk, ↓reduceDIte]
          have : (⟨k.1, hk⟩ : Fin n) = i ↔ k = ⟨i.1, by omega⟩ := by simp [Fin.ext_iff]
          simp [this]
        · simp only [hk, ↓reduceDIte]
          have : k ≠ ⟨i.1, by omega⟩ := by intro he; exact hk (by simp [he, i.2])
          simp [this]
    have hcompR : ∀ j : Fin m,
        (inertProj m j).comp (wedgeRight n m) = inertProj (n + m) ⟨n + j.1, by omega⟩ := fun j =>
      finPtHom_ext fun k => by
        dsimp only [FinPtHom.comp, inertProj, wedgeRight]
        by_cases hk : n ≤ k.1
        · simp only [hk, ↓reduceDIte]
          have : (⟨k.1 - n, by omega⟩ : Fin m) = j ↔ k = ⟨n + j.1, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [this]
        · simp only [hk, ↓reduceDIte]
          have : k ≠ ⟨n + j.1, by omega⟩ := by intro he; exact hk (by simp [he])
          simp [this]
    constructor
    · intro x y hxy
      have hL := congrArg Prod.fst hxy
      have hR := congrArg Prod.snd hxy
      apply (hseg (n + m)).1
      funext k
      dsimp only [segalMap]
      by_cases hk : k.1 < n
      · have hk' : k = ⟨k.1, by omega⟩ := rfl
        have := hcompL ⟨k.1, hk⟩
        rw [← this, X.map_comp, X.map_comp]
        exact congrArg (X.map (inertProj n ⟨k.1, hk⟩)) hL
      · have hj : k.1 - n < m := by omega
        have hkeq : k = ⟨n + (k.1 - n), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkeq, ← hcompR ⟨k.1 - n, hj⟩, X.map_comp, X.map_comp]
        exact congrArg (X.map (inertProj m ⟨k.1 - n, hj⟩)) hR
    · rintro ⟨a, b⟩
      let f : Fin (n + m) → X.obj 1 := fun k =>
        if hk : k.1 < n then segalMap X n a ⟨k.1, hk⟩
        else segalMap X m b ⟨k.1 - n, by omega⟩
      rcases (hseg (n + m)).2 f with ⟨x, hx⟩
      refine ⟨x, Prod.ext ?_ ?_⟩
      · apply (hseg n).1
        funext i
        dsimp only [segalMap, wedgeMap]
        rw [← X.map_comp, hcompL i]
        have hi := congrFun hx ⟨i.1, by omega⟩
        dsimp only [segalMap, f] at hi
        simpa [i.2] using hi
      · apply (hseg m).1
        funext j
        dsimp only [segalMap, wedgeMap]
        rw [← X.map_comp, hcompR j]
        have hj := congrFun hx ⟨n + j.1, by omega⟩
        dsimp only [segalMap, f] at hj
        have hnot : ¬ (n + j.1 < n) := by omega
        simp only [hnot, ↓reduceDIte] at hj
        simpa using hj

private lemma gamma_alg (X : GammaSet.{u}) (hseg : ∀ n : ℕ, Function.Bijective (segalMap X n)) :
    (∀ x, gammaMul X hseg (X.pt 1) x = x) ∧
    (∀ x, gammaMul X hseg x (X.pt 1) = x) ∧
    (∀ x y, gammaMul X hseg x y = gammaMul X hseg y x) ∧
    (∀ x y z, gammaMul X hseg (gammaMul X hseg x y) z = gammaMul X hseg x (gammaMul X hseg y z)) ∧
    (Function.Bijective (shearMap X) ↔ ∀ x : X.obj 1, ∃ y : X.obj 1, gammaMul X hseg x y = X.pt 1) := by
  let pair : X.obj 1 → X.obj 1 → X.obj 2 := fun x y => Function.surjInv (hseg 2).2 ![x, y]
  have hpair_eq : ∀ x y, segalMap X 2 (pair x y) = ![x, y] := fun x y =>
    Function.surjInv_eq (hseg 2).2 ![x, y]
  have hpair0 : ∀ x y, X.map (inertProj 2 0) (pair x y) = x := fun x y =>
    congrFun (hpair_eq x y) 0
  have hpair1 : ∀ x y, X.map (inertProj 2 1) (pair x y) = y := fun x y =>
    congrFun (hpair_eq x y) 1
  have hpair_of : ∀ z : X.obj 2, pair (X.map (inertProj 2 0) z) (X.map (inertProj 2 1) z) = z := by
    intro z
    apply (hseg 2).1
    rw [hpair_eq]
    funext i; fin_cases i <;> rfl
  have hmul_eq : ∀ x y, gammaMul X hseg x y = X.map foldMap (pair x y) := fun _ _ => rfl
  -- Right unit via i0 : ⟨1⟩ → ⟨2⟩ sending some 0 ↦ some 0
  have hru : ∀ x, gammaMul X hseg x (X.pt 1) = x := by
    intro x
    let i0 : FinPtHom 1 2 := ⟨fun | none => none | some _ => some 0, rfl⟩
    have hcomp0 : (inertProj 2 0).comp i0 = FinPtHom.id 1 := finPtHom_ext fun k => by fin_cases k; rfl
    have hcomp1 : (inertProj 2 1).comp i0 = ⟨fun _ => none, rfl⟩ := finPtHom_ext fun k => by fin_cases k; rfl
    have hfold : foldMap.comp i0 = FinPtHom.id 1 := finPtHom_ext fun k => by fin_cases k; rfl
    have hz : X.map i0 x = pair x (X.pt 1) := by
      apply (hseg 2).1
      rw [hpair_eq]
      funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨0, by decide⟩) = inertProj 2 0 from rfl, hcomp0, X.map_id]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨1, by decide⟩) = inertProj 2 1 from rfl, hcomp1]
        have hfac : (⟨fun _ => none, rfl⟩ : FinPtHom 1 1) =
            (⟨fun _ => none, rfl⟩ : FinPtHom 0 1).comp ⟨fun _ => none, rfl⟩ :=
          finPtHom_ext fun _ => rfl
        rw [hfac, X.map_comp]
        have h0 : X.map (⟨fun _ => none, rfl⟩ : FinPtHom 1 0) x = X.pt 0 :=
          (hseg 0).1 (funext fun k => k.elim0)
        rw [h0, X.map_pt]; rfl
    rw [hmul_eq, ← hz, ← X.map_comp, hfold, X.map_id]
  -- Commutativity via swap : ⟨2⟩ → ⟨2⟩
  have hcomm : ∀ x y, gammaMul X hseg x y = gammaMul X hseg y x := by
    intro x y
    let sw : FinPtHom 2 2 := ⟨fun | none => none | some 0 => some 1 | some 1 => some 0, rfl⟩
    have h0 : (inertProj 2 0).comp sw = inertProj 2 1 := finPtHom_ext fun k => by fin_cases k <;> rfl
    have h1 : (inertProj 2 1).comp sw = inertProj 2 0 := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hf : foldMap.comp sw = foldMap := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hz : X.map sw (pair x y) = pair y x := by
      apply (hseg 2).1
      rw [hpair_eq]
      funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨0, by decide⟩) = inertProj 2 0 from rfl, h0, hpair1]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨1, by decide⟩) = inertProj 2 1 from rfl, h1, hpair0]; rfl
    rw [hmul_eq, hmul_eq, ← hz, ← X.map_comp, hf]
  have hlu : ∀ x, gammaMul X hseg (X.pt 1) x = x := fun x => (hcomm _ _).trans (hru x)
  -- Associativity via triple : X 3
  have hassoc : ∀ x y z,
      gammaMul X hseg (gammaMul X hseg x y) z = gammaMul X hseg x (gammaMul X hseg y z) := by
    intro x y z
    let w : X.obj 3 := Function.surjInv (hseg 3).2 ![x, y, z]
    have hw : segalMap X 3 w = ![x, y, z] := Function.surjInv_eq (hseg 3).2 ![x, y, z]
    have hw0 : X.map (inertProj 3 0) w = x := congrFun hw 0
    have hw1 : X.map (inertProj 3 1) w = y := congrFun hw 1
    have hw2 : X.map (inertProj 3 2) w = z := congrFun hw 2
    let pL : FinPtHom 3 2 := ⟨fun | none => none | some 0 => some 0 | some 1 => some 0 | some 2 => some 1, rfl⟩
    let pR : FinPtHom 3 2 := ⟨fun | none => none | some 0 => some 0 | some 1 => some 1 | some 2 => some 1, rfl⟩
    let q01 : FinPtHom 3 2 := ⟨fun | none => none | some 0 => some 0 | some 1 => some 1 | some 2 => none, rfl⟩
    let q12 : FinPtHom 3 2 := ⟨fun | none => none | some 0 => none | some 1 => some 0 | some 2 => some 1, rfl⟩
    have hLfold : foldMap.comp q01 = (inertProj 2 0).comp pL := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hL2 : inertProj 3 2 = (inertProj 2 1).comp pL := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hR0 : inertProj 3 0 = (inertProj 2 0).comp pR := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hRfold : foldMap.comp q12 = (inertProj 2 1).comp pR := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hfL : foldMap.comp pL = foldMap.comp pR := finPtHom_ext fun k => by fin_cases k <;> rfl
    have hq01 : X.map q01 w = pair x y := by
      apply (hseg 2).1; rw [hpair_eq]; funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp]
        have : (inertProj 2 ⟨0, by decide⟩).comp q01 = inertProj 3 0 := finPtHom_ext fun k => by fin_cases k <;> rfl
        rw [this, hw0]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp]
        have : (inertProj 2 ⟨1, by decide⟩).comp q01 = inertProj 3 1 := finPtHom_ext fun k => by fin_cases k <;> rfl
        rw [this, hw1]; rfl
    have hq12 : X.map q12 w = pair y z := by
      apply (hseg 2).1; rw [hpair_eq]; funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp]
        have : (inertProj 2 ⟨0, by decide⟩).comp q12 = inertProj 3 1 := finPtHom_ext fun k => by fin_cases k <;> rfl
        rw [this, hw1]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp]
        have : (inertProj 2 ⟨1, by decide⟩).comp q12 = inertProj 3 2 := finPtHom_ext fun k => by fin_cases k <;> rfl
        rw [this, hw2]; rfl
    have hpL : X.map pL w = pair (gammaMul X hseg x y) z := by
      apply (hseg 2).1; rw [hpair_eq]; funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨0, by decide⟩) = inertProj 2 0 from rfl, ← hLfold, X.map_comp, hq01]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨1, by decide⟩) = inertProj 2 1 from rfl, ← hL2, hw2]; rfl
    have hpR : X.map pR w = pair x (gammaMul X hseg y z) := by
      apply (hseg 2).1; rw [hpair_eq]; funext i; fin_cases i
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨0, by decide⟩) = inertProj 2 0 from rfl, ← hR0, hw0]; rfl
      · dsimp only [segalMap]; rw [← X.map_comp, show (inertProj 2 ⟨1, by decide⟩) = inertProj 2 1 from rfl, ← hRfold, X.map_comp, hq12]; rfl
    rw [hmul_eq (gammaMul X hseg x y) z, hmul_eq x (gammaMul X hseg y z), ← hpL, ← hpR, ← X.map_comp, ← X.map_comp, hfL]
  -- Shear equivalence
  have hshear : Function.Bijective (shearMap X) ↔
      ∀ x : X.obj 1, ∃ y : X.obj 1, gammaMul X hseg x y = X.pt 1 := by
    have hshear_pair : ∀ x y, shearMap X (pair x y) = (gammaMul X hseg x y, x) := by
      intro x y; exact Prod.ext rfl (hpair0 x y)
    constructor
    · intro hbij x
      rcases hbij.2 (X.pt 1, x) with ⟨z, hz⟩
      refine ⟨X.map (inertProj 2 1) z, ?_⟩
      have h1 : shearMap X (pair (X.map (inertProj 2 0) z) (X.map (inertProj 2 1) z)) = (X.pt 1, x) := by
        rw [hpair_of z]; exact hz
      rw [hshear_pair] at h1
      have hx : X.map (inertProj 2 0) z = x := congrArg Prod.snd h1
      rw [← hx]
      exact congrArg Prod.fst h1
    · intro hinv
      constructor
      · intro z₁ z₂ h
        set x₁ := X.map (inertProj 2 0) z₁
        set y₁ := X.map (inertProj 2 1) z₁
        set x₂ := X.map (inertProj 2 0) z₂
        set y₂ := X.map (inertProj 2 1) z₂
        have hx : x₁ = x₂ := congrArg Prod.snd h
        have hm : gammaMul X hseg x₁ y₁ = gammaMul X hseg x₂ y₂ := by
          have := congrArg Prod.fst h
          rw [← hpair_of z₁, ← hpair_of z₂] at this
          exact this
        rw [hx] at hm
        rcases hinv x₂ with ⟨ix, hix⟩
        have hy : y₁ = y₂ := calc
          y₁ = gammaMul X hseg (X.pt 1) y₁ := (hlu y₁).symm
          _ = gammaMul X hseg (gammaMul X hseg ix x₂) y₁ := by rw [hcomm ix x₂, hix]
          _ = gammaMul X hseg ix (gammaMul X hseg x₂ y₁) := hassoc _ _ _
          _ = gammaMul X hseg ix (gammaMul X hseg x₂ y₂) := by rw [hm]
          _ = gammaMul X hseg (gammaMul X hseg ix x₂) y₂ := (hassoc _ _ _).symm
          _ = gammaMul X hseg (X.pt 1) y₂ := by rw [hcomm ix x₂, hix]
          _ = y₂ := hlu y₂
        exact (hpair_of z₁).symm.trans ((congrArg₂ pair hx hy).trans (hpair_of z₂))
      · rintro ⟨t, x⟩
        rcases hinv x with ⟨ix, hix⟩
        refine ⟨pair x (gammaMul X hseg ix t), ?_⟩
        rw [hshear_pair]
        apply Prod.ext
        · rw [← hassoc, hix, hlu]
        · rfl
  exact ⟨hlu, hru, hcomm, hassoc, hshear⟩

private lemma monoidGammaSet_special (M : Type u) [AddCommMonoid M] :
    IsSpecial (monoidGammaSet M) := by
  intro n m
  constructor
  · intro v₁ v₂ h
    have hL := congrArg Prod.fst h
    have hR := congrArg Prod.snd h
    funext k
    by_cases hk : k.1 < n
    · have hkL := congrFun hL ⟨k.1, hk⟩
      have hset : Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeLeft n m).toFun (some i) = some ⟨k.1, hk⟩) = {k} := by
        ext i; dsimp only [wedgeLeft]
        by_cases hi : i.1 < n
        · simp [hi, Fin.ext_iff]
        · simp [hi]; intro he; exact hi (by simp [he, hk])
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeLeft n m).toFun (some i) = some ⟨k.1, hk⟩), (v₁ : Fin (n + m) → M) i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeLeft n m).toFun (some i) = some ⟨k.1, hk⟩), (v₂ : Fin (n + m) → M) i at hkL
      rw [hset] at hkL
      exact (Finset.sum_singleton (v₁ : Fin (n + m) → M) k).symm.trans
        (hkL.trans (Finset.sum_singleton (v₂ : Fin (n + m) → M) k))
    · have hkR := congrFun hR ⟨k.1 - n, by omega⟩
      have hset : Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeRight n m).toFun (some i) = some ⟨k.1 - n, by omega⟩) = {k} := by
        ext i; dsimp only [wedgeRight]
        by_cases hi : n ≤ i.1
        · simp [hi, Fin.ext_iff]; omega
        · simp [hi]; intro he; exact hi (by simp [he]; omega)
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeRight n m).toFun (some i) = some ⟨k.1 - n, by omega⟩), (v₁ : Fin (n + m) → M) i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeRight n m).toFun (some i) = some ⟨k.1 - n, by omega⟩), (v₂ : Fin (n + m) → M) i at hkR
      rw [hset] at hkR
      exact (Finset.sum_singleton (v₁ : Fin (n + m) → M) k).symm.trans
        (hkR.trans (Finset.sum_singleton (v₂ : Fin (n + m) → M) k))
  · rintro ⟨a, b⟩
    let v : Fin (n + m) → M := fun k =>
      if hk : k.1 < n then a ⟨k.1, hk⟩ else b ⟨k.1 - n, by omega⟩
    refine ⟨v, Prod.ext ?_ ?_⟩
    · funext j
      have hset : Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeLeft n m).toFun (some i) = some j) = {⟨j.1, by omega⟩} := by
        ext i; dsimp only [wedgeLeft]
        by_cases hi : i.1 < n
        · simp [hi, Fin.ext_iff]
        · simp [hi]; intro he; exact hi (by simp [he, j.2])
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeLeft n m).toFun (some i) = some j), v i) = a j
      rw [hset, Finset.sum_singleton]
      exact dif_pos j.2
    · funext j
      have hset : Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeRight n m).toFun (some i) = some j) = {⟨n + j.1, by omega⟩} := by
        ext i; dsimp only [wedgeRight]
        by_cases hi : n ≤ i.1
        · simp [hi, Fin.ext_iff]; omega
        · simp [hi]; intro he; exact hi (by simp [he])
      have hnot : ¬ (n + j.1 < n) := by omega
      change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + m) =>
          (wedgeRight n m).toFun (some i) = some j), v i) = b j
      rw [hset, Finset.sum_singleton]
      dsimp only [v]
      rw [dif_neg hnot]
      congr 1; exact Fin.ext (by dsimp; omega)

theorem OMA.solution : type_of% @OMA.S_mo_402044.main := by
  refine ⟨fun X => ⟨special_iff_segal X, gamma_alg X⟩, ?_, ?_⟩
  · refine ⟨monoidGammaSet_special _, fun hbij => ?_⟩
    have h0 : ∀ v : Fin 2 → ULift ℕ,
        shearMap (monoidGammaSet (ULift ℕ)) v =
          (fun _ => ⟨(v 0).down + (v 1).down⟩, fun _ => v 0) := by
      intro v
      apply Prod.ext
      · funext j; fin_cases j
        have hs : Finset.univ.filter (fun i : Fin 2 => foldMap.toFun (some i) = some ⟨0, by decide⟩) = Finset.univ := by
          ext i; fin_cases i <;> simp [foldMap]
        change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => foldMap.toFun (some i) = some ⟨0, by decide⟩), v i) =
          ⟨(v 0).down + (v 1).down⟩
        rw [hs, Fin.sum_univ_two]; rfl
      · funext j; fin_cases j
        have hs : Finset.univ.filter (fun i : Fin 2 => (inertProj 2 0).toFun (some i) = some 0) = {0} := by
          ext i; fin_cases i <;> simp [inertProj]
        simp [shearMap, monoidGammaSet, hs]
    rcases hbij.2 (fun _ => ⟨0⟩, fun _ => ⟨1⟩) with ⟨v, hv⟩
    rw [h0 v] at hv
    have h1 := congrFun (congrArg Prod.fst hv) 0
    have h2 := congrFun (congrArg Prod.snd hv) 0
    have h1' : (v 0).down + (v 1).down = 0 := congrArg ULift.down h1
    have h2' : (v 0).down = 1 := congrArg ULift.down h2
    omega
  · refine ⟨monoidGammaSet_special _, ?_⟩
    have h0 : ∀ v : Fin 2 → ULift ℤ,
        shearMap (monoidGammaSet (ULift ℤ)) v =
          (fun _ => ⟨(v 0).down + (v 1).down⟩, fun _ => v 0) := by
      intro v
      apply Prod.ext
      · funext j; fin_cases j
        have hs : Finset.univ.filter (fun i : Fin 2 => foldMap.toFun (some i) = some ⟨0, by decide⟩) = Finset.univ := by
          ext i; fin_cases i <;> simp [foldMap]
        change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => foldMap.toFun (some i) = some ⟨0, by decide⟩), v i) =
          ⟨(v 0).down + (v 1).down⟩
        rw [hs, Fin.sum_univ_two]; rfl
      · funext j; fin_cases j
        have hs : Finset.univ.filter (fun i : Fin 2 => (inertProj 2 0).toFun (some i) = some 0) = {0} := by
          ext i; fin_cases i <;> simp [inertProj]
        simp [shearMap, monoidGammaSet, hs]
    constructor
    · intro v₁ v₂ h
      rw [h0 v₁, h0 v₂] at h
      have h1 : (v₁ 0).down + (v₁ 1).down = (v₂ 0).down + (v₂ 1).down :=
        congrArg ULift.down (congrFun (congrArg Prod.fst h) 0)
      have h2 : (v₁ 0).down = (v₂ 0).down :=
        congrArg ULift.down (congrFun (congrArg Prod.snd h) 0)
      funext i; fin_cases i
      · exact ULift.ext _ _ h2
      · exact ULift.ext _ _ (show (v₁ 1).down = (v₂ 1).down by omega)
    · rintro ⟨t, x⟩
      refine ⟨![x 0, ⟨(t 0).down - (x 0).down⟩], ?_⟩
      rw [h0]
      apply Prod.ext
      · funext j; fin_cases j; exact ULift.ext _ _ (by simp)
      · funext j; fin_cases j; rfl
