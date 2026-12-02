import OMAStatements.S_mo_201516

open OMA.S_mo_201516
open scoped BigOperators

namespace OMA.Mo201516

open Finset Matrix
open scoped Classical

private abbrev Mat (F : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) F

private theorem left_inverse {F : Type} [Field F] {m n : ℕ}
    (A : Mat F m n) (hA : Function.Injective A.mulVec) :
    ∃ C : Mat F n m, C * A = 1 := by
  obtain ⟨C, hC⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  exact ⟨LinearMap.toMatrix' C, Matrix.toLin'.injective (by simpa [Matrix.toLin'_mul] using hC)⟩

private theorem right_inverse {F : Type} [Field F] {m n : ℕ}
    (P : Mat F m n) (hP : Function.Surjective P.mulVec) :
    ∃ Q : Mat F n m, P * Q = 1 := by
  obtain ⟨Q, hQ⟩ := (Matrix.toLin' P).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hP)
  exact ⟨LinearMap.toMatrix' Q, Matrix.toLin'.injective (by simpa [Matrix.toLin'_mul] using hQ)⟩

private theorem injective_of_left_inverse {F : Type} [Field F] {m n : ℕ}
    {A : Mat F m n} {C : Mat F n m} (h : C * A = 1) : Function.Injective A.mulVec := by
  have hc : Function.LeftInverse C.mulVec A.mulVec := fun x => by
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact hc.injective

private theorem surjective_of_right_inverse {F : Type} [Field F] {m n : ℕ}
    {P : Mat F m n} {Q : Mat F n m} (h : P * Q = 1) : Function.Surjective P.mulVec := by
  intro x
  exact ⟨Q.mulVec x, by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩

private theorem sum_fibers {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → κ) (f : ι → ℂ) (w : κ → ℂ) :
    ∑ y, w y * (∑ x, if p x = y then f x else 0) = ∑ x, w (p x) * f x := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- A compatible pair of values for `L * A` and `P * L` can be attained simultaneously. -/
private theorem compatible_lift {F : Type} [Field F] {n r s : ℕ}
    {A : Mat F n r} {P : Mat F s r} {B : Mat F s n} {X : Mat F r r}
    (C : Mat F r n) (Q : Mat F r s) (hC : C * A = 1) (hQ : P * Q = 1)
    (hX : P * X = B * A) :
    ∃ L : Mat F r n, L * A = X ∧ P * L = B := by
  refine ⟨X * C + Q * (B - P * (X * C)), ?_, ?_⟩
  · have hPX : (P * (X * C)) * A = B * A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc X, hC, Matrix.mul_one, hX]
    rw [Matrix.add_mul, Matrix.mul_assoc X C A, hC, Matrix.mul_one,
      Matrix.mul_assoc Q, Matrix.sub_mul, hPX, sub_self, Matrix.mul_zero, add_zero]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc P Q, hQ, Matrix.one_mul]
    abel

/-- Every surjective target (P) gives a vanishing fiber sum by averaging the left-inverse sums. -/
private theorem surjective_fiber_sum {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r s : ℕ}
    (f : FullRankMat F n r → ℂ)
    (h : ∀ L : Mat F r n, (∑ A : FullRankMat F n r, if L * A.1 = 1 then f A else 0) = 0)
    (P : Mat F s r) (hP : Function.Surjective P.mulVec) (B : Mat F s n) :
    (∑ A : FullRankMat F n r, if B * A.1 = P then f A else 0) = 0 := by
  classical
  obtain ⟨Q, hQ⟩ := right_inverse P hP
  let S : Finset (Mat F r n) := univ.filter (fun L => P * L = B)
  let T : Finset (Mat F r r) := univ.filter (fun X => P * X = P)
  have hS : S.card ≠ 0 := by
    apply Finset.card_ne_zero.mpr
    exact ⟨Q * B, by simp [S, ← Matrix.mul_assoc, hQ]⟩
  let fiber (A : FullRankMat F n r) (X : Mat F r r) :=
    S.filter (fun L => L * A.1 = X)
  have hcard (A : FullRankMat F n r) (hA : B * A.1 = P) :
      S.card = T.card * (fiber A 1).card := by
    obtain ⟨C, hC⟩ := left_inverse A.1 A.2
    let φ : Mat F r n →+ (Mat F r r × Mat F s n) :=
      { toFun := fun L => (L * A.1, P * L)
        map_zero' := by simp
        map_add' := by simp [Matrix.add_mul, Matrix.mul_add] }
    have hmem {X : Mat F r r} (hX : P * X = P) : (X, B) ∈ Set.range φ := by
      obtain ⟨L, hL, hL'⟩ := compatible_lift C Q hC hQ (hX.trans hA.symm)
      exact ⟨L, Prod.ext hL hL'⟩
    have heq (X : Mat F r r) (hX : X ∈ T) : (fiber A X).card = (fiber A 1).card := by
      have hh := AddMonoidHom.card_fiber_eq_of_mem_range φ
        (hmem (by simpa [T] using hX)) (hmem (by simp : P * (1 : Mat F r r) = P))
      simpa [φ, fiber, S, Finset.filter_filter, and_comm] using hh
    calc
      S.card = ∑ X ∈ T, (fiber A X).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro L hL
        have hLB : P * L = B := by simpa [S] using hL
        simp [T, ← Matrix.mul_assoc, hLB, hA]
      _ = T.card * (fiber A 1).card := by
        simp [Finset.sum_congr rfl heq]
  have hnone (A : FullRankMat F n r) (hA : B * A.1 ≠ P) : fiber A 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro L hL
    have hL' : P * L = B ∧ L * A.1 = 1 := by simpa [fiber, S] using hL
    apply hA
    rw [← hL'.1, Matrix.mul_assoc, hL'.2, Matrix.mul_one]
  have hsum : ∑ A : FullRankMat F n r, ((fiber A 1).card : ℂ) * f A = 0 := by
    calc
      _ = ∑ A : FullRankMat F n r, ∑ L ∈ S, if L * A.1 = 1 then f A else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [← Finset.sum_filter]
        simp [fiber]
      _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero (fun L _ => h L)
  have hz : (S.card : ℂ) * (∑ A : FullRankMat F n r, if B * A.1 = P then f A else 0) = 0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ A : FullRankMat F n r, (T.card : ℂ) * (((fiber A 1).card : ℂ) * f A) := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases hA : B * A.1 = P
        · rw [if_pos hA, hcard A hA, Nat.cast_mul, mul_assoc]
        · simp [hA, hnone A hA]
      _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hS)

/-- Orthogonality of additive characters for the rectangular trace pairing. -/
private theorem trace_char_sum {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (M : Mat F n r) :
    (∑ B : Mat F r n, ψ (B * M).trace) =
      if M = 0 then (Fintype.card (Mat F r n) : ℂ) else 0 := by
  classical
  by_cases hM : M = 0
  · simp [hM]
  rw [if_neg hM]
  let t : Mat F r n →+ F :=
    { toFun := fun B => (B * M).trace
      map_zero' := by simp
      map_add' := by simp [Matrix.add_mul] }
  change (∑ B, (ψ.compAddMonoidHom t) B) = 0
  apply AddChar.sum_eq_zero_of_ne_one
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  refine AddChar.ne_one_iff.mpr ⟨Matrix.single j i (a / M i j), ?_⟩
  simpa [t, Matrix.trace_single_mul, smul_eq_mul, div_mul_cancel₀ _ hij] using ha

private theorem eq_zero_of_all_fibers {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (f : FullRankMat F n r → ℂ)
    (h : ∀ (B : Mat F r n) (D : Mat F r r),
      (∑ A : FullRankMat F n r, if B * A.1 = D then f A else 0) = 0) :
    f = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  have hψ' : ψ ≠ 1 := AddChar.ne_one_iff.mpr ⟨1, hψ⟩
  funext A₀
  have hb (B : Mat F r n) :
      (∑ A : FullRankMat F n r, ψ (B * (A.1 - A₀.1)).trace * f A) = 0 := by
    simpa [h B, Matrix.mul_sub] using
      (sum_fibers (fun A : FullRankMat F n r => B * A.1) f
        (fun D : Mat F r r => ψ (D - B * A₀.1).trace)).symm
  have hz : (∑ A : FullRankMat F n r,
      (∑ B : Mat F r n, ψ (B * (A.1 - A₀.1)).trace) * f A) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun B _ => hb B)
  simp_rw [trace_char_sum ψ hψ', sub_eq_zero, Subtype.val_inj, ite_mul, zero_mul] at hz
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem rank_factor {F : Type} [Field F] {r : ℕ} (D : Mat F r r) :
    ∃ (P : Mat F D.rank r) (I : Mat F r D.rank),
      Function.Surjective P.mulVec ∧ Function.Injective I.mulVec ∧ I * P = D := by
  let d := Matrix.toLin' D
  let e : LinearMap.range d ≃ₗ[F] (Fin D.rank → F) :=
    (Module.finBasis F (LinearMap.range d)).equivFun
  let p := e.toLinearMap.comp d.rangeRestrict
  let i := (LinearMap.range d).subtype.comp e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' i, ?_, ?_, ?_⟩
  · change Function.Surjective (Matrix.toLin' (LinearMap.toMatrix' p))
    rw [Matrix.toLin'_toMatrix']
    exact e.surjective.comp (LinearMap.range_eq_top.mp d.range_rangeRestrict)
  · change Function.Injective (Matrix.toLin' (LinearMap.toMatrix' i))
    rw [Matrix.toLin'_toMatrix']
    exact Subtype.val_injective.comp e.symm.injective
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    simp [i, p, d]

/-- If `C * D = P` is surjective and `rank D ≤ rank P`, then `D` factors through `P`. -/
private theorem factor_of_rank_le {F : Type} [Field F] {r s : ℕ}
    (D : Mat F r r) (C : Mat F s r) (P : Mat F s r) (Q : Mat F r s)
    (hP : Function.Surjective P.mulVec) (hQ : P * Q = 1)
    (hD : D.rank ≤ s) (h : C * D = P) : (D * Q) * P = D := by
  let d := Matrix.toLin' D
  let k := (Matrix.toLin' C).comp (LinearMap.range d).subtype
  have hx (x : Fin r → F) : k (d.rangeRestrict x) = P.mulVec x := by
    change C.mulVec (D.mulVec x) = P.mulVec x
    rw [Matrix.mulVec_mulVec, h]
  have hk : Function.Surjective k := by
    intro y
    obtain ⟨x, rfl⟩ := hP y
    exact ⟨d.rangeRestrict x, hx x⟩
  have hdimeq : Module.finrank F (LinearMap.range d) = Module.finrank F (Fin s → F) :=
    le_antisymm (by rw [Module.finrank_fin_fun]; exact hD)
      (k.finrank_le_finrank_of_surjective hk)
  have hki := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hk
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply]
  change d (Q.mulVec (P.mulVec x)) = d x
  have he : d.rangeRestrict (Q.mulVec (P.mulVec x)) = d.rangeRestrict x := by
    apply hki
    rw [hx, hx, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  exact congrArg Subtype.val he

/-- The sums over matrices having a given left inverse determine the coefficients.

For fixed `B`, push the coefficients forward along `A ↦ B * A`. If a matrix in the
support has maximal rank `s`, factor it through a surjection `P` onto an `s`-dimensional
space. In the fiber `C * D = P`, every `D` in the support factors as `D = A * P`
with `C * A = 1`. The left-inverse sums for these coefficients vanish by averaging,
so induction eliminates this part of the support. -/
private theorem left_inverse_sums_injective {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (r n : ℕ) (f : FullRankMat F n r → ℂ)
    (h : ∀ B : Mat F r n, (∑ A : FullRankMat F n r, if B * A.1 = 1 then f A else 0) = 0) :
    f = 0 := by
  classical
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    apply eq_zero_of_all_fibers f
    intro B D₀
    let g (D : Mat F r r) := ∑ A : FullRankMat F n r, if B * A.1 = D then f A else 0
    change g D₀ = 0
    by_contra h₀
    let S : Finset (Mat F r r) := univ.filter (fun D => g D ≠ 0)
    obtain ⟨D, hD, hmax⟩ := S.exists_max_image Matrix.rank ⟨D₀, by simp [S, h₀]⟩
    have hDn : g D ≠ 0 := by simpa [S] using hD
    have hs : D.rank < r := by
      refine lt_of_le_of_ne D.rank_le_width ?_
      intro heq
      apply hDn
      apply surjective_fiber_sum f h D
      change Function.Surjective (Matrix.toLin' D)
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact heq
    obtain ⟨P, I, hP, hI, hIP⟩ := rank_factor D
    obtain ⟨Q, hQ⟩ := right_inverse P hP
    let e : FullRankMat F r D.rank ↪ Mat F r r :=
      ⟨fun A => A.1 * P, fun A A' he => Subtype.ext (by
        have hh := congrArg (fun M : Mat F r r => M * Q) he
        simpa [Matrix.mul_assoc, hQ] using hh)⟩
    have hfiber (C : Mat F D.rank r) :
        (∑ Y : Mat F r r, if C * Y = P then g Y else 0) = 0 := by
      calc
        _ = ∑ A : FullRankMat F n r, if (C * B) * A.1 = P then f A else 0 := by
          simpa [g, ite_mul, ← Matrix.mul_assoc] using
            (sum_fibers (fun A : FullRankMat F n r => B * A.1) f
              (fun Y : Mat F r r => if C * Y = P then (1 : ℂ) else 0))
        _ = 0 := surjective_fiber_sum f h P hP (C * B)
    have hsum (C : Mat F D.rank r) :
        (∑ A : FullRankMat F r D.rank, if C * A.1 = 1 then g (e A) else 0) = 0 := by
      calc
        _ = ∑ A : FullRankMat F r D.rank, if C * e A = P then g (e A) else 0 := by
          apply Finset.sum_congr rfl
          intro A _
          have he : C * e A = P ↔ C * A.1 = 1 := by
            constructor
            · intro heq
              have hh := congrArg (fun M : Mat F D.rank r => M * Q) heq
              change (C * (A.1 * P)) * Q = P * Q at hh
              simpa [Matrix.mul_assoc, hQ] using hh
            · intro heq
              change C * (A.1 * P) = P
              rw [← Matrix.mul_assoc, heq, Matrix.one_mul]
          simp [he]
        _ = ∑ Y ∈ univ.map e, if C * Y = P then g Y else 0 := by
          rw [Finset.sum_map]
        _ = ∑ Y : Mat F r r, if C * Y = P then g Y else 0 := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro Y _ hY
          by_cases hgY : g Y = 0
          · simp [hgY]
          by_cases hCY : C * Y = P
          · exfalso
            apply hY
            have hCYQ : C * (Y * Q) = 1 := by rw [← Matrix.mul_assoc, hCY, hQ]
            refine Finset.mem_map.mpr ⟨⟨Y * Q, injective_of_left_inverse hCYQ⟩, mem_univ _, ?_⟩
            exact factor_of_rank_le Y C P Q hP hQ (hmax Y (by simp [S, hgY])) hCY
          · simp [hCY]
        _ = 0 := hfiber C
    have hz := congrFun (ih D.rank hs r (fun A => g (e A)) hsum) ⟨I, hI⟩
    change g (I * P) = 0 at hz
    rw [hIP] at hz
    exact hDn hz

/-- A surjective linear map is the first component of a splitting along its kernel. -/
private theorem split_surjection {F : Type} [Field F] {m n : ℕ}
    (b : (Fin n → F) →ₗ[F] (Fin m → F)) (hb : Function.Surjective b) :
    ∃ e : (Fin n → F) ≃ₗ[F] (Fin m → F) × LinearMap.ker b,
      ∀ x, (e x).1 = b x := by
  obtain ⟨K, hK⟩ := (LinearMap.ker b).exists_isCompl
  let p := (LinearMap.ker b).projectionOnto K hK
  have hc : IsCompl (LinearMap.ker b) (LinearMap.ker p) := by
    rwa [Submodule.ker_projectionOnto]
  exact ⟨LinearMap.equivProdOfSurjectiveOfIsCompl b p (LinearMap.range_eq_top.mpr hb)
    (Submodule.range_projectionOnto hK) hc, fun _ => rfl⟩

private theorem surjections_related_by_equiv {F : Type} [Field F] {m n : ℕ}
    (b p : (Fin n → F) →ₗ[F] (Fin m → F)) (hb : Function.Surjective b)
    (hp : Function.Surjective p) :
    ∃ e : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ x, p (e x) = b x := by
  obtain ⟨eb, hEb⟩ := split_surjection b hb
  obtain ⟨ep, hEp⟩ := split_surjection p hp
  have hdb := b.finrank_range_add_finrank_ker
  have hdp := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb, finrank_top] at hdb
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at hdp
  let ek : LinearMap.ker b ≃ₗ[F] LinearMap.ker p :=
    LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨eb.trans ((LinearEquiv.prodCongr (LinearEquiv.refl F _) ek).trans ep.symm), ?_⟩
  intro x
  change p (ep.symm ((eb x).1, ek (eb x).2)) = b x
  rw [← hEp, ep.apply_symm_apply, hEb]

private theorem exists_left_mul_top_rows {F : Type} [Field F] {n r : ℕ}
    (hr : r ≤ n) (B : Mat F r n) (hB : Function.Surjective B.mulVec) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
      ∀ A : Mat F n r, topRows hr ((g : Mat F n n) * A) = B * A := by
  let P : Mat F r n := (1 : Mat F n n).submatrix (Fin.castLE hr) id
  have hmul {k : ℕ} (M : Mat F n k) : P * M = M.submatrix (Fin.castLE hr) id := by
    simpa [P] using Matrix.one_submatrix_mul (Fin.castLE hr) (Equiv.refl (Fin n)) M
  have hP : P * P.transpose = 1 := by
    rw [hmul]
    ext i j
    simp [P, Matrix.one_apply]
  obtain ⟨e, he⟩ := surjections_related_by_equiv (Matrix.toLin' B) (Matrix.toLin' P)
    hB (surjective_of_right_inverse hP)
  let g := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg : Matrix.toLin' (g : Mat F n n) = e.toLinearMap := by
    change ((Matrix.GeneralLinearGroup.toLin g :
      LinearMap.GeneralLinearGroup F (Fin n → F)) : Module.End F (Fin n → F)) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hPg : P * (g : Mat F n n) = B := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hg]
    exact LinearMap.ext he
  refine ⟨g, fun A => ?_⟩
  change (((g : Mat F n n) * A).submatrix (Fin.castLE hr) id) = B * A
  rw [← hmul, ← Matrix.mul_assoc, hPg]

private theorem actMat_inv_cancel {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (A : FullRankMat F n r) :
    actMat g⁻¹ (actMat g A) = A := by
  apply Subtype.ext
  change (↑g⁻¹ : Mat F n n) * ((g : Mat F n n) * A.1) = A.1
  rw [← Matrix.mul_assoc]
  simp

private theorem left_inverse_sums_of_translates {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : r ≤ n) (f : FullRankMat F n r → ℂ)
    (h : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, mapT hr (actVec g f) 1 = 0)
    (B : Mat F r n) :
    (∑ A : FullRankMat F n r, if B * A.1 = 1 then f A else 0) = 0 := by
  classical
  by_cases hB : ∃ A : FullRankMat F n r, B * A.1 = 1
  · obtain ⟨A, hA⟩ := hB
    obtain ⟨g, hg⟩ := exists_left_mul_top_rows hr B (surjective_of_right_inverse hA)
    let e : FullRankMat F n r ≃ FullRankMat F n r :=
      { toFun := actMat g
        invFun := actMat g⁻¹
        left_inv := actMat_inv_cancel g
        right_inv := fun A => by simpa using actMat_inv_cancel g⁻¹ A }
    calc
      _ = ∑ A : FullRankMat F n r,
          if topRows hr (e A).1 = (1 : Mat F r r) then f (actMat g⁻¹ (e A)) else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        change (if B * A.1 = 1 then f A else 0) =
          if topRows hr ((g : Mat F n n) * A.1) = 1 then f (actMat g⁻¹ (actMat g A)) else 0
        rw [hg, actMat_inv_cancel]
      _ = ∑ A : FullRankMat F n r,
          if topRows hr A.1 = (1 : Mat F r r) then f (actMat g⁻¹ A) else 0 :=
        Equiv.sum_comp e (fun A : FullRankMat F n r =>
          if topRows hr A.1 = (1 : Mat F r r) then f (actMat g⁻¹ A) else 0)
      _ = 0 := h g
  · exact Finset.sum_eq_zero (fun A _ => if_neg (fun hA => hB ⟨A, hA⟩))

end OMA.Mo201516

open OMA.Mo201516

theorem OMA.solution : type_of% @OMA.S_mo_201516.main := by
  intro F _ _ _ n r _ hr W hW hker
  apply le_antisymm _ bot_le
  intro f hf
  have h (g : Matrix.GeneralLinearGroup (Fin n) F) : mapT hr (actVec g f) 1 = 0 := by
    have hz := LinearMap.mem_ker.mp (hker (hW g f hf))
    exact congrFun hz 1
  have hsum := left_inverse_sums_of_translates hr f h
  exact (Submodule.mem_bot ℂ).mpr (left_inverse_sums_injective r n f hsum)
