import OMAStatements.S_mo_373896
import Mathlib

open OMA.S_mo_373896

namespace PPAVProof

private theorem toPerm {α : Type} {xs ys : List α} (h : ListPerm xs ys) :
    xs.Perm ys := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.cons x
  | swap x y l => exact .swap x y l
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem fromPerm {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ListPerm xs ys := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap x y l
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem count_eq {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    listCount x xs = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x <;> simp [listCount, ih, h, Nat.add_comm]

variable {I : Type} [DecidableEq I] (S : PPAVSystem I)

private theorem prod_comps (xs : List S.Obj) :
    (S.comps (ppavProdList S xs)).Perm (xs.flatMap S.comps) := by
  induction xs with
  | nil => simp [ppavProdList, S.comps_triv]
  | cons x xs ih =>
    exact (toPerm (S.comps_prod x (ppavProdList S xs))).trans (ih.append_left _)

private theorem cancel_factors (ds cs : List S.Obj) (extra : List I)
    (hd : ∀ d ∈ ds, IsIrredPPAV S d) (hc : ∀ c ∈ cs, IsIrredPPAV S c)
    (h : (cs.flatMap S.comps).Perm (ds.flatMap S.comps ++ extra)) :
    ∃ ms rs : List S.Obj, cs.Perm (ms ++ rs) ∧ List.Forall₂ (ppavIso S) ds ms ∧
      (rs.flatMap S.comps).Perm extra := by
  classical
  induction ds generalizing cs with
  | nil => exact ⟨[], cs, .refl _, .nil, h⟩
  | cons d ds ih =>
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (hd d (by simp))
    have h' : (cs.flatMap S.comps).Perm (i :: (ds.flatMap S.comps ++ extra)) := by
      simpa [List.flatMap_cons, hi] using h
    have hm : i ∈ cs.flatMap S.comps := h'.symm.subset (by simp)
    obtain ⟨c, hcm, hic⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (hc c hcm)
    have hji : i = j := by simpa [hj] using hic
    subst j
    have hmoved := List.perm_cons_erase hcm
    have ht : ((cs.erase c).flatMap S.comps).Perm (ds.flatMap S.comps ++ extra) := by
      have hh := (hmoved.flatMap (fun a _ => List.Perm.refl (S.comps a))).symm.trans h'
      simp only [List.flatMap_cons, hj, List.singleton_append] at hh
      exact hh.cons_inv
    obtain ⟨ms, ns, hp, hf, he⟩ := ih (cs.erase c)
      (fun a ha => hd a (by simp [ha]))
      (fun a ha => hc a (hmoved.symm.subset (List.mem_cons_of_mem _ ha))) ht
    refine ⟨c :: ms, ns, hmoved.trans (hp.cons c), .cons ?_ hf, he⟩
    change ListPerm (S.comps d) (S.comps c)
    rw [hi, hj]
    exact .cons i .nil

private theorem match_factors (as bs : List S.Obj)
    (ha : ∀ a ∈ as, IsIrredPPAV S a) (hb : ∀ b ∈ bs, IsIrredPPAV S b)
    (h : (as.flatMap S.comps).Perm (bs.flatMap S.comps)) :
    as.length = bs.length ∧
      ∃ bs' : List S.Obj, ListPerm bs bs' ∧ List.Forall₂ (ppavIso S) as bs' := by
  obtain ⟨ms, rs, hp, hf, he⟩ :=
    cancel_factors S as bs [] ha hb (by simpa using h.symm)
  have hr : rs = [] := by
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hr := hb r (hp.symm.subset (by simp))
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hr
      have hl := he.length_eq
      simp [List.flatMap_cons, hi] at hl
  subst rs
  rw [List.append_nil] at hp
  exact ⟨hf.length_eq.trans hp.length_eq.symm, ms, fromPerm hp, hf⟩

private theorem part1 : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α inst xs ys
    simp only [count_eq]
    exact ⟨fun h => List.perm_iff_count.mp (toPerm h),
      fun h => fromPerm (List.perm_iff_count.mpr h)⟩
  · intro α inst xs ys zs h
    exact fromPerm ((List.perm_append_right_iff zs).mp (toPerm h))
  · intro I inst S A B C h
    apply fromPerm
    apply (List.perm_append_right_iff (S.comps C)).mp
    exact (toPerm (S.comps_prod A C)).symm.trans
      ((toPerm h).trans (toPerm (S.comps_prod B C)))
  · intro I inst S as bs ha hb h
    exact match_factors S as bs ha hb
      ((prod_comps S as).symm.trans ((toPerm h).trans (prod_comps S bs)))

private theorem split_summands (Y : S.Obj) (ds cs : List S.Obj)
    (hd : ∀ d ∈ ds, IsIrredPPAV S d) (hc : ∀ c ∈ cs, IsIrredPPAV S c)
    (h : ppavIso S (S.prod Y (ppavProdList S ds)) (ppavProdList S cs)) :
    ∃ ms rs : List S.Obj, cs.Perm (ms ++ rs) ∧ List.Forall₂ (ppavIso S) ds ms ∧
      ppavIso S Y (ppavProdList S rs) := by
  have hp := (toPerm (S.comps_prod Y (ppavProdList S ds))).trans
    ((prod_comps S ds).append_left (S.comps Y))
  have hh := ((prod_comps S cs).symm.trans (toPerm h).symm).trans
    (hp.trans List.perm_append_comm)
  obtain ⟨ms, rs, hm, hf, hr⟩ := cancel_factors S ds cs (S.comps Y) hd hc hh
  exact ⟨ms, rs, hm, hf, fromPerm (hr.symm.trans (prod_comps S rs).symm)⟩

private theorem part2 : Part2 := by
  constructor
  · intro I inst S Y ds cs hd hc h
    obtain ⟨ms, rs, hp, hf, hr⟩ := split_summands S Y ds cs hd hc h
    have hl := hp.length_eq
    rw [List.length_append, ← hf.length_eq] at hl
    refine ⟨by omega, ?_, rs, ms, fromPerm (hp.trans List.perm_append_comm),
      by omega, hf, hr⟩
    intro hy
    cases rs with
    | nil =>
      have he := (toPerm hr).length_eq
      simp only [ppavProdList, S.comps_triv, List.length_nil] at he
      simp [ppavDim, List.length_eq_zero_iff.mp he, natListSum] at hy
    | cons r rs => simp only [List.length_cons] at hl; omega
  · intro I inst S Y ds cs hy hd hc h
    have h' : ppavIso S (ppavProdList S (Y :: ds)) (ppavProdList S cs) := h
    obtain ⟨hl, bs, hp, hf⟩ := part1.2.2.2 S (Y :: ds) cs
      (by simpa using And.intro hy hd) hc h'
    refine ⟨by simpa using hl.symm, ?_⟩
    cases hf with
    | cons hi _ => exact ⟨_, (toPerm hp).symm.subset (by simp), hi⟩

private theorem sum_eq (xs : List Nat) : natListSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [natListSum, ih]

private theorem dim_iso {a b : S.Obj} (h : ppavIso S a b) :
    ppavDim S a = ppavDim S b := by
  simpa only [ppavDim, sum_eq] using ((toPerm h).map S.compDim).sum_eq

private theorem dim_product (xs : List S.Obj) :
    ppavDim S (ppavProdList S xs) = natListSum (xs.map (ppavDim S)) := by
  induction xs with
  | nil => simp [ppavDim, ppavProdList, S.comps_triv, natListSum]
  | cons x xs ih =>
    have hp := ((toPerm (S.comps_prod x (ppavProdList S xs))).map S.compDim).sum_eq
    simp only [List.map_append, List.sum_append, ← sum_eq] at hp
    change natListSum ((S.comps (S.prod x (ppavProdList S xs))).map S.compDim) =
      ppavDim S x + natListSum (xs.map (ppavDim S))
    rw [hp, ← ih]
    rfl

private theorem lower_bound (xs : List Nat) (h : natListSum xs = 5) :
    1 ≤ jacSingLowerBound xs := by
  cases xs with
  | nil => simp [natListSum] at h
  | cons x xs =>
    cases xs with
    | nil => simp [natListSum] at h; simp [jacSingLowerBound, h]
    | cons y ys =>
      change 1 ≤ natListSum (x :: y :: ys) - 2
      rw [h]
      decide

private theorem part3 : Part3 := by
  refine ⟨fun xs _ h => lower_bound xs h, ?_, ?_⟩
  · intro xs _ hl h
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        change 3 ≤ natListSum (x :: y :: ys) - 2
        rw [h]
  · intro I inst S Y ds cs sing hd hc hy hz hIso hBound h
    obtain ⟨ms, rs, hp, _, hr⟩ := split_summands S Y ds cs hd hc h
    have hsum : natListSum (rs.map (ppavDim S)) = 5 :=
      (dim_product S rs).symm.trans ((dim_iso S hr).symm.trans hy)
    have hle := hBound rs (fun a ha => hc a (hp.symm.subset (List.mem_append_right _ ha)))
    have he := (hIso Y (ppavProdList S rs) hr).symm.trans hz
    have hb := lower_bound _ hsum
    omega

private theorem norm_mul (x y : ZSqrtNeg5) :
    zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y := by
  simp only [zsnNorm, zsnMul]
  ring

private theorem norm_nonneg (x : ZSqrtNeg5) : 0 ≤ zsnNorm x := by
  unfold zsnNorm
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

private theorem unit_iff (x : ZSqrtNeg5) : zsnIsUnit x ↔ zsnNorm x = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have hm := norm_mul x y
    rw [hy] at hm
    change 1 = zsnNorm x * zsnNorm y at hm
    have hx := norm_nonneg x
    have hy' := norm_nonneg y
    have hp : 1 ≤ zsnNorm y := by
      by_contra hn
      have hzero : zsnNorm y = 0 := by omega
      simp [hzero] at hm
    by_contra hn
    by_cases hzero : zsnNorm x = 0
    · simp [hzero] at hm
    · have htwo : 2 ≤ zsnNorm x := by omega
      nlinarith [mul_nonneg (show 0 ≤ zsnNorm x - 2 by omega)
        (show 0 ≤ zsnNorm y - 1 by omega)]
  · intro h
    refine ⟨⟨x.re, -x.im⟩, ?_⟩
    unfold zsnNorm at h
    simp only [zsnMul, zsnOne, mul_neg]
    congr 1 <;> nlinarith

private theorem norm_gap (x : ZSqrtNeg5) : zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3 := by
  have aux (n : Int) (hn : n = 2 ∨ n = 3) (he : zsnNorm x = n) : False := by
    have hn' : 2 ≤ n ∧ n ≤ 3 := by omega
    unfold zsnNorm at he
    have hi : x.im = 0 := by
      by_contra h
      by_cases hp : 1 ≤ x.im
      · nlinarith [mul_nonneg (show 0 ≤ x.im - 1 by omega)
          (show 0 ≤ x.im + 1 by omega), sq_nonneg x.re]
      · nlinarith [mul_nonneg (show 0 ≤ -x.im - 1 by omega)
          (show 0 ≤ -x.im + 1 by omega), sq_nonneg x.re]
    simp [hi] at he
    have hu : x.re ≤ 1 := by
      by_contra h
      nlinarith [mul_nonneg (show 0 ≤ x.re - 2 by omega)
        (show 0 ≤ x.re + 2 by omega)]
    have hl : -1 ≤ x.re := by
      by_contra h
      nlinarith [mul_nonneg (show 0 ≤ -x.re - 2 by omega)
        (show 0 ≤ -x.re + 2 by omega)]
    interval_cases x.re <;> norm_num at he <;> omega
  exact ⟨aux 2 (Or.inl rfl), aux 3 (Or.inr rfl)⟩

private theorem irreducible_of_norm (x : ZSqrtNeg5)
    (hl : 2 ≤ zsnNorm x) (hu : zsnNorm x ≤ 9) : zsnIsIrred x := by
  refine ⟨fun h => by have := (unit_iff x).mp h; omega, ?_⟩
  intro a b hab
  by_contra hn
  push Not at hn
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hna : zsnNorm a ≠ 1 := fun h => hn.1 ((unit_iff a).mpr h)
  have hnb : zsnNorm b ≠ 1 := fun h => hn.2 ((unit_iff b).mpr h)
  have hm := norm_mul a b
  rw [hab] at hm
  have haz : zsnNorm a ≠ 0 := by intro h; simp [h] at hm; omega
  have hbz : zsnNorm b ≠ 0 := by intro h; simp [h] at hm; omega
  obtain ⟨ha2, ha3⟩ := norm_gap a
  obtain ⟨hb2, hb3⟩ := norm_gap b
  have hp : (4 : Int) * 4 ≤ zsnNorm a * zsnNorm b :=
    mul_le_mul (by omega) (by omega) (by decide) ha
  omega

private theorem assoc_norm {x y : ZSqrtNeg5} (h : zsnAssoc x y) :
    zsnNorm y = zsnNorm x := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [norm_mul, (unit_iff u).mp hu, one_mul]

private theorem part4 : Part4 := by
  refine ⟨norm_mul, unit_iff, norm_gap, ?_⟩
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply irreducible_of_norm <;> decide
  · apply irreducible_of_norm <;> decide
  · apply irreducible_of_norm <;> decide
  · apply irreducible_of_norm <;> decide
  · intro h
    have he := assoc_norm h
    norm_num [zsnNorm] at he
  · intro h
    have he := assoc_norm h
    norm_num [zsnNorm] at he

end PPAVProof

theorem OMA.solution : type_of% @OMA.S_mo_373896.main :=
  ⟨PPAVProof.part1, PPAVProof.part2, PPAVProof.part3, PPAVProof.part4⟩
