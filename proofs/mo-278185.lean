import OMAStatements.S_mo_278185

/-!
The conjectured count fails at ten vertices. Enumerate Kupisch series by prepending
the possible first projective lengths. Test the cosyzygy bound along the syzygy chain
of every indecomposable injective. The top index strictly increases at each nonzero
step, so a series of length `n` requires only the first `n` steps.
-/

namespace OMA.Proof_mo_278185

open OMA.S_mo_278185

private def prependLengths (c : List ℕ) : List (List ℕ) :=
  (List.range (c.headD 0)).map fun j => (j + 2) :: c

private def grow (series : List (List ℕ)) : List (List ℕ) :=
  series.flatMap prependLengths

/-- The Kupisch series of length `n + 1`. -/
private def kupischSeries : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 => grow (kupischSeries n)

private theorem mem_kupischSeries {n : ℕ} {c : List ℕ} :
    c ∈ kupischSeries n ↔ c.length = n + 1 ∧ IsKupisch c := by
  induction n generalizing c with
  | zero =>
    rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [kupischSeries, IsKupisch]
  | succ n ih =>
    rw [kupischSeries, grow, List.mem_flatMap]
    simp only [prependLengths]
    constructor
    · rintro ⟨d, hd, hc⟩
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      obtain ⟨hdlen, hdk⟩ := ih.mp hd
      cases d with
      | nil => simp [IsKupisch] at hdk
      | cons b t =>
        simp only [List.headD_cons] at hj
        refine ⟨by simp [hdlen], ?_⟩
        change 2 ≤ j + 2 ∧ j + 2 ≤ b + 1 ∧ IsKupisch (b :: t)
        exact ⟨by omega, by omega, hdk⟩
    · rintro ⟨hlen, hk⟩
      rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [IsKupisch] at hk
      · simp at hlen
      · change 2 ≤ a ∧ a ≤ b + 1 ∧ IsKupisch (b :: t) at hk
        refine ⟨b :: t, ih.mpr ⟨?_, hk.2.2⟩, List.mem_map.mpr ⟨a - 2, ?_, ?_⟩⟩
        · simp only [List.length_cons] at hlen ⊢
          omega
        · simp only [List.mem_range, List.headD_cons]
          omega
        · rw [Nat.sub_add_cancel hk.1]

private theorem kupischSeries_nodup (n : ℕ) : (kupischSeries n).Nodup := by
  induction n with
  | zero => simp [kupischSeries]
  | succ n ih =>
    rw [kupischSeries, grow, List.nodup_flatMap]
    refine ⟨fun c _ => List.nodup_range.map ?_, ih.imp ?_⟩
    · intro a b hab
      have hh := congrArg (fun t : List ℕ => t.headD 0) hab
      simpa only [List.headD_cons, Nat.add_right_cancel_iff] using hh
    · intro a b hab c hca hcb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hca
      obtain ⟨k, _, he⟩ := List.mem_map.mp hcb
      exact hab (List.cons.inj he).2.symm

private theorem kupisch_endpoint {c : List ℕ} (hc : IsKupisch c) {i : ℕ}
    (hi : i < c.length) : i + len c i ≤ c.length := by
  induction c generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil =>
      change a = 1 at hc
      have hi' : i = 0 := by simpa using hi
      subst a
      subst i
      decide
    | cons b t =>
      change 2 ≤ a ∧ a ≤ b + 1 ∧ IsKupisch (b :: t) at hc
      cases i with
      | zero =>
        have hb := ih hc.2.2 (i := 0) (by simp)
        simp only [Nat.zero_add, List.length_cons, len, List.getD_cons_zero] at hb ⊢
        omega
      | succ i =>
        have hb := ih hc.2.2 (i := i) (Nat.lt_of_succ_lt_succ hi)
        simp only [List.length_cons, len, List.getD_cons_succ] at hb ⊢
        omega

private theorem injStart_le (c : List ℕ) (s : ℕ) : injStart c s ≤ s := by
  unfold injStart
  cases h : (List.range (s + 1)).find? (fun t => decide (s < t + len c t)) with
  | none => exact le_rfl
  | some t => exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h))

private theorem iterate_syz_bounds {c : List ℕ} (hc : IsKupisch c) {s : ℕ}
    (hs : s < c.length) (k : ℕ) {i l : ℕ}
    (h : (syz c)^[k] (inj c s) = some (i, l)) : k ≤ i ∧ 0 < l ∧ i + l ≤ c.length := by
  induction k generalizing i l with
  | zero =>
    simp only [Function.iterate_zero_apply, inj, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := injStart_le c s
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hx : (syz c)^[k] (inj c s) with
    | none => simp [hx, syz] at h
    | some p =>
      obtain ⟨a, b⟩ := p
      obtain ⟨hka, hb, hab⟩ := ih hx
      have haEnd := kupisch_endpoint hc (show a < c.length by omega)
      rw [hx, syz] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        omega
      · contradiction

/-- Check the next `fuel` terms starting with the module in degree `k`. -/
private def checkResolution (c : List ℕ) : ℕ → ℕ → Option (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | _ + 1, _, none => true
  | fuel + 1, k, some (i, l) =>
    ((cosyz c)^[k + 2] (some (i, len c i))).isNone &&
      checkResolution c fuel (k + 1) (syz c (some (i, l)))

private def checkSeries (c : List ℕ) : Bool :=
  (List.range c.length).all fun s => checkResolution c c.length 0 (inj c s)

private theorem syz_iterate_none (c : List ℕ) (j : ℕ) : (syz c)^[j] none = none := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, syz, ih]

private theorem checkResolution_iff (c : List ℕ) (fuel k : ℕ) (x : Option (ℕ × ℕ)) :
    checkResolution c fuel k x = true ↔
      ∀ j < fuel, ∀ i l, (syz c)^[j] x = some (i, l) →
        (cosyz c)^[k + j + 2] (some (i, len c i)) = none := by
  induction fuel generalizing k x with
  | zero => simp [checkResolution]
  | succ fuel ih =>
    rcases x with _ | ⟨a, b⟩
    · simp [checkResolution, syz_iterate_none]
    · simp only [checkResolution, Bool.and_eq_true, Option.isNone_iff_eq_none, ih]
      constructor
      · rintro ⟨h₀, h₁⟩ j hj i l h
        cases j with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simpa using h₀
        | succ j =>
          rw [Function.iterate_succ_apply] at h
          rw [show k + j.succ + 2 = (k + 1) + j + 2 by omega]
          exact h₁ j (by omega) i l h
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ _) a b rfl, ?_⟩
        intro j hj i l he
        rw [show (k + 1) + j + 2 = k + j.succ + 2 by omega]
        exact h j.succ (by omega) i l (by rwa [Function.iterate_succ_apply])

private theorem checkSeries_iff {c : List ℕ} (hc : IsKupisch c) :
    checkSeries c = true ↔ SyzygyClosed c := by
  constructor
  · intro h s hs k i l he
    have h' := (checkResolution_iff c c.length 0 (inj c s)).mp
      (List.all_eq_true.mp h s (List.mem_range.mpr hs))
    obtain ⟨hki, hl, hil⟩ := iterate_syz_bounds hc hs k he
    simpa only [Nat.zero_add] using h' k (by omega) i l he
  · intro h
    apply List.all_eq_true.mpr
    intro s hs
    apply (checkResolution_iff c c.length 0 (inj c s)).mpr
    intro j _ i l he
    simpa only [Nat.zero_add] using h s (List.mem_range.mp hs) j i l he

private def checkedSeries : List (List ℕ) := (kupischSeries 9).filter checkSeries

private theorem grow_iterate_flatMap (xs : List (List ℕ)) (n : ℕ) :
    (grow^[n]) xs = xs.flatMap (fun x => (grow^[n]) [x]) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    exact List.flatMap_assoc

private def countExtensions (n : ℕ) (c : List ℕ) : ℕ :=
  (((grow^[n]) [c]).filter checkSeries).length

private theorem checkedSeries_length_eq_sum :
    checkedSeries.length = ((kupischSeries 5).map (countExtensions 4)).sum := by
  have he : kupischSeries 9 = (grow^[4]) (kupischSeries 5) := rfl
  rw [checkedSeries, he, grow_iterate_flatMap, List.filter_flatMap, List.length_flatMap]
  rfl

/-- The counts for the six-entry suffixes in the order of `kupischSeries 5`. -/
private def suffixCounts : List ℕ :=
  [35, 62, 35, 52, 90, 35, 62, 0, 70, 80, 35, 52, 59, 118,
   35, 62, 35, 52, 90, 0, 0, 35, 62, 103, 35, 0, 93, 108,
   35, 62, 0, 70, 80, 0, 0, 92, 87, 35, 52, 59, 60, 146]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem countExtensions_eq_suffixCounts :
    (kupischSeries 5).map (countExtensions 4) = suffixCounts := by
  conv =>
    lhs
    arg 2
    cbv
  simp only [List.map_cons, List.map_nil, suffixCounts]
  repeat' apply congrArg₂ List.cons
  all_goals decide +kernel

private theorem checkedSeries_length : checkedSeries.length = 2273 := by
  rw [checkedSeries_length_eq_sum, countExtensions_eq_suffixCounts]
  decide +kernel

private theorem a264228_ten : a264228 10 = 2275 := by
  have h0 : a264228List 0 = [1] := rfl
  have h1 : a264228List 1 = [1, 1] := by
    rw [a264228List, h0]
    decide +kernel
  have h2 : a264228List 2 = [1, 1, 2] := by
    rw [a264228List, h1]
    decide +kernel
  have h3 : a264228List 3 = [1, 1, 2, 5] := by
    rw [a264228List, h2]
    decide +kernel
  have h4 : a264228List 4 = [1, 1, 2, 5, 13] := by
    rw [a264228List, h3]
    decide +kernel
  have h5 : a264228List 5 = [1, 1, 2, 5, 13, 35] := by
    rw [a264228List, h4]
    decide +kernel
  have h6 : a264228List 6 = [1, 1, 2, 5, 13, 35, 97] := by
    rw [a264228List, h5]
    decide +kernel
  have h7 : a264228List 7 = [1, 1, 2, 5, 13, 35, 97, 274] := by
    rw [a264228List, h6]
    decide +kernel
  have h8 : a264228List 8 = [1, 1, 2, 5, 13, 35, 97, 274, 785] := by
    rw [a264228List, h7]
    decide +kernel
  have h9 : a264228List 9 = [1, 1, 2, 5, 13, 35, 97, 274, 785, 2275] := by
    rw [a264228List, h8]
    decide +kernel
  rw [a264228, a264228List, h9]
  rfl

private theorem count_ten : syzygyClosedCount 10 = 2273 := by
  have he : {c : List ℕ | c.length = 10 ∧ IsKupisch c ∧ SyzygyClosed c} =
      (checkedSeries.toFinset : Set (List ℕ)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, checkedSeries,
      List.mem_filter, mem_kupischSeries]
    constructor
    · rintro ⟨hlen, hk, hs⟩
      exact ⟨⟨hlen, hk⟩, (checkSeries_iff hk).mpr hs⟩
    · rintro ⟨⟨hlen, hk⟩, hs⟩
      exact ⟨hlen, hk, (checkSeries_iff hk).mp hs⟩
  have hn : checkedSeries.Nodup := (kupischSeries_nodup 9).filter checkSeries
  rw [syzygyClosedCount, he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn,
    checkedSeries_length]

end OMA.Proof_mo_278185

open OMA.S_mo_278185 OMA.Proof_mo_278185 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278185.main) := by
  intro h
  have he := h 10 (by decide)
  rw [count_ten, a264228_ten] at he
  norm_num at he
