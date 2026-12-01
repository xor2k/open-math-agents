import OMAStatements.S_mo_456886

open scoped BigOperators
open OMA.S_mo_456886 (compatible)

private theorem card_square_difference {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d : ZMod p) (hd : d ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => ∃ y : ZMod p, x ^ 2 - y ^ 2 = d).card ≤
      (p + 1) / 2 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp
  have htwo := Ring.two_ne_zero hchar
  let A := Finset.univ.filter fun x : ZMod p => ∃ y : ZMod p, x ^ 2 - y ^ 2 = d
  let P := Finset.univ.filter fun w : ZMod p × ZMod p => w.1 ^ 2 - w.2 ^ 2 = d
  let E := Finset.univ.filter fun x : ZMod p => x ^ 2 = d
  have hP : P.card ≤ p - 1 := by
    have factor (w : ZMod p × ZMod p) (hw : w ∈ P) : (w.1 + w.2) * (w.1 - w.2) = d := by
      rw [show (w.1 + w.2) * (w.1 - w.2) = w.1 ^ 2 - w.2 ^ 2 by ring]
      simpa [P] using hw
    have hne (w : ZMod p × ZMod p) (hw : w ∈ P) : w.1 + w.2 ≠ 0 := by
      intro h
      exact hd (by simpa [h] using (factor w hw).symm)
    have hcard : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
      simp [Finset.card_erase_of_mem, ZMod.card]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun w : ZMod p × ZMod p => w.1 + w.2)
    · intro w hw
      simpa using hne w hw
    · intro u hu v hv hsum
      change u.1 + u.2 = v.1 + v.2 at hsum
      have hdiff : u.1 - u.2 = v.1 - v.2 := by
        apply mul_left_cancel₀ (hne u hu)
        rw [factor u hu, hsum, factor v hv]
      apply Prod.ext
      · exact mul_left_cancel₀ htwo (by linear_combination hsum + hdiff)
      · exact mul_left_cancel₀ htwo (by linear_combination hsum - hdiff)
  have hE : E.card ≤ 2 := by
    by_cases h : E.Nonempty
    · obtain ⟨r, hr⟩ := h
      have hr' : r ^ 2 = d := by simpa [E] using hr
      refine (Finset.card_le_card (t := {r, -r}) ?_).trans Finset.card_le_two
      intro x hx
      have hx' : x ^ 2 = r ^ 2 := by simpa [E, hr'] using hx
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hx'
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  let fiber (x : ZMod p) := P.filter fun w => w.1 = x
  have hfiber : P.card = ∑ x ∈ A, (fiber x).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    intro w hw
    have h : w.1 ^ 2 - w.2 ^ 2 = d := by simpa [P] using hw
    simpa [A] using Exists.intro w.2 h
  have hcount : 2 * A.card ≤ P.card + E.card := calc
    2 * A.card = ∑ _x ∈ A, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ A, ((fiber x).card + if x ∈ E then 1 else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨y, hy⟩ : ∃ y : ZMod p, x ^ 2 - y ^ 2 = d := by simpa [A] using hx
      have hy_mem : (x, y) ∈ fiber x := by simp [fiber, P, hy]
      by_cases hy0 : y = 0
      · have hxE : x ∈ E := by simpa [E, hy0] using hy
        have hpos := Finset.card_pos.mpr ⟨_, hy_mem⟩
        simp only [hxE, if_true]
        omega
      · have hneg_mem : (x, -y) ∈ fiber x := by simp [fiber, P, hy]
        have hne : (x, y) ≠ (x, -y) := by
          intro h
          exact hy0 ((Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp
            (congrArg Prod.snd h).symm)
        have hpair : ({(x, y), (x, -y)} : Finset _).card ≤ (fiber x).card :=
          Finset.card_le_card (by
            exact Finset.insert_subset_iff.mpr ⟨hy_mem, Finset.singleton_subset_iff.mpr hneg_mem⟩)
        rw [Finset.card_pair hne] at hpair
        omega
    _ = P.card + (A.filter fun x => x ∈ E).card := by
      rw [Finset.sum_add_distrib, ← hfiber, ← Finset.sum_filter]
      simp
    _ ≤ P.card + E.card := by
      exact Nat.add_le_add_left (Finset.card_le_card (by simp [Finset.subset_iff])) _
  change A.card ≤ (p + 1) / 2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  omega

private theorem card_compatible_coordinate {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c m a : ZMod p) (ha : a ≠ m) :
    (Finset.univ.filter fun x : ZMod p => ∃ y : ZMod p, a + c * y ^ 2 = m + c * x ^ 2).card ≤
      (p + 1) / 2 := by
  classical
  by_cases hc : c = 0
  · simp [hc, ha]
  let d := (a - m) / c
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha) hc
  refine (Finset.card_le_card (t := Finset.univ.filter fun x =>
    ∃ y : ZMod p, x ^ 2 - y ^ 2 = d) ?_).trans (card_square_difference hp d hd)
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y : ZMod p, a + c * y ^ 2 = m + c * x ^ 2 := by simpa using hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, ?_⟩
  apply (eq_div_iff hc).mpr
  linear_combination -hy

theorem OMA.solution : type_of% @OMA.S_mo_456886.main := by
  classical
  intro p n _ hp C
  let Consistent (z : Fin n → ZMod p) (a : ZMod p) : Prop :=
    ∀ i, ∃ y : ZMod p, a + C i * y ^ 2 = z i
  let recover (z : Fin n → ZMod p) : ZMod p :=
    if h : ∃ a, Consistent z a then h.choose else 0
  refine ⟨recover, fun m => ⟨?_, ?_⟩⟩
  · intro x hunique
    let z : Fin n → ZMod p := fun i => m + C i * x i ^ 2
    have h : ∃ a, Consistent z a := ⟨m, fun i => ⟨x i, rfl⟩⟩
    change (if h : ∃ a, Consistent z a then h.choose else 0) = m
    rw [dif_pos h]
    exact hunique _ h.choose_spec
  · let shifts := (Finset.univ : Finset (ZMod p)).erase m
    let eligible (a : ZMod p) (i : Fin n) :=
      Finset.univ.filter fun x : ZMod p => ∃ y : ZMod p, a + C i * y ^ 2 = m + C i * x ^ 2
    let samples (a : ZMod p) := Fintype.piFinset (eligible a)
    have hshifts : shifts.card = p - 1 := by
      simp [shifts, Finset.card_erase_of_mem, ZMod.card]
    have hsamples (a : ZMod p) (ha : a ∈ shifts) : (samples a).card ≤ ((p + 1) / 2) ^ n := by
      have hne : a ≠ m := (Finset.mem_erase.mp ha).1
      calc
        (samples a).card = ∏ i : Fin n, (eligible a i).card := Fintype.card_piFinset _
        _ ≤ ∏ _i : Fin n, (p + 1) / 2 :=
          Finset.prod_le_prod' fun i _ => card_compatible_coordinate hp (C i) m a hne
        _ = ((p + 1) / 2) ^ n := by simp
    have hset : Finset.univ.filter (fun x => ∃ a, a ≠ m ∧ compatible C x m a) =
        shifts.biUnion samples := by
      ext x
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, shifts,
        Finset.mem_erase, and_true, samples, Fintype.mem_piFinset, eligible, compatible]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
    calc
      (shifts.biUnion samples).card ≤ ∑ a ∈ shifts, (samples a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ shifts, ((p + 1) / 2) ^ n := Finset.sum_le_sum hsamples
      _ = (p - 1) * ((p + 1) / 2) ^ n := by simp [hshifts]
