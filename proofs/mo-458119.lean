import OMAStatements.S_mo_458119

namespace OMA.S_mo_458119

open scoped BigOperators

private theorem sum_cycle_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n + 2) → M) : (∑ i, f (i + 1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 2))) f

/-- In the cyclic order, the interval `(a, b]` has boundary edges `a` and `b`. -/
private theorem cycle_interval_boundary {n : ℕ} {a b : Fin (n + 2)} (hab : a < b)
    (i : Fin (n + 2)) :
    (decide (a < i ∧ i ≤ b) ≠ decide (a < i + 1 ∧ i + 1 ≤ b)) ↔ i = a ∨ i = b := by
  have hab' : a.val < b.val := hab
  have hi := i.isLt
  have hb := b.isLt
  simp only [Ne, decide_eq_decide, Fin.lt_def, Fin.le_def, ← Fin.val_inj]
  by_cases h : i.val + 1 < n + 2
  · rw [Fin.val_add_one_of_lt' h]
    omega
  · have hlast : i = Fin.last (n + 1) := Fin.ext (by
      simp only [Fin.val_last]
      omega)
    rw [Fin.val_add_one, if_pos hlast]
    omega

private theorem cutValue_cycle {n : ℕ} (x : Fin (n + 2) → ℝ) (q : Fin (n + 2) → Bool) :
    cutValue (cycle n) x q =
      ∑ i ∈ Finset.univ.filter (fun i => q i ≠ q (i + 1)), x i := by
  rw [Finset.sum_filter]
  rfl

/-- A nonconstant cut has a crossing edge, and the changes in its indicator sum to zero. -/
private theorem cycle_two_crossings {n : ℕ} (q : Fin (n + 2) → Bool)
    (hq : nontrivialCut q) :
    ∃ a b, a ≠ b ∧ q a ≠ q (a + 1) ∧ q b ≠ q (b + 1) := by
  classical
  have hex : ∃ a, q a ≠ q (a + 1) := by
    by_contra h
    have heq (i : Fin (n + 2)) : q i = q (i + 1) := by
      by_contra hi
      exact h ⟨i, hi⟩
    have hconstant (i : Fin (n + 2)) : q i = q 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have hs : i.castSucc + 1 = i.succ := by
          apply Fin.ext
          exact Fin.val_add_one_of_lt' i.succ.isLt
        rw [← hs, ← heq]
        exact ih
    obtain ⟨a, b, hab⟩ := hq
    exact hab ((hconstant a).trans (hconstant b).symm)
  obtain ⟨a, ha⟩ := hex
  have hsecond : ∃ b, b ≠ a ∧ q b ≠ q (b + 1) := by
    by_contra h
    let indicator (b : Bool) : ℝ := if b then 1 else 0
    have hinj : Function.Injective indicator := by
      intro b c hbc
      cases b <;> cases c <;> first | rfl | norm_num [indicator] at hbc
    let d (i : Fin (n + 2)) : ℝ := indicator (q (i + 1)) - indicator (q i)
    have hzero : (∑ i, d i) = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      rw [sum_cycle_succ (fun i => indicator (q i)), sub_self]
    have hsingle : (∑ i, d i) = d a := by
      apply Finset.sum_eq_single a
      · intro i _ hi
        have heq : q i = q (i + 1) := by
          by_contra hne
          exact h ⟨i, hi, hne⟩
        simp [d, heq]
      · simp
    exact ha (hinj (sub_eq_zero.mp (hsingle.symm.trans hzero))).symm
  obtain ⟨b, hb, hcross⟩ := hsecond
  exact ⟨a, b, hb.symm, ha, hcross⟩

private theorem cycle_cutConnected (n : ℕ) (k : ℝ) (x : Fin (n + 2) → ℝ)
    (hx : ∀ i, 0 ≤ x i) : cutConnected (cycle n) k x ↔ pairCuts k x := by
  constructor
  · intro h
    have hordered (a b : Fin (n + 2)) (hab : a < b) : k ≤ x a + x b := by
      let q (i : Fin (n + 2)) : Bool := decide (a < i ∧ i ≤ b)
      have hcross (i : Fin (n + 2)) : (q i ≠ q (i + 1)) ↔ i = a ∨ i = b :=
        cycle_interval_boundary hab i
      have hbound := h q ⟨a, a + 1, (hcross a).mpr (Or.inl rfl)⟩
      have hfilter : Finset.univ.filter (fun i => q i ≠ q (i + 1)) = {a, b} := by
        ext i
        simp [hcross]
      rwa [cutValue_cycle, hfilter, Finset.sum_pair hab.ne] at hbound
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hordered a b hlt
    · simpa only [add_comm] using hordered b a hgt
  · intro h q hq
    obtain ⟨a, b, hab, ha, hb⟩ := cycle_two_crossings q hq
    rw [cutValue_cycle]
    refine (h a b hab).trans ?_
    rw [← Finset.sum_pair hab]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hx i)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

private theorem pairCuts_minima {E : Type*} (k : ℝ) (cap : E → ℝ) (e f : E)
    (hef : e ≠ f) (he : ∀ i, cap e ≤ cap i) (hf : ∀ i, i ≠ e → cap f ≤ cap i) :
    pairCuts k cap ↔ k ≤ cap e + cap f := by
  classical
  refine ⟨fun h => h e f hef, ?_⟩
  intro h a b hab
  by_cases hb : b = e
  · subst b
    rw [add_comm (cap a)]
    exact h.trans (add_le_add le_rfl (hf a hab))
  · exact h.trans (add_le_add (he a) (hf b hb))

private theorem cycle_succ_ne {n : ℕ} (i : Fin (n + 2)) : i ≠ i + 1 := by
  intro hi
  have h01 : (0 : Fin (n + 2)) = 1 :=
    add_left_cancel (show i + 0 = i + 1 by simpa only [add_zero] using hi)
  have hval := congrArg Fin.val h01
  simp at hval

private theorem sum_const_erase {n : ℕ} (e : Fin (n + 2)) (r : ℝ) :
    (∑ _i ∈ Finset.univ.erase e, r) = ((n : ℝ) + 1) * r := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  change ((↑(n + 1) : ℝ) * r) = _
  rw [Nat.cast_add, Nat.cast_one]

private theorem cycle_installation (n : ℕ) (k : ℝ) (cap : Fin (n + 2) → ℝ)
    (e : Fin (n + 2)) (hk : 0 ≤ k) (hc : ∀ i, 0 ≤ cap i) (he : ∀ i, cap e ≤ cap i) :
    ((∃ x, installation (cycle n) k cap x) ↔ pairCuts k cap) ∧
    (pairCuts k cap →
      installation (cycle n) k cap (allocateCycle k cap e) ∧
      (∑ i, allocateCycle k cap e i) =
        (if k / 2 ≤ cap e then ((n : ℝ) + 2) * (k / 2)
          else cap e + ((n : ℝ) + 1) * (k - cap e)) ∧
      ∀ x, installation (cycle n) k cap x → (∑ i, allocateCycle k cap e i) ≤ ∑ i, x i) := by
  have to_pairs {x : Fin (n + 2) → ℝ} (hx : installation (cycle n) k cap x) :
      pairCuts k x :=
    (cycle_cutConnected n k x (fun i => (hx.1 i).1)).mp hx.2
  suffices hgood : pairCuts k cap →
      installation (cycle n) k cap (allocateCycle k cap e) ∧
      (∑ i, allocateCycle k cap e i) =
        (if k / 2 ≤ cap e then ((n : ℝ) + 2) * (k / 2)
          else cap e + ((n : ℝ) + 1) * (k - cap e)) ∧
      ∀ x, installation (cycle n) k cap x → (∑ i, allocateCycle k cap e i) ≤ ∑ i, x i by
    refine ⟨⟨?_, fun hp => ⟨_, (hgood hp).1⟩⟩, hgood⟩
    rintro ⟨x, hx⟩ a b hab
    exact (to_pairs hx a b hab).trans (add_le_add (hx.1 a).2 (hx.1 b).2)
  intro hp
  by_cases hhalf : k / 2 ≤ cap e
  · have alloc (i : Fin (n + 2)) : allocateCycle k cap e i = k / 2 := by
      simp [allocateCycle, hhalf]
    have hn (i : Fin (n + 2)) : 0 ≤ allocateCycle k cap e i := by
      rw [alloc]
      linarith
    have hsum : (∑ i, allocateCycle k cap e i) = ((n : ℝ) + 2) * (k / 2) := by
      simp [alloc, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add]
    refine ⟨⟨?_, (cycle_cutConnected n k _ hn).mpr ?_⟩, by simpa only [if_pos hhalf] using hsum,
      ?_⟩
    · intro i
      exact ⟨hn i, (alloc i).trans_le (hhalf.trans (he i))⟩
    · intro a b _
      rw [alloc, alloc]
      linarith
    · intro x hx
      -- Summing the consecutive pair inequalities counts every edge twice.
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => to_pairs hx i (i + 1) (cycle_succ_ne i))
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_ofNat, Finset.sum_add_distrib, sum_cycle_succ x] at h
      calc
        (∑ i, allocateCycle k cap e i) = (((n : ℝ) + 2) * k) / 2 := hsum.trans (by ring)
        _ ≤ ∑ i, x i := (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_two] using h)
  · have hsmall : cap e < k / 2 := lt_of_not_ge hhalf
    have alloc (i : Fin (n + 2)) :
        allocateCycle k cap e i = if i = e then cap e else k - cap e := by
      simp [allocateCycle, hhalf]
    have hn (i : Fin (n + 2)) : 0 ≤ allocateCycle k cap e i := by
      rw [alloc]
      split
      · exact hc e
      · linarith
    have hsum : (∑ i, allocateCycle k cap e i) = cap e + ((n : ℝ) + 1) * (k - cap e) := by
      have hrest : (∑ i ∈ Finset.univ.erase e, allocateCycle k cap e i) =
          (∑ _i ∈ Finset.univ.erase e, (k - cap e)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [alloc, if_neg (Finset.mem_erase.mp hi).1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), alloc e, if_pos rfl, hrest,
        sum_const_erase]
    refine ⟨⟨?_, (cycle_cutConnected n k _ hn).mpr ?_⟩, by simpa only [if_neg hhalf] using hsum,
      ?_⟩
    · intro i
      refine ⟨hn i, ?_⟩
      rw [alloc]
      by_cases hi : i = e
      · simp [hi]
      · rw [if_neg hi]
        exact sub_le_iff_le_add.mpr (hp i e hi)
    · intro a b hab
      simp only [alloc]
      by_cases ha : a = e
      · have hb : b ≠ e := fun hb => hab (ha.trans hb.symm)
        rw [if_pos ha, if_neg hb, add_sub_cancel]
      · rw [if_neg ha]
        split <;> linarith
    · intro x hx
      have hother (i : Fin (n + 2)) (hi : i ∈ Finset.univ.erase e) : k - x e ≤ x i :=
        sub_le_iff_le_add.mpr (to_pairs hx i e (Finset.mem_erase.mp hi).1)
      have h := Finset.sum_le_sum hother
      rw [sum_const_erase] at h
      -- The lower bound from pairs containing e decreases as x e increases.
      have hdiff : 0 ≤ (n : ℝ) * (cap e - x e) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (hx.1 e).2)
      calc
        (∑ i, allocateCycle k cap e i) = cap e + ((n : ℝ) + 1) * (k - cap e) := hsum
        _ ≤ x e + ((n : ℝ) + 1) * (k - x e) := by nlinarith only [hdiff]
        _ ≤ x e + ∑ i ∈ Finset.univ.erase e, x i := add_le_add le_rfl h
        _ = ∑ i, x i := Finset.add_sum_erase _ _ (Finset.mem_univ e)

private theorem cutValue_nonneg {V E : Type*} [Fintype E] (g : Network V E)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (q : V → Bool) : 0 ≤ cutValue g x q := by
  unfold cutValue
  apply Finset.sum_nonneg
  intro e _
  split
  · exact hx e
  · exact le_rfl

private theorem bridge_installation (k : ℝ) (cap x : Unit → ℝ) :
    installation bridge k cap x ↔ 0 ≤ x () ∧ x () ≤ cap () ∧ k ≤ x () := by
  constructor
  · rintro ⟨hx, hcut⟩
    have h := hcut Option.isSome ⟨none, some (), by decide⟩
    exact ⟨(hx ()).1, (hx ()).2, by simpa [cutValue, bridge] using h⟩
  · rintro ⟨hx, hcap, hk⟩
    refine ⟨fun e => by cases e; exact ⟨hx, hcap⟩, ?_⟩
    intro q hq
    have hcross : q none ≠ q (some ()) := by
      intro heq
      have hconstant (v : Option Unit) : q v = q none := by
        cases v with
        | none => rfl
        | some u => cases u; exact heq.symm
      obtain ⟨a, b, hab⟩ := hq
      exact hab ((hconstant a).trans (hconstant b).symm)
    simpa [cutValue, bridge, hcross] using hk

private theorem relabel_installation {V W E : Type*} [Fintype E]
    (φ : V ≃ W) (g : Network V E) (k : ℝ) (cap x : E → ℝ) :
    installation (relabel φ g) k cap x ↔ installation g k cap x := by
  constructor
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, ?_⟩
    rintro q ⟨a, b, hab⟩
    have h := hcut (q ∘ φ.symm) ⟨φ a, φ b, by simpa using hab⟩
    simpa [cutValue, relabel] using h
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, ?_⟩
    rintro q ⟨a, b, hab⟩
    have h := hcut (q ∘ φ) ⟨φ.symm a, φ.symm b, by simpa using hab⟩
    exact h

private theorem cutValue_glue {A B E F : Type*} [Fintype E] [Fintype F]
    (g : Network (Option A) E) (h : Network (Option B) F)
    (x : E → ℝ) (y : F → ℝ) (q : Option (A ⊕ B) → Bool) :
    cutValue (glue g h) (Sum.elim x y) q =
      cutValue g x (q ∘ leftVertex) + cutValue h y (q ∘ rightVertex) := by
  unfold cutValue
  rw [Fintype.sum_sum_type]
  rfl

private theorem glue_installation {A B E F : Type*} [Fintype E] [Fintype F]
    (g : Network (Option A) E) (h : Network (Option B) F) (k : ℝ)
    (ca x : E → ℝ) (cb y : F → ℝ) :
    (installation (glue g h) k (Sum.elim ca cb) (Sum.elim x y) ↔
      installation g k ca x ∧ installation h k cb y) ∧
    (∑ i : E ⊕ F, Sum.elim x y i) = (∑ e, x e) + ∑ f, y f := by
  refine ⟨?_, by rw [Fintype.sum_sum_type]; rfl⟩
  constructor
  · rintro ⟨hcap, hcut⟩
    constructor
    · refine ⟨fun e => hcap (.inl e), ?_⟩
      rintro q ⟨a, b, hab⟩
      let Q : Option (A ⊕ B) → Bool
        | none => q none
        | some (.inl v) => q (some v)
        | some (.inr _) => q none
      have hleft : Q ∘ leftVertex = q := by
        funext v
        cases v <;> rfl
      have hright : Q ∘ rightVertex = fun _ => q none := by
        funext v
        cases v <;> rfl
      have hQ := hcut Q ⟨leftVertex a, leftVertex b, by
        change (Q ∘ leftVertex) a ≠ (Q ∘ leftVertex) b
        rwa [hleft]⟩
      rw [cutValue_glue, hleft, hright] at hQ
      simpa [cutValue] using hQ
    · refine ⟨fun f => hcap (.inr f), ?_⟩
      rintro q ⟨a, b, hab⟩
      let Q : Option (A ⊕ B) → Bool
        | none => q none
        | some (.inl _) => q none
        | some (.inr v) => q (some v)
      have hleft : Q ∘ leftVertex = fun _ => q none := by
        funext v
        cases v <;> rfl
      have hright : Q ∘ rightVertex = q := by
        funext v
        cases v <;> rfl
      have hQ := hcut Q ⟨rightVertex a, rightVertex b, by
        change (Q ∘ rightVertex) a ≠ (Q ∘ rightVertex) b
        rwa [hright]⟩
      rw [cutValue_glue, hleft, hright] at hQ
      simpa [cutValue] using hQ
  · rintro ⟨⟨hx, hg⟩, ⟨hy, hh⟩⟩
    refine ⟨Sum.rec (fun e => hx e) (fun f => hy f), ?_⟩
    intro q hq
    rw [cutValue_glue]
    classical
    by_cases hleft : nontrivialCut (q ∘ leftVertex)
    · exact (hg _ hleft).trans (le_add_of_nonneg_right (cutValue_nonneg h y
        (fun f => (hy f).1) _))
    · have hright : nontrivialCut (q ∘ rightVertex) := by
        by_contra hn
        have hconstant (v : Option (A ⊕ B)) : q v = q none := by
          cases v with
          | none => rfl
          | some v =>
            cases v with
            | inl a => exact not_not.mp (fun hne => hleft ⟨some a, none, hne⟩)
            | inr b => exact not_not.mp (fun hne => hn ⟨some b, none, hne⟩)
        obtain ⟨a, b, hab⟩ := hq
        exact hab ((hconstant a).trans (hconstant b).symm)
      exact (hh _ hright).trans (le_add_of_nonneg_left (cutValue_nonneg g x
        (fun e => (hx e).1) _))

end OMA.S_mo_458119

open OMA.S_mo_458119

theorem OMA.solution : type_of% @OMA.S_mo_458119.main := by
  exact ⟨cycle_cutConnected, pairCuts_minima, cycle_installation, bridge_installation,
    relabel_installation, glue_installation⟩
