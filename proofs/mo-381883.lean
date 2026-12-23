import OMAStatements.S_mo_381883

open Cardinal OMA.S_mo_381883
open scoped Cardinal

namespace SingularBounds

lemma infω : ℵ₀ ≤ alephOmega := aleph0_le_aleph _

lemma below (n : ℕ) : aleph.{0} n < alephOmega :=
  aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

lemma cofinal {c : Cardinal.{0}} (h : c < alephOmega) :
    ∃ n : ℕ, c < aleph n := by
  obtain ⟨o, ho, hc⟩ :=
    (isNormal_aleph.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp h
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n, hc⟩

lemma sum_eq (f : ℕ → Cardinal.{0}) (hu : ∀ n, f n ≤ alephOmega)
    (hl : ∀ k : ℕ, ∃ n, aleph k ≤ f n) : sum f = alephOmega := by
  apply le_antisymm
  · refine (sum_le_sum f (fun _ => alephOmega) hu).trans_eq ?_
    rw [sum_const', mk_nat, mul_eq_right infω infω aleph0_ne_zero]
  · by_contra! h
    obtain ⟨k, hk⟩ := cofinal h
    obtain ⟨n, hn⟩ := hl k
    exact hk.not_ge (hn.trans (le_sum f n))

lemma factors (h : IsStrongLimit alephOmega) :
    2 ^ alephOmega ≤ prod (fun n : ℕ => aleph.{0} n) := by
  classical
  let s (n : ℕ) := (Finset.range (n+1)).filter fun k : ℕ => 2 ^ aleph.{0} k ≤ aleph n
  let f (n : ℕ) := (s n).sup (fun k : ℕ => aleph.{0} k)
  have hf (n : ℕ) : 2 ^ f n ≤ aleph n := by
    by_cases hn : (s n).Nonempty
    · obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup (s n) hn (fun i : ℕ => aleph.{0} i)
      unfold f
      rw [he]
      exact (Finset.mem_filter.mp hk).2
    · simp [f, Finset.not_nonempty_iff_eq_empty.mp hn]
      exact one_lt_aleph0.le.trans (aleph0_le_aleph _)
  have hs : sum f = alephOmega := by
    apply sum_eq f (fun n => (cantor _).le.trans ((hf n).trans (below n).le))
    intro k
    obtain ⟨m, hm⟩ := cofinal (h.two_power_lt (below k))
    refine ⟨max k m, Finset.le_sup (f := fun i : ℕ => aleph.{0} i) ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),
      hm.le.trans (aleph_le_aleph.mpr (Nat.cast_le.mpr (le_max_right _ _)))⟩
  calc
    2 ^ alephOmega = 2 ^ sum f := congrArg (fun c : Cardinal.{0} => 2 ^ c) hs.symm
    _ = _ := power_sum 2 f
    _ ≤ _ := prod_le_prod _ _ hf

lemma reduction (h : IsStrongLimit alephOmega) :
    2 ^ alephOmega = alephOmega ^ ℵ₀ ∧
    alephOmega ^ ℵ₀ = prod (fun n : ℕ => aleph.{0} n) := by
  have a := factors h
  have b : prod (fun n : ℕ => aleph.{0} n) ≤ alephOmega ^ ℵ₀ := by
    refine (prod_le_prod _ (fun _ => alephOmega) (fun n => (below n).le)).trans_eq ?_
    rw [prod_const', mk_nat]
  have c : alephOmega ^ ℵ₀ ≤ 2 ^ alephOmega :=
    (power_le_power_left (aleph0_pos.trans_le infω).ne' infω).trans_eq
      (power_self_eq infω)
  exact ⟨le_antisymm (a.trans b) c, le_antisymm (c.trans a) b⟩

lemma small (h : IsStrongLimit alephOmega) {S : Type 1}
    (hs : #S < lift.{1} alephOmega) : #(ℕ → S) ≤ lift.{1} alephOmega := by
  obtain ⟨c, hc, he⟩ := Cardinal.lt_lift_iff.mp hs
  obtain ⟨n, hn⟩ := cofinal hc
  rw [mk_arrow, lift_id'.{0,1}, mk_nat, ← he, ← lift_power, lift_le]
  calc
    c ^ ℵ₀ ≤ aleph n ^ ℵ₀ := power_le_power_right hn.le
    _ ≤ aleph n ^ aleph n := power_le_power_left (aleph_pos _).ne' (aleph0_le_aleph _)
    _ = _ := power_self_eq (aleph0_le_aleph _)
    _ ≤ _ := (h.two_power_lt (below n)).le

lemma cover (h : IsStrongLimit alephOmega)
    (C : Set (Set (Set.Iio alephOmega.ord)))
    (hs : ∀ S ∈ C, #S < lift.{1} alephOmega)
    (hc : ∀ f : ℕ → Set.Iio alephOmega.ord, ∃ S ∈ C, Set.range f ⊆ S) :
    lift.{1} (2 ^ alephOmega) ≤ max (#C) (lift.{1} alephOmega) := by
  let g : (Σ S : C, ℕ → S.val) → ℕ → Set.Iio alephOmega.ord :=
    fun p i => (p.2 i).val
  have hg : Function.Surjective g := by
    intro f
    obtain ⟨S, hS, hf⟩ := hc f
    exact ⟨⟨⟨S,hS⟩, fun i => ⟨f i, hf ⟨i,rfl⟩⟩⟩, rfl⟩
  calc
    lift.{1} (2 ^ alephOmega) = #(ℕ → Set.Iio alephOmega.ord) := by
      rw [(reduction h).1, lift_power, mk_arrow, mk_Iio_ordinal, Cardinal.card_ord,
        mk_nat, lift_lift]
    _ ≤ _ := mk_le_of_surjective hg
    _ = _ := mk_sigma _
    _ ≤ sum (fun _ : C => lift.{1} alephOmega) :=
      sum_le_sum _ _ (fun S => small h (hs S.val S.property))
    _ ≤ _ := by
      rw [sum_const']
      exact mul_le_max_of_aleph0_le_right (aleph0_le_lift.mpr infω)

lemma codes (P : Type) [Preorder P]
    (ha : ∀ A : Set P, IsForcingAntichain A → #A ≤ alephOmega) :
    #{A : Set P // IsForcingAntichain A} ≤ #(alephOmega.out → Option P) := by
  classical
  let T := {A : Set P // IsForcingAntichain A}
  have enc (A : T) : ∃ f : alephOmega.out → Option P, ∀ p : P, p ∈ A.val ↔
      ∃ i, f i = some p := by
    have le : #(Option A.val) ≤ #alephOmega.out := by
      rw [mk_option, mk_out]
      exact (add_le_add_left (ha A.val A.property) 1).trans_eq (add_one_eq infω)
    obtain ⟨e⟩ := le
    refine ⟨fun i => Option.map Subtype.val (Function.invFun e i), fun p => ⟨fun hp => ?_, ?_⟩⟩
    · exact ⟨e (some ⟨p,hp⟩), by dsimp only; rw [Function.leftInverse_invFun e.injective _]; rfl⟩
    · rintro ⟨i, hi⟩
      dsimp only at hi
      obtain ⟨x, _, hx⟩ := Option.map_eq_some_iff.mp hi
      exact hx ▸ x.property
  choose f hf using enc
  apply mk_le_of_injective (f := f)
  intro A B hab
  apply Subtype.ext
  ext p
  rw [hf A, hf B, hab]

end SingularBounds

open SingularBounds

theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, reduction⟩, cover, ?_⟩
  · rw [alephOmega, ord_aleph, Ordinal.cof_map_of_isNormal Ordinal.isNormal_omega
      Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  · refine ⟨fun h n => h.two_power_lt (below n), fun h =>
      ⟨(aleph0_pos.trans_le infω).ne', ?_⟩⟩
    intro c hc
    obtain ⟨n, hn⟩ := cofinal hc
    exact (power_le_power_left two_ne_zero hn.le).trans_lt (h n)
  · exact lt_cof_ord_power infω one_lt_two
  · rw [aleph_add_one]
    exact Order.succ_le_of_lt (cantor _)
  · have hs := sum_eq (fun n : ℕ => aleph.{0} n) (fun n => (below n).le)
      (fun k => ⟨k, le_rfl⟩)
    exact (congrArg (fun c : Cardinal.{0} => 2 ^ c) hs.symm).trans (power_sum _ _)
  · intro P inst κ hk hp ha
    have hc : #{A : Set P // IsForcingAntichain A} ≤ 2 ^ alephOmega := by
      refine (codes P (fun A h => (ha A h).trans hk)).trans ?_
      rw [mk_arrow, lift_id, lift_id, mk_option, mk_out]
      have h₁ : #P + 1 ≤ 2 ^ alephOmega :=
        (add_le_add_left hp 1).trans_eq (add_one_eq (infω.trans (cantor _).le))
      refine (power_le_power_right h₁).trans_eq ?_
      rw [← power_mul, mul_eq_self infω]
    rw [NiceName, mk_arrow, mk_Iio_ordinal, card_ord, lift_lift]
    refine (power_le_power_right (lift_le.mpr hc)).trans_eq ?_
    rw [← lift_power, ← power_mul, mul_eq_self infω]
