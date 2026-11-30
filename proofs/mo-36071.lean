import OMAStatements.S_mo_36071
import Mathlib.Tactic

namespace OMA.P36071
open OMA.S_mo_36071

section basics

theorem permsOfFinset_empty {M : ℕ} :
    permsOfFinset (∅ : Finset (Fin M)) = {1} := by
  ext h
  rw [mem_perms_of_finset_iff, Finset.mem_singleton]
  constructor
  · intro hh; apply Equiv.ext; intro x; by_contra hne; exact Finset.notMem_empty x (hh hne)
  · intro hh x hx; simp [hh] at hx

theorem advance_empty {M : ℕ} (q : Histogram M) : advance ∅ q = q := by
  ext g
  simp [advance, permsOfFinset_empty]

theorem mass_start (M : ℕ) : mass (start M) = 1 := by
  unfold mass start
  simp

theorem mass_translate {M : ℕ} (u : Deck M) (q : Histogram M) :
    mass (translate u q) = mass q := by
  unfold mass translate
  exact Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ (fun _ => rfl)

theorem mass_advance {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) :
    mass (advance s q) = s.card.factorial * mass q := by
  unfold mass advance
  rw [Finset.sum_comm]
  have hterm : ∀ h ∈ permsOfFinset s, ∑ g : Deck M, q (h⁻¹ * g) = mass q := by
    intro h _
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    card_perms_of_finset]
  rfl

theorem mass_law_pos {M : ℕ} (ss : List (Finset (Fin M))) : 0 < mass (law ss) := by
  induction ss with
  | nil => simp [law, mass_start]
  | cons s ss ih =>
    simp only [law, mass_advance]
    exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem mem_reachable_iff {M n k : ℕ} {q : Histogram M} :
    q ∈ reachable M n k ↔
      ∃ ss : List (Finset (Fin M)), ss.length = k ∧ legal n ss ∧ q = law ss := by
  induction k generalizing q with
  | zero =>
    simp only [reachable, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · intro hq
      exact ⟨[], rfl, fun _ hs => by simp at hs, hq⟩
    · rintro ⟨ss, rfl, _, hq⟩
      exact hq
  | succ k ih =>
    simp only [reachable, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨q0, hq0, s, hs, rfl⟩
      obtain ⟨ss, hlen, hleg, rfl⟩ := (ih (q := q0)).mp hq0
      refine ⟨s :: ss, by simp [hlen], ?_, rfl⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs
      · exact hleg t ht'
    · rintro ⟨ss, hlen, hleg, rfl⟩
      cases ss with
      | nil => simp at hlen
      | cons s ss =>
        refine ⟨law ss, (ih (q := law ss)).mpr ⟨ss, Nat.succ.inj hlen, ?_, rfl⟩, s, ?_, rfl⟩
        · intro t ht; exact hleg t (List.mem_cons_of_mem s ht)
        · exact hleg s List.mem_cons_self

theorem test_true_iff_exists_le {M n r k : ℕ} :
    test M n r k = true ↔
      ∃ ss : List (Finset (Fin M)), ss.length ≤ k ∧ legal n ss ∧ balanced r (law ss) := by
  unfold test
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hbal⟩
    obtain ⟨ss, hlen, hleg, rfl⟩ := mem_reachable_iff.mp hq
    exact ⟨ss, hlen.le, hleg, hbal⟩
  · rintro ⟨ss, hle, hleg, hbal⟩
    let pad := List.replicate (k - ss.length) (∅ : Finset (Fin M))
    have hlaw : law (pad ++ ss) = law ss := by
      have : ∀ m, law (List.replicate m (∅ : Finset (Fin M)) ++ ss) = law ss := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [List.replicate_succ, law, advance_empty, ihm]
      exact this (k - ss.length)
    have hlen : (pad ++ ss).length = k := by
      simp [pad, List.length_append, Nat.sub_add_cancel hle]
    have hleg' : legal n (pad ++ ss) := by
      intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · rw [List.eq_of_mem_replicate hs1]; simp
      · exact hleg s hs2
    refine ⟨law (pad ++ ss), mem_reachable_iff.mpr ⟨pad ++ ss, hlen, hleg', rfl⟩, ?_⟩
    rw [hlaw]; exact hbal

theorem test_mono {M n r k1 k2 : ℕ} (h : k1 ≤ k2) (ht : test M n r k1 = true) :
    test M n r k2 = true := by
  rw [test_true_iff_exists_le] at ht ⊢
  obtain ⟨ss, hlen, hleg, hbal⟩ := ht
  exact ⟨ss, le_trans hlen h, hleg, hbal⟩

theorem balanced_zero {M : ℕ} (q : Histogram M) : balanced 0 q := by
  intro a b _ _
  simp only [Nat.descFactorial_zero, one_mul]
  unfold fiber mass
  apply Finset.sum_congr rfl
  intro g _
  simp

theorem attainable_zero (M n : ℕ) : attainable M n 0 :=
  ⟨[], fun _ hs => by simp at hs, balanced_zero (law [])⟩

end basics

section conj1_sec

theorem permsOfFinset_conj {M : ℕ} (u : Deck M) (s : Finset (Fin M)) (h : Deck M) :
    u⁻¹ * h * u ∈ permsOfFinset (s.image (fun x => u⁻¹ x)) ↔ h ∈ permsOfFinset s := by
  rw [mem_perms_of_finset_iff, mem_perms_of_finset_iff]
  constructor
  · intro hh x hne
    have hne' : (u⁻¹ * h * u) (u⁻¹ x) ≠ u⁻¹ x := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have hux : u (u⁻¹ x) = x := u.apply_symm_apply x
      rw [hux]
      intro heq; exact hne (u⁻¹.injective heq)
    have hmem := hh hne'
    rw [Finset.mem_image] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact u⁻¹.injective hyx ▸ hy
  · intro hh y hne
    have hne' : h (u y) ≠ u y := by
      intro heq
      apply hne
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, heq]
      exact Equiv.symm_apply_apply u y
    exact Finset.mem_image.mpr ⟨u y, hh hne', by simp⟩

theorem advance_translate {M : ℕ} (s : Finset (Fin M)) (u : Deck M) (q : Histogram M) :
    advance s (translate u q) = translate u (advance (s.image (fun x => u⁻¹ x)) q) := by
  ext g
  unfold advance translate
  symm
  refine Finset.sum_nbij'
    (fun h' => u * h' * u⁻¹)
    (fun h => u⁻¹ * h * u)
    ?_ ?_ ?_ ?_ ?_
  · intro h' hh'
    have hh : u⁻¹ * (u * h' * u⁻¹) * u = h' := by group
    exact (permsOfFinset_conj u s (u * h' * u⁻¹)).mp (hh.symm ▸ hh')
  · intro h hh
    exact (permsOfFinset_conj u s h).mpr hh
  · intro h' _; group
  · intro h _; group
  · intro h' _
    have : (u * h' * u⁻¹)⁻¹ * g = u * (h'⁻¹ * (u⁻¹ * g)) := by group
    rw [this]
    simp

theorem translate_translate {M : ℕ} (u v : Deck M) (q : Histogram M) :
    translate u (translate v q) = translate (u * v) q := by
  ext g
  unfold translate
  have : v⁻¹ * (u⁻¹ * g) = (u * v)⁻¹ * g := by group
  rw [this]

theorem run_eq_translate_law {M : ℕ} (n : ℕ) (ops : List (Move M))
    (hleg : legal n (charges ops)) :
    ∃ (u : Deck M) (ss : List (Finset (Fin M))),
      ss.length = (charges ops).length ∧ legal n ss ∧ run ops = translate u (law ss) := by
  induction ops with
  | nil =>
    refine ⟨1, [], rfl, fun _ hs => by simp at hs, ?_⟩
    ext g; simp [run, translate, law]
  | cons op ops ih =>
    cases op with
    | fixed v =>
      obtain ⟨u, ss, hlen, hleg', hrun⟩ := ih hleg
      refine ⟨v * u, ss, hlen, hleg', ?_⟩
      simp only [run, hrun, translate_translate]
    | shuffle s =>
      have hs : s.card ≤ n := hleg s List.mem_cons_self
      have hleg_ops : legal n (charges ops) := fun t ht => hleg t (List.mem_cons_of_mem s ht)
      obtain ⟨u, ss, hlen, hleg', hrun⟩ := ih hleg_ops
      refine ⟨u, s.image (fun x => u⁻¹ x) :: ss, by simp [charges, hlen], ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_trans Finset.card_image_le hs
        · exact hleg' t ht'
      · simp only [run, hrun, advance_translate, law]

theorem fiber_translate {M r : ℕ} (u : Deck M) (q : Histogram M) (a b : Fin r → Fin M) :
    fiber (translate u q) a b = fiber q a (fun i => u⁻¹ (b i)) := by
  unfold fiber translate
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ ?_
  intro g
  have hiff : (∀ i, g (a i) = b i) ↔ (∀ i, (u⁻¹ * g) (a i) = u⁻¹ (b i)) := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · intro h i; rw [h i]
    · intro h i; exact u⁻¹.injective (h i)
  by_cases h1 : ∀ i, g (a i) = b i
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

theorem balanced_translate_iff {M r : ℕ} (u : Deck M) (q : Histogram M) :
    balanced r (translate u q) ↔ balanced r q := by
  unfold balanced
  simp only [mass_translate, fiber_translate]
  constructor
  · intro h a b ha hb
    have hb' : ∀ i j, u (b i) = u (b j) → i = j := fun i j hij => hb i j (u.injective hij)
    have := h a (fun i => u (b i)) ha hb'
    simpa using this
  · intro h a b ha hb
    have hb' : ∀ i j, u⁻¹ (b i) = u⁻¹ (b j) → i = j := fun i j hij => hb i j (u⁻¹.injective hij)
    exact h a (fun i => u⁻¹ (b i)) ha hb'

theorem run_map_shuffle {M : ℕ} (ss : List (Finset (Fin M))) :
    charges (ss.map Move.shuffle) = ss ∧ run (ss.map Move.shuffle) = law ss := by
  induction ss with
  | nil => simp [charges, run, law]
  | cons s ss ih =>
    simp [charges, run, law, ih.1, ih.2]

theorem conj1 :
    ∀ M n r k, test M n r k = true ↔
      ∃ ops : List (Move M), (charges ops).length ≤ k ∧ legal n (charges ops) ∧
        balanced r (run ops) := by
  intro M n r k
  rw [test_true_iff_exists_le]
  constructor
  · rintro ⟨ss, hlen, hleg, hbal⟩
    refine ⟨ss.map Move.shuffle, ?_, ?_, ?_⟩
    · rw [(run_map_shuffle ss).1]; exact hlen
    · rw [(run_map_shuffle ss).1]; exact hleg
    · rw [(run_map_shuffle ss).2]; exact hbal
  · rintro ⟨ops, hlen, hleg, hbal⟩
    obtain ⟨u, ss, hss_len, hss_leg, hrun⟩ := run_eq_translate_law n ops hleg
    rw [hrun, balanced_translate_iff] at hbal
    exact ⟨ss, hss_len ▸ hlen, hss_leg, hbal⟩

end conj1_sec

section conj2_3_sec

theorem conj2 :
    ∀ M n, ∃ K, ∀ k ≥ K,
      IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k) := by
  classical
  intro M n
  let S : Finset ℕ := (Finset.range (M + 1)).filter (fun r => attainable M n r)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), attainable_zero M n⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let rstar := S.max' hSne
  have hrstar_mem : rstar ∈ S := Finset.max'_mem S hSne
  have hrstar_le : rstar ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrstar_mem).1)
  have hrstar_att : attainable M n rstar := (Finset.mem_filter.mp hrstar_mem).2
  obtain ⟨ss, hleg, hbal⟩ := hrstar_att
  refine ⟨ss.length, fun k hk => ?_⟩
  have htest_rstar : test M n rstar k = true :=
    test_true_iff_exists_le.mpr ⟨ss, hk, hleg, hbal⟩
  have hbest_eq : bestRank M n k = rstar := by
    unfold bestRank
    apply le_antisymm
    · apply Finset.sup_le
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hr
      obtain ⟨ss', _, hleg', hbal'⟩ := test_true_iff_exists_le.mp hr.2
      exact Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr.1), ⟨ss', hleg', hbal'⟩⟩)
    · have hrstar_in : rstar ∈ (Finset.range (M + 1)).filter (fun r => test M n r k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrstar_le), htest_rstar⟩
      exact Finset.le_sup (f := id) hrstar_in
  rw [hbest_eq]
  refine ⟨⟨hrstar_le, ⟨ss, hleg, hbal⟩⟩, ?_⟩
  intro r ⟨hrM, hratt⟩
  exact Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrM), hratt⟩)

theorem conj3 :
    ∀ M n r, attainable M n r → ∃ t,
      (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t := by
  classical
  intro M n r hatt
  have hex : ∃ l, ∃ ss : List (Finset (Fin M)), ss.length = l ∧ legal n ss ∧ balanced r (law ss) := by
    obtain ⟨ss, hleg, hbal⟩ := hatt
    exact ⟨ss.length, ss, rfl, hleg, hbal⟩
  let t := Nat.find hex
  have ht_spec : ∃ ss : List (Finset (Fin M)), ss.length = t ∧ legal n ss ∧ balanced r (law ss) :=
    Nat.find_spec hex
  have ht_min : ∀ l, (∃ ss : List (Finset (Fin M)), ss.length = l ∧ legal n ss ∧ balanced r (law ss)) → t ≤ l :=
    fun l hl => Nat.find_min' hex hl
  refine ⟨t, ?_, ht_spec, ht_min⟩
  intro k hk
  unfold costAtMost
  let ts := (Finset.range (k + 1)).filter fun m => test M n r m
  have ht_mem : t ∈ ts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    obtain ⟨ss, hlen, hleg, hbal⟩ := ht_spec
    exact test_true_iff_exists_le.mpr ⟨ss, hlen.le, hleg, hbal⟩
  have hts_ne : ts.Nonempty := ⟨t, ht_mem⟩
  rw [dif_pos hts_ne]
  congr 1
  apply le_antisymm
  · exact Finset.min'_le ts t ht_mem
  · apply Finset.le_min'
    intro m hm
    have htestm : test M n r m = true := (Finset.mem_filter.mp hm).2
    obtain ⟨ss, hlen, hleg, hbal⟩ := test_true_iff_exists_le.mp htestm
    exact le_trans (ht_min ss.length ⟨ss, rfl, hleg, hbal⟩) hlen

end conj2_3_sec

section conj4_5_6_sec

theorem dvd_mass_law_le {M n : ℕ} (ss : List (Finset (Fin M))) (hleg : legal n ss)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ mass (law ss)) : p ≤ n := by
  induction ss with
  | nil =>
    simp only [law, mass_start] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | cons s ss ih =>
    simp only [law, mass_advance] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp1 | hp2
    · exact le_trans (hp.dvd_factorial.mp hp1) (hleg s List.mem_cons_self)
    · exact ih (fun t ht => hleg t (List.mem_cons_of_mem s ht)) hp2

theorem conj4 :
    ∀ M n r p, r ≤ M → attainable M n r → p.Prime → p ∣ M.descFactorial r → p ≤ n := by
  intro M n r p hrM ⟨ss, hleg, hbal⟩ hp hdvd
  let a : Fin r → Fin M := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrM⟩
  have ha : ∀ i j, a i = a j → i = j := fun i j h => Fin.ext (by simpa [a] using congrArg Fin.val h)
  have heq := hbal a a ha ha
  have hdvd_mass : p ∣ mass (law ss) := by
    rw [← heq]
    exact dvd_mul_of_dvd_left hdvd _
  exact dvd_mass_law_le ss hleg hp hdvd_mass

theorem dvd_descFactorial_of_pos {M r : ℕ} (hr : 0 < r) : M ∣ M.descFactorial r := by
  cases r with
  | zero => omega
  | succ r =>
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ]
      exact dvd_mul_of_dvd_right (ih (Nat.succ_pos r)) _

theorem conj5 :
    ∀ M n p, p.Prime → n < p → p ∣ M →
      IsGreatest {r | r ≤ M ∧ attainable M n r} 0 := by
  intro M n p hp hnp hpM
  refine ⟨⟨Nat.zero_le M, attainable_zero M n⟩, ?_⟩
  rintro r ⟨hrM, hratt⟩
  by_contra hpos
  have hr_pos : 0 < r := by omega
  have hp_df : p ∣ M.descFactorial r := dvd_trans hpM (dvd_descFactorial_of_pos hr_pos)
  have hpn : p ≤ n := conj4 M n r p hrM hratt hp hp_df
  omega

theorem permsOfFinset_erase_mem_iff {M : ℕ} (a : Fin M) (h : Deck M) :
    h ∈ permsOfFinset (Finset.univ.erase a) ↔ h a = a := by
  rw [mem_perms_of_finset_iff]
  constructor
  · intro hh
    by_contra hne
    exact (Finset.notMem_erase a Finset.univ) (hh hne)
  · intro ha x hx
    rw [Finset.mem_erase]
    exact ⟨fun hxa => hx (hxa ▸ ha), Finset.mem_univ x⟩

theorem conj6 :
    ∀ M (a : Fin M) (q : Histogram M) (v : ℕ),
      (∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) →
        balanced M (advance (Finset.univ.erase a) q) := by
  intro M a q v hcol
  have hMpos : 0 < M := a.pos
  have hmass_q : mass q = M * v := by
    have hsum : ∑ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = M * v := by
      simp [hcol]
    rw [← hsum, Finset.sum_comm]
    unfold mass
    apply Finset.sum_congr rfl
    intro f _
    have hex : (∑ x : Fin M, if f x = a then q f else 0) = q f := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f⁻¹ a))]
      have h1 : (if f (f⁻¹ a) = a then q f else 0) = q f := by simp
      have h2 : ∑ x ∈ Finset.univ.erase (f⁻¹ a), (if f x = a then q f else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        rw [if_neg]
        intro hfx
        exact (Finset.mem_erase.mp hx).1 (f.injective (by simp [hfx]))
      rw [h1, h2, add_zero]
    exact hex.symm
  have hmass_adv : mass (advance (Finset.univ.erase a) q) = M.factorial * v := by
    rw [mass_advance, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin, hmass_q,
      ← mul_assoc, mul_comm (M - 1).factorial M, Nat.mul_factorial_pred hMpos.ne']
  intro α β hα hβ
  have hα_bij : Function.Bijective α := Finite.injective_iff_bijective.mp (fun i j h => hα i j h)
  have hβ_bij : Function.Bijective β := Finite.injective_iff_bijective.mp (fun i j h => hβ i j h)
  let g0 : Deck M := (Equiv.ofBijective α hα_bij).symm.trans (Equiv.ofBijective β hβ_bij)
  have hg0_spec : ∀ i, g0 (α i) = β i := by
    intro i; simp [g0]
  have huniq : ∀ g : Deck M, (∀ i, g (α i) = β i) ↔ g = g0 := by
    intro g
    constructor
    · intro hg
      ext y
      obtain ⟨i, rfl⟩ := hα_bij.2 y
      rw [hg i, hg0_spec i]
    · rintro rfl; exact hg0_spec
  have hfib : fiber (advance (Finset.univ.erase a) q) α β =
      advance (Finset.univ.erase a) q g0 := by
    unfold fiber
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g0)]
    have h1 : (if ∀ i, g0 (α i) = β i then advance (Finset.univ.erase a) q g0 else 0) =
        advance (Finset.univ.erase a) q g0 := by rw [if_pos hg0_spec]
    have h2 : ∑ g ∈ Finset.univ.erase g0,
        (if ∀ i, g (α i) = β i then advance (Finset.univ.erase a) q g else 0) = 0 := by
      apply Finset.sum_eq_zero; intro g hg
      rw [if_neg]
      intro hforall
      exact (Finset.mem_erase.mp hg).1 ((huniq g).mp hforall)
    rw [h1, h2, add_zero]
  rw [hfib, hmass_adv, Nat.descFactorial_self]
  congr 1
  unfold advance
  have hsum_eq : ∑ h ∈ permsOfFinset (Finset.univ.erase a), q (h⁻¹ * g0) =
      ∑ f : Deck M, if f (g0⁻¹ a) = a then q f else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun h => h⁻¹ * g0)
      (fun f => g0 * f⁻¹)
      ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hha : h a = a := (permsOfFinset_erase_mem_iff a h).mp hh
      have hinv : h⁻¹ a = a := by apply h.injective; simp [hha]
      have hg0a : g0 (g0⁻¹ a) = a := g0.apply_symm_apply a
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg0a, hinv]
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hfa : f⁻¹ a = g0⁻¹ a := f.injective (by
        have hf1 : f (f⁻¹ a) = a := f.apply_symm_apply a
        rw [hf1, hf])
      rw [permsOfFinset_erase_mem_iff]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfa]
      exact g0.apply_symm_apply a
    · intro h _; group
    · intro f _; group
    · intro h _; rfl
  rw [hsum_eq, hcol (g0⁻¹ a)]

end conj4_5_6_sec

section conj7_8_sec

def convolve {M : ℕ} (p q : Histogram M) : Histogram M :=
  fun g => ∑ σ : Deck M, p σ * q (σ⁻¹ * g)

theorem convolve_start_left {M : ℕ} (q : Histogram M) : convolve (start M) q = q := by
  ext g
  unfold convolve start
  simp

theorem advance_eq_convolve {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) :
    advance s q = convolve (fun h => if h ∈ permsOfFinset s then 1 else 0) q := by
  ext g
  unfold advance convolve
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

theorem convolve_assoc {M : ℕ} (p q r : Histogram M) :
    convolve p (convolve q r) = convolve (convolve p q) r := by
  ext g
  unfold convolve
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ ?_
  intro ρ
  have hinv1 : σ⁻¹ * (σ * ρ) = ρ := by group
  have hinv2 : (σ * ρ)⁻¹ * g = ρ⁻¹ * (σ⁻¹ * g) := by group
  simp only [Equiv.coe_mulLeft, hinv1, hinv2, mul_assoc]

theorem law_append {M : ℕ} (ss1 ss2 : List (Finset (Fin M))) :
    law (ss1 ++ ss2) = convolve (law ss1) (law ss2) := by
  induction ss1 with
  | nil => simp [law, convolve_start_left]
  | cons s ss1 ih =>
    simp only [List.cons_append, law, ih, advance_eq_convolve, convolve_assoc]

theorem mass_convolve {M : ℕ} (p q : Histogram M) :
    mass (convolve p q) = mass p * mass q := by
  unfold mass convolve
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hterm : ∀ σ : Deck M, ∑ g : Deck M, q (σ⁻¹ * g) = ∑ g : Deck M, q g :=
    fun σ => Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun _ => rfl)
  simp_rw [hterm, ← Finset.sum_mul]

def PresRows (a b : ℕ) (σ : Deck (a * b)) : Prop :=
  ∀ i : Fin a, ∀ j : Fin b, (finProdFinEquiv.symm (σ (finProdFinEquiv (i, j)))).1 = i

def PresCols (a b : ℕ) (τ : Deck (a * b)) : Prop :=
  ∀ i : Fin a, ∀ j : Fin b, (finProdFinEquiv.symm (τ (finProdFinEquiv (i, j)))).2 = j

def RowUnif (a b : ℕ) (i : Fin a) (q : Histogram (a * b)) : Prop :=
  ∀ j0 j1 : Fin b,
    b * (∑ σ : Deck (a * b), if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then q σ else 0) =
      mass q

def ColUnif (a b : ℕ) (j : Fin b) (q : Histogram (a * b)) : Prop :=
  ∀ i0 i1 : Fin a,
    a * (∑ τ : Deck (a * b), if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then q τ else 0) =
      mass q

theorem presRows_one (a b : ℕ) : PresRows a b (1 : Deck (a * b)) := by
  intro i j; simp

theorem presCols_one (a b : ℕ) : PresCols a b (1 : Deck (a * b)) := by
  intro i j; simp

theorem presRows_mul {a b : ℕ} {σ1 σ2 : Deck (a * b)}
    (h1 : PresRows a b σ1) (h2 : PresRows a b σ2) : PresRows a b (σ1 * σ2) := by
  intro i j
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  let p := finProdFinEquiv.symm (σ2 (finProdFinEquiv (i, j)))
  have hp1 : p.1 = i := h2 i j
  have hp_eq : σ2 (finProdFinEquiv (i, j)) = finProdFinEquiv (i, p.2) := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (σ2 (finProdFinEquiv (i, j)))]
    change finProdFinEquiv p = finProdFinEquiv (i, p.2)
    rw [← hp1]
  rw [hp_eq]
  exact h1 i p.2

theorem presCols_mul {a b : ℕ} {τ1 τ2 : Deck (a * b)}
    (h1 : PresCols a b τ1) (h2 : PresCols a b τ2) : PresCols a b (τ1 * τ2) := by
  intro i j
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  let p := finProdFinEquiv.symm (τ2 (finProdFinEquiv (i, j)))
  have hp2 : p.2 = j := h2 i j
  have hp_eq : τ2 (finProdFinEquiv (i, j)) = finProdFinEquiv (p.1, j) := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (τ2 (finProdFinEquiv (i, j)))]
    change finProdFinEquiv p = finProdFinEquiv (p.1, j)
    rw [← hp2]
  rw [hp_eq]
  exact h1 p.1 j

theorem presRows_inv {a b : ℕ} {σ : Deck (a * b)} (h : PresRows a b σ) :
    PresRows a b σ⁻¹ := by
  intro i j
  let p := finProdFinEquiv.symm (σ⁻¹ (finProdFinEquiv (i, j)))
  have hp_eq : σ (finProdFinEquiv p) = finProdFinEquiv (i, j) := by
    dsimp [p]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 := h p.1 p.2
  rw [hp_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

theorem presCols_inv {a b : ℕ} {τ : Deck (a * b)} (h : PresCols a b τ) :
    PresCols a b τ⁻¹ := by
  intro i j
  let p := finProdFinEquiv.symm (τ⁻¹ (finProdFinEquiv (i, j)))
  have hp_eq : τ (finProdFinEquiv p) = finProdFinEquiv (i, j) := by
    dsimp [p]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 := h p.1 p.2
  rw [hp_eq, Equiv.symm_apply_apply] at h2
  exact h2.symm

theorem convolve_presRows {a b : ℕ} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ σ, q1 σ ≠ 0 → PresRows a b σ)
    (h2 : ∀ σ, q2 σ ≠ 0 → PresRows a b σ) :
    ∀ σ, convolve q1 q2 σ ≠ 0 → PresRows a b σ := by
  intro σ hne
  unfold convolve at hne
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1τ : q1 τ ≠ 0 := left_ne_zero_of_mul hτ
  have h2τ : q2 (τ⁻¹ * σ) ≠ 0 := right_ne_zero_of_mul hτ
  have heq : τ * (τ⁻¹ * σ) = σ := by group
  rw [← heq]
  exact presRows_mul (h1 τ h1τ) (h2 (τ⁻¹ * σ) h2τ)

theorem convolve_presCols {a b : ℕ} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ τ, q1 τ ≠ 0 → PresCols a b τ)
    (h2 : ∀ τ, q2 τ ≠ 0 → PresCols a b τ) :
    ∀ τ, convolve q1 q2 τ ≠ 0 → PresCols a b τ := by
  intro τ hne
  unfold convolve at hne
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1ρ : q1 ρ ≠ 0 := left_ne_zero_of_mul hρ
  have h2ρ : q2 (ρ⁻¹ * τ) ≠ 0 := right_ne_zero_of_mul hρ
  have heq : ρ * (ρ⁻¹ * τ) = τ := by group
  rw [← heq]
  exact presCols_mul (h1 ρ h1ρ) (h2 (ρ⁻¹ * τ) h2ρ)

theorem rowUnif_convolve_left {a b : ℕ} {i : Fin a} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ σ, q1 σ ≠ 0 → PresRows a b σ)
    (h2 : ∀ σ, q2 σ ≠ 0 → PresRows a b σ)
    (hu1 : RowUnif a b i q1) : RowUnif a b i (convolve q1 q2) := by
  intro j0 j1
  rw [mass_convolve]
  have hsum : ∑ σ : Deck (a * b), (if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then convolve q1 q2 σ else 0) =
      ∑ ρ : Deck (a * b), q2 ρ * (∑ τ : Deck (a * b), if τ (ρ (finProdFinEquiv (i, j0))) = finProdFinEquiv (i, j1) then q1 τ else 0) := by
    unfold convolve
    have hstep : ∀ σ : Deck (a * b),
        (if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then ∑ τ : Deck (a * b), q1 τ * q2 (τ⁻¹ * σ) else 0) =
        ∑ τ : Deck (a * b), if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then q1 τ * q2 (τ⁻¹ * σ) else 0 := by
      intro σ; split_ifs <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hreidx : ∀ τ : Deck (a * b),
        (∑ σ : Deck (a * b), if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then q1 τ * q2 (τ⁻¹ * σ) else 0) =
        ∑ ρ : Deck (a * b), if τ (ρ (finProdFinEquiv (i, j0))) = finProdFinEquiv (i, j1) then q1 τ * q2 ρ else 0 := by
      intro τ
      exact Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun σ => by
        have hτ : τ (((Equiv.mulLeft τ⁻¹) σ) (finProdFinEquiv (i, j0))) = σ (finProdFinEquiv (i, j0)) := by
          simp [Equiv.apply_symm_apply]
        simp only [hτ]; rfl)
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    split_ifs <;> ring
  rw [hsum, Finset.mul_sum]
  have hinner : ∀ ρ : Deck (a * b),
      b * (q2 ρ * ∑ τ : Deck (a * b), if τ (ρ (finProdFinEquiv (i, j0))) = finProdFinEquiv (i, j1) then q1 τ else 0) =
      q2 ρ * mass q1 := by
    intro ρ
    by_cases hq2 : q2 ρ = 0
    · simp [hq2]
    · have hpres := h2 ρ hq2 i j0
      let p := finProdFinEquiv.symm (ρ (finProdFinEquiv (i, j0)))
      have hp_eq : ρ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, p.2) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (ρ (finProdFinEquiv (i, j0)))]
        change finProdFinEquiv p = finProdFinEquiv (i, p.2)
        rw [← hpres]
      rw [hp_eq, mul_left_comm, hu1 p.2 j1]
  simp_rw [hinner, ← Finset.sum_mul]
  change mass q2 * mass q1 = mass q1 * mass q2
  ring

theorem rowUnif_convolve_right {a b : ℕ} {i : Fin a} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ σ, q1 σ ≠ 0 → PresRows a b σ)
    (h2 : ∀ σ, q2 σ ≠ 0 → PresRows a b σ)
    (hu2 : RowUnif a b i q2) : RowUnif a b i (convolve q1 q2) := by
  intro j0 j1
  rw [mass_convolve]
  have hsum : ∑ σ : Deck (a * b), (if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then convolve q1 q2 σ else 0) =
      ∑ τ : Deck (a * b), q1 τ * (∑ ρ : Deck (a * b), if ρ (finProdFinEquiv (i, j0)) = τ⁻¹ (finProdFinEquiv (i, j1)) then q2 ρ else 0) := by
    unfold convolve
    have hstep : ∀ σ : Deck (a * b),
        (if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then ∑ τ : Deck (a * b), q1 τ * q2 (τ⁻¹ * σ) else 0) =
        ∑ τ : Deck (a * b), if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then q1 τ * q2 (τ⁻¹ * σ) else 0 := by
      intro σ; split_ifs <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ ?_
    intro σ
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
    have hiff : σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) ↔
        (τ⁻¹ * σ) (finProdFinEquiv (i, j0)) = τ⁻¹ (finProdFinEquiv (i, j1)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · intro h; rw [h]
      · intro h; exact τ⁻¹.injective h
    by_cases hA : σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1)
    · simp [hA, hiff.mp hA]
    · simp [hA, mt hiff.mpr hA]
  rw [hsum, Finset.mul_sum]
  have hinner : ∀ τ : Deck (a * b),
      b * (q1 τ * ∑ ρ : Deck (a * b), if ρ (finProdFinEquiv (i, j0)) = τ⁻¹ (finProdFinEquiv (i, j1)) then q2 ρ else 0) =
      q1 τ * mass q2 := by
    intro τ
    by_cases hq1 : q1 τ = 0
    · simp [hq1]
    · have hpres := presRows_inv (h1 τ hq1) i j1
      let p := finProdFinEquiv.symm (τ⁻¹ (finProdFinEquiv (i, j1)))
      have hp_eq : τ⁻¹ (finProdFinEquiv (i, j1)) = finProdFinEquiv (i, p.2) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (τ⁻¹ (finProdFinEquiv (i, j1)))]
        change finProdFinEquiv p = finProdFinEquiv (i, p.2)
        rw [← hpres]
      rw [hp_eq, mul_left_comm, hu2 j0 p.2]
  simp_rw [hinner, ← Finset.sum_mul]
  rfl

theorem colUnif_convolve_left {a b : ℕ} {j : Fin b} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ τ, q1 τ ≠ 0 → PresCols a b τ)
    (h2 : ∀ τ, q2 τ ≠ 0 → PresCols a b τ)
    (hu1 : ColUnif a b j q1) : ColUnif a b j (convolve q1 q2) := by
  intro i0 i1
  rw [mass_convolve]
  have hsum : ∑ τ : Deck (a * b), (if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then convolve q1 q2 τ else 0) =
      ∑ ρ : Deck (a * b), q2 ρ * (∑ σ : Deck (a * b), if σ (ρ (finProdFinEquiv (i0, j))) = finProdFinEquiv (i1, j) then q1 σ else 0) := by
    unfold convolve
    have hstep : ∀ τ : Deck (a * b),
        (if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then ∑ σ : Deck (a * b), q1 σ * q2 (σ⁻¹ * τ) else 0) =
        ∑ σ : Deck (a * b), if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then q1 σ * q2 (σ⁻¹ * τ) else 0 := by
      intro τ; split_ifs <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hreidx : ∀ σ : Deck (a * b),
        (∑ τ : Deck (a * b), if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then q1 σ * q2 (σ⁻¹ * τ) else 0) =
        ∑ ρ : Deck (a * b), if σ (ρ (finProdFinEquiv (i0, j))) = finProdFinEquiv (i1, j) then q1 σ * q2 ρ else 0 := by
      intro σ
      exact Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun τ => by
        have hσ : σ (((Equiv.mulLeft σ⁻¹) τ) (finProdFinEquiv (i0, j))) = τ (finProdFinEquiv (i0, j)) := by
          simp [Equiv.apply_symm_apply]
        simp only [hσ]; rfl)
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> ring
  rw [hsum, Finset.mul_sum]
  have hinner : ∀ ρ : Deck (a * b),
      a * (q2 ρ * ∑ σ : Deck (a * b), if σ (ρ (finProdFinEquiv (i0, j))) = finProdFinEquiv (i1, j) then q1 σ else 0) =
      q2 ρ * mass q1 := by
    intro ρ
    by_cases hq2 : q2 ρ = 0
    · simp [hq2]
    · have hpres := h2 ρ hq2 i0 j
      let p := finProdFinEquiv.symm (ρ (finProdFinEquiv (i0, j)))
      have hp_eq : ρ (finProdFinEquiv (i0, j)) = finProdFinEquiv (p.1, j) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (ρ (finProdFinEquiv (i0, j)))]
        change finProdFinEquiv p = finProdFinEquiv (p.1, j)
        rw [← hpres]
      rw [hp_eq, mul_left_comm, hu1 p.1 i1]
  simp_rw [hinner, ← Finset.sum_mul]
  change mass q2 * mass q1 = mass q1 * mass q2
  ring

theorem colUnif_convolve_right {a b : ℕ} {j : Fin b} {q1 q2 : Histogram (a * b)}
    (h1 : ∀ τ, q1 τ ≠ 0 → PresCols a b τ)
    (h2 : ∀ τ, q2 τ ≠ 0 → PresCols a b τ)
    (hu2 : ColUnif a b j q2) : ColUnif a b j (convolve q1 q2) := by
  intro i0 i1
  rw [mass_convolve]
  have hsum : ∑ τ : Deck (a * b), (if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then convolve q1 q2 τ else 0) =
      ∑ σ : Deck (a * b), q1 σ * (∑ ρ : Deck (a * b), if ρ (finProdFinEquiv (i0, j)) = σ⁻¹ (finProdFinEquiv (i1, j)) then q2 ρ else 0) := by
    unfold convolve
    have hstep : ∀ τ : Deck (a * b),
        (if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then ∑ σ : Deck (a * b), q1 σ * q2 (σ⁻¹ * τ) else 0) =
        ∑ σ : Deck (a * b), if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then q1 σ * q2 (σ⁻¹ * τ) else 0 := by
      intro τ; split_ifs <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ ?_
    intro τ
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
    have hiff : τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) ↔
        (σ⁻¹ * τ) (finProdFinEquiv (i0, j)) = σ⁻¹ (finProdFinEquiv (i1, j)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · intro h; rw [h]
      · intro h; exact σ⁻¹.injective h
    by_cases hA : τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j)
    · simp [hA, hiff.mp hA]
    · simp [hA, mt hiff.mpr hA]
  rw [hsum, Finset.mul_sum]
  have hinner : ∀ σ : Deck (a * b),
      a * (q1 σ * ∑ ρ : Deck (a * b), if ρ (finProdFinEquiv (i0, j)) = σ⁻¹ (finProdFinEquiv (i1, j)) then q2 ρ else 0) =
      q1 σ * mass q2 := by
    intro σ
    by_cases hq1 : q1 σ = 0
    · simp [hq1]
    · have hpres := presCols_inv (h1 σ hq1) i1 j
      let p := finProdFinEquiv.symm (σ⁻¹ (finProdFinEquiv (i1, j)))
      have hp_eq : σ⁻¹ (finProdFinEquiv (i1, j)) = finProdFinEquiv (p.1, j) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (σ⁻¹ (finProdFinEquiv (i1, j)))]
        change finProdFinEquiv p = finProdFinEquiv (p.1, j)
        rw [← hpres]
      rw [hp_eq, mul_left_comm, hu2 i0 p.1]
  simp_rw [hinner, ← Finset.sum_mul]
  rfl

def liftRowProd {a b : ℕ} (i : Fin a) (σ : Deck b) : Equiv.Perm (Fin a × Fin b) where
  toFun p := if p.1 = i then (i, σ p.2) else p
  invFun p := if p.1 = i then (i, σ⁻¹ p.2) else p
  left_inv p := by
    rcases p with ⟨i', j'⟩
    by_cases h : i' = i
    · subst i'; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨i', j'⟩
    by_cases h : i' = i
    · subst i'; simp
    · simp [h]

def liftPermRow {a b : ℕ} (i : Fin a) (σ : Deck b) : Deck (a * b) :=
  Equiv.permCongr finProdFinEquiv (liftRowProd i σ)

def liftColProd {a b : ℕ} (j : Fin b) (τ : Deck a) : Equiv.Perm (Fin a × Fin b) where
  toFun p := if p.2 = j then (τ p.1, j) else p
  invFun p := if p.2 = j then (τ⁻¹ p.1, j) else p
  left_inv p := by
    rcases p with ⟨i', j'⟩
    by_cases h : j' = j
    · subst j'; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨i', j'⟩
    by_cases h : j' = j
    · subst j'; simp
    · simp [h]

def liftPermCol {a b : ℕ} (j : Fin b) (τ : Deck a) : Deck (a * b) :=
  Equiv.permCongr finProdFinEquiv (liftColProd j τ)

theorem liftPermRow_one (a b : ℕ) (i : Fin a) : liftPermRow i (1 : Deck b) = 1 := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
  by_cases h : i' = i
  · subst i'; simp [liftPermRow, liftRowProd]
  · simp [liftPermRow, liftRowProd, h]

theorem liftPermCol_one (a b : ℕ) (j : Fin b) : liftPermCol j (1 : Deck a) = 1 := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
  by_cases h : j' = j
  · subst j'; simp [liftPermCol, liftColProd]
  · simp [liftPermCol, liftColProd, h]

theorem liftPermRow_mul {a b : ℕ} (i : Fin a) (σ1 σ2 : Deck b) :
    liftPermRow i (σ1 * σ2) = liftPermRow i σ1 * liftPermRow i σ2 := by
  apply Equiv.ext
  intro k
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective k
  simp only [liftPermRow, Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.symm_apply_apply]
  by_cases h : p.1 = i <;> simp [liftRowProd, h]

theorem liftPermCol_mul {a b : ℕ} (j : Fin b) (τ1 τ2 : Deck a) :
    liftPermCol j (τ1 * τ2) = liftPermCol j τ1 * liftPermCol j τ2 := by
  apply Equiv.ext
  intro k
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective k
  simp only [liftPermCol, Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.symm_apply_apply]
  by_cases h : p.2 = j <;> simp [liftColProd, h]

theorem liftPermRow_inv {a b : ℕ} (i : Fin a) (σ : Deck b) :
    (liftPermRow i σ)⁻¹ = liftPermRow i σ⁻¹ := by
  apply mul_eq_one_iff_inv_eq.mp
  rw [← liftPermRow_mul, mul_inv_cancel, liftPermRow_one a b i]

theorem liftPermCol_inv {a b : ℕ} (j : Fin b) (τ : Deck a) :
    (liftPermCol j τ)⁻¹ = liftPermCol j τ⁻¹ := by
  apply mul_eq_one_iff_inv_eq.mp
  rw [← liftPermCol_mul, mul_inv_cancel, liftPermCol_one a b j]

theorem liftPermRow_inj {a b : ℕ} (i : Fin a) : Function.Injective (liftPermRow (b := b) i) := by
  intro σ1 σ2 h
  apply Equiv.ext
  intro j
  have hk := congrArg (fun g : Deck (a * b) => (finProdFinEquiv.symm (g (finProdFinEquiv (i, j)))).2) h
  simpa [liftPermRow, liftRowProd] using hk

theorem liftPermCol_inj {a b : ℕ} (j : Fin b) : Function.Injective (liftPermCol (a := a) j) := by
  intro τ1 τ2 h
  apply Equiv.ext
  intro i
  have hk := congrArg (fun g : Deck (a * b) => (finProdFinEquiv.symm (g (finProdFinEquiv (i, j)))).1) h
  simpa [liftPermCol, liftColProd] using hk

theorem liftPermRow_presRows {a b : ℕ} (i : Fin a) (σ : Deck b) :
    PresRows a b (liftPermRow i σ) := by
  intro i' j'
  simp only [liftPermRow, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  dsimp [liftRowProd]
  split_ifs with h <;> simp [h]

theorem liftPermCol_presCols {a b : ℕ} (j : Fin b) (τ : Deck a) :
    PresCols a b (liftPermCol j τ) := by
  intro i' j'
  simp only [liftPermCol, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  dsimp [liftColProd]
  split_ifs with h <;> simp [h]

theorem mem_permsOfFinset_liftRow {a b : ℕ} (i : Fin a) (s : Finset (Fin b)) (h : Deck (a * b)) :
    h ∈ permsOfFinset (s.image (fun j => finProdFinEquiv (i, j))) ↔
      ∃ σ ∈ permsOfFinset s, h = liftPermRow i σ := by
  rw [mem_perms_of_finset_iff]
  constructor
  · intro hh
    have hfix : ∀ x, x ∉ s.image (fun j => finProdFinEquiv (i, j)) → h x = x :=
      fun x hx => by by_contra hne; exact hx (hh hne)
    have himg : ∀ j : Fin b, (finProdFinEquiv.symm (h (finProdFinEquiv (i, j)))).1 = i := by
      intro j
      by_cases hj : j ∈ s
      · have hin : h (finProdFinEquiv (i, j)) ∈ s.image (fun j => finProdFinEquiv (i, j)) := by
          by_contra hnot
          have hfx := hfix _ hnot
          exact hnot ((h.injective hfx).symm ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        rw [Finset.mem_image] at hin
        obtain ⟨j', _, hj'⟩ := hin
        rw [← hj', Equiv.symm_apply_apply]
      · have hnot : finProdFinEquiv (i, j) ∉ s.image (fun j => finProdFinEquiv (i, j)) := by
          intro hmem; rw [Finset.mem_image] at hmem
          obtain ⟨j', hj', heq⟩ := hmem
          have hjj : j' = j := (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
          exact hj (hjj ▸ hj')
        rw [hfix _ hnot, Equiv.symm_apply_apply]
    let σfn : Fin b → Fin b := fun j => (finProdFinEquiv.symm (h (finProdFinEquiv (i, j)))).2
    have hσ_inj : Function.Injective σfn := by
      intro j1 j2 heq
      have h1 : h (finProdFinEquiv (i, j1)) = finProdFinEquiv (i, σfn j1) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i, j1)))]
        congr 1; exact Prod.ext (himg j1) rfl
      have h2 : h (finProdFinEquiv (i, j2)) = finProdFinEquiv (i, σfn j2) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i, j2)))]
        congr 1; exact Prod.ext (himg j2) rfl
      have := h.injective (h1.trans (by rw [heq]; exact h2.symm))
      exact (Prod.ext_iff.mp (finProdFinEquiv.injective this)).2
    let σ : Deck b := Equiv.ofBijective σfn (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨σ, (mem_perms_of_finset_iff).mpr ?_, ?_⟩
    · intro j hj
      by_contra hnot_s
      have hnot : finProdFinEquiv (i, j) ∉ s.image (fun j => finProdFinEquiv (i, j)) := by
        intro hmem; rw [Finset.mem_image] at hmem
        obtain ⟨j', hj', heq⟩ := hmem
        have hjj : j' = j := (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
        exact hnot_s (hjj ▸ hj')
      apply hj
      change σfn j = j
      dsimp [σfn]
      rw [hfix _ hnot, Equiv.symm_apply_apply]
    · apply Equiv.ext; intro k
      obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
      simp only [liftPermRow, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      dsimp [liftRowProd]
      by_cases hp : i' = i
      · subst i'
        simp only [↓reduceIte]
        change h (finProdFinEquiv (i, j')) = finProdFinEquiv (i, σfn j')
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i, j')))]
        congr 1; exact Prod.ext (himg j') rfl
      · simp only [if_neg hp]
        apply hfix
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨j', _, heq⟩ := hmem
        exact hp (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1.symm
  · rintro ⟨σ, hσ, rfl⟩ k hne
    rw [mem_perms_of_finset_iff] at hσ
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [liftPermRow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hne ⊢
    dsimp [liftRowProd] at hne ⊢
    by_cases hp : i' = i
    · subst i'
      simp only [↓reduceIte] at hne ⊢
      have hj' : σ j' ≠ j' := fun heq => hne (by simp [heq])
      exact Finset.mem_image.mpr ⟨j', hσ hj', rfl⟩
    · simp only [if_neg hp] at hne
      exact False.elim (hne trivial)

theorem mem_permsOfFinset_liftCol {a b : ℕ} (j : Fin b) (s : Finset (Fin a)) (h : Deck (a * b)) :
    h ∈ permsOfFinset (s.image (fun i => finProdFinEquiv (i, j))) ↔
      ∃ τ ∈ permsOfFinset s, h = liftPermCol j τ := by
  rw [mem_perms_of_finset_iff]
  constructor
  · intro hh
    have hfix : ∀ x, x ∉ s.image (fun i => finProdFinEquiv (i, j)) → h x = x :=
      fun x hx => by by_contra hne; exact hx (hh hne)
    have himg : ∀ i : Fin a, (finProdFinEquiv.symm (h (finProdFinEquiv (i, j)))).2 = j := by
      intro i
      by_cases hi : i ∈ s
      · have hin : h (finProdFinEquiv (i, j)) ∈ s.image (fun i => finProdFinEquiv (i, j)) := by
          by_contra hnot
          have hfx := hfix _ hnot
          exact hnot ((h.injective hfx).symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        rw [Finset.mem_image] at hin
        obtain ⟨i', _, hi'⟩ := hin
        rw [← hi', Equiv.symm_apply_apply]
      · have hnot : finProdFinEquiv (i, j) ∉ s.image (fun i => finProdFinEquiv (i, j)) := by
          intro hmem; rw [Finset.mem_image] at hmem
          obtain ⟨i', hi', heq⟩ := hmem
          have hii : i' = i := (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1
          exact hi (hii ▸ hi')
        rw [hfix _ hnot, Equiv.symm_apply_apply]
    let τfn : Fin a → Fin a := fun i => (finProdFinEquiv.symm (h (finProdFinEquiv (i, j)))).1
    have hτ_inj : Function.Injective τfn := by
      intro i1 i2 heq
      have h1 : h (finProdFinEquiv (i1, j)) = finProdFinEquiv (τfn i1, j) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i1, j)))]
        congr 1; exact Prod.ext rfl (himg i1)
      have h2 : h (finProdFinEquiv (i2, j)) = finProdFinEquiv (τfn i2, j) := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i2, j)))]
        congr 1; exact Prod.ext rfl (himg i2)
      have := h.injective (h1.trans (by rw [heq]; exact h2.symm))
      exact (Prod.ext_iff.mp (finProdFinEquiv.injective this)).1
    let τ : Deck a := Equiv.ofBijective τfn (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨τ, (mem_perms_of_finset_iff).mpr ?_, ?_⟩
    · intro i hi
      by_contra hnot_s
      have hnot : finProdFinEquiv (i, j) ∉ s.image (fun i => finProdFinEquiv (i, j)) := by
        intro hmem; rw [Finset.mem_image] at hmem
        obtain ⟨i', hi', heq⟩ := hmem
        have hii : i' = i := (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1
        exact hnot_s (hii ▸ hi')
      apply hi
      change τfn i = i
      dsimp [τfn]
      rw [hfix _ hnot, Equiv.symm_apply_apply]
    · apply Equiv.ext; intro k
      obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
      simp only [liftPermCol, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      dsimp [liftColProd]
      by_cases hp : j' = j
      · subst j'
        simp only [↓reduceIte]
        change h (finProdFinEquiv (i', j)) = finProdFinEquiv (τfn i', j)
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (h (finProdFinEquiv (i', j)))]
        congr 1; exact Prod.ext rfl (himg i')
      · simp only [if_neg hp]
        apply hfix
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨i', _, heq⟩ := hmem
        exact hp (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2.symm
  · rintro ⟨τ, hτ, rfl⟩ k hne
    rw [mem_perms_of_finset_iff] at hτ
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [liftPermCol, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hne ⊢
    dsimp [liftColProd] at hne ⊢
    by_cases hp : j' = j
    · subst j'
      simp only [↓reduceIte] at hne ⊢
      have hi' : τ i' ≠ i' := fun heq => hne (by simp [heq])
      exact Finset.mem_image.mpr ⟨i', hτ hi', rfl⟩
    · simp only [if_neg hp] at hne
      exact False.elim (hne trivial)

def liftRow {a b : ℕ} (i : Fin a) (ss : List (Finset (Fin b))) : List (Finset (Fin (a * b))) :=
  ss.map (fun s => s.image (fun j => finProdFinEquiv (i, j)))

def liftCol {a b : ℕ} (j : Fin b) (ss : List (Finset (Fin a))) : List (Finset (Fin (a * b))) :=
  ss.map (fun s => s.image (fun i => finProdFinEquiv (i, j)))

theorem law_liftRow {a b : ℕ} (i : Fin a) (ss : List (Finset (Fin b))) :
    (∀ σ : Deck b, law (liftRow i ss) (liftPermRow i σ) = law ss σ) ∧
    (∀ g : Deck (a * b), g ∉ Set.range (liftPermRow i) → law (liftRow i ss) g = 0) := by
  induction ss with
  | nil =>
    constructor
    · intro σ
      simp only [liftRow, List.map_nil, law, start]
      by_cases hσ : σ = 1
      · subst hσ; simp [liftPermRow_one a b i]
      · have hne : liftPermRow i σ ≠ 1 := fun heq => hσ (liftPermRow_inj i (heq.trans (liftPermRow_one a b i).symm))
        simp [hσ, hne]
    · intro g hg
      simp only [liftRow, List.map_nil, law, start]
      rw [if_neg]
      rintro rfl
      exact hg ⟨1, liftPermRow_one a b i⟩
  | cons s ss ih =>
    constructor
    · intro σ
      simp only [liftRow, List.map_cons, law, advance]
      symm
      refine Finset.sum_nbij'
        (fun h => liftPermRow i h)
        (fun h' => if hmem : h' ∈ permsOfFinset (s.image (fun j => finProdFinEquiv (i, j))) then
            Classical.choose ((mem_permsOfFinset_liftRow i s h').mp hmem) else 1)
        ?_ ?_ ?_ ?_ ?_
      · intro h hh
        exact (mem_permsOfFinset_liftRow i s (liftPermRow i h)).mpr ⟨h, hh, rfl⟩
      · intro h' hh'
        rw [dif_pos hh']
        exact (Classical.choose_spec ((mem_permsOfFinset_liftRow i s h').mp hh')).1
      · intro h hh
        have hh' := (mem_permsOfFinset_liftRow i s (liftPermRow i h)).mpr ⟨h, hh, rfl⟩
        rw [dif_pos hh']
        exact liftPermRow_inj i (Classical.choose_spec ((mem_permsOfFinset_liftRow i s (liftPermRow i h)).mp hh')).2.symm
      · intro h' hh'
        rw [dif_pos hh']
        exact (Classical.choose_spec ((mem_permsOfFinset_liftRow i s h').mp hh')).2.symm
      · intro h _
        change law ss (h⁻¹ * σ) = law (liftRow i ss) ((liftPermRow i h)⁻¹ * liftPermRow i σ)
        rw [liftPermRow_inv, ← liftPermRow_mul]
        exact (ih.1 (h⁻¹ * σ)).symm
    · intro g hg
      simp only [liftRow, List.map_cons, law, advance]
      apply Finset.sum_eq_zero
      intro h hh
      obtain ⟨σ, _, rfl⟩ := (mem_permsOfFinset_liftRow i s h).mp hh
      apply ih.2
      rintro ⟨τ, hτ⟩
      apply hg
      refine ⟨σ * τ, ?_⟩
      rw [liftPermRow_mul, hτ]
      group

theorem law_liftCol {a b : ℕ} (j : Fin b) (ss : List (Finset (Fin a))) :
    (∀ τ : Deck a, law (liftCol j ss) (liftPermCol j τ) = law ss τ) ∧
    (∀ g : Deck (a * b), g ∉ Set.range (liftPermCol j) → law (liftCol j ss) g = 0) := by
  induction ss with
  | nil =>
    constructor
    · intro τ
      simp only [liftCol, List.map_nil, law, start]
      by_cases hτ : τ = 1
      · subst hτ; simp [liftPermCol_one a b j]
      · have hne : liftPermCol j τ ≠ 1 := fun heq => hτ (liftPermCol_inj j (heq.trans (liftPermCol_one a b j).symm))
        simp [hτ, hne]
    · intro g hg
      simp only [liftCol, List.map_nil, law, start]
      rw [if_neg]
      rintro rfl
      exact hg ⟨1, liftPermCol_one a b j⟩
  | cons s ss ih =>
    constructor
    · intro τ
      simp only [liftCol, List.map_cons, law, advance]
      symm
      refine Finset.sum_nbij'
        (fun h => liftPermCol j h)
        (fun h' => if hmem : h' ∈ permsOfFinset (s.image (fun i => finProdFinEquiv (i, j))) then
            Classical.choose ((mem_permsOfFinset_liftCol j s h').mp hmem) else 1)
        ?_ ?_ ?_ ?_ ?_
      · intro h hh
        exact (mem_permsOfFinset_liftCol j s (liftPermCol j h)).mpr ⟨h, hh, rfl⟩
      · intro h' hh'
        rw [dif_pos hh']
        exact (Classical.choose_spec ((mem_permsOfFinset_liftCol j s h').mp hh')).1
      · intro h hh
        have hh' := (mem_permsOfFinset_liftCol j s (liftPermCol j h)).mpr ⟨h, hh, rfl⟩
        rw [dif_pos hh']
        exact liftPermCol_inj j (Classical.choose_spec ((mem_permsOfFinset_liftCol j s (liftPermCol j h)).mp hh')).2.symm
      · intro h' hh'
        rw [dif_pos hh']
        exact (Classical.choose_spec ((mem_permsOfFinset_liftCol j s h').mp hh')).2.symm
      · intro h _
        change law ss (h⁻¹ * τ) = law (liftCol j ss) ((liftPermCol j h)⁻¹ * liftPermCol j τ)
        rw [liftPermCol_inv, ← liftPermCol_mul]
        exact (ih.1 (h⁻¹ * τ)).symm
    · intro g hg
      simp only [liftCol, List.map_cons, law, advance]
      apply Finset.sum_eq_zero
      intro h hh
      obtain ⟨τ, _, rfl⟩ := (mem_permsOfFinset_liftCol j s h).mp hh
      apply ih.2
      rintro ⟨ρ, hρ⟩
      apply hg
      refine ⟨τ * ρ, ?_⟩
      rw [liftPermCol_mul, hρ]
      group

theorem sum_liftRow {a b : ℕ} (i : Fin a) (f : Deck (a * b) → ℕ)
    (hf : ∀ σ : Deck (a * b), σ ∉ Set.range (liftPermRow i) → f σ = 0) :
    ∑ σ : Deck (a * b), f σ = ∑ τ : Deck b, f (liftPermRow i τ) := by
  classical
  have hsub : Finset.univ.image (liftPermRow (b := b) i) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => liftPermRow_inj i h)]
  · intro σ _ hσ
    apply hf
    rintro ⟨τ, rfl⟩
    exact hσ (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, rfl⟩)

theorem sum_liftCol {a b : ℕ} (j : Fin b) (f : Deck (a * b) → ℕ)
    (hf : ∀ τ : Deck (a * b), τ ∉ Set.range (liftPermCol j) → f τ = 0) :
    ∑ τ : Deck (a * b), f τ = ∑ σ : Deck a, f (liftPermCol j σ) := by
  classical
  have hsub : Finset.univ.image (liftPermCol (a := a) j) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => liftPermCol_inj j h)]
  · intro τ _ hτ
    apply hf
    rintro ⟨σ, rfl⟩
    exact hτ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

theorem balanced_one_liftRow {a b : ℕ} (i : Fin a) (ss : List (Finset (Fin b)))
    (hbal : balanced 1 (law ss)) :
    (∀ σ : Deck (a * b), law (liftRow i ss) σ ≠ 0 → PresRows a b σ) ∧
      RowUnif a b i (law (liftRow i ss)) := by
  constructor
  · intro σ hne
    by_cases hmem : σ ∈ Set.range (liftPermRow i)
    · obtain ⟨τ, rfl⟩ := hmem
      exact liftPermRow_presRows i τ
    · exact absurd ((law_liftRow i ss).2 σ hmem) hne
  · intro j0 j1
    have hmass : mass (law (liftRow i ss)) = mass (law ss) := by
      unfold mass
      rw [sum_liftRow i _ (law_liftRow i ss).2]
      simp_rw [(law_liftRow i ss).1]
    have hfib : (∑ σ : Deck (a * b), if σ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) then law (liftRow i ss) σ else 0) =
        fiber (law ss) (fun _ : Fin 1 => j0) (fun _ : Fin 1 => j1) := by
      rw [sum_liftRow i _ (fun σ hσ => by rw [(law_liftRow i ss).2 σ hσ]; simp)]
      unfold fiber
      apply Finset.sum_congr rfl
      intro τ _
      have hiff : liftPermRow i τ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1) ↔
          ∀ _ : Fin 1, τ j0 = j1 := by
        simp only [liftPermRow, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          liftRowProd, Equiv.coe_fn_mk, ↓reduceIte, forall_const]
        constructor
        · intro h; exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
        · intro h; rw [h]
      rw [(law_liftRow i ss).1 τ]
      by_cases h1 : liftPermRow i τ (finProdFinEquiv (i, j0)) = finProdFinEquiv (i, j1)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    rw [hmass, hfib]
    have h1 := hbal (fun _ => j0) (fun _ => j1) (fun x y _ => Subsingleton.elim x y) (fun x y _ => Subsingleton.elim x y)
    simpa using h1

theorem balanced_one_liftCol {a b : ℕ} (j : Fin b) (ss : List (Finset (Fin a)))
    (hbal : balanced 1 (law ss)) :
    (∀ τ : Deck (a * b), law (liftCol j ss) τ ≠ 0 → PresCols a b τ) ∧
      ColUnif a b j (law (liftCol j ss)) := by
  constructor
  · intro τ hne
    by_cases hmem : τ ∈ Set.range (liftPermCol j)
    · obtain ⟨σ, rfl⟩ := hmem
      exact liftPermCol_presCols j σ
    · exact absurd ((law_liftCol j ss).2 τ hmem) hne
  · intro i0 i1
    have hmass : mass (law (liftCol j ss)) = mass (law ss) := by
      unfold mass
      rw [sum_liftCol j _ (law_liftCol j ss).2]
      simp_rw [(law_liftCol j ss).1]
    have hfib : (∑ τ : Deck (a * b), if τ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) then law (liftCol j ss) τ else 0) =
        fiber (law ss) (fun _ : Fin 1 => i0) (fun _ : Fin 1 => i1) := by
      rw [sum_liftCol j _ (fun τ hτ => by rw [(law_liftCol j ss).2 τ hτ]; simp)]
      unfold fiber
      apply Finset.sum_congr rfl
      intro σ _
      have hiff : liftPermCol j σ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j) ↔
          ∀ _ : Fin 1, σ i0 = i1 := by
        simp only [liftPermCol, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          liftColProd, Equiv.coe_fn_mk, ↓reduceIte, forall_const]
        constructor
        · intro h; exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
        · intro h; rw [h]
      rw [(law_liftCol j ss).1 σ]
      by_cases h1 : liftPermCol j σ (finProdFinEquiv (i0, j)) = finProdFinEquiv (i1, j)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    rw [hmass, hfib]
    have h1 := hbal (fun _ => i0) (fun _ => i1) (fun x y _ => Subsingleton.elim x y) (fun x y _ => Subsingleton.elim x y)
    simpa using h1

def allRows {a b : ℕ} (ss : List (Finset (Fin b))) : List (Finset (Fin (a * b))) :=
  (List.finRange a).flatMap (fun i => liftRow i ss)

def allCols {a b : ℕ} (ss : List (Finset (Fin a))) : List (Finset (Fin (a * b))) :=
  (List.finRange b).flatMap (fun j => liftCol j ss)

theorem allRows_length {a b : ℕ} (ss : List (Finset (Fin b))) :
    (allRows (a := a) ss).length = a * ss.length := by
  unfold allRows
  simp [List.length_flatMap, liftRow]

theorem allCols_length {a b : ℕ} (ss : List (Finset (Fin a))) :
    (allCols (b := b) ss).length = b * ss.length := by
  unfold allCols
  simp [List.length_flatMap, liftCol]

theorem legal_allRows {a b n : ℕ} {ss : List (Finset (Fin b))} (hleg : legal n ss) :
    legal n (allRows (a := a) ss) := by
  intro s hs
  unfold allRows at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨i, _, hi⟩ := hs
  unfold liftRow at hi
  rw [List.mem_map] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  exact le_trans Finset.card_image_le (hleg t ht)

theorem legal_allCols {a b n : ℕ} {ss : List (Finset (Fin a))} (hleg : legal n ss) :
    legal n (allCols (b := b) ss) := by
  intro s hs
  unfold allCols at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨j, _, hj⟩ := hs
  unfold liftCol at hj
  rw [List.mem_map] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  exact le_trans Finset.card_image_le (hleg t ht)

theorem allRows_spec {a b : ℕ} (ss : List (Finset (Fin b))) (hbal : balanced 1 (law ss)) :
    (∀ σ : Deck (a * b), law (allRows (a := a) ss) σ ≠ 0 → PresRows a b σ) ∧
      (∀ i : Fin a, RowUnif a b i (law (allRows (a := a) ss))) := by
  suffices h : ∀ L : List (Fin a),
      (∀ σ : Deck (a * b), law (L.flatMap (fun i => liftRow i ss)) σ ≠ 0 → PresRows a b σ) ∧
      (∀ i ∈ L, RowUnif a b i (law (L.flatMap (fun i => liftRow i ss)))) by
    have hres := h (List.finRange a)
    exact ⟨hres.1, fun i => hres.2 i (List.mem_finRange i)⟩
  intro L
  induction L with
  | nil =>
    constructor
    · intro σ hne
      simp only [List.flatMap_nil, law, start] at hne
      by_cases h1 : σ = 1
      · subst h1; exact presRows_one a b
      · simp [h1] at hne
    · intro i hi; simp at hi
  | cons i L ih =>
    simp only [List.flatMap_cons, law_append]
    have hrow := balanced_one_liftRow i ss hbal
    constructor
    · exact convolve_presRows hrow.1 ih.1
    · intro i' hi'
      rcases List.mem_cons.mp hi' with rfl | hiL
      · exact rowUnif_convolve_left hrow.1 ih.1 hrow.2
      · exact rowUnif_convolve_right hrow.1 ih.1 (ih.2 i' hiL)

theorem allCols_spec {a b : ℕ} (ss : List (Finset (Fin a))) (hbal : balanced 1 (law ss)) :
    (∀ τ : Deck (a * b), law (allCols (b := b) ss) τ ≠ 0 → PresCols a b τ) ∧
      (∀ j : Fin b, ColUnif a b j (law (allCols (b := b) ss))) := by
  suffices h : ∀ L : List (Fin b),
      (∀ τ : Deck (a * b), law (L.flatMap (fun j => liftCol j ss)) τ ≠ 0 → PresCols a b τ) ∧
      (∀ j ∈ L, ColUnif a b j (law (L.flatMap (fun j => liftCol j ss)))) by
    have hres := h (List.finRange b)
    exact ⟨hres.1, fun j => hres.2 j (List.mem_finRange j)⟩
  intro L
  induction L with
  | nil =>
    constructor
    · intro τ hne
      simp only [List.flatMap_nil, law, start] at hne
      by_cases h1 : τ = 1
      · subst h1; exact presCols_one a b
      · simp [h1] at hne
    · intro j hj; simp at hj
  | cons j L ih =>
    simp only [List.flatMap_cons, law_append]
    have hcol := balanced_one_liftCol j ss hbal
    constructor
    · exact convolve_presCols hcol.1 ih.1
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hjL
      · exact colUnif_convolve_left hcol.1 ih.1 hcol.2
      · exact colUnif_convolve_right hcol.1 ih.1 (ih.2 j' hjL)

theorem balanced_one_convolve_cols_rows {a b : ℕ} {qC qR : Histogram (a * b)}
    (hC_pres : ∀ τ : Deck (a * b), qC τ ≠ 0 → PresCols a b τ)
    (hC_unif : ∀ j : Fin b, ColUnif a b j qC)
    (hR_pres : ∀ σ : Deck (a * b), qR σ ≠ 0 → PresRows a b σ)
    (hR_unif : ∀ i : Fin a, RowUnif a b i qR) :
    balanced 1 (convolve qC qR) := by
  intro x y _ _
  simp only [Nat.descFactorial_one]
  obtain ⟨⟨i0, j0⟩, hx0⟩ := finProdFinEquiv.surjective (x 0)
  obtain ⟨⟨i1, j1⟩, hy1⟩ := finProdFinEquiv.surjective (y 0)
  have hfib_eq : fiber (convolve qC qR) x y =
      ∑ τ : Deck (a * b), qC τ *
        (∑ σ : Deck (a * b), if τ (σ (finProdFinEquiv (i0, j0))) = finProdFinEquiv (i1, j1) then qR σ else 0) := by
    unfold fiber convolve
    have hxt : ∀ t : Fin 1, x t = finProdFinEquiv (i0, j0) := fun t => Subsingleton.elim t 0 ▸ hx0.symm
    have hyt : ∀ t : Fin 1, y t = finProdFinEquiv (i1, j1) := fun t => Subsingleton.elim t 0 ▸ hy1.symm
    have hx_eq : ∀ g : Deck (a * b), (∀ t : Fin 1, g (x t) = y t) ↔
        g (finProdFinEquiv (i0, j0)) = finProdFinEquiv (i1, j1) := by
      intro g
      simp only [hxt, hyt, forall_const]
    have hstep : ∀ g : Deck (a * b),
        (if ∀ t : Fin 1, g (x t) = y t then ∑ τ : Deck (a * b), qC τ * qR (τ⁻¹ * g) else 0) =
        ∑ τ : Deck (a * b), if g (finProdFinEquiv (i0, j0)) = finProdFinEquiv (i1, j1) then qC τ * qR (τ⁻¹ * g) else 0 := by
      intro g
      simp only [hx_eq g]
      split_ifs <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ ?_
    intro g
    have hτ : τ (((Equiv.mulLeft τ⁻¹) g) (finProdFinEquiv (i0, j0))) = g (finProdFinEquiv (i0, j0)) := by
      simp [Equiv.apply_symm_apply]
    simp only [hτ]
    split_ifs
    · rfl
    · simp
  have hinner : ∀ τ : Deck (a * b),
      b * (qC τ * ∑ σ : Deck (a * b), if τ (σ (finProdFinEquiv (i0, j0))) = finProdFinEquiv (i1, j1) then qR σ else 0) =
      (if τ (finProdFinEquiv (i0, j1)) = finProdFinEquiv (i1, j1) then qC τ else 0) * mass qR := by
    intro τ
    by_cases hqC : qC τ = 0
    · simp [hqC]
    · have hCτ := hC_pres τ hqC
      have hterm : ∀ σ : Deck (a * b),
          (if τ (σ (finProdFinEquiv (i0, j0))) = finProdFinEquiv (i1, j1) then qR σ else 0) =
          if τ (finProdFinEquiv (i0, j1)) = finProdFinEquiv (i1, j1) then
            (if σ (finProdFinEquiv (i0, j0)) = finProdFinEquiv (i0, j1) then qR σ else 0)
          else 0 := by
        intro σ
        by_cases hqR : qR σ = 0
        · split_ifs <;> simp [hqR]
        · have hRσ := hR_pres σ hqR i0 j0
          let p := finProdFinEquiv.symm (σ (finProdFinEquiv (i0, j0)))
          have hp_eq : σ (finProdFinEquiv (i0, j0)) = finProdFinEquiv (i0, p.2) := by
            conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (σ (finProdFinEquiv (i0, j0)))]
            change finProdFinEquiv p = finProdFinEquiv (i0, p.2)
            rw [← hRσ]
          rw [hp_eq]
          have hC_p := hCτ i0 p.2
          have hC_eq : (finProdFinEquiv.symm (τ (finProdFinEquiv (i0, p.2)))).2 = p.2 := hC_p
          by_cases hmatch : τ (finProdFinEquiv (i0, p.2)) = finProdFinEquiv (i1, j1)
          · have hp2 : p.2 = j1 := by
              rw [hmatch, Equiv.symm_apply_apply] at hC_eq
              exact hC_eq.symm
            subst hp2
            simp [hmatch]
          · by_cases hp2 : p.2 = j1
            · subst hp2; simp [hmatch]
            · have hne2 : finProdFinEquiv (i0, p.2) ≠ finProdFinEquiv (i0, j1) := by
                intro heq; exact hp2 (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
              split_ifs with hτ1 <;> simp [hmatch, hne2]
      simp_rw [hterm]
      by_cases hτ1 : τ (finProdFinEquiv (i0, j1)) = finProdFinEquiv (i1, j1)
      · simp only [if_pos hτ1]; rw [mul_left_comm, hR_unif i0 j0 j1]
      · simp [hτ1]
  rw [hfib_eq, mass_convolve]
  calc (a * b) * ∑ τ : Deck (a * b), qC τ * ∑ σ : Deck (a * b),
        (if τ (σ (finProdFinEquiv (i0, j0))) = finProdFinEquiv (i1, j1) then qR σ else 0)
      = a * ∑ τ : Deck (a * b), b * (qC τ * ∑ σ : Deck (a * b),
          (if τ (σ (finProdFinEquiv (i0, j0))) = finProdFinEquiv (i1, j1) then qR σ else 0)) := by
          rw [mul_assoc, Finset.mul_sum]
    _ = a * ∑ τ : Deck (a * b), (if τ (finProdFinEquiv (i0, j1)) = finProdFinEquiv (i1, j1) then qC τ else 0) * mass qR := by
          congr 1; apply Finset.sum_congr rfl; intro τ _; exact hinner τ
    _ = (a * ∑ τ : Deck (a * b), if τ (finProdFinEquiv (i0, j1)) = finProdFinEquiv (i1, j1) then qC τ else 0) * mass qR := by
          rw [← Finset.sum_mul, mul_assoc]
    _ = mass qC * mass qR := by rw [hC_unif j1 i0 i1]

theorem balanced_one_univ (a : ℕ) : balanced 1 (law [(Finset.univ : Finset (Fin a))]) := by
  intro x y _ _
  have huniv : permsOfFinset (Finset.univ : Finset (Fin a)) = Finset.univ := by
    ext h; simp [mem_perms_of_finset_iff]
  have hlaw_eq : law [(Finset.univ : Finset (Fin a))] = fun _ => 1 := by
    ext g
    simp only [law, advance, start, huniv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
    have h1 : (if g⁻¹ * g = 1 then (1 : ℕ) else 0) = 1 := by simp
    have h2 : ∑ h ∈ Finset.univ.erase g, (if h⁻¹ * g = 1 then (1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro h hh
      rw [if_neg]; intro heq
      exact (Finset.mem_erase.mp hh).1 (inv_mul_eq_one.mp heq)
    rw [h1, h2, add_zero]
  rw [hlaw_eq]
  have hmass : mass (fun _ : Deck a => 1) = a.factorial := by
    unfold mass
    simp [Fintype.card_perm]
  have hfib : fiber (fun _ : Deck a => 1) x y =
      (Finset.univ.filter (fun g : Deck a => g (x 0) = y 0)).card := by
    unfold fiber
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro g _
    have hiff : (∀ t : Fin 1, g (x t) = y t) ↔ g (x 0) = y 0 :=
      ⟨fun h => h 0, fun h t => Subsingleton.elim t 0 ▸ h⟩
    by_cases h1 : ∀ t : Fin 1, g (x t) = y t
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  simp only [Nat.descFactorial_one, hmass, hfib]
  by_cases ha : a = 0
  · subst ha; exact Fin.elim0 (x 0)
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let g0 : Deck a := Equiv.swap (x 0) (y 0)
    have hcard : (Finset.univ.filter (fun g : Deck a => g (x 0) = y 0)).card = (a - 1).factorial := by
      have hsub : (Finset.univ.filter (fun g : Deck a => g (x 0) = y 0)).card =
          (permsOfFinset (Finset.univ.erase (x 0))).card := by
        refine Finset.card_nbij'
          (fun g => g0⁻¹ * g)
          (fun h => g0 * h)
          ?_ ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rw [Finset.mem_coe, permsOfFinset_erase_mem_iff]
          simp [g0, hg]
        · intro h hh
          rw [Finset.mem_coe, permsOfFinset_erase_mem_iff] at hh
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.coe_mul, Function.comp_apply, hh, g0, Equiv.swap_apply_left]
        · intro g _; group
        · intro h _; group
      rw [hsub, card_perms_of_finset, Finset.card_erase_of_mem (Finset.mem_univ (x 0)), Finset.card_fin]
    rw [hcard, Nat.mul_factorial_pred ha_pos.ne']

theorem conj8 :
    ∀ a b n, 0 < a → 0 < b → a ≤ n → b ≤ n → test (a * b) n 1 (a + b) = true := by
  intro a b n ha hb han hbn
  rw [test_true_iff_exists_le]
  let ssA : List (Finset (Fin a)) := [Finset.univ]
  let ssB : List (Finset (Fin b)) := [Finset.univ]
  have hlegA : legal n ssA := by
    intro s hs; simp only [ssA, List.mem_singleton] at hs; subst hs; simpa using han
  have hlegB : legal n ssB := by
    intro s hs; simp only [ssB, List.mem_singleton] at hs; subst hs; simpa using hbn
  let ss := allCols (b := b) ssA ++ allRows (a := a) ssB
  refine ⟨ss, ?_, ?_, ?_⟩
  · simp [ss, List.length_append, allCols_length, allRows_length, ssA, ssB]
    omega
  · intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact legal_allCols hlegA s hs1
    · exact legal_allRows hlegB s hs2
  · simp only [ss, law_append]
    have hC := allCols_spec (b := b) ssA (balanced_one_univ a)
    have hR := allRows_spec (a := a) ssB (balanced_one_univ b)
    exact balanced_one_convolve_cols_rows hC.1 hC.2 hR.1 hR.2

theorem conj7 :
    ∀ M n, 0 < M → (attainable M n 1 ↔ ∀ p, p.Prime → p ∣ M → p ≤ n) := by
  intro M n hMpos
  constructor
  · intro hatt p hp hpM
    have h1M : 1 ≤ M := hMpos
    have hpdf : p ∣ M.descFactorial 1 := by simpa using hpM
    exact conj4 M n 1 p h1M hatt hp hpdf
  · intro hprimes
    induction M using Nat.strong_induction_on with
    | h M ih =>
      by_cases hM1 : M = 1
      · subst hM1
        refine ⟨[], fun _ hs => by simp at hs, ?_⟩
        intro x y _ _
        have hxy : x = y := funext fun i => Subsingleton.elim (x i) (y i)
        subst hxy
        simp [law, start, mass, fiber]
      · have hMgt1 : 1 < M := lt_of_le_of_ne hMpos (Ne.symm hM1)
        let p := M.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpM : p ∣ M := Nat.minFac_dvd M
        have hpn : p ≤ n := hprimes p hp hpM
        let k := M / p
        have hpk : p * k = M := Nat.mul_div_cancel' hpM
        have hk0 : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpk; omega
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hklt : k < M := Nat.div_lt_self hMpos hp.one_lt
        have hkprimes : ∀ q, q.Prime → q ∣ k → q ≤ n :=
          fun q hq hqk => hprimes q hq (dvd_trans hqk ⟨p, by rw [mul_comm, hpk]⟩)
        obtain ⟨ss_k, hleg_k, hbal_k⟩ := ih k hklt hkpos hkprimes
        rw [← hpk]
        let ssA : List (Finset (Fin p)) := [Finset.univ]
        have hlegA : legal n ssA := by
          intro s hs; simp only [ssA, List.mem_singleton] at hs; subst hs; simpa using hpn
        let ss := allCols (b := k) ssA ++ allRows (a := p) ss_k
        refine ⟨ss, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with hs1 | hs2
          · exact legal_allCols hlegA s hs1
          · exact legal_allRows hleg_k s hs2
        · simp only [ss, law_append]
          have hC := allCols_spec (b := k) ssA (balanced_one_univ p)
          have hR := allRows_spec (a := p) ss_k hbal_k
          exact balanced_one_convolve_cols_rows hC.1 hC.2 hR.1 hR.2

end conj7_8_sec

section conj9_sec

theorem balanced4_implies {q : Histogram 4} (hbal : balanced 4 q) :
    (24 ∣ mass q) ∧ ∀ u c : Fin 4, 4 * (∑ g : Deck 4, if g u = c then q g else 0) = mass q := by
  have h24 : ∀ a b : Fin 4 → Fin 4, (∀ i j, a i = a j → i = j) → (∀ i j, b i = b j → i = j) →
      24 * fiber q a b = mass q := by
    intro a b ha hb
    have := hbal a b ha hb
    simpa using this
  constructor
  · exact ⟨fiber q id id, (h24 id id (fun _ _ h => h) (fun _ _ h => h)).symm⟩
  · intro u c
    let F : Finset (Deck 4) := Finset.univ.filter (fun g : Deck 4 => g u = c)
    have hF_card : F.card = 6 := by
      have hcard : F.card = (permsOfFinset (Finset.univ.erase u)).card := by
        let g0 : Deck 4 := Equiv.swap u c
        refine Finset.card_nbij' (fun g => g0⁻¹ * g) (fun h => g0 * h) ?_ ?_ ?_ ?_
        · intro g hg
          simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rw [Finset.mem_coe, permsOfFinset_erase_mem_iff]
          simp [g0, hg]
        · intro h hh
          rw [Finset.mem_coe, permsOfFinset_erase_mem_iff] at hh
          simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.coe_mul, Function.comp_apply, hh, g0, Equiv.swap_apply_left]
        · intro g _; group
        · intro h _; group
      rw [hcard, card_perms_of_finset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      norm_num
    have hsumF : 24 * (∑ g : Deck 4, if g u = c then q g else 0) = 6 * mass q := by
      have hfib_id : ∀ g : Deck 4, fiber q id g = q g := by
        intro g
        unfold fiber
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
        have h1 : (if ∀ i, g (id i) = g i then q g else 0) = q g := by simp
        have h2 : ∑ f ∈ Finset.univ.erase g, (if ∀ i, f (id i) = g i then q f else 0) = 0 := by
          apply Finset.sum_eq_zero; intro f hf
          rw [if_neg]; intro hfg; exact (Finset.mem_erase.mp hf).1 (Equiv.ext hfg)
        rw [h1, h2, add_zero]
      have h24q : ∀ g : Deck 4, 24 * q g = mass q := fun g =>
        (congrArg (24 * ·) (hfib_id g)).symm.trans (h24 id g (fun _ _ h => h) (fun _ _ h => g.injective h))
      rw [← Finset.sum_filter]
      change 24 * ∑ g ∈ F, q g = 6 * mass q
      rw [Finset.mul_sum]
      simp_rw [h24q, Finset.sum_const, hF_card, smul_eq_mul]
    omega

theorem perms_fin4_fiber_ne {s : Finset (Fin 4)} (hs : s.card ≤ 3) (u c : Fin 4) :
    4 * ((permsOfFinset s).filter (fun h => h u = c)).card ≠ s.card.factorial := by
  by_cases hu : u ∈ s
  · by_cases hc : c ∈ s
    · have hcard : ((permsOfFinset s).filter (fun h => h u = c)).card = (s.card - 1).factorial := by
        let g0 : Deck 4 := Equiv.swap u c
        have hg0 : g0 ∈ permsOfFinset s := by
          rw [mem_perms_of_finset_iff]
          intro x hne
          by_contra hxs
          have hxu : x ≠ u := fun h => hxs (h ▸ hu)
          have hxc : x ≠ c := fun h => hxs (h ▸ hc)
          exact hne (Equiv.swap_apply_of_ne_of_ne hxu hxc)
        have hsub : ((permsOfFinset s).filter (fun h => h u = c)).card =
            (permsOfFinset (s.erase u)).card := by
          refine Finset.card_nbij' (fun h => g0⁻¹ * h) (fun k => g0 * k) ?_ ?_ ?_ ?_
          · intro h hh
            simp only [Finset.mem_coe, Finset.mem_filter] at hh
            rw [Finset.mem_coe, mem_perms_of_finset_iff]
            intro x hne
            by_contra hx
            by_cases hxu : x = u
            · subst hxu
              apply hne
              simp [g0, hh.2]
            · have hxs : x ∉ s := fun hmem => hx (Finset.mem_erase.mpr ⟨hxu, hmem⟩)
              have hhx : h x = x := by by_contra hnh; exact hxs ((mem_perms_of_finset_iff).mp hh.1 hnh)
              have hg0x : g0 x = x := by by_contra hng; exact hxs ((mem_perms_of_finset_iff).mp hg0 hng)
              have hinv : g0⁻¹ x = x := by
                change (Equiv.swap u c).symm x = x
                rw [Equiv.symm_swap]
                exact hg0x
              apply hne
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, hhx, hinv]
          · intro k hk
            rw [Finset.mem_coe, mem_perms_of_finset_iff] at hk
            simp only [Finset.mem_coe, Finset.mem_filter]
            constructor
            · rw [mem_perms_of_finset_iff]
              intro x hne
              by_contra hxs
              have hxe : x ∉ s.erase u := fun hmem => hxs (Finset.erase_subset u s hmem)
              have hkx : k x = x := by by_contra hnk; exact hxe (hk hnk)
              have hg0x : g0 x = x := by by_contra hng; exact hxs ((mem_perms_of_finset_iff).mp hg0 hng)
              apply hne
              simp [Equiv.Perm.coe_mul, hkx, hg0x]
            · have hku : k u = u := by by_contra hnk; exact (Finset.notMem_erase u s) (hk hnk)
              simp [g0, hku]
          · intro h _; group
          · intro k _; group
        rw [hsub, card_perms_of_finset, Finset.card_erase_of_mem hu]
      rw [hcard]
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨u, hu⟩
      have hfac : s.card * (s.card - 1).factorial = s.card.factorial := Nat.mul_factorial_pred hpos.ne'
      have hfp : 0 < (s.card - 1).factorial := Nat.factorial_pos _
      intro heq
      have h4 : 4 * (s.card - 1).factorial = s.card * (s.card - 1).factorial := heq.trans hfac.symm
      have : s.card = 4 := (Nat.eq_of_mul_eq_mul_right hfp h4).symm
      omega
    · have h0 : (permsOfFinset s).filter (fun h => h u = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh huc
        have hhc : h c = c := by by_contra hnc; exact hc ((mem_perms_of_finset_iff).mp hh hnc)
        have : u = c := h.injective (huc.trans hhc.symm)
        exact hc (this ▸ hu)
      rw [h0, Finset.card_empty, mul_zero]
      exact (Nat.factorial_pos _).ne
  · by_cases huc : u = c
    · subst huc
      have hall : (permsOfFinset s).filter (fun h => h u = u) = permsOfFinset s := by
        rw [Finset.filter_eq_self]
        intro h hh
        by_contra hnu; exact hu ((mem_perms_of_finset_iff).mp hh hnu)
      rw [hall, card_perms_of_finset]
      have hfp : 0 < s.card.factorial := Nat.factorial_pos _
      omega
    · have h0 : (permsOfFinset s).filter (fun h => h u = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh heq
        have hhu : h u = u := by by_contra hnu; exact hu ((mem_perms_of_finset_iff).mp hh hnu)
        exact huc (hhu.symm.trans heq)
      rw [h0, Finset.card_empty, mul_zero]
      exact (Nat.factorial_pos _).ne

theorem permsOfFinset_pair {M : ℕ} {u v : Fin M} (huv : u ≠ v) :
    permsOfFinset ({u, v} : Finset (Fin M)) = {1, Equiv.swap u v} := by
  ext h
  rw [mem_perms_of_finset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hh
    have hfix : ∀ x, x ≠ u → x ≠ v → h x = x := by
      intro x hxu hxv
      by_contra hnx
      have := @hh x hnx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    by_cases hhu : h u = u
    · left
      apply Equiv.ext; intro x
      by_cases hxu : x = u
      · subst x; exact hhu
      · by_cases hxv : x = v
        · subst x
          by_contra hnv
          have hmem : v ∈ ({u, v} : Finset (Fin M)) := @hh v hnv
          have hhv_eq : h v = u ∨ h v = v := by
            by_cases h1 : h v = u
            · left; exact h1
            · right; by_contra h2
              have : h v ∈ ({u, v} : Finset (Fin M)) := by
                apply @hh (h v)
                intro hhh; exact h2 (h.injective hhh)
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with hvu | hvv
              · exact h1 hvu
              · exact h2 hvv
          rcases hhv_eq with hv | hv
          · exact hxu (h.injective (hhu.trans hv.symm)).symm
          · exact hnv hv
        · exact hfix x hxu hxv
    · right
      have hmem_u : u ∈ ({u, v} : Finset (Fin M)) := Finset.mem_insert_self u {v}
      have hhu_img : h u ∈ ({u, v} : Finset (Fin M)) := by
        by_contra hnot
        have hfix_hu : h (h u) = h u := by
          by_contra hne; exact hnot (@hh (h u) hne)
        exact hhu (h.injective hfix_hu)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hhu_img
      have hvu : h u = v := by rcases hhu_img with h1 | h2; exact absurd h1 hhu; exact h2
      have hhv : h v ≠ v := fun heq => huv (h.injective (hvu.trans heq.symm))
      have hhv_img : h v ∈ ({u, v} : Finset (Fin M)) := by
        by_contra hnot
        have hfix_hv : h (h v) = h v := by
          by_contra hne; exact hnot (@hh (h v) hne)
        exact hhv (h.injective hfix_hv)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hhv_img
      have huv' : h v = u := by rcases hhv_img with h1 | h2; exact h1; exact absurd h2 hhv
      apply Equiv.ext; intro x
      by_cases hxu : x = u
      · subst x; simp [hvu]
      · by_cases hxv : x = v
        · subst x; simp [huv']
        · rw [hfix x hxu hxv, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · rintro (rfl | rfl) x hne
    · exact absurd rfl hne
    · by_contra hnx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
      exact hne (Equiv.swap_apply_of_ne_of_ne hnx.1 hnx.2)

theorem advance_pair {M : ℕ} {u v : Fin M} (huv : u ≠ v) (q : Histogram M) (g : Deck M) :
    advance {u, v} q g = q g + q (Equiv.swap u v * g) := by
  unfold advance
  rw [permsOfFinset_pair huv]
  have hne : (1 : Deck M) ≠ Equiv.swap u v := by
    intro h
    have := congrArg (fun σ : Deck M => σ u) h
    simp at this
    exact huv this
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  simp

theorem sum_col_advance_pair {M : ℕ} {u v : Fin M} (huv : u ≠ v)
    (q : Histogram M) (x y : Fin M) :
    (∑ f : Deck M, if f x = y then advance {u, v} q f else 0) =
    (∑ f : Deck M, if f x = y then q f else 0) +
    (∑ f : Deck M, if f x = Equiv.swap u v y then q f else 0) := by
  simp_rw [advance_pair huv]
  have hsplit : ∀ f : Deck M,
      (if f x = y then q f + q (Equiv.swap u v * f) else 0) =
      (if f x = y then q f else 0) + (if f x = y then q (Equiv.swap u v * f) else 0) := by
    intro f; split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap u v)) _ _ ?_
  intro f
  have hiff : f x = y ↔ ((Equiv.mulLeft (Equiv.swap u v)) f) x = Equiv.swap u v y := by
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
    exact (Equiv.swap u v).injective.eq_iff.symm
  simp only [hiff, Equiv.coe_mulLeft]
  rfl

theorem sum_col_start {M : ℕ} (x y : Fin M) :
    (∑ f : Deck M, if f x = y then start M f else 0) = if x = y then 1 else 0 := by
  unfold start
  have hsplit : ∀ f : Deck M,
      (if f x = y then (if f = 1 then 1 else 0) else 0) =
      if f = 1 then (if x = y then 1 else 0) else 0 := by
    intro f
    by_cases hf : f = 1
    · subst hf; simp
    · simp [hf]
  simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem conj9 : costAtMost 4 3 4 4 = some 4 := by
  let q3 : Histogram 4 := law [{1, 3}, {2, 3}, {0, 1}]
  have hq3_col : ∀ x : Fin 4, (∑ f : Deck 4, if f x = 3 then q3 f else 0) = 2 := by
    intro x
    dsimp only [q3, law]
    rw [sum_col_advance_pair (by decide : (1 : Fin 4) ≠ 3)]
    rw [sum_col_advance_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [sum_col_advance_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [sum_col_advance_pair (by decide : (0 : Fin 4) ≠ 1)]
    rw [sum_col_advance_pair (by decide : (0 : Fin 4) ≠ 1)]
    rw [sum_col_advance_pair (by decide : (0 : Fin 4) ≠ 1)]
    rw [sum_col_advance_pair (by decide : (0 : Fin 4) ≠ 1)]
    simp only [sum_col_start, Equiv.swap_apply_def]
    fin_cases x <;> decide
  have hbal4 : balanced 4 (law [Finset.univ.erase 3, {1, 3}, {2, 3}, {0, 1}]) :=
    conj6 4 3 q3 2 hq3_col
  have htest4 : test 4 3 4 4 = true := by
    rw [test_true_iff_exists_le]
    refine ⟨[Finset.univ.erase 3, {1, 3}, {2, 3}, {0, 1}], le_rfl, ?_, hbal4⟩
    unfold legal
    decide
  have hno_lt4 : ∀ t < 4, test 4 3 4 t = false := by
    intro t ht
    rw [Bool.eq_false_iff]
    intro htrue
    rw [test_true_iff_exists_le] at htrue
    obtain ⟨ss, hlen, hleg, hbal⟩ := htrue
    have hss_lt4 : ss.length < 4 := lt_of_le_of_lt hlen ht
    have ⟨hdvd24, hfib4⟩ := balanced4_implies hbal
    clear hbal hlen ht
    rcases ss with _ | ⟨s3, _ | ⟨s2, _ | ⟨s1, _ | ⟨s4, ss'⟩⟩⟩⟩
    · rw [law, mass_start] at hdvd24
      norm_num at hdvd24
    · have hs3 : s3.card ≤ 3 := hleg s3 (by simp)
      rw [law, law, mass_advance, mass_start, mul_one] at hdvd24
      have : s3.card.factorial ≤ 6 := by
        interval_cases h : s3.card <;> norm_num
      have hpos : 0 < s3.card.factorial := Nat.factorial_pos _
      have := Nat.le_of_dvd hpos hdvd24
      omega
    · have hs3 : s3.card ≤ 3 := hleg s3 (by simp)
      have hs2 : s2.card ≤ 3 := hleg s2 (by simp)
      rw [law, law, law, mass_advance, mass_advance, mass_start, mul_one] at hdvd24
      interval_cases h3 : s3.card <;> interval_cases h2 : s2.card <;> norm_num at hdvd24
    · have hs1 : s1.card ≤ 3 := hleg s1 (by simp)
      have hs3 : s3.card ≤ 3 := hleg s3 (by simp)
      have hs2 : s2.card ≤ 3 := hleg s2 (by simp)
      have hu_ex : ∃ u : Fin 4, u ∉ s1 := by
        by_contra hall
        push Not at hall
        have : Finset.univ ⊆ s1 := fun u _ => hall u
        have := Finset.card_le_card this
        simp at this; omega
      have hc_ex : ∃ c : Fin 4, c ∉ s3 := by
        by_contra hall
        push Not at hall
        have : Finset.univ ⊆ s3 := fun c _ => hall c
        have := Finset.card_le_card this
        simp at this; omega
      obtain ⟨u, hu⟩ := hu_ex
      obtain ⟨c, hc⟩ := hc_ex
      have hfib_eq := hfib4 u c
      have hlaw3_mass : mass (law [s3, s2, s1]) = s3.card.factorial * s2.card.factorial * s1.card.factorial := by
        simp [law, mass_advance, mass_start, mul_assoc]
      have hlaw3_fib : (∑ g : Deck 4, if g u = c then law [s3, s2, s1] g else 0) =
          s3.card.factorial * s1.card.factorial * ((permsOfFinset s2).filter (fun h => h u = c)).card := by
        have hexp : ∀ g : Deck 4, law [s3, s2, s1] g =
            ∑ h3 ∈ permsOfFinset s3, ∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1,
              if h3 * h2 * h1 = g then (1 : ℕ) else 0 := by
          intro g
          simp only [law, advance, start]
          apply Finset.sum_congr rfl; intro h3 _
          apply Finset.sum_congr rfl; intro h2 _
          apply Finset.sum_congr rfl; intro h1 _
          have hiff : h1⁻¹ * (h2⁻¹ * (h3⁻¹ * g)) = 1 ↔ h3 * h2 * h1 = g := by
            constructor
            · intro h
              calc h3 * h2 * h1 = (h3 * h2 * h1) * (h1⁻¹ * (h2⁻¹ * (h3⁻¹ * g))) := by rw [h, mul_one]
                _ = g := by group
            · intro h; rw [← h]; group
          simp only [hiff]
        simp_rw [hexp]
        have hpush : ∀ g : Deck 4,
            (if g u = c then ∑ h3 ∈ permsOfFinset s3, ∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1,
              if h3 * h2 * h1 = g then (1 : ℕ) else 0 else 0) =
            ∑ h3 ∈ permsOfFinset s3, ∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1,
              if g u = c ∧ h3 * h2 * h1 = g then (1 : ℕ) else 0 := by
          intro g
          by_cases hgu : g u = c
          · simp [hgu]
          · simp [hgu]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := permsOfFinset s2)]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := permsOfFinset s1)]
        have hinner : ∀ h3 ∈ permsOfFinset s3, ∀ h2 ∈ permsOfFinset s2, ∀ h1 ∈ permsOfFinset s1,
            (∑ g : Deck 4, if g u = c ∧ h3 * h2 * h1 = g then (1 : ℕ) else 0) =
              if h2 u = c then (1 : ℕ) else 0 := by
          intro h3 hh3 h2 _ h1 hh1
          have hh1u : h1 u = u := by by_contra hnu; exact hu ((mem_perms_of_finset_iff).mp hh1 hnu)
          have hh3c : ∀ x : Fin 4, h3 x = c ↔ x = c := by
            intro x
            have h3c : h3 c = c := by by_contra hnc; exact hc ((mem_perms_of_finset_iff).mp hh3 hnc)
            exact ⟨fun h => h3.injective (h.trans h3c.symm), fun h => h ▸ h3c⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (h3 * h2 * h1))]
          have hrest : ∑ g ∈ Finset.univ.erase (h3 * h2 * h1),
              (if g u = c ∧ h3 * h2 * h1 = g then (1 : ℕ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro g hg
            rw [if_neg]; intro ⟨_, heq⟩
            exact (Finset.mem_erase.mp hg).1 heq.symm
          rw [hrest, add_zero]
          have hcond : ((h3 * h2 * h1) u = c ∧ h3 * h2 * h1 = h3 * h2 * h1) ↔ h2 u = c := by
            simp only [and_true, Equiv.Perm.coe_mul, Function.comp_apply, hh1u, hh3c]
          by_cases ha : (h3 * h2 * h1) u = c ∧ h3 * h2 * h1 = h3 * h2 * h1
          · rw [if_pos ha, if_pos (hcond.mp ha)]
          · rw [if_neg ha, if_neg (mt hcond.mpr ha)]
        have hsum_step : ∑ h3 ∈ permsOfFinset s3, ∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1,
            (∑ g : Deck 4, if g u = c ∧ h3 * h2 * h1 = g then (1 : ℕ) else 0) =
            ∑ h3 ∈ permsOfFinset s3, ∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1,
              (if h2 u = c then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro h3 hh3
          apply Finset.sum_congr rfl; intro h2 hh2
          apply Finset.sum_congr rfl; intro h1 hh1
          exact hinner h3 hh3 h2 hh2 h1 hh1
        rw [hsum_step]
        have hs1_sum : ∀ h3 ∈ permsOfFinset s3,
            (∑ h2 ∈ permsOfFinset s2, ∑ h1 ∈ permsOfFinset s1, (if h2 u = c then (1 : ℕ) else 0)) =
            s1.card.factorial * ∑ h2 ∈ permsOfFinset s2, (if h2 u = c then (1 : ℕ) else 0) := by
          intro h3 _
          simp_rw [Finset.sum_const, smul_eq_mul, card_perms_of_finset, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hs1_sum, Finset.sum_const, smul_eq_mul, card_perms_of_finset]
        rw [Finset.card_filter]
        ring
      rw [hlaw3_mass, hlaw3_fib] at hfib_eq
      have hpos : 0 < s3.card.factorial * s1.card.factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hcancel : 4 * ((permsOfFinset s2).filter (fun h => h u = c)).card = s2.card.factorial := by
        have hmul : (s3.card.factorial * s1.card.factorial) * (4 * ((permsOfFinset s2).filter (fun h => h u = c)).card) =
            (s3.card.factorial * s1.card.factorial) * s2.card.factorial := by
          calc (s3.card.factorial * s1.card.factorial) * (4 * ((permsOfFinset s2).filter (fun h => h u = c)).card)
              = 4 * (s3.card.factorial * s1.card.factorial * ((permsOfFinset s2).filter (fun h => h u = c)).card) := by ring
            _ = s3.card.factorial * s2.card.factorial * s1.card.factorial := hfib_eq
            _ = (s3.card.factorial * s1.card.factorial) * s2.card.factorial := by ring
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      exact perms_fin4_fiber_ne hs2 u c hcancel
    · simp only [List.length_cons] at hss_lt4
      omega
  unfold costAtMost
  let ts := (Finset.range (4 + 1)).filter fun t => test 4 3 4 t
  have h4mem : 4 ∈ ts := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htest4⟩
  have hne : ts.Nonempty := ⟨4, h4mem⟩
  rw [dif_pos hne, Option.some.injEq]
  apply le_antisymm
  · exact Finset.min'_le ts 4 h4mem
  · apply Finset.le_min'
    intro t ht
    by_contra hlt
    have hlt4 : t < 4 := by omega
    have htf : test 4 3 4 t = true := (Finset.mem_filter.mp ht).2
    have hf := hno_lt4 t hlt4
    rw [htf] at hf
    exact Bool.noConfusion hf

end conj9_sec

end OMA.P36071

open OMA.P36071 in
theorem OMA.solution : type_of% @OMA.S_mo_36071.main :=
  ⟨conj1, conj2, conj3, conj4, conj5, conj6, conj7, conj8, conj9⟩

