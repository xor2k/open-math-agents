import OMAStatements.S_arxiv_1801_03467
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1801_03467 Finset

variable {R : Type} [CommRing R]

def D (A : ℕ → R) : ℕ → R := fun k => A (k+1)

noncomputable def P {α : Type} [DecidableEq α] (A B : ℕ → R) (s : Finset α) : R :=
  ∑ π : Finpartition s, A π.parts.card * ∏ b ∈ π.parts, B b.card

lemma P_empty {α : Type} [DecidableEq α] (A B : ℕ → R) : P A B (∅ : Finset α) = A 0 := by
  unfold P
  have h : ∀ π : Finpartition (∅ : Finset α), π.parts = ∅ := fun π =>
    (Finpartition.parts_eq_empty_iff (P := π)).2 rfl
  have : Unique (Finpartition (∅ : Finset α)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
  rw [Fintype.sum_unique, h]
  simp

lemma P_insert {α : Type} [DecidableEq α] (A B : ℕ → R) (a : α) (s : Finset α) (ha : a ∉ s) :
    P A B (insert a s) = ∑ t ∈ s.powerset, B (t.card+1) * P (D A) B (s \ t) := by
  classical
  unfold P
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  have hne : ∀ t : Finset α, insert a t ≠ ⊥ := fun t => (insert_nonempty a t).ne_empty
  have hdis : ∀ t : Finset α, Disjoint (s \ t) (insert a t) := by
    intro t
    rw [disjoint_insert_right]
    exact ⟨fun h => ha (mem_sdiff.1 h).1, sdiff_disjoint⟩
  have hsup : ∀ t ∈ s.powerset, (s \ t) ⊔ (insert a t) = insert a s := by
    intro t ht
    rw [mem_powerset] at ht
    rw [sup_eq_union, union_insert, sdiff_union_of_subset ht]
  have hnm : ∀ (t : Finset α) (σ : Finpartition (s \ t)), insert a t ∉ σ.parts := by
    intro t σ h
    exact ha (mem_sdiff.1 (σ.le h (mem_insert_self a t))).1
  refine Finset.sum_bij (fun x hx => x.2.extend (hne x.1) (hdis x.1)
      (hsup x.1 (mem_sigma.1 hx).1)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨t, σ⟩ hx ⟨u, τ⟩ hy h
    have ht := mem_powerset.1 (mem_sigma.1 hx).1
    have hu := mem_powerset.1 (mem_sigma.1 hy).1
    have hp : insert (insert a t) σ.parts = insert (insert a u) τ.parts :=
      congrArg Finpartition.parts h
    have key : insert a t = insert a u := by
      have h1 : insert a t ∈ insert (insert a u) τ.parts := hp ▸ mem_insert_self _ _
      rcases mem_insert.1 h1 with h2 | h2
      · exact h2
      · exact absurd (mem_sdiff.1 (τ.le h2 (mem_insert_self a t))).1 ha
    have htu : t = u := by
      have := congrArg (fun x => x.erase a) key
      simpa [erase_insert (fun h => ha (ht h)), erase_insert (fun h => ha (hu h))] using this
    subst htu
    have : σ.parts = τ.parts := by
      have := congrArg (fun x => x.erase (insert a t)) hp
      simpa [erase_insert (hnm t σ), erase_insert (hnm t τ)] using this
    have : σ = τ := Finpartition.ext this
    subst this
    rfl
  · intro π _
    have has : a ∈ insert a s := mem_insert_self a s
    set c := π.part a with hc
    have hcm : c ∈ π.parts := π.part_mem.2 has
    have hac : a ∈ c := π.mem_part has
    have hcs : c ⊆ insert a s := π.le hcm
    set t := c.erase a with ht
    have hct : insert a t = c := insert_erase hac
    have hts : t ⊆ s := by
      intro x hx
      obtain ⟨hxa, hxc⟩ := mem_erase.1 hx
      exact (mem_insert.1 (hcs hxc)).resolve_left hxa
    have hsd : s \ t = insert a s \ c := by
      ext x
      simp only [ht, mem_sdiff, mem_erase, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h3 => h2 ⟨fun e => ha (e ▸ h1), h3⟩⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ hac) h2
        · exact ⟨h1, fun h3 => h2 h3.2⟩
    have hdj : ∀ d ∈ π.parts.erase c, Disjoint d c := by
      intro d hd
      obtain ⟨h1, h2⟩ := mem_erase.1 hd
      exact π.disjoint h2 hcm h1
    let σ : Finpartition (s \ t) :=
      { parts := π.parts.erase c
        supIndep := π.supIndep.subset (erase_subset _ _)
        sup_parts := by
          rw [hsd]
          ext x
          simp only [mem_sup, id_eq, mem_sdiff]
          constructor
          · rintro ⟨d, hd, hx⟩
            exact ⟨π.le (mem_erase.1 hd).2 hx, disjoint_left.1 (hdj d hd) hx⟩
          · rintro ⟨h1, h2⟩
            refine ⟨π.part x, mem_erase.2 ⟨?_, π.part_mem.2 h1⟩, π.mem_part h1⟩
            intro e
            exact h2 (e ▸ π.mem_part h1)
        bot_notMem := fun h => π.bot_notMem (mem_erase.1 h).2 }
    refine ⟨⟨t, σ⟩, mem_sigma.2 ⟨mem_powerset.2 hts, mem_univ _⟩, ?_⟩
    apply Finpartition.ext
    change insert (insert a t) (π.parts.erase c) = π.parts
    rw [hct, insert_erase hcm]
  · rintro ⟨t, σ⟩ hx
    have ht := mem_powerset.1 (mem_sigma.1 hx).1
    change B (t.card+1) * (D A σ.parts.card * ∏ b ∈ σ.parts, B b.card) =
      A (insert (insert a t) σ.parts).card * ∏ b ∈ insert (insert a t) σ.parts, B b.card
    rw [card_insert_of_notMem (hnm t σ), prod_insert (hnm t σ),
      card_insert_of_notMem (fun h => ha (ht h))]
    unfold D
    ring

lemma P_card (B : ℕ → R) :
    ∀ (n : ℕ) (A : ℕ → R) {α : Type} [DecidableEq α] (s : Finset α), s.card = n →
      P A B s = P A B (univ : Finset (Fin n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A α _ s hs
    cases n with
    | zero =>
      rw [card_eq_zero] at hs
      subst hs
      rw [P_empty, univ_eq_empty, P_empty]
    | succ n =>
      have key : ∀ {γ : Type} [DecidableEq γ] (u : Finset γ), u.card = n+1 →
          P A B u = ∑ k ∈ range (n+1), n.choose k • (B (k+1) * P (D A) B (univ : Finset (Fin (n-k)))) := by
        intro γ _ u hu
        obtain ⟨a, u', ha, rfl, hu'⟩ := card_eq_succ.1 hu
        rw [P_insert A B a u' ha, ← hu', ← sum_powerset_apply_card
          (fun k => B (k+1) * P (D A) B (univ : Finset (Fin (u'.card-k)))) (x := u')]
        refine sum_congr rfl fun v hv => ?_
        rw [mem_powerset] at hv
        have h1 : (u' \ v).card = u'.card - v.card := card_sdiff_of_subset hv
        congr 1
        exact ih (u'.card - v.card) (by omega) (D A) (u' \ v) h1
      rw [key s hs, key (univ : Finset (Fin (n+1))) (by rw [card_univ, Fintype.card_fin])]

lemma dc_eq (A B : ℕ → R) (n : ℕ) :
    dayConv A B n = ∑ k ∈ range (n+1), n.choose k • (A k * B (n-k)) := by
  unfold dayConv
  have := sum_powerset_apply_card (fun k => A k * B (n-k)) (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  rw [← this]
  refine sum_congr rfl fun s _ => ?_
  rw [card_univ_diff, Fintype.card_fin]

lemma cp_zero (A B : ℕ → R) : compProduct A B 0 = A 0 := by
  change P A B (univ : Finset (Fin 0)) = A 0
  rw [univ_eq_empty, P_empty]

lemma cp_succ (A B : ℕ → R) (n : ℕ) :
    compProduct A B (n+1) = dayConv (D B) (compProduct (D A) B) n := by
  change P A B (univ : Finset (Fin (n+1))) = _
  have h0 : (0 : Fin (n+1)) ∉ (univ : Finset (Fin n)).image Fin.succ := by
    simp [Fin.succ_ne_zero]
  have hu : (univ : Finset (Fin (n+1))) = insert 0 ((univ : Finset (Fin n)).image Fin.succ) := by
    ext x
    refine Fin.cases ?_ ?_ x <;> simp
  have hc : ((univ : Finset (Fin n)).image Fin.succ).card = n := by
    rw [card_image_of_injective _ (Fin.succ_injective n), card_univ, Fintype.card_fin]
  rw [hu, P_insert A B _ _ h0, dc_eq]
  have := sum_powerset_apply_card (fun k => B (k+1) * compProduct (D A) B (n-k))
    (x := (univ : Finset (Fin n)).image Fin.succ)
  rw [hc] at this
  unfold D at this ⊢
  rw [← this]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_powerset] at hv
  congr 1
  refine P_card B (n - v.card) _ _ ?_
  rw [card_sdiff_of_subset hv, hc]

lemma dc_zero (A B : ℕ → R) : dayConv A B 0 = A 0 * B 0 := by
  simp [dc_eq]

lemma dc_succ (A B : ℕ → R) (n : ℕ) :
    dayConv A B (n+1) = dayConv (D A) B n + dayConv A (D B) n := by
  simp only [dc_eq, D, nsmul_eq_mul]
  rw [sum_choose_succ_mul (fun i j => A i * B j) n, add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have : n + 1 - i = n - i + 1 := by omega
  rw [this]

lemma dc_D (A B : ℕ → R) : D (dayConv A B) = dayConv (D A) B + dayConv A (D B) := by
  funext n
  exact dc_succ A B n

lemma dc_congr (A A' B B' : ℕ → R) (n : ℕ) (h : ∀ k ≤ n, A k = A' k) (h' : ∀ k ≤ n, B k = B' k) :
    dayConv A B n = dayConv A' B' n := by
  rw [dc_eq, dc_eq]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [h k (by omega), h' (n-k) (by omega)]

lemma dc_add_left (A B C : ℕ → R) (n : ℕ) :
    dayConv (A+B) C n = dayConv A C n + dayConv B C n := by
  simp only [dayConv, Pi.add_apply, add_mul, sum_add_distrib]

lemma dc_add_right (A B C : ℕ → R) (n : ℕ) :
    dayConv A (B+C) n = dayConv A B n + dayConv A C n := by
  simp only [dayConv, Pi.add_apply, mul_add, sum_add_distrib]

lemma dc_comm (n : ℕ) : ∀ A B : ℕ → R, dayConv A B n = dayConv B A n := by
  induction n with
  | zero => intro A B; rw [dc_zero, dc_zero, mul_comm]
  | succ n ih =>
    intro A B
    rw [dc_succ, dc_succ, ih (D A), ih A, add_comm]

lemma dc_assoc (n : ℕ) : ∀ A B C : ℕ → R,
    dayConv (dayConv A B) C n = dayConv A (dayConv B C) n := by
  induction n with
  | zero => intro A B C; simp only [dc_zero, mul_assoc]
  | succ n ih =>
    intro A B C
    rw [dc_succ, dc_succ A, dc_D, dc_D, dc_add_left, dc_add_right, ih, ih, ih]
    ring

lemma cp_add (n : ℕ) (A A' B : ℕ → R) :
    compProduct (A+A') B n = compProduct A B n + compProduct A' B n := by
  simp only [compProduct, Pi.add_apply, add_mul, sum_add_distrib]

lemma cp_D (A B : ℕ → R) : D (compProduct A B) = dayConv (D B) (compProduct (D A) B) := by
  funext n
  exact cp_succ A B n

lemma distrib (C : ℕ → R) : ∀ (n : ℕ) (A B : ℕ → R),
    compProduct (dayConv A B) C n = dayConv (compProduct A C) (compProduct B C) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B
    cases n with
    | zero => rw [cp_zero, dc_zero, dc_zero, cp_zero, cp_zero]
    | succ n =>
      rw [cp_succ, dc_D, dc_succ, cp_D, cp_D, dc_assoc]
      have e : dayConv (compProduct A C) (dayConv (D C) (compProduct (D B) C)) n
          = dayConv (D C) (dayConv (compProduct A C) (compProduct (D B) C)) n := by
        rw [← dc_assoc, dc_congr _ (dayConv (D C) (compProduct A C)) _ (compProduct (D B) C) n
          (fun k _ => dc_comm k _ _) (fun _ _ => rfl), dc_assoc]
      rw [e, ← dc_add_right]
      refine dc_congr _ _ _ _ n (fun _ _ => rfl) fun k hk => ?_
      rw [cp_add, ih k (by omega), ih k (by omega)]
      rfl

lemma assoc (C : ℕ → R) : ∀ (n : ℕ) (A B : ℕ → R),
    compProduct (compProduct A B) C n = compProduct A (compProduct B C) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B
    cases n with
    | zero => simp only [cp_zero]
    | succ n =>
      rw [cp_succ, cp_succ A, cp_D, cp_D, dc_assoc]
      refine dc_congr _ _ _ _ n (fun _ _ => rfl) fun k hk => ?_
      rw [distrib]
      exact dc_congr _ _ _ _ k (fun _ _ => rfl) fun j hj => ih j (by omega) _ _

lemma D_id : D (idDeriv R) = fun k => if k = 0 then 1 else 0 := by
  funext k
  simp [D, idDeriv]

lemma dc_one (F : ℕ → R) (n : ℕ) : dayConv (fun k => if k = 0 then (1:R) else 0) F n = F n := by
  rw [dc_eq, sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma right_unit (n : ℕ) : ∀ A : ℕ → R, compProduct A (idDeriv R) n = A n := by
  induction n with
  | zero => intro A; rw [cp_zero]
  | succ n ih =>
    intro A
    rw [cp_succ, D_id, dc_one, ih]
    rfl

lemma cp_zeroA (B : ℕ → R) (n : ℕ) : compProduct 0 B n = 0 := by
  simp [compProduct]

lemma left_unit (A : ℕ → R) (h : A 0 = 0) (n : ℕ) : compProduct (idDeriv R) A n = A n := by
  cases n with
  | zero => rw [cp_zero, h]; simp [idDeriv]
  | succ n =>
    have h1 : ∀ m, compProduct (D (idDeriv R)) A m = if m = 0 then 1 else 0 := by
      intro m
      cases m with
      | zero => rw [cp_zero, D_id]
      | succ m =>
        have : D (D (idDeriv R)) = 0 := by
          rw [D_id]; funext k; simp [D]
        rw [cp_succ, this]
        have z : compProduct 0 A = (0 : ℕ → R) := funext fun k => cp_zeroA A k
        rw [z]
        simp [dayConv]
    rw [cp_succ, dc_comm, funext h1, dc_one]
    rfl

lemma gd_succ (p : Polynomial R) (n : ℕ) :
    goodwillieDeriv p (n+1) = goodwillieDeriv p.derivative n := by
  simp only [goodwillieDeriv, Function.iterate_succ_apply]

lemma leib (p q : Polynomial R) (n : ℕ) :
    goodwillieDeriv (p * q) n = dayConv (goodwillieDeriv p) (goodwillieDeriv q) n := by
  rw [dc_comm, dc_eq]
  unfold goodwillieDeriv
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finset_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_smul, Polynomial.eval_mul, mul_comm]

lemma chain (q : Polynomial R) (hq : q.eval 0 = 0) : ∀ (n : ℕ) (p : Polynomial R),
    goodwillieDeriv (p.comp q) n = compProduct (goodwillieDeriv p) (goodwillieDeriv q) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    cases n with
    | zero =>
      rw [cp_zero]
      simp [goodwillieDeriv, Polynomial.eval_comp, hq]
    | succ n =>
      rw [gd_succ, Polynomial.derivative_comp, leib, cp_succ]
      refine dc_congr _ _ _ _ n (fun k _ => (gd_succ q k).symm) fun k hk => ?_
      rw [ih k (by omega)]
      have : D (goodwillieDeriv p) = goodwillieDeriv p.derivative := funext fun m => gd_succ p m
      rw [this]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03467.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ p q hq n
    exact OMA_H_S.chain q hq n p
  · intro R _ n
    unfold OMA.S_arxiv_1801_03467.goodwillieDeriv OMA.S_arxiv_1801_03467.idDeriv
    match n with
    | 0 => simp
    | 1 => simp
    | n+2 =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp [Polynomial.iterate_derivative_zero]
  · intro R _ A n
    exact ⟨OMA_H_S.right_unit n A, fun h => OMA_H_S.left_unit A h n⟩
  · intro R _ A B C n
    exact OMA_H_S.assoc C n A B
  · intro R _ p q n
    exact OMA_H_S.leib p q n
  · intro R _ A B C n
    exact OMA_H_S.distrib C n A B
