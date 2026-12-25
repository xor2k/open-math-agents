import OMAStatements.S_mo_322395

/-!
Source: https://mathoverflow.net/questions/322395
Credit: @Kay0k1

Induction on the level for left-associated products, then normal forms by short words.
-/

namespace OMA.S_mo_322395

section
variable {X : Type} {N : ℕ} (A : LevelAlgebra X N)

/-- left products along a sequence -/
def P (x : X) (y : ℕ → X) : ℕ → X
  | 0 => x
  | k + 1 => A.op (P x y k) (y k)

lemma P_shift (x : X) (y : ℕ → X) (b : ℕ) :
    P A x y (b + 1) = P A (A.op x (y 0)) (fun i => y (i + 1)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [P, ih]; rfl

lemma P_add (x : X) (y : ℕ → X) (a b : ℕ) :
    P A x y (a + b) = P A (P A x y a) (fun i => y (a + i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [P]; rw [ih]

lemma act_gt (w : X) (m : ℕ) (hw : A.crit w ≤ m) (hm : m < N) : m < A.act w m := by
  induction hw with
  | refl => exact A.act_crit w hm
  | @step m hw ih =>
    have h1 := ih (by omega)
    have h2 := A.act_le w m (by omega)
    by_cases h3 : A.act w m < N
    · have := A.act_strict w m (by omega) h3
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have := A.act_mono w (m + 1) (by omega) m (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega

lemma chain (m : ℕ) : m ≤ N → ∀ (x : X) (y : ℕ → X), ∃ k < 2 ^ m, m ≤ A.crit (P A x y k) := by
  classical
  induction m with
  | zero => intro _ x y; exact ⟨0, by simp, Nat.zero_le _⟩
  | succ m ih =>
    intro hm x y
    obtain ⟨k, hk, hq⟩ := ih (by omega) x y
    rcases hq.lt_or_eq with hq | hq
    · exact ⟨k, by rw [pow_succ]; omega, hq⟩
    set q := P A x y k with hqdef
    let z : ℕ → X := fun i => y (k + 1 + i)
    have hex : ∃ j, m ≤ A.crit (P A (y k) z j) := by
      obtain ⟨j, _, h⟩ := ih (by omega) (y k) z
      exact ⟨j, h⟩
    let j := Nat.find hex
    have hj : m ≤ A.crit (P A (y k) z j) := Nat.find_spec hex
    have hjlt : j < 2 ^ m := by
      obtain ⟨j', h1, h2⟩ := ih (by omega) (y k) z
      exact lt_of_le_of_lt (Nat.find_min' hex h2) h1
    have hmin : ∀ i < j, A.crit (P A (y k) z i) < m := fun i hi => not_le.1 (Nat.find_min hex hi)
    have key : ∀ i ≤ j, A.eqv (m + 1) (P A (A.op q (y k)) z i) (A.op q (P A (y k) z i)) := by
      intro i
      induction i with
      | zero => intro _; exact A.eqv_refl _ hm _
      | succ i ihi =>
        intro hi
        have h0 := ihi (by omega)
        have hc := hmin i (by omega)
        set w := A.op q (P A (y k) z i) with hw
        have hwc : A.crit w < m := by
          rw [hw, A.crit_op, A.act_below q _ (by omega) (by omega)]; exact hc
        have hgt := act_gt A w m hwc.le (by omega)
        have h1 : A.eqv (m + 1) (A.op (P A (A.op q (y k)) z i) (z i)) (A.op w (z i)) :=
          A.eqv_right _ hm _ _ _ h0
        have h2 : A.eqv m (z i) (A.op q (z i)) := by
          have := A.eqv_fix q (z i)
          rw [← hq] at this
          exact A.eqv_symm _ (by omega) _ _ this
        have h3 : A.eqv (m + 1) (A.op w (z i)) (A.op w (A.op q (z i))) :=
          A.eqv_anti _ (A.act_le w m (by omega)) _ hgt _ _ (A.eqv_left m (by omega) w _ _ h2)
        have h4 : A.op q (P A (y k) z (i + 1)) = A.op w (A.op q (z i)) := by
          simp only [P]; rw [A.ld]
        rw [h4]
        exact A.eqv_trans _ hm _ _ _ h1 h3
    refine ⟨k + 1 + j, by rw [pow_succ]; omega, ?_⟩
    have hP : P A x y (k + 1 + j) = P A (A.op q (y k)) z j := by
      rw [P_add]; rfl
    rw [hP]
    refine A.eqv_crit _ hm _ _ (A.eqv_symm _ hm _ _ (key j le_rfl)) ?_
    rw [A.crit_op]
    have h1 := act_gt A q m hq.ge (by omega)
    exact le_trans h1 (A.act_mono q _ (A.crit_le _) m hj)

lemma foldl_eq_P (x : X) (l : List X) (k : ℕ) (hk : k ≤ l.length) :
    (l.take k).foldl A.op x = P A x (fun i => l.getD i x) k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have hk' : k < l.length := by omega
    rw [List.take_add_one, List.foldl_append, ih (by omega)]
    simp [P, hk']

lemma list_chain (x : X) (l : List X) (hl : 2 ^ N ≤ l.length + 1) :
    ∃ k, k < 2 ^ N ∧ A.crit ((l.take k).foldl A.op x) = N := by
  obtain ⟨k, hk, h⟩ := chain A N le_rfl x (fun i => l.getD i x)
  refine ⟨k, hk, ?_⟩
  rw [foldl_eq_P A x l k (by omega)]
  exact le_antisymm (A.crit_le _) h

lemma id_op {x : X} (hx : A.crit x = N) (y : X) : A.op x y = y := by
  have := A.eqv_fix x y
  rw [hx] at this
  exact A.eqv_top _ _ this

/-- identities and words in S -/
def W (S : Finset X) (x : X) : Prop :=
  A.crit x = N ∨ ∃ a ∈ S, ∃ l : List X, (∀ b ∈ l, b ∈ S) ∧ x = l.foldl A.op a

lemma W_op (S : Finset X) (n : ℕ) : ∀ x : X, (∀ y : ℕ → X, ∃ k < n, A.crit (P A x y k) = N) →
    W A S x → ∀ z, W A S z → W A S (A.op x z) := by
  induction n with
  | zero => intro x h; obtain ⟨k, hk, _⟩ := h (fun _ => x); omega
  | succ n ih =>
    intro x h hx z hz
    by_cases hc : A.crit x = N
    · rw [id_op A hc]; exact hz
    have hnext : ∀ v, ∀ y : ℕ → X, ∃ k < n, A.crit (P A (A.op x v) y k) = N := by
      intro v y
      obtain ⟨k, hk, hk'⟩ := h (fun i => Nat.casesOn i v y)
      cases k with
      | zero => exact (hc hk').elim
      | succ k => rw [P_shift] at hk'; exact ⟨k, by omega, hk'⟩
    obtain ⟨a, ha, l, hl, hxl⟩ := hx.resolve_left hc
    have hgen : ∀ c ∈ S, W A S (A.op x c) := by
      intro c hcS
      refine Or.inr ⟨a, ha, l ++ [c], ?_, by rw [List.foldl_append, ← hxl]; rfl⟩
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hl b hb
      · rw [List.mem_singleton.1 hb]; exact hcS
    rcases hz with hz | ⟨b, hb, l', hl', rfl⟩
    · left; rw [A.crit_op, hz, A.act_top]
    · induction l' using List.reverseRecOn with
      | nil => exact hgen b hb
      | append_singleton l' c ihl =>
        have hcS : c ∈ S := hl' c (by simp)
        have h1 := ihl (fun d hd => hl' d (List.mem_append_left _ hd))
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [A.ld]
        exact ih _ (hnext _) h1 _ (hgen c hcS)

lemma W_all (S : Finset X) (hS : ∀ x, Gen A.op (S : Set X) x) (x : X) : W A S x := by
  induction hS x with
  | base h => exact Or.inr ⟨_, h, [], by simp, rfl⟩
  | mul _ _ h1 h2 =>
    refine W_op A S (2 ^ N) _ (fun y => ?_) h1 _ h2
    obtain ⟨k, hk, h⟩ := chain A N le_rfl _ y
    exact ⟨k, hk, le_antisymm (A.crit_le _) h⟩

lemma short (S : Finset X) (n : ℕ) : ∀ (a : X) (l : List X), a ∈ S → (∀ b ∈ l, b ∈ S) →
    l.length ≤ n → A.crit (l.foldl A.op a) ≠ N →
    ∃ a' ∈ S, ∃ l' : List X, (∀ b ∈ l', b ∈ S) ∧ l'.length + 1 < 2 ^ N ∧
      l'.foldl A.op a' = l.foldl A.op a := by
  induction n with
  | zero =>
    intro a l ha hl hn hc
    by_cases hlen : l.length + 1 < 2 ^ N
    · exact ⟨a, ha, l, hl, hlen, rfl⟩
    · obtain ⟨k, _, h⟩ := list_chain A a l (by omega)
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)] at h hc
      simp only [List.take_nil] at h
      exact (hc h).elim
  | succ n ih =>
    intro a l ha hl hn hc
    by_cases hlen : l.length + 1 < 2 ^ N
    · exact ⟨a, ha, l, hl, hlen, rfl⟩
    · obtain ⟨k, _, h⟩ := list_chain A a l (by omega)
      have hk : k < l.length := by
        by_contra hk
        rw [List.take_of_length_le (by omega)] at h
        exact hc h
      have hsplit : l.foldl A.op a = (l.drop (k + 1)).foldl A.op l[k] := by
        conv_lhs => rw [← List.take_append_drop k l, List.foldl_append,
          List.drop_eq_getElem_cons hk, List.foldl_cons, id_op A h]
      rw [hsplit] at hc ⊢
      exact ih _ _ (hl _ (List.getElem_mem hk)) (fun b hb => hl b (List.mem_of_mem_drop hb))
        (by rw [List.length_drop]; omega) hc

lemma card_bound (S : Finset X) (hS : ∀ x, Gen A.op (S : Set X) x) :
    Finite X ∧ Nat.card X ≤ ∑ k ∈ Finset.range (2 ^ N), S.card ^ k := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨inferInstance, by simp⟩
  have he : ∃ e : X, ∀ x, A.crit x = N → x = e := by
    by_cases h : ∃ e, A.crit e = N
    · obtain ⟨e, he⟩ := h
      exact ⟨e, fun x hx => A.eqv_top _ _ (A.eqv_id N le_rfl _ _ hx.ge he.ge)⟩
    · exact ⟨x0, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨e, he⟩ := he
  let ev : List X → X := fun l => match l with
    | [] => e
    | a :: l => l.foldl A.op a
  let g : (Σ k : Fin (2 ^ N), (Fin k → S)) → X := fun p => ev (List.ofFn fun i => (p.2 i : X))
  have hg : Function.Surjective g := by
    intro x
    by_cases hx : A.crit x = N
    · refine ⟨⟨⟨0, by positivity⟩, fun i => i.elim0⟩, ?_⟩
      simp only [g, List.ofFn_zero, ev]
      exact (he x hx).symm
    · obtain ⟨a, ha, l, hl, hxl⟩ := (W_all A S hS x).resolve_left hx
      rw [hxl] at hx
      obtain ⟨a', ha', l', hl', hlen, hx'⟩ := short A S l.length a l ha hl le_rfl hx
      have hmem : ∀ b ∈ a' :: l', b ∈ S := by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha'
        · exact hl' b hb
      refine ⟨⟨⟨(a' :: l').length, by simpa using hlen⟩,
        fun i => ⟨(a' :: l').get i, hmem _ (List.get_mem _ _)⟩⟩, ?_⟩
      have : List.ofFn (fun i : Fin (a' :: l').length => (a' :: l').get i) = a' :: l' :=
        List.ofFn_get _
      change ev (List.ofFn (fun i : Fin (a' :: l').length => (a' :: l').get i)) = x
      rw [this, hxl]
      exact hx'
  refine ⟨Finite.of_surjective g hg, ?_⟩
  refine (Nat.card_le_card_of_surjective g hg).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_range]
  simp

end

/-- depth one algebra with r generators -/
def flat (r : ℕ) : LevelAlgebra (Option (Fin r)) 1 where
  op x y := match x with
    | none => y
    | some _ => none
  crit x := match x with
    | none => 1
    | some _ => 0
  act x i := match x with
    | none => i
    | some _ => 1
  eqv i x y := i = 0 ∨ x = y
  ld x y z := by cases x <;> cases y <;> rfl
  crit_le x := by cases x <;> simp
  act_le x i hi := by cases x <;> simp [hi]
  act_top x := by cases x <;> rfl
  act_mono x j hj i hi := by cases x <;> simp [hi]
  act_strict x i hi h := by cases x <;> simp_all
  act_below x i hi h := by cases x <;> simp_all
  act_crit x h := by cases x <;> simp_all
  crit_op x y := by cases x <;> cases y <;> rfl
  act_op x y i hi := by cases x <;> cases y <;> rfl
  eqv_refl i hi x := Or.inr rfl
  eqv_symm i hi x y h := h.imp id Eq.symm
  eqv_trans i hi x y z h1 h2 := by
    rcases h1 with h | rfl
    · exact Or.inl h
    · exact h2
  eqv_anti j hj i hi x y h := by
    rcases h with h | h
    · left; omega
    · exact Or.inr h
  eqv_top x y h := by simpa using h
  eqv_right i hi x x' y h := by
    rcases h with h | rfl
    · exact Or.inl h
    · exact Or.inr rfl
  eqv_left i hi z x y h := by
    rcases h with h | rfl
    · cases z with
      | none => exact Or.inl h
      | some a => exact Or.inr rfl
    · exact Or.inr rfl
  eqv_fix x y := by cases x <;> simp
  eqv_crit i hi x y h h' := by
    rcases h with h | rfl
    · omega
    · exact h'
  eqv_id i hi x y h1 h2 := by
    cases x with
    | none =>
      cases y with
      | none => exact Or.inr rfl
      | some b => left; simpa using h2
    | some a => left; simpa using h1

/-- the Laver table with 8 elements; the entry i stands for i + 1 -/
def tab : Fin 8 → Fin 8 → Fin 8 :=
  ![![1, 3, 5, 7, 1, 3, 5, 7], ![2, 3, 6, 7, 2, 3, 6, 7], ![3, 7, 3, 7, 3, 7, 3, 7],
    ![4, 5, 6, 7, 4, 5, 6, 7], ![5, 7, 5, 7, 5, 7, 5, 7], ![6, 7, 6, 7, 6, 7, 6, 7],
    ![7, 7, 7, 7, 7, 7, 7, 7], ![0, 1, 2, 3, 4, 5, 6, 7]]

def cr : Fin 8 → ℕ := ![0, 1, 0, 2, 0, 1, 0, 3]

def pt : ℕ → Fin 8
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 7

set_option maxRecDepth 100000 in
def laver : LevelAlgebra (Fin 8) 3 where
  op := tab
  crit := cr
  act x i := cr (tab x (pt i))
  eqv i x y := x.val % 2 ^ i = y.val % 2 ^ i
  ld := by decide +kernel
  crit_le := by decide +kernel
  act_le := by decide +kernel
  act_top := by decide +kernel
  act_mono := by decide +kernel
  act_strict := by decide +kernel
  act_below := by decide +kernel
  act_crit := by decide +kernel
  crit_op := by decide +kernel
  act_op := by decide +kernel
  eqv_refl i hi x := rfl
  eqv_symm i hi x y h := h.symm
  eqv_trans i hi x y z h1 h2 := h1.trans h2
  eqv_anti := by decide +kernel
  eqv_top := by decide +kernel
  eqv_right := by decide +kernel
  eqv_left := by decide +kernel
  eqv_fix := by decide +kernel
  eqv_crit := by decide +kernel
  eqv_id := by decide +kernel

end OMA.S_mo_322395

open OMA.S_mo_322395 in
theorem OMA.solution : type_of% @OMA.S_mo_322395.main := by
  refine ⟨fun X N A => ⟨list_chain A, card_bound A, ?_⟩, ?_, ?_⟩
  · intro _ h
    have h' : ∀ i : Fin (N + 1), ∃ x, A.crit x = i := fun i => h i (by omega)
    choose f hf using h'
    have hinj : Function.Injective f := by
      intro i j hij
      have h1 := hf i
      have h2 := hf j
      rw [hij, h2] at h1
      exact Fin.ext h1.symm
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this
  · intro r hr
    refine ⟨Option (Fin r), flat r, Finset.univ.map Function.Embedding.some, by simp, ?_, ?_⟩
    · have hs : ∀ a : Fin r, Gen (flat r).op
          ((Finset.univ.map Function.Embedding.some : Finset (Option (Fin r))) : Set _) (some a) :=
        fun a => Gen.base (by simp)
      intro x
      cases x with
      | none => exact Gen.mul (hs ⟨0, by omega⟩) (hs ⟨0, by omega⟩)
      | some a => exact hs a
    · simp [Finset.sum_range_succ, add_comm]
  · refine ⟨Fin 8, laver, {0}, by simp, ?_, by simp⟩
    have h0 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 0 := Gen.base (by simp)
    have h1 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 1 := Gen.mul h0 h0
    have h2 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 2 := Gen.mul h1 h0
    have h3 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 3 := Gen.mul h2 h0
    have h4 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 4 := Gen.mul h3 h0
    have h5 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 5 := Gen.mul h4 h0
    have h6 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 6 := Gen.mul h5 h0
    have h7 : Gen laver.op (({0} : Finset (Fin 8)) : Set (Fin 8)) 7 := Gen.mul h6 h0
    intro x
    fin_cases x
    exacts [h0, h1, h2, h3, h4, h5, h6, h7]
