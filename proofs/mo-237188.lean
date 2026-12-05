import OMAStatements.S_mo_237188

open OMA.S_mo_237188

namespace MO237188

def chain (k : ℕ) : Language Bool :=
  {w | k ≤ w.length ∧ true ∉ w}

def mixed : Language Bool :=
  {w | w = [true] ∨ w ∈ chain 2}

def machine (s : Set (Bool × Fin 3)) : DFA Bool (Bool × Fin 3) where
  start := (false, 0)
  step p a := (p.1 || a, if p.2 = 0 then 1 else 2)
  accept := s

def code (w : List Bool) : Bool × Fin 3 :=
  (decide (true ∈ w), if w.length = 0 then 0 else if w.length = 1 then 1 else 2)

lemma eval_machine (s : Set (Bool × Fin 3)) (w : List Bool) :
    (machine s).eval w = code w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    change ((code w).1 || a, if (code w).2 = 0 then 1 else 2) = code (w ++ [a])
    apply Prod.ext
    · cases a <;> simp [code, List.mem_append]
    · simp only [code, List.length_append, List.length_singleton]
      split_ifs <;> simp_all

lemma chain_regular (k : ℕ) (hk : k = 1 ∨ k = 2) : (chain k).IsRegular := by
  apply Language.isRegular_iff.mpr
  refine ⟨Bool × Fin 3, inferInstance, machine {p | p.1 = false ∧ k ≤ p.2.val}, ?_⟩
  ext w
  rw [DFA.mem_accepts, eval_machine]
  change ((code w).1 = false ∧ k ≤ (code w).2.val) ↔ k ≤ w.length ∧ true ∉ w
  rcases hk with rfl | rfl <;> simp only [code, decide_eq_false_iff_not]
  all_goals split_ifs <;> simp_all <;> try omega
  all_goals
    rename_i hn h1
    have h0 : w.length ≠ 0 := by simpa using hn
    omega

lemma mixed_regular : mixed.IsRegular := by
  apply Language.isRegular_iff.mpr
  refine ⟨Bool × Fin 3, inferInstance,
    machine {p | (p.1 = true ∧ p.2 = 1) ∨ (p.1 = false ∧ p.2 = 2)}, ?_⟩
  ext w
  rw [DFA.mem_accepts, eval_machine]
  change (((code w).1 = true ∧ (code w).2 = 1) ∨
    ((code w).1 = false ∧ (code w).2 = 2)) ↔ w = [true] ∨ (2 ≤ w.length ∧ true ∉ w)
  have ht : w = [true] ↔ w.length = 1 ∧ true ∈ w := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, hm⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      simpa using hm
  rw [ht]
  simp only [code, decide_eq_false_iff_not, decide_eq_true_eq]
  split_ifs <;> simp_all <;> try omega
  all_goals
    rename_i hn h1
    have h0 : w.length ≠ 0 := by simpa using hn
    omega

lemma chain_word (k : ℕ) (w : Words (chain k)) :
    w.val = List.replicate w.val.length false := by
  apply List.eq_replicate_of_mem
  intro b hb
  cases b
  · rfl
  · exact False.elim (w.property.2 hb)

def chainIndex (k : ℕ) (n : ℕ) : Words (chain k) :=
  ⟨List.replicate (n+k) false, by
    change k ≤ (List.replicate (n+k) false).length ∧ true ∉ List.replicate (n+k) false
    simp⟩

lemma chainIndex_length (k n : ℕ) : (chainIndex k n).val.length = n + k := by
  simp [chainIndex]

lemma chainIndex_injective (k : ℕ) : Function.Injective (chainIndex k) := by
  intro m n h
  have hh := congrArg (fun w : Words (chain k) => w.val.length) h
  simp only [chainIndex_length] at hh
  omega

lemma chainIndex_surjective (k : ℕ) : Function.Surjective (chainIndex k) := by
  intro w
  have h : k ≤ w.val.length := w.property.1
  refine ⟨w.val.length - k, Subtype.ext ?_⟩
  change List.replicate (w.val.length - k + k) false = w.val
  rw [Nat.sub_add_cancel h, ← chain_word k w]

lemma chainIndex_sublist {k m n : ℕ} (h : m ≤ n) :
    (chainIndex k m).val.Sublist (chainIndex k n).val :=
  (List.replicate_sublist_replicate false).2 (by omega)

lemma maximal_chain (k : ℕ) : maximalType (chain k) = Ordinal.omega0 := by
  let f := chainIndex k
  have all_types (r : Words (chain k) → Words (chain k) → Prop)
      [hr : IsWellOrder (Words (chain k)) r]
      (he : ∀ a b, a.val.Sublist b.val → a ≠ b → r a b) :
      Ordinal.type r = Ordinal.omega0 := by
    have forward {m n : ℕ} (h : m < n) : r (f m) (f n) :=
      he _ _ (chainIndex_sublist h.le) (fun h' => h.ne (chainIndex_injective k h'))
    let e : ((· < ·) : ℕ → ℕ → Prop) ↪r r :=
      { toEmbedding := ⟨f, chainIndex_injective k⟩
        map_rel_iff' := by
          intro m n
          change r (f m) (f n) ↔ m < n
          refine ⟨fun h => ?_, forward⟩
          rcases lt_trichotomy m n with hl | rfl | hg
          · exact hl
          · exact False.elim (Std.Irrefl.irrefl _ h)
          · exact False.elim (Std.Asymm.asymm _ _ h (forward hg)) }
    rw [← Ordinal.type_nat_lt]
    exact (RelIso.ofSurjective e (chainIndex_surjective k)).ordinalType_congr.symm
  have hm : Ordinal.omega0 ∈ extensionTypes (chain k) := by
    let r : Words (chain k) → Words (chain k) → Prop := fun a b => a.val.length < b.val.length
    have hinj : Function.Injective (fun a : Words (chain k) => a.val.length) := by
      intro a b h
      change a.val.length = b.val.length at h
      apply Subtype.ext
      calc
        a.val = List.replicate a.val.length false := chain_word k a
        _ = List.replicate b.val.length false := by rw [h]
        _ = b.val := (chain_word k b).symm
    let hr : IsWellOrder (Words (chain k)) r :=
      hinj.isWellOrder ((· < ·) : ℕ → ℕ → Prop)
    have he (a b : Words (chain k)) (h : a.val.Sublist b.val) (hne : a ≠ b) : r a b :=
      lt_of_le_of_ne h.length_le (fun h' => hne (hinj h'))
    exact ⟨r, hr, he, all_types r he⟩
  have hs : extensionTypes (chain k) = {Ordinal.omega0} := by
    ext o
    constructor
    · rintro ⟨r, hr, he, rfl⟩
      let := hr
      exact all_types r he
    · intro h
      have hh : o = Ordinal.omega0 := h
      simpa only [hh] using hm
  rw [maximalType, hs, csSup_singleton]

lemma bdd_types (L : Language Bool) : BddAbove (extensionTypes L) := by
  refine ⟨(Order.succ (Cardinal.mk (Words L))).ord, ?_⟩
  rintro o ⟨r, hr, h, rfl⟩
  let := hr
  apply le_of_lt
  rw [Cardinal.lt_ord, Ordinal.card_type]
  exact Order.lt_succ _

def special : Words mixed := ⟨[true], Or.inl rfl⟩

def includeChain (a : Words (chain 2)) : Words mixed := ⟨a.val, Or.inr a.property⟩

noncomputable def rank (a : Words mixed) : Ordinal.{0} :=
  if a.val = [true] then Ordinal.omega0 else (a.val.length : Ordinal)

lemma include_ne (a : Words (chain 2)) : a.val ≠ [true] := by
  intro h
  have hh : 2 ≤ a.val.length := a.property.1
  simp [h] at hh

lemma rank_include (a : Words (chain 2)) : rank (includeChain a) = (a.val.length : Ordinal) :=
  if_neg (include_ne a)

lemma rank_special : rank special = Ordinal.omega0 := if_pos rfl

lemma rank_injective : Function.Injective rank := by
  intro a b h
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a = [true] ∨ a ∈ chain 2 at ha
  change b = [true] ∨ b ∈ chain 2 at hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · change rank special = rank (includeChain ⟨b, hb⟩) at h
    rw [rank_special, rank_include] at h
    exact False.elim ((Ordinal.natCast_lt_omega0 b.length).ne h.symm)
  · change rank (includeChain ⟨a, ha⟩) = rank special at h
    rw [rank_special, rank_include] at h
    exact False.elim ((Ordinal.natCast_lt_omega0 a.length).ne h)
  · change rank (includeChain ⟨a, ha⟩) = rank (includeChain ⟨b, hb⟩) at h
    rw [rank_include, rank_include] at h
    have hh : a.length = b.length := by exact_mod_cast h
    apply Subtype.ext
    change a = b
    calc
      a = List.replicate a.length false := chain_word 2 ⟨a, ha⟩
      _ = List.replicate b.length false := by rw [hh]
      _ = b := (chain_word 2 ⟨b, hb⟩).symm

lemma rank_extends (a b : Words mixed) (h : a.val.Sublist b.val) (hne : a ≠ b) :
    rank a < rank b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a = [true] ∨ a ∈ chain 2 at ha
  change b = [true] ∨ b ∈ chain 2 at hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact False.elim (hne rfl)
  · exact False.elim (hb.2 (h.mem (by simp)))
  · change rank (includeChain ⟨a, ha⟩) < rank special
    rw [rank_include, rank_special]
    exact Ordinal.natCast_lt_omega0 _
  · change rank (includeChain ⟨a, ha⟩) < rank (includeChain ⟨b, hb⟩)
    rw [rank_include, rank_include]
    exact_mod_cast (lt_of_le_of_ne h.length_le
      (fun hh => hne (Subtype.ext (h.eq_of_length hh))))

lemma maximal_mixed_gt : Ordinal.omega0 < maximalType mixed := by
  let r : Words mixed → Words mixed → Prop := fun a b => rank a < rank b
  let hr : IsWellOrder (Words mixed) r :=
    rank_injective.isWellOrder ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop)
  have hm : Ordinal.type r ∈ extensionTypes mixed := ⟨r, hr, rank_extends, rfl⟩
  apply lt_of_lt_of_le _ (le_csSup (bdd_types mixed) hm)
  let f (n : ℕ) := includeChain (chainIndex 2 n)
  have ht (n : ℕ) : r (f n) special := by
    change rank (includeChain (chainIndex 2 n)) < rank special
    rw [rank_include, rank_special]
    exact Ordinal.natCast_lt_omega0 _
  have hs (n : ℕ) : r (f n) (f (n+1)) := by
    change rank (includeChain (chainIndex 2 n)) < rank (includeChain (chainIndex 2 (n+1)))
    rw [rank_include, rank_include, chainIndex_length, chainIndex_length]
    exact_mod_cast (show n + 2 < n + 1 + 2 by omega)
  have hn (n : ℕ) : (n : Ordinal) ≤ (Ordinal.typein r).toRelEmbedding (f n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := lt_of_le_of_lt ih ((Ordinal.typein_lt_typein r).mpr (hs n))
      simpa only [Ordinal.natCast_succ] using (Order.succ_le_iff.mpr hh)
  have hw : Ordinal.omega0 ≤ (Ordinal.typein r).toRelEmbedding special :=
    Ordinal.omega0_le.mpr (fun n => (hn n).trans ((Ordinal.typein_lt_typein r).mpr (ht n)).le)
  exact hw.trans_lt (Ordinal.typein_lt_type r special)

lemma word_unique (k : ℕ) {a b : List Bool} (ha : a ∈ chain k) (hb : b ∈ chain k)
    (h : a.length = b.length) : a = b := by
  calc
    a = List.replicate a.length false := chain_word k ⟨a, ha⟩
    _ = List.replicate b.length false := by rw [h]
    _ = b := (chain_word k ⟨b, hb⟩).symm

lemma profile_one (L : Language Bool) (n : ℕ) (w : List Bool) (hm : w ∈ L)
    (hl : w.length = n) (hu : ∀ v, v ∈ L → v.length = n → v = w) :
    lengthProfile L n = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨⟨w, hm, hl⟩⟩⟩
  intro a b
  exact Subtype.ext ((hu a.val a.property.1 a.property.2).trans
    (hu b.val b.property.1 b.property.2).symm)

lemma profile_zero (L : Language Bool) (n : ℕ) (h : ∀ w, w ∈ L → w.length ≠ n) :
    lengthProfile L n = 0 := by
  let : IsEmpty {w : List Bool // w ∈ L ∧ w.length = n} :=
    ⟨fun w => h w.val w.property.1 w.property.2⟩
  simp [lengthProfile]

lemma profile_chain (k n : ℕ) (h : k ≤ n) : lengthProfile (chain k) n = 1 := by
  let w := chainIndex k (n-k)
  have hw : w.val.length = n := by
    change (chainIndex k (n-k)).val.length = n
    rw [chainIndex_length, Nat.sub_add_cancel h]
  exact profile_one _ _ w.val w.property hw
    (fun v hv hl => word_unique k hv w.property (hl.trans hw.symm))

lemma profile_mixed (n : ℕ) (h : 1 ≤ n) : lengthProfile mixed n = 1 := by
  by_cases hn : n = 1
  · subst n
    refine profile_one _ _ [true] special.property rfl ?_
    intro v hv hl
    rcases hv with he | hc
    · exact he
    · have hvc : 2 ≤ v.length := hc.1
      omega
  · have hn' : 2 ≤ n := by omega
    let w := chainIndex 2 (n-2)
    have hw : w.val.length = n := by
      change (chainIndex 2 (n-2)).val.length = n
      rw [chainIndex_length, Nat.sub_add_cancel hn']
    refine profile_one _ _ w.val (includeChain w).property hw ?_
    intro v hv hl
    rcases hv with rfl | hc
    · exact False.elim (hn hl.symm)
    · exact word_unique 2 hc w.property (hl.trans hw.symm)

lemma profiles_eq : lengthProfile (chain 1) = lengthProfile mixed := by
  funext n
  cases n with
  | zero =>
    rw [profile_zero (chain 1) 0, profile_zero mixed 0]
    · intro w hw hl
      rcases hw with rfl | hc
      · contradiction
      · have hh : 2 ≤ w.length := hc.1
        omega
    · intro w hw hl
      have hh : 1 ≤ w.length := hw.1
      omega
  | succ n =>
    rw [profile_chain 1 (n+1) (by omega), profile_mixed (n+1) (by omega)]

end MO237188

theorem OMA.solution : type_of% @OMA.S_mo_237188.main := by
  open MO237188 in
    constructor
    · intro h
      have he := h Bool (chain 1) mixed (chain_regular 1 (Or.inl rfl)) mixed_regular profiles_eq
      rw [maximal_chain] at he
      exact maximal_mixed_gt.ne he
    · intro h
      have he := h Bool (chain 1) (chain 2) (chain_regular 1 (Or.inl rfl))
        (chain_regular 2 (Or.inr rfl)) ((maximal_chain 1).trans (maximal_chain 2).symm)
      have hh := congrFun he 1
      rw [profile_chain 1 1 (by omega), profile_zero (chain 2) 1] at hh
      · contradiction
      · intro w hw hl
        have hwl : 2 ≤ w.length := hw.1
        omega
