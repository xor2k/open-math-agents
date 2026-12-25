import OMAStatements.S_mo_490687

open OMA.S_mo_490687

namespace OMA.P490687

open ZFSet Ordinal Cardinal

theorem mem_level {l : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ Level l ↔ rank x < l := mem_vonNeumann

section zermelo

variable {l : Ordinal.{0}}

theorem trans_level {x y : ZFSet.{0}} (hx : x ∈ Level l) (hy : y ∈ x) : y ∈ Level l :=
  mem_level.2 ((rank_lt_of_mem hy).trans (mem_level.1 hx))

theorem sub_level {x y : ZFSet.{0}} (hx : x ∈ Level l) (hy : y ⊆ x) : y ∈ Level l :=
  mem_level.2 ((rank_mono hy).trans_lt (mem_level.1 hx))

theorem pair_level (hl : Order.IsSuccLimit l) {x y : ZFSet.{0}} (hx : x ∈ Level l) (hy : y ∈ Level l) :
    ({x, y} : ZFSet.{0}) ∈ Level l := by
  rw [mem_level, rank_pair]
  exact max_lt (hl.succ_lt (mem_level.1 hx)) (hl.succ_lt (mem_level.1 hy))

theorem succ_level (hl : Order.IsSuccLimit l) {x : ZFSet.{0}} (hx : x ∈ Level l) : insert x x ∈ Level l := by
  rw [mem_level, rank_insert]
  exact max_lt (hl.succ_lt (mem_level.1 hx)) (mem_level.1 hx)

theorem ord_level {a : Ordinal.{0}} (h : a < l) : a.toZFSet ∈ Level l := by
  rw [mem_level, rank_toZFSet]
  exact h

theorem zermelo (hl : Order.IsSuccLimit l) (hω : ω < l) : IsZermeloModel (Level l) where
  transitive x hx y hy := trans_level hx hy
  extensionality x hx y hy h := by
    ext z
    exact ⟨fun hz => (h z (trans_level hx hz)).1 hz, fun hz => (h z (trans_level hy hz)).2 hz⟩
  foundation x hx := by
    rintro ⟨y, _, hy⟩
    obtain ⟨z, hz, h⟩ := regularity x (by rintro rfl; exact notMem_empty _ hy)
    refine ⟨z, trans_level hx hz, hz, fun w _ hw hw' => ?_⟩
    have h1 : w ∈ x ∩ z := mem_inter.2 ⟨hw', hw⟩
    rw [h] at h1
    exact notMem_empty _ h1
  pairing x hx y hy := ⟨{x, y}, pair_level hl hx hy, fun z _ => mem_pair⟩
  union x hx := by
    refine ⟨⋃₀ x, mem_level.2 ((rank_sUnion_le x).trans_lt (mem_level.1 hx)), fun z _ => ?_⟩
    rw [mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨y, trans_level hx hy, hy, hz⟩, fun ⟨y, _, hy, hz⟩ => ⟨y, hy, hz⟩⟩
  powerset x hx := by
    refine ⟨ZFSet.powerset x, ?_, fun z hz => ?_⟩
    · rw [mem_level, rank_powerset]
      exact hl.succ_lt (mem_level.1 hx)
    · rw [mem_powerset]
      exact ⟨fun h w _ hw => h hw, fun h w hw => h w (trans_level hz hw) hw⟩
  infinity := by
    refine ⟨(ω : Ordinal.{0}).toZFSet, ord_level hω, ⟨∅, ?_, ?_, fun z _ => notMem_empty z⟩, fun x hx hxa => ?_⟩
    · rw [← toZFSet_zero]
      exact ord_level (omega0_pos.trans hω)
    · rw [← toZFSet_zero]
      exact toZFSet_mem_toZFSet_iff.2 omega0_pos
    · refine ⟨insert x x, succ_level hl hx, ?_, fun z _ => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hxa
        rw [← toZFSet_add_one, toZFSet_mem_toZFSet_iff]
        exact isSuccLimit_omega0.add_one_lt ha
      · rw [mem_insert_iff, or_comm]
  separation φ v _ a ha := by
    refine ⟨ZFSet.sep (fun x => Sat (Level l) φ (Function.update v 0 x)) a, sub_level ha sep_subset, fun x _ => ?_⟩
    rw [mem_sep]
  choice a ha h1 h2 := by
    classical
    let f : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, y ∈ x then h.choose else ∅
    have hf : ∀ x ∈ a, f x ∈ x := by
      intro x hx
      obtain ⟨y, _, hy⟩ := h1 x (trans_level ha hx) hx
      have h : ∃ y, y ∈ x := ⟨y, hy⟩
      have h3 : f x = h.choose := dif_pos h
      rw [h3]
      exact h.choose_spec
    refine ⟨ZFSet.sep (fun z => ∃ x ∈ a, z = f x) (⋃₀ a), ?_, fun x hx hxa => ⟨f x, ⟨?_, hf x hxa, ?_⟩, ?_⟩⟩
    · exact sub_level (mem_level.2 ((rank_sUnion_le a).trans_lt (mem_level.1 ha))) sep_subset
    · exact trans_level hx (hf x hxa)
    · exact mem_sep.2 ⟨mem_sUnion.2 ⟨x, hxa, hf x hxa⟩, x, hxa, rfl⟩
    · rintro z ⟨hz, hzx, hzc⟩
      obtain ⟨_, y, hy, rfl⟩ := mem_sep.1 hzc
      rw [h2 x hx y (trans_level ha hy) hxa hy ⟨f y, hz, hzx, hf y hy⟩]

end zermelo

section definability

variable (M : Set ZFSet.{0})

/-- Predicates on assignments with values in M that are given by a formula. -/
def Def (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ φ : Formula, ∀ v : ℕ → ZFSet.{0}, (∀ i, v i ∈ M) → (Sat M φ v ↔ P v)

variable {M}

theorem upd {v : ℕ → ZFSet.{0}} (hv : ∀ i, v i ∈ M) (i : ℕ) {m : ZFSet.{0}} (hm : m ∈ M) :
    ∀ j, Function.update v i m j ∈ M := by
  intro j
  by_cases h : j = i
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hv j

theorem def_mem (i j : ℕ) : Def M fun v => v i ∈ v j := ⟨.mem i j, fun _ _ => Iff.rfl⟩

theorem def_eq (i j : ℕ) : Def M fun v => v i = v j := ⟨.eq i j, fun _ _ => Iff.rfl⟩

variable {P Q : (ℕ → ZFSet.{0}) → Prop}

theorem def_not (h : Def M P) : Def M fun v => ¬ P v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.neg φ, fun v hv => not_congr (hφ v hv)⟩

theorem def_and (h : Def M P) (h' : Def M Q) : Def M fun v => P v ∧ Q v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.conj φ ψ, fun v hv => and_congr (hφ v hv) (hψ v hv)⟩

theorem def_congr (h : Def M P) (h' : ∀ v : ℕ → ZFSet.{0}, (∀ i, v i ∈ M) → (P v ↔ Q v)) : Def M Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v hv => (hφ v hv).trans (h' v hv)⟩

theorem def_imp (h : Def M P) (h' : Def M Q) : Def M fun v => P v → Q v :=
  def_congr (def_not (def_and h (def_not h'))) fun v _ => by tauto

theorem def_or (h : Def M P) (h' : Def M Q) : Def M fun v => P v ∨ Q v :=
  def_congr (def_not (def_and (def_not h) (def_not h'))) fun v _ => by tauto

theorem def_iff (h : Def M P) (h' : Def M Q) : Def M fun v => P v ↔ Q v :=
  def_congr (def_and (def_imp h h') (def_imp h' h)) fun v _ => by tauto

theorem def_all (i : ℕ) (h : Def M P) : Def M fun v => ∀ m ∈ M, P (Function.update v i m) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.all i φ, fun v hv => forall₂_congr fun m hm => hφ _ (upd hv i hm)⟩

variable (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
include ht

theorem def_pair (a b c : ℕ) (ha : a ≠ 11) (hb : b ≠ 11) (hc : c ≠ 11) : Def M fun v => v c = {v a, v b} := by
  refine def_congr (def_all 11 (def_iff (def_mem 11 c) (def_or (def_eq 11 a) (def_eq 11 b)))) fun v hv => ?_
  simp only [Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
  constructor
  · intro h
    ext z
    rw [mem_pair]
    refine ⟨fun hz => (h z (ht _ (hv c) z hz)).1 hz, fun hz => ?_⟩
    refine (h z ?_).2 hz
    rcases hz with rfl | rfl
    · exact hv a
    · exact hv b
  · intro h z _
    rw [h, mem_pair]

theorem def_succ (a c : ℕ) (ha : a ≠ 11) (hc : c ≠ 11) : Def M fun v => v c = insert (v a) (v a) := by
  refine def_congr (def_all 11 (def_iff (def_mem 11 c) (def_or (def_eq 11 a) (def_mem 11 a)))) fun v hv => ?_
  simp only [Function.update_self, Function.update_of_ne ha, Function.update_of_ne hc]
  constructor
  · intro h
    ext z
    rw [mem_insert_iff]
    refine ⟨fun hz => (h z (ht _ (hv c) z hz)).1 hz, fun hz => ?_⟩
    refine (h z ?_).2 hz
    rcases hz with rfl | hz
    · exact hv a
    · exact ht _ (hv a) z hz
  · intro h z _
    rw [h, mem_insert_iff]

theorem def_empty (c : ℕ) (hc : c ≠ 11) : Def M fun v => v c = ∅ := by
  refine def_congr (def_all 11 (def_not (def_mem 11 c))) fun v hv => ?_
  simp only [Function.update_self, Function.update_of_ne hc]
  constructor
  · intro h
    ext z
    exact ⟨fun hz => absurd hz (h z (ht _ (hv c) z hz)), fun hz => absurd hz (notMem_empty z)⟩
  · intro h z _
    rw [h]
    exact notMem_empty z

omit ht in
/-- The relation that holds between n and b + n: each set of pairs which contains {0, b} and is closed under successors
below n contains {n, y}. -/
def Step (M : Set ZFSet.{0}) (b x y : ZFSet.{0}) : Prop :=
  ∀ g ∈ M, ((∀ e ∈ M, e = ∅ → ∀ c ∈ M, c = {e, b} → c ∈ g) ∧
    ∀ k ∈ M, ∀ z ∈ M, ∀ c ∈ M, ∀ k' ∈ M, ∀ z' ∈ M, ∀ c' ∈ M,
      (k ∈ x ∧ c = {k, z} ∧ c ∈ g ∧ k' = insert k k ∧ z' = insert z z ∧ c' = {k', z'}) → c' ∈ g) →
    ∀ c ∈ M, c = {x, y} → c ∈ g

theorem step_def : ∃ φ : Formula, ∀ b ∈ M, ∀ x ∈ M, ∀ y ∈ M,
    (Sat M φ (Function.update (Function.update (fun _ => b) 0 x) 1 y) ↔ Step M b x y) := by
  obtain ⟨φ, hφ⟩ := def_all 3 (def_imp
    (def_and
      (def_all 4 (def_imp (def_empty ht 4 (by decide))
        (def_all 5 (def_imp (def_pair ht 4 2 5 (by decide) (by decide) (by decide)) (def_mem 5 3)))))
      (def_all 6 (def_all 7 (def_all 5 (def_all 8 (def_all 9 (def_all 10 (def_imp
        (def_and (def_mem 6 0) (def_and (def_pair ht 6 7 5 (by decide) (by decide) (by decide))
          (def_and (def_mem 5 3) (def_and (def_succ ht 6 8 (by decide) (by decide))
            (def_and (def_succ ht 7 9 (by decide) (by decide))
              (def_pair ht 8 9 10 (by decide) (by decide) (by decide)))))))
        (def_mem 10 3)))))))))
    (def_all 5 (def_imp (def_pair ht 0 1 5 (by decide) (by decide) (by decide)) (def_mem 5 3))))
  refine ⟨φ, fun b hb x hx y hy => (hφ _ (upd (upd (fun _ => hb) 0 hx) 1 hy)).trans ?_⟩
  exact Iff.rfl

end definability

section failure

/-- The finite ordinals as sets. -/
noncomputable def N (k : ℕ) : ZFSet.{0} := (k : Ordinal.{0}).toZFSet

/-- The ordinals β + k as sets. -/
noncomputable def B (β : Ordinal.{0}) (k : ℕ) : ZFSet.{0} := (β + k).toZFSet

theorem N_zero : N 0 = ∅ := by
  rw [N, Nat.cast_zero, toZFSet_zero]

theorem B_zero (β : Ordinal.{0}) : B β 0 = β.toZFSet := by
  rw [B, Nat.cast_zero, add_zero]

theorem N_succ (k : ℕ) : N (k + 1) = insert (N k) (N k) := by
  rw [N, N, Nat.cast_succ, toZFSet_add_one]

theorem B_succ (β : Ordinal.{0}) (k : ℕ) : B β (k + 1) = insert (B β k) (B β k) := by
  rw [B, B, Nat.cast_succ, ← add_assoc, toZFSet_add_one]

variable {β : Ordinal.{0}} (hβ : ω ≤ β)
include hβ

theorem N_ne_B (i j : ℕ) : N i ≠ B β j := by
  intro h
  have h1 : (i : Ordinal.{0}) = β + j := toZFSet_injective h
  have h2 : (i : Ordinal.{0}) < β + j := (natCast_lt_omega0 i).trans_le (hβ.trans le_self_add)
  exact h2.ne h1

theorem pair_eq {i j : ℕ} {z : ZFSet.{0}} (h : ({N i, z} : ZFSet.{0}) = {N j, B β j}) : i = j ∧ z = B β j := by
  have h1 : N i ∈ ({N j, B β j} : ZFSet.{0}) := by rw [← h]; exact mem_pair.2 (Or.inl rfl)
  have h2 : B β j ∈ ({N i, z} : ZFSet.{0}) := by rw [h]; exact mem_pair.2 (Or.inr rfl)
  constructor
  · rcases mem_pair.1 h1 with h3 | h3
    · exact Nat.cast_injective (toZFSet_injective h3)
    · exact absurd h3 (N_ne_B hβ i j)
  · rcases mem_pair.1 h2 with h3 | h3
    · exact absurd h3.symm (N_ne_B hβ i j)
    · exact h3.symm

omit hβ in
theorem limit : Order.IsSuccLimit (β + ω) := isSuccLimit_add β isSuccLimit_omega0

omit hβ in
theorem B_level (k : ℕ) : B β k ∈ Level (β + ω) := ord_level (by
  exact (add_lt_add_iff_left β).2 (natCast_lt_omega0 k))

theorem N_level (k : ℕ) : N k ∈ Level (β + ω) := ord_level
  ((natCast_lt_omega0 k).trans_le (hβ.trans le_self_add))

/-- The set of all pairs {k, β + k} with k ≤ n. -/
theorem graph_level (n : ℕ) :
    ZFSet.range (fun k : Fin (n + 1) => ({N k, B β k} : ZFSet.{0})) ∈ Level (β + ω) := by
  have h1 : rank (ZFSet.range (fun k : Fin (n + 1) => ({N k, B β k} : ZFSet.{0}))) ≤ β + ((n + 2 : ℕ) : Ordinal.{0}) := by
    rw [rank_le_iff]
    intro y hy
    obtain ⟨k, rfl⟩ := mem_range.1 hy
    have h2 : ((k : ℕ) : Ordinal.{0}) ≤ β + (k : ℕ) := le_add_self
    have h3 : β + ((k : ℕ) : Ordinal.{0}) + 1 < β + ((n + 2 : ℕ) : Ordinal.{0}) := by
      rw [add_assoc, ← Nat.cast_succ]
      refine (add_lt_add_iff_left β).2 (Nat.cast_lt.2 ?_)
      have := k.2
      omega
    rw [rank_pair, N, B, rank_toZFSet, rank_toZFSet]
    refine max_lt ?_ h3
    exact lt_of_le_of_lt (Order.succ_le_succ h2) h3
  exact mem_level.2 (h1.trans_lt ((add_lt_add_iff_left β).2 (natCast_lt_omega0 _)))

theorem step_iff (n : ℕ) (y : ZFSet.{0}) (hy : y ∈ Level (β + ω)) :
    Step (Level (β + ω)) β.toZFSet (N n) y ↔ y = B β n := by
  have hB0 : β.toZFSet ∈ Level (β + ω) := by
    rw [← B_zero]
    exact B_level 0
  constructor
  · intro h
    have h1 := h _ (graph_level hβ n) ⟨?_, ?_⟩ {N n, y} (pair_level limit (N_level hβ n) hy) rfl
    · obtain ⟨k, hk⟩ := mem_range.1 h1
      obtain ⟨h2, h3⟩ := pair_eq hβ hk.symm
      rw [h3, ← h2]
    · rintro e _ rfl c _ rfl
      exact mem_range.2 ⟨0, by rw [Fin.val_zero, N_zero, B_zero]⟩
    · rintro k _ z _ c _ k' _ z' _ c' _ ⟨hk, rfl, hc, rfl, rfl, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hk
      obtain ⟨i, rfl⟩ := lt_omega0.1 (ha.trans (natCast_lt_omega0 n))
      have hi : i < n := Nat.cast_lt.1 ha
      obtain ⟨j, hj⟩ := mem_range.1 hc
      obtain ⟨h2, rfl⟩ := pair_eq hβ (i := i) hj.symm
      refine mem_range.2 ⟨⟨i + 1, by omega⟩, ?_⟩
      change ({N (i + 1), B β (i + 1)} : ZFSet.{0}) = _
      rw [N_succ, B_succ, h2]
      rfl
  · rintro rfl g _ ⟨h1, h2⟩ c _ rfl
    have h3 : ∀ k ≤ n, ({N k, B β k} : ZFSet.{0}) ∈ g := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [N_zero, B_zero]
        refine h1 ∅ ?_ rfl _ (pair_level limit ?_ hB0) rfl
        · rw [← N_zero]; exact N_level hβ 0
        · rw [← N_zero]; exact N_level hβ 0
      | succ k ih =>
        intro hk
        refine h2 (N k) (N_level hβ k) (B β k) (B_level k) _ (pair_level limit (N_level hβ k) (B_level k))
          (N (k + 1)) (N_level hβ _) (B β (k + 1)) (B_level _) _ (pair_level limit (N_level hβ _) (B_level _))
          ⟨?_, rfl, ih (by omega), N_succ k, B_succ β k, rfl⟩
        exact toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (by omega))
    exact h3 n le_rfl

theorem no_replacement : ¬ Replacement (Level (β + ω)) := by
  intro h
  obtain ⟨φ, hφ⟩ := step_def (M := Level (β + ω)) fun x hx y hy => trans_level hx hy
  have hB0 : β.toZFSet ∈ Level (β + ω) := by
    rw [← B_zero]
    exact B_level 0
  have hω : (ω : Ordinal.{0}).toZFSet ∈ Level (β + ω) :=
    ord_level (hβ.trans_lt (lt_add_of_pos_right β omega0_pos))
  have key : ∀ (n : ℕ), ∀ y ∈ Level (β + ω),
      (Sat (Level (β + ω)) φ (Function.update (Function.update (fun _ => β.toZFSet) 0 (N n)) 1 y) ↔ y = B β n) :=
    fun n y hy => (hφ _ hB0 _ (N_level hβ n) y hy).trans (step_iff hβ n y hy)
  obtain ⟨b, hb, h1⟩ := h φ (fun _ => β.toZFSet) (fun _ => hB0) _ hω (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hx
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    exact ⟨B β n, ⟨B_level n, (key n _ (B_level n)).2 rfl⟩, fun y hy => (key n y hy.1).1 hy.2⟩)
  have h2 : ∀ n : ℕ, β + n < rank b := by
    intro n
    have h3 := h1 (N n) (toZFSet_mem_toZFSet_iff.2 (natCast_lt_omega0 n)) _ (B_level n) ((key n _ (B_level n)).2 rfl)
    have h4 := rank_lt_of_mem h3
    rwa [B, rank_toZFSet] at h4
  obtain ⟨d, hd, h3⟩ := (Ordinal.lt_add_iff omega0_ne_zero).1 (mem_level.1 hb)
  obtain ⟨n, rfl⟩ := lt_omega0.1 hd
  exact absurd (h2 n) (not_lt_of_ge h3)

end failure

end OMA.P490687

open OMA.P490687 in
theorem OMA.solution : type_of% @OMA.S_mo_490687.main := by
  refine ⟨fun α => ?_, fun l hl hω => zermelo hl hω, fun β hβ => no_replacement hβ, fun l m hl _ hω hlm => ?_⟩
  · rw [ZFSet.card_vonNeumann, Cardinal.beth_eq_preBeth]
  · exact ⟨ZFSet.vonNeumann l, ZFSet.vonNeumann_mem_of_lt hlm, zermelo hl hω⟩
