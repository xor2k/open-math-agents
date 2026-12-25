import OMAStatements.S_mo_444550

namespace OMA.P_mo_444550

open ZFSet OMA.S_mo_444550

universe u

lemma sat_sub {a : Ordinal.{u}} {s : ℕ → ZFSet.{u}} {S : ℕ → Set ZFSet.{u}} {i j : ℕ}
    (hi : s i ∈ V_ a) : Sat a s S (Fm.sub i j) ↔ ∀ z ∈ s i, z ∈ s j := by
  have h1 : i ≠ i + j + 1 := by omega
  have h2 : j ≠ i + j + 1 := by omega
  simp only [Fm.sub, Sat, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    not_and, not_not]
  exact ⟨fun h z hz => h z ((isTransitive_vonNeumann a).mem_trans hz hi) hz, fun h z _ hz => h z hz⟩

lemma sat_rel {a b : Ordinal.{u}} (hb : b < a) (p : Fm) : ∀ (t : ℕ → ZFSet.{u}) (T : ℕ → Set ZFSet.{u})
    (s : ℕ → ZFSet.{u}) (S : ℕ → Set ZFSet.{u}), t 0 = V_ b → (∀ i, t (2 * i + 1) = s i) →
    (∀ i z, z ∈ t (2 * i + 2) ↔ z ∈ S i) → (Sat a t T p.rel ↔ Sat b s S p) := by
  induction p with
  | mem i j => intro t T s S _ h1 _; simp [Fm.rel, Sat, h1]
  | eq i j => intro t T s S _ h1 _; simp [Fm.rel, Sat, h1]
  | cls i j => intro t T s S _ h1 h2; simp only [Fm.rel, Sat, h1, h2]
  | lev i => intro t T s S _ h1 _; simp [Fm.rel, Sat, h1]
  | neg p ih => intro t T s S h0 h1 h2; simp only [Fm.rel, Sat, ih t T s S h0 h1 h2]
  | and p q ih1 ih2 =>
    intro t T s S h0 h1 h2
    simp only [Fm.rel, Sat, ih1 t T s S h0 h1 h2, ih2 t T s S h0 h1 h2]
  | all i p ih =>
    intro t T s S h0 h1 h2
    have key : ∀ x, Sat a (Function.update t (2 * i + 1) x) T p.rel ↔
        Sat b (Function.update s i x) S p := by
      intro x
      apply ih
      · rw [Function.update_of_ne (by omega)]; exact h0
      · intro j
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]; exact h1 j
      · intro j z
        rw [Function.update_of_ne (by omega)]; exact h2 j z
    have h00 : ∀ x : ZFSet.{u}, Function.update t (2 * i + 1) x 0 = V_ b := fun x => by
      rw [Function.update_of_ne (by omega)]; exact h0
    simp only [Fm.rel, Sat, Function.update_self, key, not_and, not_not, h00]
    exact ⟨fun h x hx => h x (vonNeumann_subset_of_le hb.le hx) hx, fun h x _ hx => h x hx⟩
  | allC i p ih =>
    intro t T s S h0 h1 h2
    have key : ∀ (y : ZFSet.{u}) (X : Set ZFSet.{u}), (∀ z, z ∈ y ↔ z ∈ X) →
        (Sat a (Function.update t (2 * i + 2) y) T p.rel ↔ Sat b s (Function.update S i X) p) := by
      intro y X hX
      apply ih
      · rw [Function.update_of_ne (by omega)]; exact h0
      · intro j
        rw [Function.update_of_ne (by omega)]; exact h1 j
      · intro j z
        by_cases h : j = i
        · subst h; simpa using hX z
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]; exact h2 j z
    have hs : ∀ y ∈ V_ a, (Sat a (Function.update t (2 * i + 2) y) T (Fm.sub (2 * i + 2) 0) ↔
        ∀ z ∈ y, z ∈ V_ b) := by
      intro y hy
      rw [sat_sub (by simpa using hy), Function.update_self, Function.update_of_ne (by omega), h0]
    simp only [Fm.rel, Sat, not_and, not_not]
    constructor
    · intro h X hX
      let y : ZFSet.{u} := ZFSet.sep (fun z => z ∈ X) (V_ b)
      have hyX : ∀ z, z ∈ y ↔ z ∈ X := fun z => by
        simp only [y, ZFSet.mem_sep]; exact ⟨fun h => h.2, fun h => ⟨hX z h, h⟩⟩
      have hya : y ∈ V_ a := by
        rw [mem_vonNeumann]
        refine lt_of_le_of_lt (subset_vonNeumann.1 ?_) hb
        intro z hz; exact hX z ((hyX z).1 hz)
      exact (key y X hyX).1 (h y hya ((hs y hya).2 fun z hz => hX z ((hyX z).1 hz)))
    · intro h y hy hsub
      exact (key y {z | z ∈ y} fun z => Iff.rfl).2 (h _ ((hs y hy).1 hsub))

lemma sat_prime {p : Fm} (hp : Sentence.{u} p) (a : Ordinal.{u}) (s : ℕ → ZFSet.{u})
    (S : ℕ → Set ZFSet.{u}) : Sat a s S p.prime ↔ ∀ x ∈ V_ a, ∃ b < a, x ∈ V_ b ∧ Holds b p := by
  have key : ∀ (b : Ordinal.{u}) (x : ZFSet.{u}), b < a →
      (Sat a (Function.update (Function.update s 1 x) 0 (V_ b)) S p.rel ↔ Holds b p) := by
    intro b x hb
    rw [sat_rel hb p _ S (fun i => Function.update (Function.update s 1 x) 0 (V_ b) (2 * i + 1))
      (fun i => {z | z ∈ Function.update (Function.update s 1 x) 0 (V_ b) (2 * i + 2)}) (by simp)
      (fun i => rfl) (fun i z => Iff.rfl)]
    exact hp _ _ _ _ _
  simp only [Fm.prime, Sat, Function.update_self, not_forall, not_not]
  refine forall₂_congr fun x hx => ?_
  have h1 : ∀ v : ZFSet.{u}, Function.update (Function.update s 1 x) 0 v 1 = x := fun v => by
    rw [Function.update_of_ne (by omega), Function.update_self]
  simp only [h1]
  constructor
  · rintro ⟨v, hv, ⟨b, rfl⟩, h2, h3⟩
    have hb := vonNeumann_mem_vonNeumann_iff.1 hv
    exact ⟨b, hb, h2, (key b x hb).1 h3⟩
  · rintro ⟨b, hb, h2, h3⟩
    exact ⟨V_ b, vonNeumann_mem_vonNeumann_iff.2 hb, ⟨b, rfl⟩, h2, (key b x hb).2 h3⟩

lemma sentence_prime {p : Fm} (hp : Sentence.{u} p) : Sentence.{u} p.prime := fun a s t S T => by
  rw [sat_prime hp, sat_prime hp]

lemma sentence_iter {p : Fm} (hp : Sentence.{u} p) (n : ℕ) : Sentence.{u} (Fm.prime^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact sentence_prime ih

lemma holds_prime {p : Fm} (hp : Sentence.{u} p) (a : Ordinal.{u}) :
    Holds a p.prime ↔ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p := by
  rw [Holds, sat_prime hp]
  constructor
  · intro h c hc
    obtain ⟨b, h1, h2, h3⟩ := h (V_ c) (vonNeumann_mem_of_lt hc)
    exact ⟨b, vonNeumann_mem_vonNeumann_iff.1 h2, h1, h3⟩
  · intro h x hx
    obtain ⟨b, h1, h2, h3⟩ := h _ (mem_vonNeumann.1 hx)
    exact ⟨b, h2, mem_vonNeumann.2 h1, h3⟩

lemma refl_sentence {a : Ordinal.{u}} (ha : Refl a) {p : Fm} (hp : Sentence.{u} p) (h : Holds a p) :
    ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p := by
  intro c hc
  obtain ⟨b, h1, h2, h3⟩ := ha p (V_ c) (vonNeumann_mem_of_lt hc) ∅ (by simp) ((hp _ _ _ _ _).1 h)
  exact ⟨b, vonNeumann_mem_vonNeumann_iff.1 h2, h1, (hp _ _ _ _ _).1 h3⟩

lemma iter {a : Ordinal.{u}} (ha : Refl a) {p : Fm} (hp : Sentence.{u} p) (h : Holds a p) (n : ℕ) :
    Holds a (Fm.prime^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', holds_prime (sentence_iter hp n)]
    exact refl_sentence ha (sentence_iter hp n) ih

/-- The conjunction of the first n + 1 iterates. -/
def con (p : Fm) : ℕ → Fm
  | 0 => p
  | n + 1 => .and (con p n) (Fm.prime^[n + 1] p)

lemma sat_con (p : Fm) (n : ℕ) (a : Ordinal.{u}) (s : ℕ → ZFSet.{u}) (S : ℕ → Set ZFSet.{u}) :
    Sat a s S (con p n) ↔ ∀ m ≤ n, Sat a s S (Fm.prime^[m] p) := by
  induction n with
  | zero => simp [con]
  | succ n ih =>
    simp only [con, Sat, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_or_ge n m with h | h
      · obtain rfl : m = n + 1 := by omega
        exact h2
      · exact h1 m h
    · intro h
      exact ⟨fun m hm => h m (by omega), h _ le_rfl⟩

lemma sentence_con {p : Fm} (hp : Sentence.{u} p) (n : ℕ) : Sentence.{u} (con p n) :=
  fun a s t S T => by
    rw [sat_con, sat_con]
    exact forall₂_congr fun m _ => sentence_iter hp m a s t S T

lemma fo_rel (p : Fm) : p.rel.FirstOrder := by
  induction p <;> simp_all [Fm.rel, Fm.FirstOrder, Fm.sub]

theorem main : ∀ p : Fm, Sentence.{u} p →
    -- 1. what phi' says
    (Sentence.{u} p.prime ∧ p.prime.FirstOrder ∧
      ∀ a : Ordinal.{u}, Holds a p.prime ↔ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p) ∧
    -- 2. reflection and phi imply all iterates, together at unboundedly many levels
    (∀ a : Ordinal.{u}, Refl a → Holds a p → ∀ n : ℕ, Holds a (Fm.prime^[n] p) ∧
      ∀ c < a, ∃ b, c < b ∧ b < a ∧ ∀ m ≤ n, Holds b (Fm.prime^[m] p)) ∧
    -- 3. phi' does not imply phi together with reflection
    (∀ a : Ordinal.{u}, 0 < a → Refl a → Holds a p →
      ∃ b, 0 < b ∧ b < a ∧ Holds b p.prime ∧ ¬ (Holds b p ∧ Refl b)) ∧
    -- 4. without reflection phi does not imply phi'
    ((∃ a : Ordinal.{u}, 0 < a ∧ Holds a p) →
      ∃ a : Ordinal.{u}, 0 < a ∧ Holds a p ∧ ¬ Holds a p.prime ∧ ¬ Refl a) := by
  intro p hp
  have h3 : ∀ a : Ordinal.{u}, 0 < a → Refl a → Holds a p →
      ∃ b, 0 < b ∧ b < a ∧ Holds b p.prime ∧ ¬ (Holds b p ∧ Refl b) := by
    intro a h0 ha h
    obtain ⟨b, ⟨hb0, hb⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u}))
      {b | 0 < b ∧ Holds b p.prime} ⟨a, h0, iter ha hp h 1⟩
    have hnot : ¬ (Holds b p ∧ Refl b) := by
      rintro ⟨h1, h2⟩
      obtain ⟨c, hc0, hcb, hc⟩ := refl_sentence h2 (sentence_con hp 1)
        ((sat_con p 1 b _ _).2 fun m _ => iter h2 hp h1 m) 0 hb0
      exact hmin c ⟨hc0, (sat_con p 1 c _ _).1 hc 1 le_rfl⟩ hcb
    have hba : b ≤ a := not_lt.1 (hmin a ⟨h0, iter ha hp h 1⟩)
    refine ⟨b, hb0, lt_of_le_of_ne hba ?_, hb, hnot⟩
    rintro rfl
    exact hnot ⟨h, ha⟩
  refine ⟨⟨sentence_prime hp, ?_, holds_prime hp⟩, ?_, h3, ?_⟩
  · simp [Fm.prime, Fm.FirstOrder, fo_rel]
  · intro a ha h n
    refine ⟨iter ha hp h n, fun c hc => ?_⟩
    obtain ⟨b, h1, h2, h4⟩ := refl_sentence ha (sentence_con hp n)
      ((sat_con p n a _ _).2 fun m _ => iter ha hp h m) c hc
    exact ⟨b, h1, h2, (sat_con p n b _ _).1 h4⟩
  · rintro ⟨a, h0, h⟩
    obtain ⟨b, ⟨hb0, hb⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u}))
      {b | 0 < b ∧ Holds b p} ⟨a, h0, h⟩
    have hnot : ¬ Holds b p.prime := by
      rw [holds_prime hp]
      intro h1
      obtain ⟨c, hc0, hcb, hc⟩ := h1 0 hb0
      exact hmin c ⟨hc0, hc⟩ hcb
    exact ⟨b, hb0, hb, hnot, fun h1 => hnot (iter h1 hp hb 1)⟩

end OMA.P_mo_444550

theorem OMA.solution : type_of% @OMA.S_mo_444550.main := by
  exact OMA.P_mo_444550.main
