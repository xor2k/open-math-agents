import OMAStatements.S_mo_510864

namespace OMA.P_mo_510864

open OMA.S_mo_510864

/-! ### The levels are countable -/

/-- A code of a formula by a list of natural numbers. -/
def code : Fml → List ℕ
  | .mem i j => [0, i, j]
  | .eq i j => [1, i, j]
  | .pred i => [2, i]
  | .neg p => 3 :: code p
  | .and p q => 4 :: (code p ++ code q)
  | .all i p => 5 :: i :: code p

lemma code_inj : ∀ (p q : Fml) (l l' : List ℕ), code p ++ l = code q ++ l' → p = q ∧ l = l' := by
  intro p
  induction p with
  | mem i j => intro q l l' h; cases q <;> simp_all [code]
  | eq i j => intro q l l' h; cases q <;> simp_all [code]
  | pred i => intro q l l' h; cases q <;> simp_all [code]
  | neg p ih =>
    intro q l l' h
    cases q <;> simp [code] at h
    rename_i q
    obtain ⟨rfl, rfl⟩ := ih q l l' h
    exact ⟨rfl, rfl⟩
  | and p p' ih ih' =>
    intro q l l' h
    cases q <;> simp [code] at h
    rename_i q q'
    obtain ⟨rfl, h2⟩ := ih q _ _ h
    obtain ⟨rfl, rfl⟩ := ih' q' l l' h2
    exact ⟨rfl, rfl⟩
  | all i p ih =>
    intro q l l' h
    cases q <;> simp [code] at h
    rename_i j q
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ih q l l' h
    exact ⟨rfl, rfl⟩

instance : Countable Fml :=
  Function.Injective.countable (f := code) fun p q h => (code_inj p q [] [] (by simpa using h)).1

lemma def_countable (r : ℕ → Bool) (D : Set ZFSet.{0}) (hD : D.Countable) : {x | IsDef r D x}.Countable := by
  have : Countable D := hD
  have h1 : ∀ x : {x | IsDef r D x}, ∃ q : Fml × List D, ∀ y, y ∈ x.1 ↔ (y ∈ D ∧ q.1.sat r D (env (y :: q.2.map Subtype.val))) := by
    rintro ⟨x, p, l, hl, hx⟩
    refine ⟨(p, l.attach.map fun a => ⟨a.1, hl a.1 a.2⟩), fun y => ?_⟩
    have : (l.attach.map fun a => (⟨a.1, hl a.1 a.2⟩ : D)).map Subtype.val = l := by
      rw [List.map_map]
      exact List.attach_map_subtype_val l
    simp only [this]
    exact hx y
  choose q hq using h1
  have : Countable {x | IsDef r D x} := Function.Injective.countable (f := q) fun x x' h => by
    refine Subtype.ext (ZFSet.ext fun y => ?_)
    rw [hq x, hq x', h]
  exact this

lemma mem_lev (r : ℕ → Bool) (a : Ordinal.{0}) (x : ZFSet.{0}) : x ∈ Lev r a ↔ ∃ b < a, IsDef r (Lev r b) x := by
  rw [Lev]
  simp

lemma lev_countable (r : ℕ → Bool) (a : Ordinal.{0}) : (Set.Iio a).Countable → (Lev r a).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have h1 : Lev r a = ⋃ b ∈ Set.Iio a, {x | IsDef r (Lev r b) x} := by
      ext x
      rw [mem_lev]
      simp
    rw [h1]
    exact ha.biUnion fun b hb => def_countable r _ (ih b hb (ha.mono (Set.Iio_subset_Iio (le_of_lt hb))))

lemma lev_mono (r : ℕ → Bool) {a b : Ordinal.{0}} (h : a ≤ b) : Lev r a ⊆ Lev r b := by
  intro x hx
  rw [mem_lev] at *
  obtain ⟨c, h1, h2⟩ := hx
  exact ⟨c, h1.trans_le h, h2⟩

lemma lev_trans (r : ℕ → Bool) {a : Ordinal.{0}} {x y : ZFSet.{0}} (hx : x ∈ Lev r a) (hy : y ∈ x) : y ∈ Lev r a := by
  obtain ⟨b, h1, p, l, -, h2⟩ := (mem_lev r a x).1 hx
  exact lev_mono r h1.le ((h2 y).1 hy).1

/-- One real codes end extensions of all L_a with a ≤ b. -/
lemma exists_code (b : Ordinal.{0}) (hb : (Set.Iio b).Countable) : ∃ s, ∀ a ≤ b, Codes s a := by
  classical
  obtain ⟨j, hj⟩ := Set.countable_iff_exists_injOn.1 (lev_countable (fun _ => false) b hb)
  let R : ℕ → Prop := fun n => ∃ x ∈ Lev (fun _ => false) b, ∃ y ∈ Lev (fun _ => false) b, n = Nat.pair (j x) (j y) ∧ x ∈ y
  refine ⟨fun n => decide (R n), fun a ha => ⟨j, hj.mono (lev_mono _ ha), ?_, ?_⟩⟩
  · intro x hx y hy
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨x', hx', y', hy', h1, h2⟩
      obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
      rw [hj (lev_mono _ ha hx) hx' h3, hj (lev_mono _ ha hy) hy' h4]
      exact h2
    · intro h
      exact ⟨x, lev_mono _ ha hx, y, lev_mono _ ha hy, rfl, h⟩
  · intro y hy m hm
    rw [decide_eq_true_iff] at hm
    obtain ⟨x', hx', y', hy', h1, h2⟩ := hm
    obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
    rw [← hj (lev_mono _ ha hy) hy' h4] at h2
    exact ⟨x', lev_trans _ hy h2, h3⟩

/-! ### The games -/

lemma tle_of {s r : ℕ → Bool} (a : ℕ → ℕ) (ha : Primrec a) (h : ∀ n, s n = r (a n)) : TLe s r := by
  have h1 : Nat.RecursiveIn {fun n => Part.some (r n).toNat} fun n => Part.some (a n) >>= fun n => Part.some (r n).toNat :=
    Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
      (Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec (Primrec.nat_iff.1 ha)))
  have h2 : (fun n => Part.some (a n) >>= fun n => (Part.some (r n).toNat : Part ℕ)) = fun n => Part.some (s n).toNat := by
    funext n
    rw [h n]
    exact Part.bind_some _ _
  rw [h2] at h1
  unfold TLe TuringReducible RecursiveIn
  simp only [Encodable.decode_nat, Encodable.encode_nat, Part.coe_some, Part.bind_some, Part.map_some]
  exact h1

lemma prim (a b : ℕ) : Primrec fun n => a * n + b :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id) (Primrec.const b)

lemma first_length (x : ℕ → Bool) (n : ℕ) : (first x n).length = n := by simp [first]

theorem part1 (A : Set Fml) (c : ℕ → Bool) (b : Ordinal.{0}) (hb : (Set.Iio b).Countable)
    (h : ∀ r, TLe c r → ∃ a ≤ b, IsHeight A r a) : WinsI (SA A) := by
  obtain ⟨s, hs⟩ := exists_code b hb
  refine ⟨fun l => if l.length % 2 = 0 then c (l.length / 2) else s (l.length / 2), fun r hr => ?_⟩
  simp only [first_length] at hr
  have h1 : TLe c r := tle_of (fun n => 4 * n + 0) (prim 4 0) fun n => by
    have := hr (2 * n)
    rw [if_pos (by omega)] at this
    rw [show 4 * n + 0 = 2 * (2 * n) by ring, this]
    congr 1; omega
  have h2 : TLe s r := tle_of (fun n => 4 * n + 2) (prim 4 2) fun n => by
    have := hr (2 * n + 1)
    rw [if_neg (by omega)] at this
    rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, this]
    congr 1; omega
  obtain ⟨a, h3, h4⟩ := h r h1
  exact ⟨a, h4, s, h2, hs a h3⟩

theorem part2 (A : Set Fml) (c : ℕ → Bool) (h : ∀ r, TLe c r → ¬ ∃ a, IsHeight A r a) : WinsII (SA A) := by
  refine ⟨fun l => c (l.length - 1), fun r hr => ?_⟩
  simp only [first_length] at hr
  have h1 : TLe c r := tle_of (fun n => 2 * n + 1) (prim 2 1) fun n => by rw [hr n]; rfl
  rintro ⟨a, ha, -⟩
  exact h r h1 ⟨a, ha⟩

theorem main (A : Set Fml) :
    ((∃ (c : ℕ → Bool) (b : Ordinal.{0}), (Set.Iio b).Countable ∧ ∀ r, TLe c r → ∃ a ≤ b, IsHeight A r a) → WinsI (SA A)) ∧
    ((∃ c : ℕ → Bool, ∀ r, TLe c r → ¬ ∃ a, IsHeight A r a) → WinsII (SA A)) ∧
    (¬ (WinsI (SA A) ∨ WinsII (SA A)) →
      (∀ (c : ℕ → Bool) (b : Ordinal.{0}), (Set.Iio b).Countable → ∃ r, TLe c r ∧ ∀ a, IsHeight A r a → b < a) ∧
      ∀ c : ℕ → Bool, ∃ r, TLe c r ∧ ∃ a, IsHeight A r a) := by
  refine ⟨fun ⟨c, b, hb, h⟩ => part1 A c b hb h, fun ⟨c, h⟩ => part2 A c h, fun hn => ⟨fun c b hb => ?_, fun c => ?_⟩⟩
  · by_contra h
    push Not at h
    refine hn (Or.inl (part1 A c b hb fun r hr => ?_))
    obtain ⟨a, h1, h2⟩ := h r hr
    exact ⟨a, h2, h1⟩
  · by_contra h
    push Not at h
    exact hn (Or.inr (part2 A c fun r hr ⟨a, ha⟩ => h r hr a ha))

end OMA.P_mo_510864

theorem OMA.solution : type_of% @OMA.S_mo_510864.main := by
  exact OMA.P_mo_510864.main
