import OMAStatements.S_mo_222286

/-!
# Uniformly Sigma-1 functions over n-admissible sets do not raise hereditary cardinality

Source: https://mathoverflow.net/questions/222286
Credit: @Kay0k1
-/

namespace Mo222286

open OMA.S_mo_222286 Cardinal

lemma sigma_succ {k n : ℕ} {φ : Fm n} (h : OMA.S_mo_222286.Sigma k φ) :
    OMA.S_mo_222286.Sigma (k + 1) φ := by
  induction h with
  | delta0 h => exact .delta0 h
  | neg _ ih => exact .neg ih
  | ex _ ih => exact .ex ih

lemma sigma_mono {k l n : ℕ} {φ : Fm n} (hkl : k ≤ l) (h : OMA.S_mo_222286.Sigma k φ) :
    OMA.S_mo_222286.Sigma l φ := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact sigma_succ ih

lemma adm_mono {m n : ℕ} (h : m ≤ n) {A : ZFSet.{0}} (hA : Admissible n A) : Admissible m A :=
  ⟨hA.nonempty, hA.trans, hA.pair, hA.union, hA.sep,
    fun k φ hφ => hA.coll k φ (sigma_mono h hφ)⟩

lemma erec_mono (m n : ℕ) (f : ZFSet.{0} → ZFSet.{0}) (h : m ≤ n) (hf : ERec m f) : ERec n f := by
  obtain ⟨φ, h1, h2⟩ := hf
  exact ⟨φ, h1, fun A hA => h2 A (adm_mono h hA)⟩

/-! ### The sets that are hereditarily of size at most `κ` -/

variable {κ : Cardinal.{0}}

lemma her_iff (x : ZFSet.{0}) : HerCard κ x ↔ x.card ≤ κ ∧ ∀ y ∈ x, HerCard κ y :=
  ZFSet.hereditarily_iff

lemma rank_lt (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0}) (hx : HerCard κ x) :
    x.rank < (Order.succ κ).ord := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    have h1 := (her_iff x).1 hx
    have hr : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
    let e := equivShrink {y // y ∈ x}
    have h2 : ⨆ i : Shrink {y // y ∈ x}, ((e.symm i).1.rank + 1) < (Order.succ κ).ord := by
      refine Cardinal.iSup_lt_ord_of_isRegular hr (Order.lt_succ_iff.2 h1.1) fun i => ?_
      have h3 := ih _ (e.symm i).2 (h1.2 _ (e.symm i).2)
      have h4 := (Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))).succ_lt h3
      rwa [← Ordinal.add_one_eq_succ] at h4
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun y hy => ?_) h2
    have h5 := Ordinal.le_iSup (fun i : Shrink {y // y ∈ x} => ((e.symm i).1.rank + 1)) (e ⟨y, hy⟩)
    simp only [Equiv.symm_apply_apply] at h5
    exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) h5

/-- The set of all sets hereditarily of size at most `κ`. -/
noncomputable def H (κ : Cardinal.{0}) : ZFSet.{0} :=
  ZFSet.sep (HerCard κ) (ZFSet.vonNeumann (Order.succ κ).ord)

lemma mem_H (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0}) : x ∈ H κ ↔ HerCard κ x := by
  unfold H
  rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann]
  exact ⟨fun h => h.2, fun h => ⟨rank_lt hκ x h, h⟩⟩

lemma card_range_le (a : ZFSet.{0}) (g : {y // y ∈ a} → ZFSet.{0}) :
    (ZFSet.range g).card ≤ a.card := by
  let e := equivShrink {y // y ∈ a}
  have h1 : ZFSet.range g = ZFSet.range fun i => g (e.symm i) := by
    ext z
    simp only [ZFSet.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  rw [h1]
  have h2 := ZFSet.lift_card_range_le (f := fun i => g (e.symm i))
  rw [Cardinal.lift_id, Cardinal.lift_id] at h2
  exact h2

lemma card_union_le' (hκ : ℵ₀ ≤ κ) (a : ZFSet.{0}) (h1 : a.card ≤ κ)
    (h2 : ∀ y ∈ a, ZFSet.card y ≤ κ) : (ZFSet.sUnion a).card ≤ κ := by
  let e := equivShrink {y // y ∈ a}
  have h3 : ZFSet.sUnion a = ZFSet.iUnion fun i => (e.symm i).1 := by
    ext z
    rw [ZFSet.mem_sUnion, ZFSet.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ⟨e ⟨y, hy⟩, by simpa using hz⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, (e.symm i).2, hi⟩
  rw [h3]
  have h4 := ZFSet.lift_card_iUnion_le_sum_card (f := fun i => (e.symm i).1)
  rw [Cardinal.lift_id] at h4
  refine h4.trans ((Cardinal.sum_le_sum _ (fun _ => κ) fun i => h2 _ (e.symm i).2).trans ?_)
  rw [Cardinal.sum_const']
  exact (mul_le_mul' h1 le_rfl).trans (Cardinal.mul_eq_self hκ).le

lemma adm_H (hκ : ℵ₀ ≤ κ) (n : ℕ) : Admissible n (H κ) := by
  have sub : ∀ x y : ZFSet.{0}, x ⊆ y → HerCard κ y → HerCard κ x := by
    intro x y hxy hy
    rw [her_iff] at hy ⊢
    exact ⟨(ZFSet.card_mono hxy).trans hy.1, fun z hz => hy.2 z (hxy hz)⟩
  refine ⟨⟨∅, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_H hκ, her_iff, ZFSet.card_empty]
    exact ⟨zero_le, fun y hy => absurd hy (ZFSet.notMem_empty y)⟩
  · intro x hx y hy
    rw [mem_H hκ] at hx ⊢
    exact ((her_iff x).1 hx).2 y hy
  · intro x hx y hy
    rw [mem_H hκ] at hx hy ⊢
    rw [her_iff]
    constructor
    · refine (ZFSet.card_insert_le).trans ?_
      rw [ZFSet.card_singleton]
      refine le_trans ?_ hκ
      have : (1 + 1 : Cardinal.{0}) = ((2 : ℕ) : Cardinal.{0}) := by norm_num
      rw [this]
      exact (Cardinal.natCast_lt_aleph0).le
    · intro z hz
      rw [ZFSet.mem_pair] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
  · intro x hx
    rw [mem_H hκ] at hx ⊢
    have h1 := (her_iff x).1 hx
    rw [her_iff]
    refine ⟨card_union_le' hκ x h1.1 fun y hy => ((her_iff y).1 (h1.2 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hz⟩ := ZFSet.mem_sUnion.1 hz
    exact ((her_iff y).1 (h1.2 y hy)).2 z hz
  · intro m φ _ v _ a ha
    refine ⟨ZFSet.sep (fun x => Sat (H κ) φ (Fin.cons x v)) a, ?_, fun x => ZFSet.mem_sep⟩
    rw [mem_H hκ] at ha ⊢
    exact sub _ _ ZFSet.sep_subset ha
  · intro m φ _ v _ a ha h
    choose! g hg using h
    refine ⟨ZFSet.range fun y : {y // y ∈ a} => g y.1, ?_, fun x hx =>
      ⟨g x, ZFSet.mem_range.2 ⟨⟨x, hx⟩, rfl⟩, (hg x hx).2⟩⟩
    rw [mem_H hκ] at ha ⊢
    rw [her_iff]
    refine ⟨(card_range_le a _).trans ((her_iff a).1 ha).1, fun z hz => ?_⟩
    obtain ⟨y, rfl⟩ := ZFSet.mem_range.1 hz
    exact (mem_H hκ _).1 (hg y.1 y.2).1

lemma bound (n : ℕ) (f : ZFSet.{0} → ZFSet.{0}) (hf : ERec n f) (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0})
    (hx : HerCard κ x) : HerCard κ (f x) := by
  obtain ⟨φ, -, h⟩ := hf
  exact (mem_H hκ _).1 (h _ (adm_H hκ n) x ((mem_H hκ x).2 hx)).1

/-! ### The set of natural numbers and the union function -/

lemma her_omega : HerCard ℵ₀ (Ordinal.toZFSet Ordinal.omega0) := by
  have h : ∀ o : Ordinal.{0}, o ≤ Ordinal.omega0 → HerCard ℵ₀ o.toZFSet := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho
      rw [her_iff]
      constructor
      · rw [Ordinal.card_toZFSet, ← Ordinal.card_omega0]
        exact Ordinal.card_le_card ho
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
        exact ih a ha (ha.le.trans ho)
  exact h _ le_rfl

/-- The formula saying that the second variable is the union of the first one. -/
def unionFm : Fm 2 :=
  .and (.neg (.bex 1 (.neg (.bex 1 (.mem 1 0)))))
    (.neg (.bex 0 (.bex 0 (.neg (.mem 0 3)))))

lemma erec_union (n : ℕ) : ERec n ZFSet.sUnion := by
  refine ⟨unionFm, .delta0 ⟨trivial, trivial⟩, fun A hA x hx => ⟨hA.union x hx, fun y hy => ?_⟩⟩
  have tr : ∀ {a b : ZFSet.{0}}, a ∈ b → b ∈ A → a ∈ A := fun h1 h2 => hA.trans _ h2 h1
  have e : Sat A unionFm ![x, y] ↔
      (¬ ∃ z ∈ A, z ∈ y ∧ ¬ ∃ w ∈ A, w ∈ x ∧ z ∈ w) ∧
      ¬ ∃ w ∈ A, w ∈ x ∧ ∃ z ∈ A, z ∈ w ∧ ¬ z ∈ y := Iff.rfl
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      by_contra hn
      exact h1 ⟨z, tr hz hy, hz, fun ⟨w, _, h3, h4⟩ => hn ⟨w, h3, h4⟩⟩
    · rintro ⟨w, hw, hz⟩
      by_contra hn
      exact h2 ⟨w, tr hw hx, hw, z, tr hz (tr hw hx), hz, hn⟩
  · rintro rfl
    constructor
    · rintro ⟨z, _, hz, h⟩
      obtain ⟨w, hw, hz⟩ := ZFSet.mem_sUnion.1 hz
      exact h ⟨w, tr hw hx, hw, hz⟩
    · rintro ⟨w, _, hw, z, _, hz, h⟩
      exact h (ZFSet.mem_sUnion.2 ⟨w, hw, hz⟩)

end Mo222286

open OMA.S_mo_222286 Mo222286 in
theorem OMA.solution : type_of% @OMA.S_mo_222286.main := by
  refine ⟨erec_mono, fun n f hf κ hκ x hx => bound n f hf hκ x hx, fun n h => ?_,
    fun n f hf x hx => ((her_iff _).1 (bound n f hf le_rfl x hx)).1, erec_union⟩
  have h1 := ((her_iff _).1 (bound n _ h le_rfl _ her_omega)).1
  rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0] at h1
  exact absurd h1 (not_le.2 (Cardinal.cantor _))
