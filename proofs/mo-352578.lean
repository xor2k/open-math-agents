import OMAStatements.S_mo_352578
import Mathlib

open Nat.Partrec OMA.S_mo_352578
namespace OMA_Helpers

def pool (k : ℕ) := Code.ofNatCode '' Set.Iio (2^k)

lemma pool_fin (k : ℕ) : (pool k).Finite :=
  (Set.finite_Iio _).image _

lemma unpack {k x y : ℕ} (h : short k x y) :
    ∃ p ∈ pool k, y ∈ p.eval x := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨_, ⟨i, hi, rfl⟩, h⟩

lemma cover {r : RelationN} {s : Set Code} (hs : s.Finite)
    (h : ∀ x y, r x y → (∃ p ∈ s, y ∈ p.eval x) ∧ (∃ q ∈ s, x ∈ q.eval y)) :
    near r := by
  obtain ⟨k, hk⟩ := (hs.image Encodable.encode).bddAbove
  have aux : ∀ x y, (∃ p ∈ s, y ∈ p.eval x) → short k x y := by
    rintro x y ⟨p, hp, he⟩
    refine ⟨Encodable.encode p, lt_of_le_of_lt (hk ⟨p, hp, rfl⟩) Nat.lt_two_pow_self, ?_⟩
    simpa [← Code.ofNatCode_eq] using he
  exact ⟨k, fun x y hr => (h x y hr).imp (aux x y) (aux y x)⟩

lemma outputs (k x : ℕ) : {y | short k x y}.Finite := by
  have h : ∀ p : Code, {y | y ∈ p.eval x}.Finite :=
    fun p => Set.Subsingleton.finite (fun _ ha _ hb => Part.mem_unique ha hb)
  apply ((pool_fin k).biUnion (fun p _ => h p)).subset
  intro y hy
  obtain ⟨p, hp, he⟩ := unpack hy
  exact Set.mem_biUnion hp he

lemma enlarge {k l x y : ℕ} (h : k ≤ l) (a : short k x y) : short l x y := by
  obtain ⟨i, hi, he⟩ := a
  exact ⟨i, hi.trans_le (Nat.pow_le_pow_right (by decide) h), he⟩

lemma common {r s : RelationN} (hr : near r) (hs : near s) :
    ∃ k, ∀ x y, r x y ∨ s x y → short k x y ∧ short k y x := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  refine ⟨max i j, ?_⟩
  rintro x y (h | h)
  · exact (hi x y h).imp (enlarge (le_max_left ..)) (enlarge (le_max_left ..))
  · exact (hj x y h).imp (enlarge (le_max_right ..)) (enlarge (le_max_right ..))

lemma coarseNear : Coarse near := by
  refine ⟨?_, ?_, fun _ _ => common, ?_, ?_⟩
  · apply cover (Set.finite_singleton Code.id)
    rintro x _ rfl
    exact ⟨⟨Code.id, rfl, by simp⟩, ⟨Code.id, rfl, by simp⟩⟩
  · rintro r s ⟨k, hk⟩ h
    exact ⟨k, fun x y a => hk x y (h x y a)⟩
  · rintro r ⟨k, hk⟩
    exact ⟨k, fun x y a => (hk y x a).symm⟩
  · intro r s hr hs
    obtain ⟨k, hk⟩ := common hr hs
    let t := (fun z : Code × Code => z.2.comp z.1) '' (pool k ×ˢ pool k)
    have ht : t.Finite := ((pool_fin k).prod (pool_fin k)).image _
    have aux {x y z : ℕ} (a : short k x y) (b : short k y z) :
        ∃ p ∈ t, z ∈ p.eval x := by
      obtain ⟨p, hp, ep⟩ := unpack a
      obtain ⟨q, hq, eq⟩ := unpack b
      refine ⟨q.comp p, ⟨(p,q), ⟨hp,hq⟩, rfl⟩, ?_⟩
      change z ∈ Part.bind (p.eval x) q.eval
      exact Part.mem_bind_iff.mpr ⟨y, ep, eq⟩
    apply cover ht
    rintro x z ⟨y, a, b⟩
    obtain ⟨u,v⟩ := hk x y (.inl a)
    obtain ⟨w,d⟩ := hk y z (.inr b)
    exact ⟨aux u w, aux d v⟩

lemma unions {E : RelationN → Prop} (h : Coarse E) {α : Type} (s : Set α)
    (hs : s.Finite) (r : α → RelationN) (hr : ∀ a, E (r a)) :
    E (fun x y => ∃ a ∈ s, r a x y) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact h.2.1 Eq _ h.1 (by simp)
  | @insert a s _ _ ih =>
    apply h.2.1 _ _ (h.2.2.1 _ _ (hr a) ih)
    rintro x y ⟨b, hb, he⟩
    rcases hb with rfl | hb
    · exact Or.inl he
    · exact Or.inr ⟨b, hb, he⟩

lemma diagonal : ∃ f : ℕ → ℕ, StrictMono f ∧ ¬ near (fun x y => f x = y) := by
  choose b hb using fun n => (outputs n n).bddAbove
  let f : ℕ → ℕ := fun n => Nat.rec (b 0 + 1) (fun i a => a + b (i+1) + 1) n
  have hf (n : ℕ) : f (n+1) = f n + b (n+1) + 1 := rfl
  refine ⟨f, strictMono_nat_of_lt_succ (fun n => by rw [hf]; omega), ?_⟩
  rintro ⟨k, hk⟩
  have h : f k ≤ b k := hb k (hk k (f k) rfl).1
  cases k with
  | zero => exact Nat.not_succ_le_self _ h
  | succ k => rw [hf] at h; omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_352578.main := by
  refine ⟨coarseNear, ?_, ?_, ?_, diagonal⟩
  · intro p q
    apply cover (Set.finite_singleton q |>.insert p)
    exact fun _ _ h => ⟨⟨p, by simp, h.1⟩, ⟨q, by simp, h.2⟩⟩
  · rintro E h hs r ⟨k, hk⟩
    have hu := unions h (pool k) (pool_fin k)
      (fun p x y => ∃ q ∈ pool k, step p q x y)
      (fun p => unions h _ (pool_fin k) (step p) (hs p))
    apply h.2.1 _ _ hu
    intro x y a
    obtain ⟨p, hp, ep⟩ := unpack (hk x y a).1
    obtain ⟨q, hq, eq⟩ := unpack (hk x y a).2
    exact ⟨p, hp, q, hq, ep, eq⟩
  · intro S
    constructor
    · rintro ⟨k, hk⟩
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Set.finite_empty
      exact (outputs k x).subset (fun y hy => (hk x y ⟨hx, hy⟩).1)
    · intro hs
      apply cover (hs.image Code.const)
      rintro x y ⟨hx, hy⟩
      exact ⟨⟨_, ⟨y, hy, rfl⟩, by simp⟩, ⟨_, ⟨x, hx, rfl⟩, by simp⟩⟩
