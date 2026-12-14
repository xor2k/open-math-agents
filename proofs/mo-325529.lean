import OMAStatements.S_mo_325529
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

open Relation OMA.S_mo_325529

namespace TorusReduction

private lemma unitStep {a b c d : ℤ} (h : a * d - b * c = 1) :
    TorusDehnStep 1 (a, b) (c, d) := by
  have hw : torusOmega (a, b) (c - a, d - b) = 1 := by
    change a * (d - b) - b * (c - a) = 1
    rw [← h]
    ring
  refine ⟨(c - a, d - b), Or.inl hw, ?_⟩
  rw [hw]
  simp

private lemma splitPath {p q : ℤ × ℤ}
    (h : ReflTransGen (TorusDehnStep 2) p q) :
    ReflTransGen (TorusDehnStep 1) p q := by
  induction h with
  | refl => exact .refl
  | @tail r s _ hrs ih =>
    obtain ⟨a, b⟩ := r
    obtain ⟨⟨x, y⟩, hw, rfl⟩ := hrs
    change a * y - b * x = 1 ∨ a * y - b * x = -1 at hw
    simp only [torusOmega]
    let t := a * y - b * x
    have ht : t * (a * y - b * x) = 1 := by
      unfold t
      rcases hw with e | e <;> rw [e] <;> decide
    apply ih.trans
    refine ReflTransGen.head (b := (a + t * x, b + t * y)) (unitStep ?_)
      (.single (unitStep ?_))
    · rw [← ht]
      ring
    · rw [← ht]
      unfold t
      ring

private lemma squareStep {a b x y c d : ℤ} (h : a * y - b * x = 1)
    (hc : a + 2 * x = c) (hd : b + 2 * y = d) :
    TorusDehnStep 2 (a, b) (c, d) := by
  have hw : torusOmega (a, b) (x, y) = 1 := h
  refine ⟨(x, y), Or.inl hw, ?_⟩
  rw [hw]
  simp [hc, hd]

private lemma negate {a b x y : ℤ} (h : a * y - b * x = 1) :
    ReflTransGen (TorusDehnStep 2) (a, b) (-a, -b) := by
  refine .head (squareStep h rfl rfl) (.single
    (squareStep (x := -a - x) (y := -b - y) ?_ (by ring) (by ring)))
  rw [← h]
  ring

private def Reduced (a b : ℤ) : Prop :=
  ∃ q ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)),
    ReflTransGen (TorusDehnStep 2) (a, b) q

private lemma prepend {a b c d : ℤ}
    (h : ReflTransGen (TorusDehnStep 2) (a, b) (c, d)) (hr : Reduced c d) :
    Reduced a b := by
  obtain ⟨q, hq, hp⟩ := hr
  exact ⟨q, hq, h.trans hp⟩

private lemma row (a : ℤ) : Reduced a 1 := by
  induction a using (measure Int.natAbs).wf.induction with
  | h a ih =>
    by_cases ha : 1 < a
    · have h : a * 0 - 1 * (-1) = 1 := by ring
      exact prepend (.single (squareStep h (c := a - 2) (by ring) (by ring)))
        (ih (a - 2) (show (a - 2).natAbs < a.natAbs by omega))
    by_cases hn : a < 0
    · have h : a * (-1) - 1 * (-a - 1) = 1 := by ring
      have h' : (-(a + 2)) * 0 - (-1) * 1 = 1 := by ring
      have ht : ReflTransGen (TorusDehnStep 2) (-(a + 2), -1) (a + 2, 1) := by
        simpa using negate h'
      refine prepend (.head (squareStep h (by ring) (by ring)) ht) ?_
      by_cases he : a = -1
      · rw [he]
        exact ⟨(1, 1), by decide, .refl⟩
      exact ih (a + 2) (show (a + 2).natAbs < a.natAbs by omega)
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact ⟨(0, 1), by decide, .refl⟩
    · exact ⟨(1, 1), by decide, .refl⟩

private lemma descend {a b x y : ℤ} (h : a * y - b * x = 1) (hb : 1 < b.natAbs) :
    ∃ u v : ℤ, a * v - b * u = 1 ∧ (b + 2 * v).natAbs < b.natAbs := by
  have hn : b ≠ 0 := by omega
  have h0 := Int.emod_nonneg y hn
  have h1 := Int.emod_lt y hn
  have hr : a * (y % b) - b * (x - a * (y / b)) = 1 := by
    rw [Int.emod_def, ← h]
    ring
  have hne : y % b ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_sub, ← neg_mul] at hr
    have hm := congrArg Int.natAbs hr
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one] at hm
    have : b.natAbs ∣ 1 := ⟨_, hm.symm⟩
    have := Nat.eq_one_of_dvd_one this
    omega
  by_cases hp : 0 < b
  · refine ⟨x - a * (y / b) - a, y % b - b, ?_, by omega⟩
    rw [← hr]
    ring
  · exact ⟨_, _, hr, by omega⟩

private lemma reduce (a b : ℤ) (x y : ℤ) (h : a * y - b * x = 1) :
    Reduced a b := by
  induction b using (measure Int.natAbs).wf.induction generalizing a x y with
  | h b ih =>
    by_cases hb : 1 < b.natAbs
    · obtain ⟨u, v, huv, hv⟩ := descend h hb
      refine prepend (.single (squareStep huv rfl rfl))
        (ih (b + 2 * v) hv (a + 2 * u) u v ?_)
      rw [← huv]
      ring
    rcases (show b = 0 ∨ b = 1 ∨ b = -1 by omega) with rfl | rfl | rfl
    · simp only [zero_mul, sub_zero] at h
      have ha := Nat.eq_one_of_dvd_one
        (show a.natAbs ∣ 1 from ⟨y.natAbs, by rw [← Int.natAbs_mul, h]; rfl⟩)
      rcases (show a = 1 ∨ a = -1 by omega) with rfl | rfl
      · exact ⟨(1, 0), by decide, .refl⟩
      · exact prepend (negate (a := -1) (b := 0) (x := 0) (y := -1) (by decide))
          ⟨(1, 0), by decide, .refl⟩
    · exact row a
    · exact prepend (negate h) (by simpa using row (-a))

private lemma reduceGcd (a b : ℤ) (hg : Int.gcd a b = 1) : Reduced a b := by
  apply reduce a b (-Int.gcdB a b) (Int.gcdA a b)
  rw [mul_neg, sub_neg_eq_add, ← Int.gcd_eq_gcd_ab, hg]
  rfl

private lemma finishRow (a : ℤ) :
    ReflTransGen (TorusDehnStep 1) (a, 1) (1, 0) := by
  refine .head (unitStep (c := -1) (d := 0) (by ring))
    (.head (unitStep (c := 0) (d := -1) (by decide)) (.single (unitStep (by decide))))

private def bits (p : ℤ × ℤ) : Bool × Bool :=
  (decide (p.1 % 2 = 1), decide (p.2 % 2 = 1))

private lemma bits_add (p q : ℤ × ℤ) (k : ℤ) :
    bits (p.1 + 2 * k * q.1, p.2 + 2 * k * q.2) = bits p := by
  have he (x y : ℤ) : (x + 2 * k * y) % 2 = x % 2 := by
    rw [mul_assoc]
    omega
  simp only [bits, he]

private lemma torusBits {p q : ℤ × ℤ} (h : ReflTransGen (TorusDehnStep 2) p q) :
    bits q = bits p := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨w, _, rfl⟩ := hs
    exact (bits_add _ w _).trans ih

private lemma genusBits {g : ℕ} {p q : Fin g → ℤ × ℤ}
    (h : ReflTransGen (GenusDehnSqStep g) p q) (i : Fin g) :
    bits (q i) = bits (p i) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨w, _, he⟩ := hs
    rw [he i]
    exact (bits_add _ (w i) _).trans ih

private def liftPair (p : Bool × Bool) : ℤ × ℤ :=
  (if p.1 then 1 else 0, if p.2 then 1 else 0)

private lemma bits_lift : ∀ p : Bool × Bool, bits (liftPair p) = p := by decide

private lemma primitive {g : ℕ} {v : Fin g → Bool × Bool}
    (hv : v ≠ fun _ => (false, false)) : IsPrimitiveH1 g (fun i => liftPair (v i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ (false, false) at hj
  refine ⟨fun i => if i = j then (if (v j).1 then (0, 1) else (-1, 0)) else (0, 0), ?_⟩
  unfold genusOmega
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    generalize v j = t at hj ⊢
    rcases t with ⟨_ | _, _ | _⟩
    · exact (hj rfl).elim
    all_goals decide
  · intro i _ hi
    simp [hi]
  · intro hj'
    exact (hj' (Finset.mem_univ _)).elim

end TorusReduction

open TorusReduction

theorem OMA.solution : type_of% @OMA.S_mo_325529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hg
    obtain ⟨q, hq, hp⟩ := reduceGcd a b hg
    apply (splitPath hp).trans
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact .refl
    · exact finishRow 0
    · exact finishRow 1
  · rintro ⟨a, b⟩ hg
    exact reduceGcd a b hg
  · intro S hS
    let T : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
    have hsub : T ⊆ S.image bits := by
      intro v hv
      have hg : Int.gcd (liftPair v).1 (liftPair v).2 = 1 := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> decide
      obtain ⟨q, hq, hp⟩ := hS (liftPair v) hg
      exact Finset.mem_image.mpr ⟨q, hq, (torusBits hp).trans (bits_lift v)⟩
    calc
      3 = T.card := by decide
      _ ≤ (S.image bits).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  · intro g S hS
    classical
    let f : (Fin g → ℤ × ℤ) → Fin g → Bool × Bool := fun p i => bits (p i)
    let T : Finset (Fin g → Bool × Bool) := Finset.univ.erase (fun _ => (false, false))
    have hsub : T ⊆ S.image f := by
      intro v hv
      obtain ⟨q, hq, hp⟩ := hS _ (primitive (Finset.mem_erase.mp hv).1)
      refine Finset.mem_image.mpr ⟨q, hq, ?_⟩
      exact funext fun i => (genusBits hp i).trans (bits_lift (v i))
    calc
      2 ^ (2 * g) - 1 = T.card := by
        unfold T
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_mul]
        rfl
      _ ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
