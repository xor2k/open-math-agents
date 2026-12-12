import OMAStatements.S_mo_456214
import Mathlib

open OMA.S_mo_456214

namespace Cellular

variable {G : GroupData} {A : AbData}

lemma inverse_unique (x y : G.Carrier) (e : G.mul x y = G.one) :
    G.inv x = y := by
  rw [← G.mul_one (G.inv x), ← e, ← G.mul_assoc, G.inv_mul, G.one_mul]

lemma twice (x : G.Carrier) : G.inv (G.inv x) = x :=
  inverse_unique _ _ (G.inv_mul x)

lemma reverse_mul (x y : G.Carrier) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply inverse_unique
  rw [G.mul_assoc, ← G.mul_assoc y, G.mul_inv, G.one_mul, G.mul_inv]

lemma flip_support {f : G.Carrier → A.Carrier} (hf : HasFinSupp G A f) :
    HasFinSupp G A (fun h => f (G.inv h)) := by
  obtain ⟨s, hs⟩ := hf
  exact ⟨s.map G.inv, fun h hn => hs _ fun hm =>
    hn (List.mem_map.mpr ⟨_, hm, twice h⟩)⟩

lemma smul_zero (A : AbData) (z : Int) : abZsmul A z A.zero = A.zero := by
  have hn (n : Nat) : abNsmul A n A.zero = A.zero := by
    induction n with
    | zero => rfl
    | succ n ih => rw [abNsmul, A.zero_add, ih]
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  cases z <;> simp only [abZsmul, hn, h]

lemma support_zero (G : GroupData) (A : AbData) :
    HasFinSupp G A (fun _ => A.zero) :=
  ⟨[], fun _ _ => rfl⟩

lemma support_add {f g : G.Carrier → A.Carrier}
    (hf : HasFinSupp G A f) (hg : HasFinSupp G A g) :
    HasFinSupp G A (fun x => A.add (f x) (g x)) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ++ t, fun x hx => ?_⟩
  simp only [List.mem_append, not_or] at hx
  dsimp only
  rw [hs x hx.1, ht x hx.2, A.zero_add]

lemma support_list (f : G.Carrier → A.Carrier) (hf : HasFinSupp G A f)
    (l : List (G.Carrier × Int)) :
    HasFinSupp G A (fun h => abListSum A (l.map (fun p =>
      abZsmul A p.2 (indLeftAct G A p.1 f h)))) := by
  induction l with
  | nil => exact support_zero G A
  | cons p l ih =>
    simp only [List.map_cons, abListSum]
    refine support_add ?_ ih
    obtain ⟨s, hs⟩ := hf
    refine ⟨s.map (G.mul p.1), fun h hn => ?_⟩
    dsimp only [indLeftAct]
    rw [hs, smul_zero]
    intro hm
    apply hn
    exact List.mem_map.mpr ⟨_, hm, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩

lemma support_fin {m : Nat} (f : Fin m → G.Carrier → A.Carrier)
    (hf : ∀ i, HasFinSupp G A (f i)) :
    HasFinSupp G A (fun h => abFinSum A (fun i => f i h)) := by
  induction m with
  | zero => exact support_zero G A
  | succ m ih =>
    simp only [abFinSum]
    exact support_add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

def ZG : GroupData :=
  ⟨Int, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_neg_cancel, neg_add_cancel⟩

def ZA : AbData :=
  ⟨Int, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩

def line : FreeCocompactComplex ZG where
  rk n := if n < 2 then 1 else 0
  bdry _ _ _ := [((1 : Int), 1), ((0 : Int), -1)]

lemma vanish (f : Int → Int) (s : List Int) (hs : ∀ x, x ∉ s → f x = 0)
    (step : ∀ x, f (x + 1) = f x) (x : Int) : f x = 0 := by
  have bound : ∃ b : Int, ∀ y ∈ s, y ≤ b := by
    clear hs
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons a t ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max a b, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_max_left _ _
      · exact (hb y hy).trans (le_max_right _ _)
  obtain ⟨b, hb⟩ := bound
  have shift (n : Nat) : f (x + n) = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, step, ih]
  rw [← shift (b - x + 1).toNat]
  apply hs
  intro hy
  have := hb _ hy
  omega

end Cellular

open Cellular

theorem OMA.solution : type_of% @OMA.S_mo_456214.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G A X n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ
      choose s hs using fun i => flip_support (φ i).property
      refine ⟨(List.finRange (X.rk n)).flatMap s, fun h i hn => hs i h ?_⟩
      exact fun hm => hn (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hm⟩)
    · intro φ ψ e i h
      simpa only [psiMap, twice] using e (G.inv h) i
    · rintro Φ ⟨s, hs⟩
      have hf (i : Fin (X.rk n)) : HasFinSupp G A (fun h => Φ h i) :=
        ⟨s, fun h => hs h i⟩
      refine ⟨fun i => ⟨_, flip_support (hf i)⟩, ?_⟩
      intro h i
      simp only [psiMap, twice]
    · intro φ j
      exact support_fin (fun i h => abListSum A ((X.bdry n j i).map (fun p =>
        abZsmul A p.2 (indLeftAct G A p.1 (φ i).val h))))
        (fun i => support_list _ (φ i).property _)
    · intro φ h j
      simp only [cellCobdry, psiMap, homIndCobdry, indLeftAct, reverse_mul]
  · intro G A X n
    refine ⟨?_, fun _ _ e i h => e h i, fun c => ⟨fun i h => c h i, fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
    intro f a b h
    simp only [coindRightAct, reverse_mul, G.mul_assoc]
  · let : NeZero (line.rk 0) := ⟨by decide⟩
    let : NeZero (line.rk 1) := ⟨by decide⟩
    refine ⟨ZG, rfl, ZA, rfl, line, fun _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => (1 : Int), fun _ => rfl, ⟨0, by change (1 : Int) ≠ 0; decide⟩⟩
    · rintro Φ ⟨s, hs⟩ hc h i
      change Int → Fin 1 → Int at Φ
      change Fin 1 at i
      have ei : i = 0 := Subsingleton.elim _ _
      subst i
      refine vanish (fun x => Φ x 0) s (fun x => hs x 0) ?_ h
      intro x
      have e := hc x 0
      change ((Φ ((x : Int) + 1) 0 : Int) + 0 + (-((Φ ((x : Int) + 0) 0 : Int) + 0) + 0)) + 0 = 0 at e
      simpa only [add_zero, add_neg_eq_zero] using e
    · exact ⟨fun _ _ => (1 : Int), fun _ _ => rfl, ⟨(0 : Int), 0, by change (1 : Int) ≠ 0; decide⟩⟩
    · rintro c ⟨s, hs⟩ hc h j
      change Int → Fin 1 → Int at c
      change Fin 1 at j
      have ej : j = 0 := Subsingleton.elim _ _
      subst j
      refine vanish (fun x => c x 0) s (fun x => hs x 0) ?_ h
      intro x
      have e := hc (x + 1) 0
      change ((c (x + 1 + -1) 0 : Int) + 0 + (-((c (x + 1 + -0) 0 : Int) + 0) + 0)) + 0 = 0 at e
      symm
      simpa only [add_zero, add_assoc, add_neg_cancel, neg_zero, add_neg_eq_zero] using e
