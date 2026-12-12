import OMAStatements.S_mo_188241
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.Mo188241Aux

open OMA.S_mo_188241

private theorem realizable_order_one {x : ℕ} (G : FinGroupLe x)
    (h : IsGaloisGroupOverRat G) : G.1.1 = 1 := by
  obtain ⟨K, f, a, m, hg, ⟨e⟩⟩ := h
  have hn : NeZero G.1.1 := ⟨Nat.ne_of_gt G.1.2.1⟩
  let z : Fin G.1.1 := 0
  have absorb (b : Fin G.1.1) : z * b = z := Fin.zero_mul b
  have eq_zero (b : Fin G.1.1) : b = z := by
    apply e.injective
    have hb : e z * e b = e z :=
      (e.map_mul z b).symm.trans (congrArg e (absorb b))
    have hz : e z * e z = e z :=
      (e.map_mul z z).symm.trans (congrArg e (absorb z))
    exact mul_left_cancel (hb.trans hz.symm)
  have : Subsingleton (Fin G.1.1) := ⟨fun a b => (eq_zero a).trans (eq_zero b).symm⟩
  simpa using (Nat.card_unique : Nat.card (Fin G.1.1) = 1)

private theorem galois_le_one (x : ℕ) : galoisGroupCount x ≤ 1 := by
  let f (_ : {c : GroupIsoClassLe x // ∃ G : FinGroupLe x,
    Quot.mk GroupIso G = c ∧ IsGaloisGroupOverRat G}) : Unit := ()
  have hf : Function.Injective f := by
    intro c d _
    obtain ⟨G, hG, hrG⟩ := c.2
    obtain ⟨H, hH, hrH⟩ := d.2
    apply Subtype.ext
    rw [← hG, ← hH]
    apply Quot.sound
    have : Unique (Fin G.1.1) := by rw [realizable_order_one G hrG]; infer_instance
    have : Unique (Fin H.1.1) := by rw [realizable_order_one H hrH]; infer_instance
    exact ⟨MulEquiv.ofUnique⟩
  simpa [f, galoisGroupCount] using Nat.card_le_card_of_injective f hf

private theorem finite_structures (n : ℕ) : Finite (Group (Fin n)) := by
  apply Finite.of_injective (fun g : Group (Fin n) => g.toMul.mul)
  intro g h e
  exact Group.ext e

private theorem finite_classes (x : ℕ) : Finite (GroupIsoClassLe x) := by
  have : Finite {n : ℕ // 1 ≤ n ∧ n ≤ x} :=
    Finite.of_injective (fun n => (⟨n.1, Nat.lt_succ_of_le n.2.2⟩ : Fin (x + 1)))
      (fun a b h => Subtype.ext (congrArg Fin.val h))
  have (n : {n : ℕ // 1 ≤ n ∧ n ≤ x}) : Finite (Group (Fin n.1)) := finite_structures n.1
  have : Finite (FinGroupLe x) := inferInstance
  apply Finite.of_surjective (Quot.mk GroupIso)
  intro c
  induction c using Quot.ind with
  | _ G => exact ⟨G, rfl⟩

private abbrev groupOne : Group (Fin 1) :=
  letI : One (Fin 1) := ⟨0⟩
  letI : Mul (Fin 1) := ⟨fun _ _ => 0⟩
  letI : Inv (Fin 1) := ⟨id⟩
  Group.ofLeftAxioms (fun _ _ _ => rfl) (fun _ => Subsingleton.elim _ _)
    (fun _ => rfl)

private abbrev groupTwo : Group (Fin 2) :=
  letI : One (Fin 2) := ⟨0⟩
  letI : Mul (Fin 2) := ⟨fun a b => a + b⟩
  letI : Inv (Fin 2) := ⟨id⟩
  Group.ofLeftAxioms (by decide) (by decide) (by decide)

private def order (x : ℕ) : GroupIsoClassLe x → ℕ :=
  Quot.lift (fun G : FinGroupLe x => G.1.1) fun _ _ h => by
    obtain ⟨e⟩ := h
    simpa using Nat.card_congr e.toEquiv

private theorem two_le_finite {x : ℕ} (hx : 2 ≤ x) : 2 ≤ finiteGroupCount x := by
  have := finite_classes x
  let G : FinGroupLe x := ⟨⟨1, le_rfl, by omega⟩, groupOne⟩
  let H : FinGroupLe x := ⟨⟨2, by omega, hx⟩, groupTwo⟩
  let f : Bool → GroupIsoClassLe x
    | false => Quot.mk GroupIso G
    | true => Quot.mk GroupIso H
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · have he := congrArg (order x) h
      change 1 = 2 at he
      omega
    · have he := congrArg (order x) h
      change 2 = 1 at he
      omega
    · rfl
  simpa [finiteGroupCount] using Nat.card_le_card_of_injective f hf

end OMA.Mo188241Aux

open OMA.S_mo_188241 OMA.Mo188241Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188241.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let x := max N 2
  have hlt := hN x (le_max_left N 2)
  have hnum : (galoisGroupCount x : ℝ) ≤ 1 := by exact_mod_cast galois_le_one x
  have hden : (2 : ℝ) ≤ finiteGroupCount x := by
    exact_mod_cast two_le_finite (le_max_right N 2)
  have hpos : (0 : ℝ) < finiteGroupCount x := by linarith
  have hm := (lt_div_iff₀ hpos).mp hlt
  linarith
