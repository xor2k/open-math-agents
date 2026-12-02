import OMAStatements.S_mo_428596
import Mathlib

namespace OMA.S_mo_428596_aux
open OMA.S_mo_428596

abbrev Q := QuaternionGroup 2

def inS (x y g : Q) : Bool := decide (g = x ∨ g = x⁻¹ ∨ g = y ∨ g = y⁻¹)

def col (x y g : Q) : Bool := !(inS x y (x⁻¹ * g))

lemma fin_check : ∀ x y : Q, x ^ 4 = 1 → x ^ 2 ≠ 1 → y ^ 4 = 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    (∀ g h : Q, (g ≠ h ∧ (inS x y (g⁻¹ * h) = true ∨ inS x y (h⁻¹ * g) = true)) ↔ col x y g ≠ col x y h) ∧
    (Finset.univ.filter (fun g => col x y g = true)).card = 4 ∧
    (Finset.univ.filter (fun g => col x y g = false)).card = 4 := by
  decide +kernel

lemma adj_iff (x y g h : Q) : (cayley x y).Adj g h ↔ (g ≠ h ∧ (inS x y (g⁻¹ * h) = true ∨ inS x y (h⁻¹ * g) = true)) := by
  simp [cayley, SimpleGraph.fromRel_adj, inS, or_comm, or_left_comm, or_assoc]

lemma iso_exists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (h1 : ∀ g h : V, G.Adj g h ↔ c g ≠ c h)
    (h2 : (Finset.univ.filter (fun g => c g = true)).card = 4)
    (h3 : (Finset.univ.filter (fun g => c g = false)).card = 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  classical
  have hT : Fintype.card {a // c a = true} = 4 := by
    rw [Fintype.card_subtype]; exact h2
  have hF : Fintype.card {a // ¬ c a = true} = 4 := by
    rw [Fintype.card_subtype]; simpa using h3
  let e : V ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.sumCompl (fun a => c a = true)).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hT) (Fintype.equivFinOfCardEq hF))
  have hl : ∀ v, (e v).isLeft = true ↔ c v = true := by
    intro v
    by_cases hv : c v = true
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hv, hv]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hv, hv]
  have hr : ∀ v, (e v).isRight = !(c v) := by
    intro v
    have := hl v
    rcases hev : e v with z | z <;> rw [hev] at this <;> simp_all
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [completeBipartiteGraph_adj, h1]
  have ha := hl a
  have hb := hl b
  have ha' := hr a
  have hb' := hr b
  cases hca : c a <;> cases hcb : c b <;> simp_all
end OMA.S_mo_428596_aux

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy4 : y ^ 4 = 1 := hy ▸ pow_orderOf_eq_one y
  have hx2 : x ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by rw [hx]; norm_num)
  have hy2 : y ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by rw [hy]; norm_num)
  obtain ⟨k1, k2, k3⟩ := OMA.S_mo_428596_aux.fin_check x y hx4 hx2 hy4 hy2 hyx hyx'
  exact OMA.S_mo_428596_aux.iso_exists _ (OMA.S_mo_428596_aux.col x y)
    (fun g h => (OMA.S_mo_428596_aux.adj_iff x y g h).trans (k1 g h)) k2 k3
