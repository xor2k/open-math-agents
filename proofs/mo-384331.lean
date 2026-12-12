import OMAStatements.S_mo_384331
import Mathlib.Data.Finset.Prod

open OMA.S_mo_384331 Finset

namespace JohnsonHelpers

variable {n : ℕ}

lemma pairInter {S : Finset (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∉ S) :
    S ∩ {a, b} = {a} := by
  ext x
  simp only [mem_inter, mem_insert, mem_singleton]
  grind

lemma outside {S T : Vertex n} (h : S ≠ T) : ∃ a ∈ S.val, a ∉ T.val := by
  apply Finset.not_subset.mp
  intro hs
  exact h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [S.property, T.property])))

lemma degree (S : Vertex n) : (johnsonGraph n).degree S = 2 * (n - 2) := by
  let P := S.val ×ˢ (univ \ S.val)
  have memP (p : Fin n × Fin n) : p ∈ P ↔ p.1 ∈ S.val ∧ p.2 ∉ S.val := by
    simp [P]
  have distinct (p : Fin n × Fin n) (hp : p ∈ P) : p.1 ≠ p.2 := by
    obtain ⟨ha, hb⟩ := (memP p).mp hp
    exact fun e => hb (e ▸ ha)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  suffices h : P.card = ((johnsonGraph n).neighborFinset S).card by
    rw [← h]
    unfold P
    rw [card_product, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      S.property]
  refine card_bij (fun p hp => ⟨{p.1, p.2}, card_pair (distinct p hp)⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := (memP p).mp hp
    rw [SimpleGraph.mem_neighborFinset]
    change (S.val ∩ {p.1, p.2}).card = 1
    rw [pairInter ha hb, card_singleton]
  · intro p hp q hq he
    obtain ⟨ha, hb⟩ := (memP p).mp hp
    obtain ⟨hc, hd⟩ := (memP q).mp hq
    have e : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := congrArg Subtype.val he
    have h₁ : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← e]; simp
    have h₂ : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (fun h => hd (h ▸ ha)))
      (h₂.resolve_left (fun h => hb (h.symm ▸ hc)))
  · intro T hT
    rw [SimpleGraph.mem_neighborFinset] at hT
    change (S.val ∩ T.val).card = 1 at hT
    have hd : (T.val \ S.val).card = 1 := by rw [card_sdiff, hT, T.property]
    obtain ⟨a, ha⟩ := card_eq_one.mp hT
    obtain ⟨b, hb⟩ := card_eq_one.mp hd
    have ha' : a ∈ S.val ∩ T.val := by simp [ha]
    have hb' : b ∈ T.val \ S.val := by simp [hb]
    refine ⟨(a, b), (memP _).mpr ⟨(mem_inter.mp ha').1, (mem_sdiff.mp hb').2⟩, ?_⟩
    apply Subtype.ext
    change ({a, b} : Finset (Fin n)) = T.val
    have e := sdiff_union_inter T.val S.val
    rw [inter_comm, ha, hb, union_comm] at e
    simpa using e

end JohnsonHelpers

open JohnsonHelpers

theorem OMA.solution : type_of% @OMA.S_mo_384331.main := by
  intro n
  refine ⟨?_, JohnsonHelpers.degree, ?_⟩
  · calc
      Fintype.card (Vertex n) = (powersetCard 2 (univ : Finset (Fin n))).card :=
        Fintype.card_of_subtype _ (fun _ => mem_powersetCard_univ)
      _ = Nat.choose n 2 := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro _ S T h
    obtain ⟨a, ha, hat⟩ := outside h
    obtain ⟨b, hb, hbs⟩ := outside (Ne.symm h)
    have hab : a ≠ b := fun e => hbs (e ▸ ha)
    let U : Vertex n := ⟨{a, b}, card_pair hab⟩
    have hSU : (johnsonGraph n).Adj S U := by
      change (S.val ∩ {a, b}).card = 1
      rw [pairInter ha hbs, card_singleton]
    have hUT : (johnsonGraph n).Adj U T := by
      change (({a, b} : Finset (Fin n)) ∩ T.val).card = 1
      rw [inter_comm, pair_comm, pairInter hb hat, card_singleton]
    exact ⟨.cons hSU (.cons hUT .nil), le_rfl⟩
