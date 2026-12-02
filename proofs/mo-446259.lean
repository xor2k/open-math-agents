import OMAStatements.S_mo_446259
import Mathlib

namespace OMAH446259
open OMA.S_mo_446259 Finset

theorem before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {a b c : Fin n}
    (h1 : before p a b) (h2 : before p b c) : before p a c :=
  ⟨lt_trans h1.1 h2.1, fun q hq => lt_trans (h1.2 q hq) (h2.2 q hq)⟩

noncomputable def L {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) : Fin n → ℕ :=
  (wellFounded_lt (α := Fin n)).fix (fun v IH =>
    1 + (univ.filter (fun u => before p u v)).attach.sup
      (fun u => IH u.1 (mem_filter.1 u.2).2.1))

theorem L_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    L p v = 1 + (univ.filter (fun u => before p u v)).sup (L p) := by
  unfold L
  rw [WellFounded.fix_eq]
  congr 1
  exact Finset.sup_attach _ _

theorem chain_le {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ (rest : List (Fin n)) (v : Fin n), (v :: rest).Pairwise (fun v u => before p u v) →
      (v :: rest).length ≤ L p v := by
  intro rest
  induction rest with
  | nil => intro v _; rw [L_eq]; simp
  | cons w rest ih =>
    intro v h
    have hvw : before p w v := (List.pairwise_cons.1 h).1 w (by simp)
    have h' := ih w (List.pairwise_cons.1 h).2
    have hle : L p w ≤ (univ.filter (fun u => before p u v)).sup (L p) :=
      Finset.le_sup (f := L p) (mem_filter.2 ⟨mem_univ _, hvw⟩)
    rw [L_eq p v]
    simp only [List.length_cons] at h' ⊢
    omega

theorem chain_exists {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    ∃ rest : List (Fin n), (v :: rest).Pairwise (fun v u => before p u v) ∧
      (v :: rest).length = L p v := by
  induction v using (wellFounded_lt (α := Fin n)).induction with
  | _ v IH =>
  by_cases hs : (univ.filter (fun u => before p u v)).Nonempty
  · obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup _ hs (L p)
    have hbu : before p u v := (mem_filter.1 hu).2
    obtain ⟨rest, hr, hl⟩ := IH u hbu.1
    refine ⟨u :: rest, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨?_, hr⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hbu
      · exact before_trans ((List.pairwise_cons.1 hr).1 w hw) hbu
    · rw [L_eq p v, hmax, ← hl]; simp; omega
  · refine ⟨[], by simp, ?_⟩
    rw [L_eq p v, Finset.not_nonempty_iff_eq_empty.1 hs]; simp

end OMAH446259

open OMAH446259 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨L p, L_eq p, ?_⟩
  have hall : ∀ t : List (Fin n), t.Pairwise (fun v u => OMA.S_mo_446259.before p u v) →
      t.length ≤ univ.sup (L p) := by
    intro t ht
    cases t with
    | nil => simp
    | cons v rest => exact (chain_le p rest v ht).trans (Finset.le_sup (f := L p) (mem_univ v))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[], by simp, by simp, fun t ht => ?_⟩
    simpa using hall t ht
  · have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup _ hne (L p)
    obtain ⟨rest, hr, hl⟩ := chain_exists p v
    refine ⟨v :: rest, hr, by rw [hl, hv], fun t ht => ?_⟩
    rw [hl, ← hv]; exact hall t ht
