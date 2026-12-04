import OMAStatements.S_mo_286014

open OMA.S_mo_286014

namespace OMA.Mo286014

lemma eval_substitute {ι κ L : Type} [Lattice L] (v : κ → L) (f : ι → Word κ)
    (w : Word ι) :
    (w.substitute f).eval v = w.eval (fun i => (f i).eval v) := by
  induction w <;> simp [Word.substitute, Word.eval, *]

lemma eval_clamp_bounded {n : ℕ} {L : Type} [Lattice L] [BoundedOrder L]
    (v : Fin n → L) (i : BoundedVar n) :
    (clamp i).eval (boundedVal v) = boundedVal v i := by
  cases i with
  | none => simp [clamp, Word.eval, boundedVal]
  | some i =>
    cases i <;> simp [clamp, Word.eval, boundedVal]

end OMA.Mo286014

theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro n rels s t
  constructor
  · intro h L _ v hr
    let lo := v none ⊓ v (some none)
    let hi := v none ⊔ v (some none)
    have hle : lo ≤ hi := le_trans inf_le_left le_sup_left
    let intervalOrder : Fact (lo ≤ hi) := ⟨hle⟩
    let u (i : Fin n) : Set.Icc lo hi :=
      ⟨lo ⊔ (v (some (some i)) ⊓ hi), le_sup_left, sup_le hle inf_le_right⟩
    have hc (i : BoundedVar n) :
        ((boundedVal u i : Set.Icc lo hi) : L) = (clamp i).eval v := by
      cases i with
      | none => rfl
      | some i => cases i <;> rfl
    have he (w : Word (BoundedVar n)) :
        ((w.eval (boundedVal u) : Set.Icc lo hi) : L) = (w.substitute clamp).eval v := by
      rw [OMA.Mo286014.eval_substitute]
      induction w with
      | var i => exact hc i
      | meet a b ha hb => exact congrArg₂ (· ⊓ ·) ha hb
      | join a b ha hb => exact congrArg₂ (· ⊔ ·) ha hb
    have hb := h (Set.Icc lo hi) u (by
      intro p hp
      apply Subtype.ext
      rw [he, he]
      exact hr _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact (he s).symm.trans ((congrArg Subtype.val hb).trans (he t))
  · intro h L _ _ v hr
    have hc : (fun i : BoundedVar n => (clamp i).eval (boundedVal v)) = boundedVal v :=
      funext (OMA.Mo286014.eval_clamp_bounded v)
    have he (w : Word (BoundedVar n)) :
        (w.substitute clamp).eval (boundedVal v) = w.eval (boundedVal v) := by
      rw [OMA.Mo286014.eval_substitute, hc]
    rw [← he s, ← he t]
    apply h L (boundedVal v)
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    change (q.1.substitute clamp).eval (boundedVal v) =
      (q.2.substitute clamp).eval (boundedVal v)
    rw [he, he]
    exact hr q hq
