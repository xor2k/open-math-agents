import OMAStatements.S_mo_181578

namespace OMA.S_mo_181578

private def monIneq {n : ℕ} (p q : Mon n) : IntAffineIneq n :=
  (fun j => (p.2 j : ℤ) - (q.2 j : ℤ), q.1 - p.1)

private theorem polyMem_monIneqs {n : ℕ} (f : TropPoly n) (q : Mon n) (x : Fin n → ℝ) :
    polyMem (f.toList.map (fun p => monIneq p q)) x ↔
      ∀ p ∈ f, monEval p x ≤ monEval q x := by
  have h (p : Mon n) :
      (∑ j, ((monIneq p q).1 j : ℝ) * x j) ≤ (monIneq p q).2 ↔
        monEval p x ≤ monEval q x := by
    simp only [monIneq, Int.cast_sub, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, monEval]
    constructor <;> intro h <;> linarith
  simp only [polyMem, List.forall_mem_map, Finset.mem_toList, h]

private theorem tropEval_le_iff {n : ℕ} {f : TropPoly n} {x : Fin n → ℝ} {y : WithBot ℝ} :
    tropEval f x ≤ y ↔ ∀ m ∈ f, (monEval m x : WithBot ℝ) ≤ y :=
  Finset.sup_le_iff

-- Use one piece for each monomial of the right side that can dominate the left side.
open scoped Classical in
private noncomputable def inequalityPieces {n : ℕ} (f g : TropPoly n) :
    List (List (IntAffineIneq n)) :=
  if f = ∅ then [[]] else g.toList.map (fun q => f.toList.map (fun p => monIneq p q))

private theorem inequalityPieces_spec {n : ℕ} (f g : TropPoly n) (x : Fin n → ℝ) :
    (∃ P ∈ inequalityPieces f g, polyMem P x) ↔ tropEval f x ≤ tropEval g x := by
  classical
  by_cases hf : f = ∅
  · subst f
    simp [inequalityPieces, tropEval, polyMem]
  simp only [inequalityPieces, if_neg hf, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨P, ⟨q, hq, rfl⟩, hx⟩
    apply tropEval_le_iff.mpr
    intro p hp
    exact (WithBot.coe_le_coe.mpr ((polyMem_monIneqs f q x).mp hx p hp)).trans
      (Finset.le_sup (f := fun m => (monEval m x : WithBot ℝ)) hq)
  · intro h
    have hg : g.Nonempty := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hf
      have hp_le := tropEval_le_iff.mp h p hp
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, tropEval, Finset.sup_empty] at hp_le
      exact WithBot.not_coe_le_bot _ hp_le
    obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup g hg
      (fun m => (monEval m x : WithBot ℝ))
    change tropEval g x = _ at hmax
    rw [hmax] at h
    refine ⟨_, ⟨q, hq, rfl⟩, (polyMem_monIneqs f q x).mpr ?_⟩
    intro p hp
    exact WithBot.coe_le_coe.mp (tropEval_le_iff.mp h p hp)

private def intersectPieces {n : ℕ} (Ps Qs : List (List (IntAffineIneq n))) :
    List (List (IntAffineIneq n)) :=
  Ps.flatMap fun P => Qs.map fun Q => P ++ Q

private theorem intersectPieces_spec {n : ℕ} (Ps Qs : List (List (IntAffineIneq n)))
    (x : Fin n → ℝ) :
    (∃ R ∈ intersectPieces Ps Qs, polyMem R x) ↔
      (∃ P ∈ Ps, polyMem P x) ∧ (∃ Q ∈ Qs, polyMem Q x) := by
  have happ (P Q : List (IntAffineIneq n)) :
      polyMem (P ++ Q) x ↔ polyMem P x ∧ polyMem Q x := by
    simp only [polyMem, List.mem_append, or_imp, forall_and]
  simp only [intersectPieces, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨R, ⟨P, hP, Q, hQ, rfl⟩, hx⟩
    obtain ⟨hxP, hxQ⟩ := (happ P Q).mp hx
    exact ⟨⟨P, hP, hxP⟩, ⟨Q, hQ, hxQ⟩⟩
  · rintro ⟨⟨P, hP, hxP⟩, ⟨Q, hQ, hxQ⟩⟩
    exact ⟨P ++ Q, ⟨P, hP, Q, hQ, rfl⟩, (happ P Q).mpr ⟨hxP, hxQ⟩⟩

private noncomputable def relationPieces {n : ℕ} :
    List (TropRel n) → List (List (IntAffineIneq n))
  | [] => [[]]
  | r :: rs => intersectPieces (inequalityPieces r.1 r.2) (relationPieces rs)

private theorem relationPieces_spec {n : ℕ} (rs : List (TropRel n)) (x : Fin n → ℝ) :
    (∃ P ∈ relationPieces rs, polyMem P x) ↔
      ∀ r ∈ rs, tropEval r.1 x ≤ tropEval r.2 x := by
  induction rs with
  | nil => simp [relationPieces, polyMem]
  | cons r rs ih =>
    simp only [relationPieces, intersectPieces_spec, inequalityPieces_spec, ih,
      List.forall_mem_cons]

private noncomputable def semialgPieces {n : ℕ} :
    TropSemialg n → List (List (IntAffineIneq n))
  | .basic eqs ineqs => relationPieces (eqs ++ eqs.map Prod.swap ++ ineqs)
  | .union s t => semialgPieces s ++ semialgPieces t

private theorem semialgPieces_spec {n : ℕ} (s : TropSemialg n) (x : Fin n → ℝ) :
    x ∈ semialgSet s ↔ ∃ P ∈ semialgPieces s, polyMem P x := by
  induction s with
  | basic eqs ineqs =>
    rw [semialgPieces, relationPieces_spec]
    simp only [semialgSet, Set.mem_ofPred_eq, List.mem_append, or_imp, forall_and,
      List.forall_mem_map, Prod.fst_swap, Prod.snd_swap]
    constructor
    · rintro ⟨heq, hle⟩
      exact ⟨⟨fun r hr => (heq r hr).le, fun r hr => (heq r hr).ge⟩, hle⟩
    · rintro ⟨⟨h₁, h₂⟩, hle⟩
      exact ⟨fun r hr => le_antisymm (h₁ r hr) (h₂ r hr), hle⟩
  | union s t ihs iht =>
    simp only [semialgSet, Set.mem_union, ihs, iht, semialgPieces, List.mem_append]
    constructor
    · rintro (⟨P, hP, hx⟩ | ⟨P, hP, hx⟩)
      · exact ⟨P, Or.inl hP, hx⟩
      · exact ⟨P, Or.inr hP, hx⟩
    · rintro ⟨P, hP | hP, hx⟩
      · exact Or.inl ⟨P, hP, hx⟩
      · exact Or.inr ⟨P, hP, hx⟩

end OMA.S_mo_181578

open OMA.S_mo_181578 in
theorem OMA.solution : type_of% @OMA.S_mo_181578.main := by
  intro n s
  let Ps := semialgPieces s
  have hcover (x : Fin n → ℝ) :
      x ∈ semialgSet s ↔ ∃ i : Fin Ps.length, polyMem (Ps.get i) x :=
    (semialgPieces_spec s x).trans List.exists_mem_iff_get
  refine ⟨Fin Ps.length, inferInstance, Ps.get, hcover, ?_⟩
  intro f
  have hnonpos (x : Fin n → ℝ) :
      tropEval f x ≤ 0 ↔ ∀ m ∈ f, monEval m x ≤ 0 := by
    simp only [tropEval_le_iff, WithBot.coe_le_zero]
  constructor
  · rintro h i ⟨x, hPx, hx⟩
    exact ((hnonpos x).mpr hx).not_gt (h x ((hcover x).mpr ⟨i, hPx⟩))
  · intro h x hx
    apply lt_of_not_ge
    intro hle
    obtain ⟨i, hi⟩ := (hcover x).mp hx
    exact h i ⟨x, hi, (hnonpos x).mp hle⟩
