import OMAStatements.S_arxiv_2609_32065

namespace OMA.S_arxiv_2609_32065_proof

open OMA.S_arxiv_2609_32065

private def slice {r : ℕ} (S : Finset (Fin r × Fin 4)) (j : Fin r) : Finset (Fin 4) :=
  Finset.univ.filter (fun k => (j, k) ∈ S)

private def unslice {r : ℕ} (g : Fin r → Finset (Fin 4)) : Finset (Fin r × Fin 4) :=
  Finset.univ.filter (fun p => p.2 ∈ g p.1)

private lemma slice_unslice {r : ℕ} (g : Fin r → Finset (Fin 4)) : slice (unslice g) = g := by
  ext j k
  simp [slice, unslice]

private lemma unslice_slice {r : ℕ} (S : Finset (Fin r × Fin 4)) : unslice (slice S) = S := by
  ext ⟨j, k⟩
  simp [slice, unslice]

private lemma mem_image_act_iff {r : ℕ} (f : Fin 4 → Fin 4) (S : Finset (Fin r × Fin 4))
    (j : Fin r) (k : Fin 4) :
    (j, k) ∈ S.image (fun p => (p.1, f p.2)) ↔ k ∈ (slice S j).image f := by
  simp only [Finset.mem_image, slice, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨j', k', hmem, hpair⟩
    have hj : j' = j := congrArg Prod.fst hpair
    have hk : f k' = k := congrArg Prod.snd hpair
    subst hj
    exact ⟨k', hmem, hk⟩
  · rintro ⟨k', hmem, hk⟩
    exact ⟨j, k', hmem, Prod.ext rfl hk⟩

private lemma image_act_eq_self_iff {r : ℕ} (f : Fin 4 → Fin 4) (S : Finset (Fin r × Fin 4)) :
    S.image (fun p => (p.1, f p.2)) = S ↔ ∀ j : Fin r, (slice S j).image f = slice S j := by
  simp only [Finset.ext_iff, Prod.forall, mem_image_act_iff]
  constructor
  · intro h j k
    simpa [slice] using h j k
  · intro h j k
    simpa [slice] using h j k

private def equivSubtype {r : ℕ} (P : Finset (Fin 4) → Prop) :
    { S : Finset (Fin r × Fin 4) // ∀ j, P (slice S j) } ≃ (Fin r → { T : Finset (Fin 4) // P T }) where
  toFun S j := ⟨slice S.1 j, S.2 j⟩
  invFun g := ⟨unslice (fun j => (g j).1), fun j => by rw [slice_unslice]; exact (g j).2⟩
  left_inv S := Subtype.ext (unslice_slice S.1)
  right_inv g := funext fun j => Subtype.ext (by simp [slice_unslice])

private lemma card_filter_eq_pow {r : ℕ} (P : Finset (Fin 4) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => ∀ j, P (slice S j))).card =
      (Fintype.card { T : Finset (Fin 4) // P T }) ^ r := by
  have h1 :
      ((Finset.univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => ∀ j, P (slice S j))).card =
        Fintype.card { S : Finset (Fin r × Fin 4) // ∀ j, P (slice S j) } := by
    rw [← Fintype.card_subtype]
  rw [h1, Fintype.card_congr (equivSubtype P), Fintype.card_fun, Fintype.card_fin]

private lemma card_tPos_stable :
    Fintype.card { T : Finset (Fin 4) // T.image tPos = T } = 4 := by
  decide

private lemma card_rtPos_stable :
    Fintype.card { T : Finset (Fin 4) // T.image rtPos = T } = 4 := by
  decide

private lemma card_both_stable :
    Fintype.card { T : Finset (Fin 4) // T.image tPos = T ∧ T.image rtPos = T } = 2 := by
  decide

private lemma main_proof (r : ℕ) :
    ((Finset.univ : Finset (Finset (Fin r × Fin 4))).filter (fun S =>
      S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S))).card = 2 * 4 ^ r - 2 ^ r - 1 := by
  let U : Finset (Finset (Fin r × Fin 4)) := Finset.univ
  let A : Finset (Finset (Fin r × Fin 4)) := U.filter (fun S => S.image tAct = S)
  let B : Finset (Finset (Fin r × Fin 4)) := U.filter (fun S => S.image rtAct = S)
  have hfilter :
      U.filter (fun S => S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S)) = (A ∪ B).erase ∅ := by
    ext S
    simp [U, A, B, Finset.nonempty_iff_ne_empty]
  have hempty : (∅ : Finset (Fin r × Fin 4)) ∈ A ∪ B := by
    simp [U, A]
  have hA : A.card = 4 ^ r := by
    have hA_eq : A = U.filter (fun S => ∀ j, (slice S j).image tPos = slice S j) := by
      ext S
      simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact image_act_eq_self_iff tPos S
    rw [hA_eq, card_filter_eq_pow (fun T => T.image tPos = T), card_tPos_stable]
  have hB : B.card = 4 ^ r := by
    have hB_eq : B = U.filter (fun S => ∀ j, (slice S j).image rtPos = slice S j) := by
      ext S
      simp only [B, U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact image_act_eq_self_iff rtPos S
    rw [hB_eq, card_filter_eq_pow (fun T => T.image rtPos = T), card_rtPos_stable]
  have hAB : (A ∩ B).card = 2 ^ r := by
    have hAB_eq :
        A ∩ B = U.filter (fun S => ∀ j, (slice S j).image tPos = slice S j ∧ (slice S j).image rtPos = slice S j) := by
      ext S
      simp only [A, B, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      change (S.image (fun p => (p.1, tPos p.2)) = S ∧ S.image (fun p => (p.1, rtPos p.2)) = S) ↔ _
      rw [image_act_eq_self_iff tPos S, image_act_eq_self_iff rtPos S, forall_and]
    rw [hAB_eq, card_filter_eq_pow (fun T => T.image tPos = T ∧ T.image rtPos = T), card_both_stable]
  have hunion := Finset.card_union_add_card_inter A B
  rw [hfilter, Finset.card_erase_of_mem hempty]
  omega

end OMA.S_arxiv_2609_32065_proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main :=
  OMA.S_arxiv_2609_32065_proof.main_proof
