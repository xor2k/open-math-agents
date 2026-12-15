import OMAStatements.S_mo_509980

open OMA.S_mo_509980 Submodule

namespace PBWProof

variable {s φ : Sizes} {R : Type} [AddCommGroup R] [Module ℂ R]
    {A : ℕ → Submodule ℂ R} {P : Product R} {d : ℕ} {g : Fin d → R} {o : OrderData d}

private lemma dim_piece {n : ℕ}
    (hA : Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) :
    Module.finrank ℂ (A n) = hilbert s φ n := by
  obtain ⟨e⟩ := hA
  rw [e.finrank_eq, Module.finrank_pi ℂ, Fintype.card_sigma]
  simp [hilbert, Fintype.card_prod]

private lemma finite_words (o : OrderData d) (n : ℕ) :
    Finite (NormalWords o n) := by
  let f : NormalWords o n → (Fin n → Fin d) :=
    fun w i => w.val.get (i.cast w.prop.1.symm)
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  apply List.ext_getElem (u.prop.1.trans v.prop.1.symm)
  intro i hu hv
  have hi := congrFun h ⟨i, u.prop.1 ▸ hu⟩
  simpa [f] using hi

private lemma word_mem (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) :
    ∀ w : List (Fin d), word P g w ∈ A w.length
  | [] => hP.1
  | x :: w => by
    simp only [word, List.length_cons]
    simpa [Nat.add_comm] using hP.2.1 1 w.length (g x) (hg x) (word P g w) (word_mem hP hg w)

private lemma word_append (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) :
    ∀ u v : List (Fin d), word P g (u ++ v) = P.mul u.length v.length (word P g u) (word P g v)
  | [], v => (hP.2.2.1 v.length (word P g v) (word_mem hP hg v)).1.symm
  | x :: u, v => by
    simp only [List.cons_append, word, List.length_append, List.length_cons,
      word_append hP hg u v]
    rw [Nat.add_comm u.length 1]
    exact (hP.2.2.2 1 u.length v.length (g x) (hg x) (word P g u) (word_mem hP hg u)
      (word P g v) (word_mem hP hg v)).symm

private lemma straighten (hP : Graded P A) (hg : ∀ x, g x ∈ A 1)
    (hQ : Quadratic P g o) (n : ℕ) (w : List (Fin d)) (hw : w.length = n) :
    word P g w ∈ span ℂ (Set.range (evalNormal P g o n)) := by
  induction w using (measure o.rank).wf.induction with
  | h w ih =>
    by_cases hn : OMA.S_mo_509980.Normal o w
    · exact subset_span ⟨⟨w, hw, hn⟩, rfl⟩
    unfold OMA.S_mo_509980.Normal at hn
    push Not at hn
    obtain ⟨a, b, x, y, rfl, hxy⟩ := hn
    let f : R →ₗ[ℂ] R :=
      ((P.mul (a.length + 2) b.length).flip (word P g b)).comp
        (P.mul a.length 2 (word P g a))
    have hf (u : List (Fin d)) (hu : u.length = 2) :
        f (word P g u) = word P g (a ++ u ++ b) := by
      simp only [f, LinearMap.comp_apply, LinearMap.flip_apply]
      rw [word_append hP hg (a ++ u) b, word_append hP hg a u, List.length_append, hu]
    rw [← hf [x, y] rfl, ← Submodule.mem_comap]
    refine (span_le.mpr ?_) (hQ x y hxy)
    rintro _ ⟨v, ⟨hv, _, hr⟩, rfl⟩
    change f (word P g v) ∈ span ℂ (Set.range (evalNormal P g o n))
    rw [hf v hv]
    apply ih (a ++ v ++ b)
    · exact o.compat a b v [x, y] hv hr
    · simpa only [List.length_append, hv, show [x, y].length = 2 from rfl] using hw

private lemma normal_le (P : Product R) (g : Fin d → R) (o : OrderData d) (n : ℕ) :
    span ℂ (Set.range (evalNormal P g o n)) ≤ span ℂ (word P g '' {w | w.length = n}) := by
  apply span_mono
  rintro _ ⟨w, rfl⟩
  exact ⟨w.val, w.prop.1, rfl⟩

private lemma card_iff {n : ℕ} (hA : Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ)))
    (hs : span ℂ (Set.range (evalNormal P g o n)) = A n) :
    LinearIndependent ℂ (evalNormal P g o n) ↔ Nat.card (NormalWords o n) = hilbert s φ n := by
  have : Finite (NormalWords o n) := finite_words o n
  let : Fintype (NormalWords o n) := Fintype.ofFinite _
  rw [linearIndependent_iff_card_eq_finrank_span, Nat.card_eq_fintype_card]
  change (Fintype.card (NormalWords o n) =
    Module.finrank ℂ (span ℂ (Set.range (evalNormal P g o n)))) ↔ _
  rw [hs, dim_piece hA]

private lemma pbw_iff (hA : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ)))
    (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (o : OrderData d) :
    PBW P A g o ↔ Quadratic P g o ∧ Generated P A g ∧
      ∀ n, Nat.card (NormalWords o n) = hilbert s φ n := by
  constructor
  · rintro ⟨hQ, hb⟩
    refine ⟨hQ, ?_, fun n => (card_iff (hA n) (hb n).2).mp (hb n).1⟩
    intro n
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact hw ▸ word_mem hP hg w
    · rw [← (hb n).2]
      exact normal_le P g o n
  · rintro ⟨hQ, hGen, hc⟩
    refine ⟨hQ, fun n => ?_⟩
    have hs : span ℂ (Set.range (evalNormal P g o n)) = A n := by
      rw [← hGen n]
      refine le_antisymm (normal_le P g o n) (span_le.mpr ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact straighten hP hg hQ n w hw
    exact ⟨(card_iff (hA n) hs).mpr (hc n), hs⟩

private lemma coeff_assoc (t i j k : ℕ) :
    coeff t i j * coeff t (i + j) k = coeff t j k * coeff t i (j + k) := by
  unfold coeff
  split_ifs <;> first | rfl | omega | simp

private lemma cut_mul (P : Product R) (t i j : ℕ) :
    (cut P t).mul i j = coeff t i j • P.mul i j := by
  simp only [cut, coeff]
  split_ifs <;> simp

private lemma graded_cut (hP : Graded P A) (t : ℕ) : Graded (cut P t) A := by
  refine ⟨hP.1, ?_, ?_, ?_⟩
  · intro i j x hx y hy
    rw [cut_mul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact (A (i+j)).smul_mem _ (hP.2.1 i j x hx y hy)
  · intro i x hx
    simpa [cut] using hP.2.2.1 i x hx
  · intro i j k x hx y hy z hz
    simp only [cut_mul, LinearMap.smul_apply, map_smul, smul_smul]
    rw [coeff_assoc t i j k, hP.2.2.2 i j k x hx y hy z hz]

private lemma word_cut (P : Product R) {t : ℕ} (g : Fin d → R)
    (w : List (Fin d)) (hw : w.length ≤ t) :
    word (cut P t) g w = word P g w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at hw
    have h : 1 + w.length ≤ t := by omega
    rw [word, word, ih (by omega)]
    simp [cut, h]

private lemma quadratic_cut (P : Product R) {t : ℕ} (ht : 2 ≤ t)
    (g : Fin d → R) (o : OrderData d) :
    Quadratic (cut P t) g o ↔ Quadratic P g o := by
  unfold Quadratic
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have he : word (cut P t) g ''
      {v | v.length = 2 ∧ OMA.S_mo_509980.Normal o v ∧ o.rank v < o.rank [x,y]} =
      word P g '' {v | v.length = 2 ∧ OMA.S_mo_509980.Normal o v ∧ o.rank v < o.rank [x,y]} :=
    Set.image_congr fun v hv => word_cut P g v (hv.1.trans_le ht)
  rw [he, word_cut P g [x,y] ht]

private lemma cut_span_bot (P : Product R) {t : ℕ} (ht : 2 ≤ t) (g : Fin d → R) :
    span ℂ (word (cut P t) g '' {w | w.length = t + 1}) ≤ ⊥ := by
  rw [span_le]
  rintro _ ⟨w, hw, rfl⟩
  change w.length = t + 1 at hw
  cases w with
  | nil => simp at hw
  | cons x w =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
    have h : ¬ ((1 : ℕ) = 0 ∨ t = 0 ∨ 1 + t ≤ t) := by omega
    change word (cut P t) g (x :: w) = 0
    rw [word, hw]
    simp only [cut, if_neg h, LinearMap.zero_apply]

end PBWProof

open PBWProof

theorem OMA.solution : type_of% @OMA.S_mo_509980.main := by
  intro s φ R _ _ A hA P hP
  refine ⟨fun d g hg o => pbw_iff hA hP hg o, ?_⟩
  intro t ht hpos
  refine ⟨?_, coeff_assoc t, cut_mul P t, graded_cut hP t, rfl, ?_, ?_, ?_⟩
  · intro i
    simp [coeff]
  · intro i j hij
    simp [cut, hij]
  · exact fun d g o => quadratic_cut P ht g o
  · intro d g
    have hne : ¬ A (t + 1) ≤ ⊥ := by
      intro h
      have hd := dim_piece (hA (t + 1))
      rw [eq_bot_iff.mpr h, finrank_bot] at hd
      omega
    have hz := cut_span_bot P ht g
    constructor
    · intro hGen
      apply hne
      rwa [hGen (t + 1)] at hz
    · intro o hb
      apply hne
      rw [← (hb.2 (t + 1)).2]
      exact (normal_le (cut P t) g o (t + 1)).trans hz
