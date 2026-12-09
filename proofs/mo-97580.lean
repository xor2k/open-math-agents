import OMAStatements.S_mo_97580
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_97580

lemma up_lem (l : List Bool) : ∀ (k : Nat) (h : Int), 0 ≤ h →
    (IsGradedInterval (List.replicate k true ++ l) h ↔ IsGradedInterval l (h + k)) := by
  intro k
  induction k with
  | zero => intro h _; simp
  | succ k ih =>
    intro h hh
    simp only [List.replicate_succ, List.cons_append, IsGradedInterval]
    rw [ih (h + 1) (by omega)]
    have : h + 1 + (k : Int) = h + ((k + 1 : Nat) : Int) := by push_cast; ring
    rw [this]
    simp [hh]

lemma down_lem (l : List Bool) : ∀ (k : Nat) (h : Int), (k : Int) ≤ h →
    (IsGradedInterval (List.replicate k false ++ l) h ↔ IsGradedInterval l (h - k)) := by
  intro k
  induction k with
  | zero => intro h _; simp
  | succ k ih =>
    intro h hh
    simp only [List.replicate_succ, List.cons_append, IsGradedInterval]
    rw [ih (h - 1) (by push_cast at hh; omega)]
    have : h - 1 - (k : Int) = h - ((k + 1 : Nat) : Int) := by push_cast; ring
    rw [this]
    constructor
    · exact fun x => x.2
    · intro x; exact ⟨by push_cast at hh; omega, x⟩

lemma aux_valid : ∀ (mid : List (Nat × Nat)) (prev last : Nat),
    ValidDoubleSeqAux prev mid last → IsGradedInterval (expandDoubleSeqAux prev mid last) prev := by
  intro mid
  induction mid with
  | nil =>
    intro prev last hv
    simp only [ValidDoubleSeqAux] at hv
    simp only [expandDoubleSeqAux]
    rw [up_lem _ _ _ (by omega)]
    have e : (prev : Int) + ((last - prev : Nat) : Int) = last := by omega
    rw [e]
    have hd := down_lem [] last (last : Int) (le_refl _)
    rw [List.append_nil] at hd
    rw [hd]
    simp [IsGradedInterval]
  | cons pv rest ih =>
    obtain ⟨p, v⟩ := pv
    intro prev last hv
    simp only [ValidDoubleSeqAux] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    simp only [expandDoubleSeqAux, List.append_assoc]
    rw [up_lem _ _ _ (by omega)]
    have e : (prev : Int) + ((p - prev : Nat) : Int) = p := by omega
    rw [e, down_lem _ _ _ (by omega)]
    have e2 : (p : Int) - ((p - v : Nat) : Int) = v := by omega
    rw [e2]
    exact ih v last h3

lemma aux_len : ∀ (mid : List (Nat × Nat)) (prev last acc : Nat),
    ValidDoubleSeqAux prev mid last →
    (expandDoubleSeqAux prev mid last).length + prev + 2 * acc =
      2 * (mid.foldl (fun acc pv => acc + pv.1 - pv.2) acc + last) := by
  intro mid
  induction mid with
  | nil =>
    intro prev last acc hv
    simp only [ValidDoubleSeqAux] at hv
    simp only [expandDoubleSeqAux, List.length_append, List.length_replicate, List.foldl_nil]
    omega
  | cons pv rest ih =>
    obtain ⟨p, v⟩ := pv
    intro prev last acc hv
    simp only [ValidDoubleSeqAux] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have := ih v last (acc + p - v) h3
    simp only [expandDoubleSeqAux, List.length_append, List.length_replicate, List.foldl_cons]
    omega

lemma simplex_valid : ∀ n, IsGradedInterval (simplexSteps n) 0 := by
  intro n
  induction n with
  | zero => simp [simplexSteps, IsGradedInterval]
  | succ n ih =>
    show 0 ≤ (0 : Int) ∧ 0 ≤ (0 : Int) + 1 - 1 ∧ IsGradedInterval (simplexSteps n) ((0 : Int) + 1 - 1)
    have : (0 : Int) + 1 - 1 = 0 := by norm_num
    rw [this]
    exact ⟨le_refl _, le_refl _, ih⟩

lemma simplex_len : ∀ n, (simplexSteps n).length = 2 * n := by
  intro n
  induction n with
  | zero => simp [simplexSteps]
  | succ n ih => simp [simplexSteps, ih]; omega

noncomputable def faceEquiv (n : Nat) : SimplexFace n ≃ Fin (n + 1) := by
  classical
  let F : Fin (n + 1) → SimplexFace n := fun i => ⟨i.succAbove, Fin.strictMono_succAbove i⟩
  have hb : Function.Bijective F := by
    constructor
    · intro i j hij
      have hm : i.succAbove = j.succAbove := congrArg SimplexFace.map hij
      by_contra ne
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := i) (y := j) ne
      apply Fin.succAbove_ne i z
      rw [hm]; exact hz
    · intro f
      have hsm : StrictMono f.map := fun i j h => f.strictMono i j h
      have hinj : Function.Injective f.map := hsm.injective
      have hc : (Finset.univ.image f.map)ᶜ.card = 1 := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ hinj]
        simp
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      refine ⟨i, ?_⟩
      have hr : Set.range i.succAbove = Set.range f.map := by
        rw [Fin.range_succAbove]
        ext x
        have hxiff : x ∈ (Finset.univ.image f.map)ᶜ ↔ x = i := by rw [hi]; simp
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · intro hx
          by_contra hcon
          apply hx
          apply hxiff.mp
          simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
          exact hcon
        · rintro ⟨y, rfl⟩ hx
          have h5 := hxiff.mpr hx
          simp at h5
      have hh := ((Fin.strictMono_succAbove i).range_inj hsm).mp hr
      cases f with
      | mk fm fs =>
        have hh' : i.succAbove = fm := hh
        subst hh'
        rfl
  exact (Equiv.ofBijective F hb).symm

lemma drop_len : ∀ (l : List Bool) (i : Nat), i < l.length → (dropAt i l).length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => simp [dropAt]
    | succ i =>
      simp only [List.length_cons] at h
      have := ih i (by omega)
      simp [dropAt, this] <;> omega

lemma drop_iff : ∀ (l : List Bool) (k : Nat) (h : Int), l[k]? = some true → l[k+1]? = some true →
    l[k+2]? = some false → l[k+3]? = some false →
    (IsGradedInterval (dropAt (k+1) (dropAt (k+2) l)) h ↔ IsGradedInterval l h) := by
  intro l
  induction l with
  | nil => intro k h h0; simp at h0
  | cons x xs ih =>
    intro k h h0 h1 h2 h3
    cases k with
    | zero =>
      rcases xs with _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩ <;> simp at h0 h1 h2 h3
      subst h0 h1 h2 h3
      show IsGradedInterval (true :: false :: rest) h ↔
        IsGradedInterval (true :: true :: false :: false :: rest) h
      simp only [IsGradedInterval]
      have e : h + 1 + 1 - 1 - 1 = h := by omega
      have e2 : h + 1 - 1 = h := by omega
      rw [e, e2]
      constructor
      · rintro ⟨a, b, r⟩
        exact ⟨a, by omega, by omega, b, r⟩
      · rintro ⟨a, -, -, b, r⟩
        exact ⟨a, b, r⟩
    | succ k =>
      have h0' : xs[k]? = some true := by simpa using h0
      have h1' : xs[k+1]? = some true := by simpa using h1
      have h2' : xs[k+2]? = some false := by simpa using h2
      have h3' : xs[k+3]? = some false := by simpa using h3
      show IsGradedInterval (x :: dropAt (k+1) (dropAt (k+2) xs)) h ↔ IsGradedInterval (x :: xs) h
      cases x
      · simp only [IsGradedInterval]
        exact and_congr_right fun _ => ih k (h - 1) h0' h1' h2' h3'
      · simp only [IsGradedInterval]
        exact and_congr_right fun _ => ih k (h + 1) h0' h1' h2' h3'

end OMA_Helpers

open OMA_Helpers OMA.S_mo_97580 in
theorem OMA.solution : type_of% @OMA.S_mo_97580.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨aux_valid s.mid 0 s.lastPeak hs, ?_⟩
    have := aux_len s.mid 0 s.lastPeak 0 hs
    simp only [expandDoubleSeq, doubleSeqDim]
    omega
  · intro n
    exact ⟨simplex_valid n, simplex_len n, ⟨faceEquiv n⟩⟩
  · intro n g k hk h0 h1 h2 h3
    refine ⟨(drop_iff g.steps k 0 h0 h1 h2 h3).2 g.valid, ?_⟩
    have l1 := drop_len g.steps (k+2) (by omega)
    have l2 := drop_len (dropAt (k+2) g.steps) (k+1) (by omega)
    have := g.len_eq
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ValidDoubleSeq, zigzag2, ValidDoubleSeqAux]
    · decide
    · simp [ValidDoubleSeq, doubleFork2, ValidDoubleSeqAux]
    · decide
    · decide
    · decide
