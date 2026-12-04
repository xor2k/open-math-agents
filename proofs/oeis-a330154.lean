import OMAStatements.S_oeis_a330154

open OMA.S_oeis_a330154

namespace A330154

lemma eligible_congr {a b : ℕ → ℕ} {i d : ℕ}
    (h : ∀ j, 0 < j → j < i → a j = b j) :
    Eligible a i d ↔ Eligible b i d := by
  constructor <;> rintro ⟨hp, hs, ht⟩ <;> refine ⟨hp, hs, ?_⟩
  · intro j hj hji
    rw [← h j hj hji]
    exact ht j hj hji
  · intro j hj hji
    rw [h j hj hji]
    exact ht j hj hji

lemma eligible_exists (a : ℕ → ℕ) (i : ℕ) : ∃ d, Eligible a i d := by
  let m := (Finset.range i).sup a
  let d := 2 * (m + 2)
  have hd : ¬ Nat.Prime d := by
    intro hp
    have hdiv : 2 ∣ d := ⟨m + 2, rfl⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> dsimp [d] at * <;> omega
  have hmd : m < d := by dsimp [d]; omega
  refine ⟨d, by omega, ?_, ?_⟩
  · rw [successor, if_neg hd]
    omega
  · intro j hj hji
    have hm : a j ≤ m := Finset.le_sup (f := a) (Finset.mem_range.mpr hji)
    refine ⟨by omega, ?_⟩
    unfold successor
    rw [if_neg hd]
    split <;> omega

noncomputable def greedy : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix fun i prev =>
    let a : ℕ → ℕ := fun j => if h : j < i then prev j h else 0
    open Classical in
    Nat.find (eligible_exists a i)

lemma greedy_least (i : ℕ) :
    IsLeast {d : ℕ | Eligible greedy i d} (greedy i) := by
  classical
  let a : ℕ → ℕ := fun j => if j < i then greedy j else 0
  have heq : greedy i = Nat.find (eligible_exists a i) := by
    unfold greedy
    rw [WellFounded.fix_eq]
    rfl
  have hcongr (d : ℕ) : Eligible a i d ↔ Eligible greedy i d :=
    eligible_congr (fun j _ hj => if_pos hj)
  rw [heq]
  exact ⟨(hcongr _).mp (Nat.find_spec (eligible_exists a i)),
    fun d hd => Nat.find_min' (eligible_exists a i) ((hcongr d).mpr hd)⟩

lemma no_backward_injection (N : ℕ) (b : ℕ → ℕ)
    (hb : ∀ k, b k < N + k) (hinj : Function.Injective b)
    (hgap : Function.Injective (fun k => N + k - b k)) : False := by
  classical
  let gap (k : ℕ) := N + k - b k
  let w (e : ℕ) := if he : ∃ k, gap k = e then Classical.choose he else 0
  let T := (Finset.range (N + 1)).sup w + 1
  have hlarge (k : ℕ) (hk : T ≤ k) : N < gap k := by
    by_contra! h
    have hex : ∃ l, gap l = gap k := ⟨k, rfl⟩
    have hw : w (gap k) = k := by
      exact (dif_pos hex).trans (hgap (Classical.choose_spec hex))
    have hle : w (gap k) ≤ (Finset.range (N + 1)).sup w :=
      Finset.le_sup (f := w) (Finset.mem_range.mpr (by omega))
    omega
  let f (k : Fin (T + N + 1)) : Fin (T + N) :=
    ⟨b k, by
      have hk := k.isLt
      have hbk := hb k
      by_cases h : T ≤ (k : ℕ)
      · have hg := hlarge k h
        dsimp [gap] at hg
        omega
      · omega⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (hinj (congrArg Fin.val hxy))
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard

def shift (d : ℕ) : ℤ := if d.Prime then -(d : ℤ) else d

lemma successor_shift (i d : ℕ) : successor i d = (i : ℤ) + shift d := by
  unfold successor shift
  split <;> omega

lemma shift_injective : Function.Injective shift := by
  intro d e h
  unfold shift at h
  split at h <;> split at h <;> omega

lemma greedy_injective {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (h : greedy i = greedy j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (((greedy_least j).1.2.2 i hi hij).1 h)
  · exact hij
  · exact False.elim (((greedy_least i).1.2.2 j hj hij).1 h.symm)

lemma greedy_surjective (d : ℕ) (hd : 0 < d) :
    ∃ i, 0 < i ∧ greedy i = d := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_contra hmissing
    let w (e : ℕ) :=
      if he : 0 < e ∧ e < d then Classical.choose (ih e he.2 he.1) else 0
    let N := (Finset.range d).sup w + d + 2
    have hgt (k : ℕ) : d < greedy (N + k) := by
      have hi : 0 < N + k := by dsimp [N]; omega
      have hp := (greedy_least (N + k)).1.1
      by_contra! h
      have hne : greedy (N + k) ≠ d := fun he => hmissing ⟨N + k, hi, he⟩
      have he : 0 < greedy (N + k) ∧ greedy (N + k) < d := ⟨hp, by omega⟩
      obtain ⟨hwpos, hweq⟩ : 0 < w (greedy (N + k)) ∧
          greedy (w (greedy (N + k))) = greedy (N + k) := by
        dsimp [w]
        rw [dif_pos he]
        exact Classical.choose_spec (ih _ he.2 he.1)
      have hle : w (greedy (N + k)) ≤ (Finset.range d).sup w :=
        Finset.le_sup (f := w) (Finset.mem_range.mpr he.2)
      have heq := greedy_injective hwpos hi hweq
      have hN : (Finset.range d).sup w < N + k := by dsimp [N]; omega
      omega
    have hblocked (k : ℕ) :
        ∃ j, 0 < j ∧ j < N + k ∧ successor j (greedy j) = successor (N + k) d := by
      by_contra h
      have hel : Eligible greedy (N + k) d := by
        refine ⟨hd, ?_, ?_⟩
        · unfold successor
          dsimp [N]
          split <;> omega
        · intro j hj hjk
          exact ⟨fun he => hmissing ⟨j, hj, he⟩, fun he => h ⟨j, hj, hjk, he⟩⟩
      exact (not_le_of_gt (hgt k)) ((greedy_least (N + k)).2 hel)
    choose b hb using hblocked
    have hsum (k : ℕ) :
        (b k : ℤ) + shift (greedy (b k)) = ((N + k : ℕ) : ℤ) + shift d := by
      simpa only [successor_shift] using (hb k).2.2
    have hbinj : Function.Injective b := by
      intro k l he
      have hk := hsum k
      have hl := hsum l
      rw [he] at hk
      omega
    refine no_backward_injection N b (fun k => (hb k).2.1) hbinj ?_
    intro k l he
    have hk := hsum k
    have hl := hsum l
    have hbk := (hb k).2.1
    have hbl := (hb l).2.1
    have hs : shift (greedy (b k)) = shift (greedy (b l)) := by
      dsimp at he
      omega
    exact hbinj (greedy_injective (hb k).1 (hb l).1 (shift_injective hs))

end A330154

theorem OMA.solution : type_of% @OMA.S_oeis_a330154.main := by
  exact ⟨A330154.greedy, fun i _ => A330154.greedy_least i, A330154.greedy_surjective⟩
