import OMAStatements.S_mo_434546

open OMA.S_mo_434546

namespace Mo434546

abbrev Play := ℕ → ℕ
abbrev Strategy := List ℕ → ℕ

@[simp] lemma pos_length (x : Play) (n : ℕ) : (pos x n).length = n := by
  simp [pos]

lemma pos_take (x : Play) {k n : ℕ} (h : k ≤ n) :
    (pos x n).take k = pos x k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp [pos]

lemma pos_eq_of_moves {x y : Play} {n : ℕ} (h : ∀ i < n, x i = y i) :
    pos x n = pos y n := by
  unfold pos
  congr 1
  funext i
  exact h i i.isLt

lemma moves_of_pos_eq {x y : Play} {n i : ℕ}
    (h : pos x n = pos y n) (hi : i < n) : x i = y i := by
  have he := congrArg (fun l : List ℕ => l[i]?) h
  simpa [pos, hi] using he

lemma pos_mono {x y : Play} {k n : ℕ}
    (h : pos x n = pos y n) (hk : k ≤ n) : pos x k = pos y k := by
  simpa only [pos_take _ hk] using congrArg (List.take k) h

lemma pos_succ_eq {x y : Play} {n : ℕ}
    (h : pos x n = pos y n) (hm : x n = y n) : pos x (n + 1) = pos y (n + 1) := by
  apply pos_eq_of_moves
  intro i hi
  by_cases hn : i = n
  · simpa [hn] using hm
  · exact moves_of_pos_eq h (by omega)

def FollowsFrom (P : ℕ → Prop) (s : Strategy) (x : Play) (n : ℕ) : Prop :=
  ∀ i, n ≤ i → P i → x i = s (pos x i)

def Bad (P : ℕ → Prop) (W : Play → Prop) (l : List ℕ) : Prop :=
  ∃ s : Strategy, ∀ x : Play, pos x l.length = l →
    FollowsFrom P s x l.length → ¬ W x

noncomputable def badStrategy (P : ℕ → Prop) (W : Play → Prop) (l : List ℕ)
    (h : Bad P W l) : Strategy := Classical.choose h

lemma badStrategy_eq (P : ℕ → Prop) (W : Play → Prop) {l m : List ℕ}
    (e : l = m) (hl : Bad P W l) (hm : Bad P W m) :
    badStrategy P W l hl = badStrategy P W m hm := by
  subst m
  rfl

lemma safe_play (P : ℕ → Prop) (W : Play → Prop) (s : Strategy)
    (l : List ℕ) (hg : ¬ Bad P W l) :
    ∃ x : Play, pos x l.length = l ∧ FollowsFrom P s x l.length ∧ W x ∧
      ∀ i, l.length ≤ i → ¬ Bad P W (pos x i) := by
  classical
  let B (p : List ℕ) (k : ℕ) := l.length ≤ k ∧ k ≤ p.length ∧ Bad P W (p.take k)
  let t (p : List ℕ) : ℕ := if h : ∃ k, B p k then
    badStrategy P W (p.take (Nat.find h)) (Nat.find_spec h).2.2 p else s p
  have hw : ∃ x : Play, pos x l.length = l ∧ FollowsFrom P t x l.length ∧ W x := by
    by_contra! h
    exact hg ⟨t, h⟩
  obtain ⟨x, hx, ht, hW⟩ := hw
  have hb : ¬ ∃ k, l.length ≤ k ∧ Bad P W (pos x k) := by
    intro he
    let k := Nat.find he
    have hk : l.length ≤ k ∧ Bad P W (pos x k) := Nat.find_spec he
    have key (i : ℕ) (hi : k ≤ i) :
        t (pos x i) = badStrategy P W (pos x k) hk.2 (pos x i) := by
      have hkB : B (pos x i) k := by
        simpa [B, pos_take x hi, hi] using hk
      have hex : ∃ j, B (pos x i) j := ⟨k, hkB⟩
      have hfind : Nat.find hex = k := by
        apply le_antisymm (Nat.find_min' hex hkB)
        have hh := Nat.find_spec hex
        change l.length ≤ Nat.find hex ∧ Nat.find hex ≤ (pos x i).length ∧
          Bad P W ((pos x i).take (Nat.find hex)) at hh
        have hle : Nat.find hex ≤ i := by simpa using hh.2.1
        exact Nat.find_min' he ⟨hh.1, by simpa only [pos_take x hle] using hh.2.2⟩
      unfold t
      rw [dif_pos hex]
      have hp : (pos x i).take (Nat.find hex) = pos x k := by
        rw [hfind, pos_take x hi]
      exact congrFun (badStrategy_eq P W hp _ _) _
    have hs : ∀ y : Play, pos y (pos x k).length = pos x k →
        FollowsFrom P (badStrategy P W (pos x k) hk.2) y (pos x k).length → ¬ W y :=
      Classical.choose_spec hk.2
    apply hs x (by simp) _ hW
    simp only [pos_length]
    intro i hi hPi
    exact (ht i (hk.1.trans hi) hPi).trans (key i hi)
  refine ⟨x, hx, ?_, hW, fun i hi hbad => hb ⟨i, hi, hbad⟩⟩
  intro i hi hPi
  have hn : ¬ ∃ k, B (pos x i) k := by
    rintro ⟨k, hk, hki, hbad⟩
    simp only [pos_length] at hki
    exact hb ⟨k, hk, by simpa only [pos_take x hki] using hbad⟩
  simpa only [t, dif_neg hn] using ht i hi hPi

lemma good_step {P : ℕ → Prop} {W : Play → Prop} {z : Play} {n : ℕ}
    (hg : ¬ Bad P W (pos z n)) (hn : P n) : ¬ Bad P W (pos z (n+1)) := by
  classical
  rintro ⟨s, hs⟩
  apply hg
  refine ⟨fun l => if l.length = n then z n else s l, ?_⟩
  simp only [pos_length] at hs ⊢
  intro x hx hf
  have he : x n = z n := by simpa using hf n le_rfl hn
  apply hs x (pos_succ_eq hx he)
  intro i hi hPi
  have hne : i ≠ n := by omega
  simpa [hne] using hf i (by omega) hPi

def Compatible (P : ℕ → Prop) (x y : Play) : Prop :=
  ∀ i, ¬ P i → pos x i = pos y i → x i = y i

lemma Compatible.symm {P : ℕ → Prop} {x y : Play} (h : Compatible P x y) :
    Compatible P y x := fun i hi e => (h i hi e.symm).symm

lemma exists_max_list {α : Type} (f : α → ℕ) (L : List α) (h : L ≠ []) :
    ∃ z ∈ L, ∀ y ∈ L, f y ≤ f z := by
  induction L with
  | nil => exact (h rfl).elim
  | cons a L ih =>
    by_cases hL : L = []
    · subst L
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨b, hb, hmax⟩ := ih hL
      by_cases hab : f a ≤ f b
      · exact ⟨b, List.mem_cons_of_mem _ hb, fun y hy =>
          (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hab) (hmax y)⟩
      · exact ⟨a, by simp, fun y hy =>
          (List.mem_cons.mp hy).elim (fun e => e.symm ▸ le_rfl)
            (fun hy' => (hmax y hy').trans (Nat.le_of_lt (Nat.lt_of_not_ge hab)))⟩

lemma extend {P : ℕ → Prop} {W : Play → Prop}
    (hroot : ¬ Bad P W []) (L : List Play)
    (hW : ∀ y ∈ L, W y)
    (hgood : ∀ y ∈ L, ∀ i, ¬ Bad P W (pos y i))
    (hcompat : ∀ y ∈ L, ∀ z ∈ L, Compatible P y z)
    (s : Strategy) :
    ∃ x : Play, FollowsFrom P s x 0 ∧ W x ∧
      (∀ i, ¬ Bad P W (pos x i)) ∧ ∀ y ∈ L, Compatible P x y := by
  classical
  by_cases he : ∃ y ∈ L, FollowsFrom P s y 0
  · obtain ⟨y, hy, hf⟩ := he
    exact ⟨y, hf, hW y hy, hgood y hy, hcompat y hy⟩
  by_cases hL : L = []
  · subst L
    obtain ⟨x, _, hxf, hxW, hxg⟩ := safe_play P W s [] hroot
    exact ⟨x, hxf, hxW, fun i => hxg i (Nat.zero_le i), by simp⟩
  let Fail (y : Play) (i : ℕ) := P i ∧ y i ≠ s (pos y i)
  have failure (y : Play) (hy : y ∈ L) : ∃ i, Fail y i := by
    by_contra! h
    apply he
    exact ⟨y, hy, fun i _ hi => by
      by_contra hn
      exact h i ⟨hi, hn⟩⟩
  let rank (y : Play) := if h : ∃ i, Fail y i then Nat.find h else 0
  have rank_fail (y : Play) (hy : y ∈ L) : Fail y (rank y) := by
    simpa only [rank, dif_pos (failure y hy)] using Nat.find_spec (failure y hy)
  have rank_before (y : Play) (hy : y ∈ L) (i : ℕ) (hi : i < rank y) :
      ¬ Fail y i := by
    have hh := failure y hy
    exact Nat.find_min hh (by simpa only [rank, dif_pos hh] using hi)
  obtain ⟨z, hz, hmax⟩ := exists_max_list rank L hL
  let n := rank z
  have hPn : P n := (rank_fail z hz).1
  let u : Play := fun i => if i = n then s (pos z n) else z i
  have hu : pos u n = pos z n := by
    apply pos_eq_of_moves
    intro i hi
    have hne : i ≠ n := by omega
    simp [u, hne]
  have hug : ¬ Bad P W (pos u (n+1)) := good_step (hu.symm ▸ hgood z hz n) hPn
  obtain ⟨x, hx, hxf, hxW, hxg⟩ := safe_play P W s (pos u (n+1)) hug
  simp only [pos_length] at hx hxf hxg
  have hxz : pos x n = pos z n := (pos_mono hx (by omega)).trans hu
  have hf : FollowsFrom P s x 0 := by
    intro i _ hPi
    by_cases hlt : i < n
    · have hnot := rank_before z hz i hlt
      have hm : z i = s (pos z i) := by
        by_contra hne
        exact hnot ⟨hPi, hne⟩
      rw [moves_of_pos_eq hxz hlt, pos_mono hxz hlt.le, hm]
    · by_cases hie : i = n
      · subst i
        rw [moves_of_pos_eq hx (Nat.lt_succ_self _), hxz]
        simp [u]
      · exact hxf i (by omega) hPi
  refine ⟨x, hf, hxW, ?_, ?_⟩
  · intro i
    by_cases hi : i ≤ n
    · rw [pos_mono hxz hi]
      exact hgood z hz i
    · exact hxg i (by omega)
  · intro y hy i hPi hxy
    by_cases hi : i < n
    · have hxzi := pos_mono hxz hi.le
      exact (moves_of_pos_eq hxz hi).trans (hcompat z hz y hy i hPi (hxzi.symm.trans hxy))
    · have hin : n < i := by
        by_contra! hni
        have hie : i = n := by omega
        exact hPi (hie.symm ▸ hPn)
      have hr : rank y < i := lt_of_le_of_lt (hmax y hy) hin
      have hbad := rank_fail y hy
      exfalso
      apply hbad.2
      rw [← moves_of_pos_eq hxy hr, ← pos_mono hxy hr.le]
      exact hf _ (Nat.zero_le _) hbad.1

def Valid (P : ℕ → Prop) (W : Play → Prop) (L : List Play) : Prop :=
  (∀ y ∈ L, W y) ∧ (∀ y ∈ L, ∀ i, ¬ Bad P W (pos y i)) ∧
    (∀ y ∈ L, ∀ z ∈ L, Compatible P y z)

lemma extend_valid {P : ℕ → Prop} {W : Play → Prop}
    (hroot : ¬ Bad P W []) (L : List Play) (hL : Valid P W L) (s : Strategy) :
    ∃ x : Play, FollowsFrom P s x 0 ∧ Valid P W (x :: L) := by
  obtain ⟨x, hxf, hxW, hxg, hxc⟩ := extend hroot L hL.1 hL.2.1 hL.2.2 s
  refine ⟨x, hxf, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxW
    · exact hL.1 y hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxg
    · exact hL.2.1 y hy
  · intro y hy z hz
    rcases List.mem_cons.mp hy with hey | hy'
    · rcases List.mem_cons.mp hz with hez | hz'
      · rw [hey, hez]
        exact fun _ _ _ => rfl
      · rw [hey]
        exact hxc z hz'
    · rcases List.mem_cons.mp hz with hez | hz'
      · rw [hez]
        exact (hxc y hy').symm
      · exact hL.2.2 y hy' z hz'

lemma combine (P : ℕ → Prop) (W : Play → Prop) (hroot : ¬ Bad P W [])
    (S : Set Strategy) (hS : S.Countable) :
    ∃ r : Strategy, ∀ s ∈ S, ∀ y, FollowsFrom P s y 0 →
      FollowsFrom (fun i => ¬ P i) r y 0 → W y := by
  classical
  have hen : ∃ f : ℕ → Strategy, S ⊆ Set.range f := by
    exact Set.countable_iff_exists_subset_range.mp hS
  obtain ⟨f, hf⟩ := hen
  have hnil : Valid P W [] := by simp [Valid]
  let next (L : {L : List Play // Valid P W L}) (s : Strategy) :=
    Classical.choose (extend_valid hroot L.val L.property s)
  have next_spec (L : {L : List Play // Valid P W L}) (s : Strategy) :
      FollowsFrom P s (next L s) 0 ∧ Valid P W (next L s :: L.val) :=
    Classical.choose_spec (extend_valid hroot L.val L.property s)
  let lists : ℕ → {L : List Play // Valid P W L} :=
    fun n => Nat.rec ⟨[], hnil⟩
      (fun i L => ⟨next L (f i) :: L.val, (next_spec L (f i)).2⟩) n
  have step (i : ℕ) : (lists (i+1)).val = next (lists i) (f i) :: (lists i).val := rfl
  have mem_mono {x : Play} {i j : ℕ} (hij : i ≤ j) (hx : x ∈ (lists i).val) :
      x ∈ (lists j).val := by
    induction hij with
    | refl => exact hx
    | step h ih =>
      rw [step]
      exact List.mem_cons_of_mem _ ih
  let plays : Set Play := {x | ∃ i, x ∈ (lists i).val}
  have comp {x y : Play} (hx : x ∈ plays) (hy : y ∈ plays) : Compatible P x y := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact (lists (max i j)).property.2.2 x (mem_mono (le_max_left i j) hi)
      y (mem_mono (le_max_right i j) hj)
  let r (l : List ℕ) : ℕ := if h : ∃ x ∈ plays, pos x l.length = l then
    Classical.choose h l.length else 0
  have resp {x : Play} (hx : x ∈ plays) : FollowsFrom (fun i => ¬ P i) r x 0 := by
    intro i _ hi
    have hex : ∃ z ∈ plays, pos z (pos x i).length = pos x i :=
      ⟨x, hx, by simp⟩
    have hz := Classical.choose_spec hex
    have he : pos (Classical.choose hex) i = pos x i := by
      simpa only [pos_length] using hz.2
    simpa only [r, dif_pos hex, pos_length] using comp hx hz.1 i hi he.symm
  refine ⟨r, ?_⟩
  intro s hs y hyf hyr
  obtain ⟨i, rfl⟩ := hf hs
  let x := next (lists i) (f i)
  have hx : x ∈ (lists (i+1)).val := by
    rw [step]
    exact List.mem_cons_self
  have hxf : FollowsFrom P (f i) x 0 := (next_spec (lists i) (f i)).1
  have hxr := resp (show x ∈ plays from ⟨i+1, hx⟩)
  have he : y = x := by
    funext j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have hp : pos y j = pos x j := pos_eq_of_moves ih
      by_cases hj : P j
      · rw [hyf j (Nat.zero_le _) hj, hxf j (Nat.zero_le _) hj, hp]
      · rw [hyr j (Nat.zero_le _) hj, hxr j (Nat.zero_le _) hj, hp]
  exact he.symm ▸ (lists (i+1)).property.1 x hx

end Mo434546

theorem OMA.solution : type_of% @OMA.S_mo_434546.main := by
  classical
  intro A hI hII
  constructor
  · intro S hS
    have hroot : ¬ Mo434546.Bad Even (fun x => x ∉ A) [] := by
      rintro ⟨s, hs⟩
      apply hI
      refine ⟨s, fun x hx => not_not.mp (hs x ?_ ?_)⟩
      · simp [pos]
      · exact fun i _ hi => hx i hi
    obtain ⟨r, hr⟩ := Mo434546.combine Even (fun x => x ∉ A) hroot S hS
    refine ⟨r, fun s hs x hx hy => hr s hs x (fun i _ hi => hx i hi) ?_⟩
    intro i _ hi
    exact hy i (Nat.not_even_iff_odd.mp hi)
  · intro S hS
    have hroot : ¬ Mo434546.Bad Odd (fun x => x ∈ A) [] := by
      rintro ⟨s, hs⟩
      apply hII
      refine ⟨s, fun x hx => hs x ?_ ?_⟩
      · simp [pos]
      · exact fun i _ hi => hx i hi
    obtain ⟨r, hr⟩ := Mo434546.combine Odd (fun x => x ∈ A) hroot S hS
    refine ⟨r, fun s hs x hx hy => hr s hs x (fun i _ hi => hy i hi) ?_⟩
    intro i _ hi
    exact hx i (Nat.not_odd_iff_even.mp hi)
