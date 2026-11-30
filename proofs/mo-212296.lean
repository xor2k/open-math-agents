import OMAStatements.S_mo_212296
import Mathlib

open OMA.S_mo_212296

namespace OMA.Mo212296

variable {α : Type*} [DecidableEq α]

private theorem legal_mono {T : Finset α} {a : ℕ} {L M : List (Finset α)}
    (h : L ⊆ M) (hM : Legal T a M) : Legal T a L := by
  apply le_trans (Finset.card_le_card _) hM
  intro x hx
  obtain ⟨hx, hT⟩ := Finset.mem_inter.mp hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨S, List.mem_toFinset.mpr (h (List.mem_toFinset.mp hS)), hxS⟩, hT⟩

private theorem cut_ge {T : Finset α} {a : ℕ} {L : List (Finset α)} {k : ℕ}
    (hk : k ≤ L.length) (h : Legal T a (L.take k)) : k ≤ cut T a L :=
  (Nat.le_findGreatest hk h).trans (le_max_right _ _)

/-- A list can be covered by at most the given number of consecutive legal blocks. -/
private inductive Cover (T : Finset α) (a : ℕ) : ℕ → List (Finset α) → Prop
  | nil (k : ℕ) : Cover T a k []
  | append {k : ℕ} {B L : List (Finset α)} :
      Legal T a B → Cover T a k L → Cover T a (k+1) (B ++ L)

private theorem Cover.weaken {T : Finset α} {a k : ℕ} {L : List (Finset α)}
    (h : Cover T a k L) : Cover T a (k+1) L := by
  induction h with
  | nil k => exact .nil _
  | append hB _ ih => exact .append hB ih

private theorem Cover.drop {T : Finset α} {a k : ℕ} {L : List (Finset α)}
    (h : Cover T a k L) (n : ℕ) : Cover T a k (L.drop n) := by
  induction h generalizing n with
  | nil k => simpa using (Cover.nil (T := T) (a := a) k)
  | @append k B L hB hL ih =>
    rw [List.drop_append]
    by_cases hn : n ≤ B.length
    · simpa [Nat.sub_eq_zero_of_le hn] using
        (Cover.append (legal_mono (List.drop_subset n B) hB) hL)
    · rw [List.drop_eq_nil_of_le (by omega : B.length ≤ n), List.nil_append]
      exact (ih _).weaken

private theorem greedy_le_cover {T : Finset α} {a k : ℕ} {L : List (Finset α)}
    (h : Cover T a k L) : (greedy T a L).length ≤ k := by
  induction k generalizing L with
  | zero =>
    cases h
    simp [greedy]
  | succ k ih =>
    cases h with
    | nil => simp [greedy]
    | @append _ B M hB hM =>
      cases he : B ++ M with
      | nil => simp [greedy]
      | cons x xs =>
        have hc : B.length ≤ cut T a (x :: xs) := by
          rw [← he]
          apply cut_ge (by simp)
          simpa using hB
        have hd : (x :: xs).drop (cut T a (x :: xs)) =
            M.drop (cut T a (x :: xs) - B.length) := by
          have hdrop := List.drop_append (l₁ := B) (l₂ := M) (i := cut T a (x :: xs))
          rw [he, List.drop_eq_nil_of_le hc, List.nil_append] at hdrop
          exact hdrop
        rw [greedy, List.length_cons, hd]
        exact Nat.succ_le_succ (ih (hM.drop _))

private abbrev Word (n : ℕ) := Fin n → Bool

private def designSet {n : ℕ} (w : Word n) : Finset (Point n) :=
  insert none (Finset.univ.map ⟨fun i => some (i, w i), fun _ _ h =>
    congrArg Prod.fst (Option.some.inj h)⟩)

private theorem some_mem_designSet {n : ℕ} (w : Word n) (i : Fin n) (v : Bool) :
    some (i, v) ∈ designSet w ↔ v = w i := by
  simp only [designSet, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map]
  change (∃ j : Fin n, j ∈ Finset.univ ∧ some (j, w j) = some (i, v)) ↔ v = w i
  simp [eq_comm]

private theorem designSet_card {n : ℕ} (w : Word n) : (designSet w).card = n+1 := by
  rw [designSet, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp [Finset.mem_map]

private theorem designSet_injective {n : ℕ} : Function.Injective (@designSet n) := by
  intro w v h
  funext i
  apply (some_mem_designSet v i (w i)).mp
  rw [← h, some_mem_designSet]

private theorem legal_missing {n : ℕ} (w : Word n) (L : List (Word n)) (i : Fin n)
    (h : ∀ v ∈ L, v i ≠ w i) : Legal (designSet w) n (L.map designSet) := by
  apply le_trans (Finset.card_le_card (_ :
      (((L.map designSet).toFinset.biUnion id) ∩ designSet w) ⊆
        (designSet w).erase (some (i, w i)))) _
  · intro x hx
    obtain ⟨hx, hw⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hw⟩
    rintro rfl
    obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact h v hv ((some_mem_designSet v i (w i)).mp hxS).symm
  · rw [Finset.card_erase_of_mem ((some_mem_designSet w i (w i)).mpr rfl), designSet_card]
    omega

private def lexWords : (n : ℕ) → List (Word n)
  | 0 => [fun i => i.elim0]
  | n+1 => (lexWords n).map (Fin.cons false) ++ (lexWords n).map (Fin.cons true)

private theorem mem_lexWords {n : ℕ} (w : Word n) : w ∈ lexWords n := by
  induction n with
  | zero =>
    simp only [lexWords, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail w]
    cases hw : w 0 <;> simp [lexWords, ih (Fin.tail w)]

private theorem lexWords_nodup (n : ℕ) : (lexWords n).Nodup := by
  induction n with
  | zero => simp [lexWords]
  | succ n ih =>
    rw [lexWords, List.nodup_append]
    refine ⟨ih.map (Fin.cons_right_injective _), ih.map (Fin.cons_right_injective _), ?_⟩
    intro w hw v hv he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    have := congrFun he 0
    simp at this

/-- Each block before a word in lexicographic order differs at a fixed coordinate. -/
private theorem lex_split {n : ℕ} (w : Word n) :
    ∃ B : List (List (Word n)), ∃ R : List (Word n),
      lexWords n = B.flatten ++ w :: R ∧ B.length ≤ n ∧
        ∀ L ∈ B, ∃ i : Fin n, ∀ v ∈ L, v i ≠ w i := by
  induction n with
  | zero =>
    have hw : w = fun i => i.elim0 := funext fun i => i.elim0
    exact ⟨[], [], by simp [lexWords, hw], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, R, he, hlen, hB⟩ := ih (Fin.tail w)
    let c : Word n → Word (n+1) := Fin.cons (α := fun _ => Bool) (w 0)
    have hw : c (Fin.tail w) = w := Fin.cons_self_tail w
    have hm : (lexWords n).map c = (B.map (List.map c)).flatten ++ w :: R.map c := by
      conv_lhs => rw [he]
      rw [List.map_append, List.map_flatten, List.map_cons, hw]
    have hmap : ∀ L ∈ B.map (List.map c), ∃ i : Fin (n+1), ∀ v ∈ L, v i ≠ w i := by
      intro L hL
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
      obtain ⟨i, hi⟩ := hB M hM
      refine ⟨i.succ, ?_⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      simpa [c, Fin.tail] using hi u hu
    cases h : w 0
    · have hfirst : @Fin.cons n (fun _ => Bool) false = c := by simp [c, h]
      refine ⟨B.map (List.map c), R.map c ++ (lexWords n).map (Fin.cons true),
        ?_, ?_, hmap⟩
      · rw [lexWords, hfirst, hm]
        simp [List.append_assoc]
      · simpa using Nat.le_succ_of_le hlen
    · have hsecond : @Fin.cons n (fun _ => Bool) true = c := by simp [c, h]
      let F := (lexWords n).map (@Fin.cons n (fun _ => Bool) false)
      refine ⟨F :: B.map (List.map c), R.map c, ?_, ?_, ?_⟩
      · rw [lexWords, hsecond, hm]
        simp [F, List.append_assoc]
      · simpa using Nat.succ_le_succ hlen
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | hL
        · refine ⟨0, ?_⟩
          intro v hv
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
          simp [h]
        · exact hmap L hL

private theorem cover_encoded {n : ℕ} (w : Word n) (B : List (List (Word n)))
    (hB : ∀ L ∈ B, ∃ i : Fin n, ∀ v ∈ L, v i ≠ w i) :
    Cover (designSet w) n B.length (B.flatten.map designSet) := by
  induction B with
  | nil => exact .nil _
  | cons L B ih =>
    obtain ⟨i, hi⟩ := hB L (by simp)
    simpa only [List.flatten_cons, List.map_append, List.length_cons] using
      Cover.append (legal_missing w L i hi) (ih fun M hM => hB M (List.mem_cons_of_mem _ hM))

private theorem lex_good {n : ℕ} (w : Word n) :
    ∃ P R, (lexWords n).map designSet = P ++ designSet w :: R ∧
      (greedy (designSet w) n P).length ≤ n := by
  obtain ⟨B, R, he, hl, hB⟩ := lex_split w
  refine ⟨B.flatten.map designSet, R.map designSet, ?_, (greedy_le_cover (cover_encoded w B hB)).trans hl⟩
  simp [he]

private theorem illegal_pair {n : ℕ} (w v : Word n) (L : List (Finset (Point n)))
    (hv : designSet v ∈ L) (hc : designSet (fun i => !(v i)) ∈ L) :
    ¬ Legal (designSet w) n L := by
  intro h
  have hs : designSet w ⊆ (L.toFinset.biUnion id) ∩ designSet w := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨?_, hx⟩
    cases x with
    | none =>
      exact Finset.mem_biUnion.mpr ⟨designSet v, List.mem_toFinset.mpr hv, by simp [designSet]⟩
    | some p =>
      obtain ⟨i, u⟩ := p
      by_cases he : u = v i
      · exact Finset.mem_biUnion.mpr
          ⟨designSet v, List.mem_toFinset.mpr hv, (some_mem_designSet v i u).mpr he⟩
      · have hu : u = !(v i) := by cases u <;> cases hvi : v i <;> simp_all
        exact Finset.mem_biUnion.mpr
          ⟨_, List.mem_toFinset.mpr hc, (some_mem_designSet (fun j => !(v j)) i u).mpr hu⟩
  have := (Finset.card_le_card hs).trans h
  rw [designSet_card] at this
  omega

/-- Every length-three window is illegal whenever that window exists. -/
private def Short (T : Finset α) (a : ℕ) (L : List (Finset α)) : Prop :=
  ∀ k, 3 ≤ (L.drop k).length → ¬ Legal T a ((L.drop k).take 3)

private theorem Short.take {T : Finset α} {a : ℕ} {L : List (Finset α)}
    (h : Short T a L) (m : ℕ) : Short T a (L.take m) := by
  intro k hk
  rw [List.drop_take] at hk ⊢
  rw [List.length_take] at hk
  rw [List.take_take, Nat.min_eq_left (by omega : 3 ≤ m - k)]
  exact h k (by omega)

private theorem Short.drop {T : Finset α} {a : ℕ} {L : List (Finset α)}
    (h : Short T a L) (m : ℕ) : Short T a (L.drop m) := by
  intro k
  rw [List.drop_drop]
  exact h (m + k)

private theorem Short.cut_le {T : Finset α} {a : ℕ} {L : List (Finset α)}
    (h : Short T a L) : cut T a L ≤ 2 := by
  let g := Nat.findGreatest (fun k => Legal T a (L.take k)) L.length
  have hg : g ≤ L.length := Nat.findGreatest_le _
  have hl : Legal T a (L.take g) :=
    Nat.findGreatest_spec (P := fun k => Legal T a (L.take k)) (Nat.zero_le _) (by simp [Legal] : Legal T a (L.take 0))
  have hg₂ : g ≤ 2 := by
    by_contra! hh
    apply h 0 (by simpa using (show 3 ≤ L.length by omega))
    rw [List.drop_zero]
    apply legal_mono _ hl
    have he : (L.take g).take 3 = L.take 3 := by
      rw [List.take_take, Nat.min_eq_left (by omega : 3 ≤ g)]
    rw [← he]
    exact List.take_subset _ _
  exact max_le (by decide) hg₂

private theorem greedy_ge_short {T : Finset α} {a : ℕ} {L : List (Finset α)}
    (h : Short T a L) : L.length ≤ 2 * (greedy T a L).length := by
  induction L using (measure (fun L : List (Finset α) => L.length)).wf.induction with
  | h L ih =>
    cases L with
    | nil => simp
    | cons x xs =>
      let k := cut T a (x :: xs)
      have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hlen : ((x :: xs).drop k).length < (x :: xs).length := by
        simp only [List.length_drop, List.length_cons]
        omega
      have hb := ih _ hlen (h.drop k)
      have hc : k ≤ 2 := h.cut_le
      rw [greedy, List.length_cons]
      change (x :: xs).length ≤ 2 * ((greedy T a ((x :: xs).drop k)).length + 1)
      rw [List.length_drop] at hb
      omega

private def lowerWord {n : ℕ} (v : Word n) : Word (n+1) := Fin.cons false v

private def upperWord {n : ℕ} (v : Word n) : Word (n+1) := fun i => !(lowerWord v i)

private def pair {n : ℕ} (v : Word n) : List (Finset (Point (n+1))) :=
  [designSet (lowerWord v), designSet (upperWord v)]

private def paired {n : ℕ} (L : List (Word n)) : List (Finset (Point (n+1))) :=
  L.flatMap pair

private theorem paired_short {n : ℕ} (w : Word (n+1)) (L : List (Word n)) :
    Short (designSet w) (n+1) (paired L) := by
  induction L with
  | nil => simp [Short, paired]
  | cons v L ih =>
    intro k hk
    cases k with
    | zero =>
      apply illegal_pair w (lowerWord v)
      · simp [paired, pair, List.take_succ_cons]
      · change designSet (upperWord v) ∈ _
        simp [paired, pair, List.take_succ_cons]
    | succ k =>
      cases k with
      | zero =>
        cases L with
        | nil => simp [paired, pair] at hk
        | cons u M =>
          apply illegal_pair w (lowerWord u)
          · simp [paired, pair, List.take_succ_cons]
          · change designSet (upperWord u) ∈ _
            simp [paired, pair, List.take_succ_cons]
      | succ k =>
        apply ih k
        simpa [paired, pair] using hk

private theorem lowerWord_zero {n : ℕ} (v : Word n) : lowerWord v 0 = false := by
  simp [lowerWord]

private theorem upperWord_zero {n : ℕ} (v : Word n) : upperWord v 0 = true := by
  simp [upperWord, lowerWord]

private theorem lowerWord_injective {n : ℕ} : Function.Injective (@lowerWord n) :=
  Fin.cons_right_injective (α := fun _ => Bool) false

private theorem upperWord_injective {n : ℕ} : Function.Injective (@upperWord n) := by
  intro v u h
  apply lowerWord_injective
  funext i
  have he := congrArg Bool.not (congrFun h i)
  simpa [upperWord] using he

private theorem lowerWord_ne_upperWord {n : ℕ} (v u : Word n) : lowerWord v ≠ upperWord u := by
  intro h
  have he := congrFun h 0
  simp [lowerWord_zero, upperWord_zero] at he

private theorem paired_nodup {n : ℕ} {L : List (Word n)} (h : L.Nodup) : (paired L).Nodup := by
  rw [paired, List.nodup_flatMap]
  constructor
  · intro v _
    simpa [pair] using
      (fun he => lowerWord_ne_upperWord v v (designSet_injective he) :
        designSet (lowerWord v) ≠ designSet (upperWord v))
  · apply h.imp
    intro v u hne
    refine List.disjoint_left.mpr ?_
    intro S hv hu
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hv hu
    rcases hv with rfl | rfl <;> rcases hu with hu | hu
    · exact hne (lowerWord_injective (designSet_injective hu))
    · exact lowerWord_ne_upperWord v u (designSet_injective hu)
    · exact lowerWord_ne_upperWord u v (designSet_injective hu.symm)
    · exact hne (upperWord_injective (designSet_injective hu))

private theorem mem_paired_lex {n : ℕ} (w : Word (n+1)) :
    designSet w ∈ paired (lexWords n) := by
  rw [paired, List.mem_flatMap]
  cases h : w 0
  · refine ⟨Fin.tail w, mem_lexWords _, ?_⟩
    have he : lowerWord (Fin.tail w) = w := by
      simpa [lowerWord, h] using Fin.cons_self_tail w
    simp [pair, he]
  · let v : Word n := fun i => !(w i.succ)
    refine ⟨v, mem_lexWords _, ?_⟩
    have he : upperWord v = w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [upperWord_zero, h]
      · simp [upperWord, lowerWord, v]
    simp [pair, he]

private theorem paired_length {n : ℕ} (L : List (Word n)) : (paired L).length = 2 * L.length := by
  induction L with
  | nil => simp [paired]
  | cons v L ih =>
    change (pair v ++ paired L).length = 2 * (L.length + 1)
    simp [pair, ih]
    omega

private theorem sum_half (m : ℕ) :
    (∑ i : Fin (2*m), (i.val+1)/2) = m*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (∑ i : Fin (2*m+1+1), (i.val+1)/2) = (m+1)*(m+1)
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih, show (2*m+1)/2 = m by omega, show (2*m+1+1)/2 = m+1 by omega]
    ring

private theorem mean_bound {N : ℕ} (hN : ∃ m, N = 2*m) (g : Fin N → ℕ)
    (h : ∀ i, i.val ≤ 2*g i) : N^2 ≤ 4*(∑ i, g i) := by
  obtain ⟨m, rfl⟩ := hN
  have hs : (∑ i : Fin (2*m), (i.val+1)/2) ≤ ∑ i, g i :=
    Finset.sum_le_sum (fun i _ => by have hi := h i; omega)
  rw [sum_half] at hs
  calc
    (2*m)^2 = 4*(m*m) := by ring
    _ ≤ 4*(∑ i, g i) := Nat.mul_le_mul_left _ hs

end OMA.Mo212296

open OMA.Mo212296 in
theorem OMA.solution : type_of% @OMA.S_mo_212296.main := by
  intro b
  let D : Finset (Finset (Point (b+1))) :=
    Finset.univ.map ⟨designSet, designSet_injective⟩
  let good := (lexWords (b+1)).map designSet
  let bad := paired (lexWords b)
  have hD (T : Finset (Point (b+1))) : T ∈ D ↔ ∃ w : Word (b+1), designSet w = T := by
    simp [D, Finset.mem_map]
  have hgood : good.toFinset = D := by
    ext T
    rw [List.mem_toFinset, hD]
    simp [good, List.mem_map, mem_lexWords]
  have hbad : bad.toFinset = D := by
    ext T
    rw [List.mem_toFinset, hD]
    constructor
    · intro ht
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ht
      simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨lowerWord v, rfl⟩
      · exact ⟨upperWord v, rfl⟩
    · rintro ⟨w, rfl⟩
      exact mem_paired_lex w
  have hposition (t : Fin bad.length) :
      t.val ≤ 2*(greedy bad[t.val] (b+1) (bad.take t.val)).length := by
    have ht : bad[t.val] ∈ D := by
      rw [← hbad, List.mem_toFinset]
      exact List.getElem_mem t.isLt
    obtain ⟨w, hw⟩ := (hD _).mp ht
    have h := greedy_ge_short ((paired_short w (lexWords b)).take t.val)
    change (bad.take t.val).length ≤ 2*(greedy (designSet w) (b+1) (bad.take t.val)).length at h
    simpa [List.length_take, Nat.min_eq_left t.isLt.le, hw] using h
  refine ⟨D, good, bad, ?_, ?_, (lexWords_nodup _).map designSet_injective,
    paired_nodup (lexWords_nodup _), hgood, hbad, ?_, ?_, ?_, hposition, ?_⟩
  · simp [Point, Fintype.card_option, Fintype.card_prod, Nat.mul_comm]
  · simp [D, Fintype.card_pi]
  · intro T ht
    obtain ⟨w, rfl⟩ := (hD _).mp ht
    exact designSet_card w
  · intro T ht S hs hne
    obtain ⟨w, rfl⟩ := (hD _).mp ht
    obtain ⟨v, rfl⟩ := (hD _).mp hs
    have hsub : designSet v ∩ designSet w ⊂ designSet v := by
      apply lt_of_le_of_ne Finset.inter_subset_left
      intro he
      apply hne
      apply Finset.eq_of_subset_of_card_le
      · rw [← he]
        exact Finset.inter_subset_right
      · rw [designSet_card, designSet_card]
    have hc := Finset.card_lt_card hsub
    rw [designSet_card] at hc
    omega
  · intro T ht
    obtain ⟨w, rfl⟩ := (hD _).mp ht
    exact lex_good w
  · exact mean_bound ⟨(lexWords b).length, paired_length _⟩ _ hposition
