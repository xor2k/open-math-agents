import OMAStatements.S_mo_302977

namespace OMA.S_mo_302977_Helper

open OMA.S_mo_302977

private lemma closed_iff (κ : Type) (A : Real → Prop) :
    IsKappaSuslin κ A ↔
      ∃ F : Real → (Nat → κ) → Prop, IsClosedProd κ F ∧ ∀ x, A x ↔ ∃ f, F x f := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨IsBranch T, ?_, hT⟩
    intro x f h n
    obtain ⟨y, g, heq, hb⟩ := h n
    have e : (fun i : Fin n => (y i.val, g i.val)) = (fun i : Fin n => (x i.val, f i.val)) :=
      funext fun i => Prod.ext (heq i).1 (heq i).2
    rw [← e]
    exact hb n
  · rintro ⟨F, hF, hA⟩
    let T : Tree κ :=
      { mem := fun n s => ∃ (y : Real) (g : Nat → κ),
          (∀ i : Fin n, y i.val = (s i).1 ∧ g i.val = (s i).2) ∧ F y g
        prefix_closed := fun _ _ ⟨y, g, heq, hy⟩ =>
          ⟨y, g, fun i => heq i.castSucc, hy⟩ }
    refine ⟨T, fun x => (hA x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, fun _ => ⟨x, f, fun _ => ⟨rfl, rfl⟩, hf⟩⟩
    · rintro ⟨f, hb⟩
      exact ⟨f, hF x f hb⟩

private lemma retract (κ μ : Type) (ι : κ → μ) (ρ : μ → κ) (hρι : ∀ a, ρ (ι a) = a)
    (A : Real → Prop) (hA : IsKappaSuslin κ A) : IsKappaSuslin μ A := by
  obtain ⟨T, hT⟩ := hA
  let U : Tree μ :=
    { mem := fun n s => T.mem n (fun i => ((s i).1, ρ (s i).2))
      prefix_closed := fun n s hs => T.prefix_closed n (fun i => ((s i).1, ρ (s i).2)) hs }
  refine ⟨U, fun x => (hT x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨f, hb⟩
    refine ⟨fun k => ι (f k), fun n => ?_⟩
    change T.mem n (fun i => (x i.val, ρ (ι (f i.val))))
    simp only [hρι]
    exact hb n
  · rintro ⟨g, hb⟩
    exact ⟨fun k => ρ (g k), hb⟩

private lemma combine (κ μ : Type) (A B : Real → Prop)
    (ha : IsKappaSuslin κ A) (hb : IsKappaSuslin μ B) :
    IsKappaSuslin (κ × μ) (fun x => A x ∧ B x) ∧
    IsKappaSuslin (Sum κ μ) (fun x => A x ∨ B x) := by
  obtain ⟨F, hf, ea⟩ := (closed_iff _ _).mp ha
  obtain ⟨G, hg, eb⟩ := (closed_iff _ _).mp hb
  constructor
  · apply (closed_iff _ _).mpr
    refine ⟨fun x f => F x (fun i => (f i).1) ∧ G x (fun i => (f i).2), ?_, ?_⟩
    · intro x f h
      constructor
      · apply hf
        intro n
        obtain ⟨y, g, e, p, _⟩ := h n
        exact ⟨y, fun i => (g i).1, fun i => ⟨(e i).1, congrArg Prod.fst (e i).2⟩, p⟩
      · apply hg
        intro n
        obtain ⟨y, g, e, _, q⟩ := h n
        exact ⟨y, fun i => (g i).2, fun i => ⟨(e i).1, congrArg Prod.snd (e i).2⟩, q⟩
    · intro x
      rw [ea, eb]
      exact ⟨fun ⟨⟨f, p⟩, ⟨g, q⟩⟩ => ⟨fun i => (f i, g i), p, q⟩,
        fun ⟨f, p, q⟩ => ⟨⟨fun i => (f i).1, p⟩, ⟨fun i => (f i).2, q⟩⟩⟩
  · apply (closed_iff _ _).mpr
    let H : Real → (Nat → Sum κ μ) → Prop := fun x f =>
      match f 0 with
      | .inl a => F x (fun i => Sum.elim id (fun _ => a) (f i))
      | .inr b => G x (fun i => Sum.elim (fun _ => b) id (f i))
    refine ⟨H, ?_, ?_⟩
    · intro x f h
      unfold H
      cases h0 : f 0 with
      | inl a =>
        apply hf
        intro n
        obtain ⟨y, g, e, p⟩ := h (n + 1)
        unfold H at p
        rw [(e ⟨0, Nat.zero_lt_succ n⟩).2, h0] at p
        exact ⟨y, fun i => Sum.elim id (fun _ => a) (g i), fun i =>
          ⟨(e i.castSucc).1, congrArg (Sum.elim id (fun _ => a)) (e i.castSucc).2⟩, p⟩
      | inr b =>
        apply hg
        intro n
        obtain ⟨y, g, e, p⟩ := h (n + 1)
        unfold H at p
        rw [(e ⟨0, Nat.zero_lt_succ n⟩).2, h0] at p
        exact ⟨y, fun i => Sum.elim (fun _ => b) id (g i), fun i =>
          ⟨(e i.castSucc).1, congrArg (Sum.elim (fun _ => b) id) (e i.castSucc).2⟩, p⟩
    · intro x
      rw [ea, eb]
      constructor
      · rintro (⟨f, p⟩ | ⟨g, q⟩)
        · exact ⟨fun i => .inl (f i), p⟩
        · exact ⟨fun i => .inr (g i), q⟩
      · rintro ⟨f, p⟩
        unfold H at p
        cases e : f 0 with
        | inl a =>
          rw [e] at p
          exact Or.inl ⟨fun i => Sum.elim id (fun _ => a) (f i), p⟩
        | inr b =>
          rw [e] at p
          exact Or.inr ⟨fun i => Sum.elim (fun _ => b) id (f i), p⟩

private lemma enumerate (κ : Type) (A : Real → Prop) (enum : κ → Real)
    (h : ∀ x, A x → ∃ a, enum a = x) : IsKappaSuslin κ A := by
  apply (closed_iff _ _).mpr
  refine ⟨fun x f => A (enum (f 0)) ∧ enum (f 0) = x, ?_, ?_⟩
  · intro x f hc
    obtain ⟨y, g, e, p, _⟩ := hc 1
    have e0 : g 0 = f 0 := (e ⟨0, Nat.zero_lt_one⟩).2
    rw [e0] at p
    refine ⟨p, funext fun k => ?_⟩
    obtain ⟨z, u, d, _, q⟩ := hc (k + 1)
    have d0 : u 0 = f 0 := (d ⟨0, Nat.zero_lt_succ k⟩).2
    rw [d0] at q
    rw [q]
    exact (d ⟨k, Nat.lt_succ_self k⟩).1
  · intro x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := h x hx
      exact ⟨fun _ => a, hx, rfl⟩
    · rintro ⟨f, p, rfl⟩
      exact p

private lemma indexed (κ : Type) (A : Real → Prop) (ha : IsWellOrderedIndexed κ A) :
    IsKappaSuslin κ A := by
  obtain ⟨e, he⟩ := ha
  exact enumerate κ A e (fun x => (he x).mp)

private lemma surj (κ : Type) (hs : ∃ e : κ → Real, ∀ x : Real, ∃ a, e a = x)
    (A : Real → Prop) : IsKappaSuslin κ A := by
  obtain ⟨e, he⟩ := hs
  exact enumerate κ A e (fun x _ => he x)

private lemma analytic (A : Real → Prop) (hA : IsSigma11 A) : IsSigma12 A := by
  obtain ⟨T, hT⟩ := hA
  let U : DecTree3 :=
    { mem := fun m s =>
        match m, s with
        | 0, _ => true
        | m' + 1, s =>
          let k := (s ⟨0, Nat.zero_lt_succ m'⟩).2.2
          if h : k ≤ m' + 1 then
            !T.mem k (fun i => ((s ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩).1,
              (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩).2.1))
          else true
      prefix_closed := fun m s hs => by
        cases m with
        | zero => rfl
        | succ m =>
          dsimp only at hs ⊢
          by_cases h : (s 0).2.2 ≤ m + 1
          · erw [dif_pos (Nat.le_succ_of_le h)] at hs
            erw [dif_pos h]
            exact hs
          · erw [dif_neg h] }
  refine ⟨U, fun x => (hT x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rintro ⟨z, hz⟩
    have hm := hz (z 0 + 1)
    dsimp only [U] at hm
    erw [dif_pos (Nat.le_succ (z 0)), hy (z 0)] at hm
    cases hm
  · rintro ⟨y, hy⟩
    refine ⟨y, fun n => ?_⟩
    cases hn : T.mem n (fun i => (x i.val, y i.val)) with
    | true => rfl
    | false =>
      exfalso
      apply hy
      refine ⟨fun _ => n, fun m => ?_⟩
      cases m with
      | zero => rfl
      | succ m =>
        dsimp only [U]
        by_cases h : n ≤ m + 1
        · erw [dif_pos h, hn]
          rfl
        · erw [dif_neg h]

private lemma coanalytic (A : Real → Prop) (hA : IsPi11 A) : IsSigma12 A := by
  obtain ⟨B, ⟨T, hT⟩, hAB⟩ := hA
  let U : DecTree3 :=
    { mem := fun n s => T.mem n (fun i => ((s i).1, (s i).2.2))
      prefix_closed := fun n s hs => T.prefix_closed n (fun i => ((s i).1, (s i).2.2)) hs }
  refine ⟨U, fun x => (hAB x).trans ⟨?_, ?_⟩⟩
  · exact fun h => ⟨fun _ => 0, fun p => h ((hT x).mpr p)⟩
  · exact fun ⟨_, h⟩ p => h ((hT x).mp p)

private lemma pair_zero_succ (b : Nat) : pair (b + 1) 0 = pair 0 b + 1 := by
  unfold pair
  have h1 : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by
    rw [Nat.mul_add (b + 1) b 2, Nat.mul_comm (b + 1) b, Nat.mul_comm (b + 1) 2]
  have h2 : (b * (b + 1) + 2 * (b + 1)) / 2 = b * (b + 1) / 2 + (b + 1) :=
    Nat.add_mul_div_left (b * (b + 1)) (b + 1) (by decide : 0 < 2)
  simpa [Nat.add_assoc, h1] using h2

private lemma pair_succ_left (a b : Nat) : pair a (b + 1) = pair (a + 1) b + 1 := by
  unfold pair
  have h : a + (b + 1) = a + 1 + b := by omega
  rw [h]
  exact (Nat.add_assoc _ b 1).symm

private lemma unpair_pair_aux : ∀ (s a b : Nat), a + b = s → unpair (pair a b) = (a, b) := by
  intro s
  induction s with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    rfl
  | succ s ih =>
    intro a b h
    induction b generalizing a with
    | zero =>
      have ha : a = s + 1 := by omega
      subst a
      rw [pair_zero_succ]
      unfold unpair
      rw [ih 0 s (Nat.zero_add s)]
    | succ b ihb =>
      rw [pair_succ_left]
      unfold unpair
      rw [ihb (a + 1) (by omega)]

private lemma unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_pair_aux (a + b) a b rfl

private lemma decode_aux : ∀ (l : List Nat) (fuel : Nat),
    codeSeq l ≤ fuel → uncodeSeqAux fuel (codeSeq l) = l
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | x :: xs, 0, h => by
    unfold codeSeq at h
    omega
  | x :: xs, fuel + 1, h => by
    unfold codeSeq at h ⊢
    unfold uncodeSeqAux
    rw [unpair_pair]
    dsimp
    congr 1
    apply decode_aux xs fuel
    have hle : codeSeq xs ≤ pair x (codeSeq xs) := Nat.le_add_left _ _
    omega

private lemma decode_code (l : List Nat) : uncodeSeq (codeSeq l) = l :=
  decode_aux l (codeSeq l) (Nat.le_refl _)

private def triple (t : Nat × Nat × Nat) : Nat :=
  pair t.1 (pair t.2.1 t.2.2)

private def readTriple (k : Nat) : Nat × Nat × Nat :=
  ((unpair k).1, unpair (unpair k).2)

private lemma read_triple (t : Nat × Nat × Nat) : readTriple (triple t) = t := by
  simp only [readTriple, triple, unpair_pair]

private lemma mem_congr (T : DecTree3) {m n : Nat} (h : m = n)
    (s : Fin m → Nat × Nat × Nat) (t : Fin n → Nat × Nat × Nat)
    (hst : ∀ i : Fin m, s i = t ⟨i.val, h ▸ i.isLt⟩) :
    T.mem m s = T.mem n t := by
  subst n
  exact congrArg (T.mem m) (funext hst)

private def treeCode (T : DecTree3) : Real := fun m =>
  let l := uncodeSeq m
  if T.mem l.length (fun i => readTriple (l.get i)) then 0 else 1

private lemma treeCode_prefix (T : DecTree3) (n : Nat) (s : Fin n → Nat × Nat × Nat) :
    treeCode T (codePrefix3 n s) = 0 ↔ T.mem n s = true := by
  let l := (List.finRange n).map (fun i => triple (s i))
  have hlen : l.length = n := by simp [l]
  have hm : T.mem l.length (fun i => readTriple (l.get i)) = T.mem n s := by
    apply mem_congr T hlen
    intro i
    have hg : l.get i = triple (s ⟨i.val, hlen ▸ i.isLt⟩) := by
      simp [l, List.get_eq_getElem]
    rw [hg, read_triple]
  change treeCode T (codeSeq l) = 0 ↔ _
  unfold treeCode
  rw [decode_code]
  change (if T.mem l.length (fun i => readTriple (l.get i)) then 0 else 1) = 0 ↔ _
  rw [hm]
  cases T.mem n s <;> simp

private lemma branches (T : DecTree3) (x y z : Real) :
    IsDecBranch3 (decTree3OfReal (treeCode T)) x y z ↔ IsDecBranch3 T x y z := by
  constructor
  · intro h n
    have p := h n
    unfold decTree3OfReal at p
    dsimp at p
    rw [List.all_eq_true] at p
    have q := p ⟨n, Nat.lt_succ_self n⟩ (List.mem_finRange _)
    rw [decide_eq_true_eq, treeCode_prefix] at q
    exact q
  · intro h n
    unfold decTree3OfReal
    dsimp
    rw [List.all_eq_true]
    intro k _
    rw [decide_eq_true_eq, treeCode_prefix]
    exact h k.val

private lemma universal (A : Real → Prop) (ha : IsSigma12 A) :
    ∃ c : Real, ∀ x : Real, A x ↔ univSigma12 c x := by
  obtain ⟨T, hT⟩ := ha
  refine ⟨treeCode T, fun x => (hT x).trans ?_⟩
  simp only [univSigma12, branches]

private lemma diagonal : ¬ IsSigma12 diagPi12 := by
  intro h
  obtain ⟨c, hc⟩ := universal diagPi12 h
  have p : diagPi12 c := fun q => (hc c).mpr q q
  exact p ((hc c).mp p)

private lemma word_inv {b a : WOrd} (h : WOrdLt b a) :
    match a with
    | WOrd.zero => False
    | WOrd.succ a' => b = a' ∨ WOrdLt b a'
    | WOrd.lim f => ∃ n : Nat, b = f n ∨ WOrdLt b (f n) := by
  induction h with
  | step_succ a' => exact Or.inl rfl
  | step_lim f n => exact ⟨n, Or.inl rfl⟩
  | @trans x y z h1 h2 _ ih2 =>
    cases z with
    | zero => exact ih2
    | succ z' =>
      rcases ih2 with rfl | hy
      · exact Or.inr h1
      · exact Or.inr (WOrdLt.trans h1 hy)
    | lim f =>
      rcases ih2 with ⟨n, rfl | hy⟩
      · exact ⟨n, Or.inr h1⟩
      · exact ⟨n, Or.inr (WOrdLt.trans h1 hy)⟩

private lemma wf_word : WellFounded WOrdLt := by
  constructor
  intro a
  induction a with
  | zero =>
    exact Acc.intro _ (fun _ h => False.elim (word_inv h))
  | succ a ih =>
    refine Acc.intro _ (fun b h => ?_)
    rcases word_inv h with rfl | h'
    · exact ih
    · exact ih.inv h'
  | lim f ih =>
    refine Acc.intro _ (fun b h => ?_)
    rcases word_inv h with ⟨n, rfl | h'⟩
    · exact ih n
    · exact (ih n).inv h'

private def accepts (T : DecTree3) (x y : Real) (v : List Nat) : Bool :=
  T.mem v.length (fun k => (x k.val, y k.val, v.get k))

private lemma step_iff (T : DecTree3) (x y : Real) (v u : List Nat) :
    treeStep T x y v u ↔ ∃ a : Nat, v = u ++ [a] ∧ accepts T x y v = true := by
  have eq (a : Nat) : accepts T x y (u ++ [a]) =
      T.mem (u.length + 1) (fun i =>
        (x i.val, y i.val, (u ++ [a]).get ⟨i.val, by
          rw [List.length_append, List.length_singleton]
          exact i.isLt⟩)) := by
    apply mem_congr T (by rw [List.length_append, List.length_singleton])
    intro i
    rfl
  constructor
  · rintro ⟨a, rfl, p⟩
    exact ⟨a, rfl, (eq a).trans p⟩
  · rintro ⟨a, rfl, p⟩
    exact ⟨a, rfl, (eq a).symm.trans p⟩

private lemma to_wf (T : DecTree3) (x : Real) :
    treeProj (shoenfieldTree T) x → ∃ y : Real, WellFounded (treeStep T x y) := by
  rintro ⟨f, hb⟩
  let y : Real := fun k => (f k).1
  let r : List Nat → WOrd := fun v => (f (codeSeq v)).2
  refine ⟨y, Subrelation.wf ?_ (InvImage.wf r wf_word)⟩
  intro v u h
  obtain ⟨a, hv, p⟩ := (step_iff T x y v u).mp h
  let n := codeSeq u + codeSeq v + v.length + 1
  have hi : codeSeq u < n := by omega
  have hj : codeSeq v < n := by omega
  have he : uncodeSeq (codeSeq v) = uncodeSeq (codeSeq u) ++ [a] := by
    rw [decode_code, decode_code, hv]
  have hl : (uncodeSeq (codeSeq v)).length ≤ n := by
    rw [decode_code]
    omega
  have hp : accepts T x y (uncodeSeq (codeSeq v)) = true := by
    rw [decode_code]
    exact p
  exact hb n ⟨codeSeq u, hi⟩ ⟨codeSeq v, hj⟩ a he hl hp

private lemma from_wf (T : DecTree3) (x y : Real) (hw : WellFounded (treeStep T x y)) :
    treeProj (shoenfieldTree T) x := by
  let rank : List Nat → WOrd :=
    hw.fix (fun u rec =>
      WOrd.lim (fun a =>
        if h : accepts T x y (u ++ [a]) = true then
          rec (u ++ [a]) ((step_iff T x y _ u).mpr ⟨a, rfl, h⟩)
        else WOrd.zero))
  have hr (u : List Nat) (a : Nat) (p : accepts T x y (u ++ [a]) = true) :
      WOrdLt (rank (u ++ [a])) (rank u) := by
    let children := fun b : Nat =>
      if _h : accepts T x y (u ++ [b]) = true then rank (u ++ [b]) else WOrd.zero
    have e : rank u = WOrd.lim children := WellFounded.fix_eq hw _ u
    have ea : children a = rank (u ++ [a]) := dif_pos p
    rw [e, ← ea]
    exact WOrdLt.step_lim children a
  refine ⟨fun k => (y k, rank (uncodeSeq k)), fun n i j a he _ hm => ?_⟩
  change accepts T x y (uncodeSeq j.val) = true at hm
  change WOrdLt (rank (uncodeSeq j.val)) (rank (uncodeSeq i.val))
  rw [he] at hm ⊢
  exact hr _ a hm

private lemma no_branch (T : DecTree3) (x y : Real) (hw : WellFounded (treeStep T x y)) :
    ¬ ∃ z : Real, IsDecBranch3 T x y z := by
  rintro ⟨z, hz⟩
  let pref := fun n => (List.range n).map z
  have step (n : Nat) : treeStep T x y (pref (n + 1)) (pref n) := by
    apply (step_iff T x y _ _).mpr
    refine ⟨z n, by simp [pref, List.range_succ], ?_⟩
    have e : accepts T x y (pref (n + 1)) =
        T.mem (n + 1) (fun i => (x i.val, y i.val, z i.val)) := by
      apply mem_congr T (by simp [pref])
      intro i
      simp [pref, List.get_eq_getElem]
    exact e.trans (hz (n + 1))
  have bad (u : List Nat) (h : Acc (treeStep T x y) u) : ∀ n : Nat, pref n = u → False := by
    induction h with
    | intro u _ ih =>
      intro n hn
      subst u
      exact ih _ (step n) (n + 1) rfl
  exact bad _ (hw.apply (pref 0)) 0 rfl

end OMA.S_mo_302977_Helper

open OMA.S_mo_302977 OMA.S_mo_302977_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_302977.main := by
  refine ⟨⟨closed_iff, retract, combine, indexed, surj⟩,
    ⟨analytic, coanalytic, universal, diagonal, ?_, ?_⟩, ⟨wf_word, ?_⟩, ⟨?_, ?_⟩⟩
  · intro κ hstar hs
    exact diagonal (hstar diagPi12 (surj κ hs diagPi12))
  · intro κ hstar A hn hi
    exact hn (hstar A (indexed κ A hi))
  · intro T x
    refine ⟨⟨to_wf T x, fun ⟨y, hw⟩ => from_wf T x y hw⟩, ?_⟩
    intro hp
    obtain ⟨y, hw⟩ := to_wf T x hp
    exact ⟨y, no_branch T x y hw⟩
  · intro T
    exact analytic _ ⟨T, fun _ => Iff.rfl⟩
  · intro hstar
    exact diagonal (hstar diagPi12 (surj Real ⟨id, fun x => ⟨x, rfl⟩⟩ diagPi12))
