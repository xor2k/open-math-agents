import OMAStatements.S_mo_304564

open OMA.S_mo_304564
namespace MW

lemma lang (l : List Segment) :
    IsLanglandsOrdered l ↔ l.Pairwise (fun a b => ¬ Precedes a b) := by
  induction l <;> simp_all [IsLanglandsOrdered]

lemma zel (l : List Segment) :
    IsZelevinskyOrdered l ↔ l.Pairwise (fun a b => ¬ Precedes b a) := by
  induction l <;> simp_all [IsZelevinskyOrdered]

lemma rev (l : List Segment) :
    IsLanglandsOrdered l ↔ IsZelevinskyOrdered l.reverse := by
  rw [lang, zel, List.pairwise_reverse]

def Sorted (l : List Segment) := l.Pairwise (fun a b => b.stop ≤ a.stop)

lemma memIns (a b : Segment) (l : List Segment) :
    b ∈ insertSeg a l ↔ b = a ∨ b ∈ l := by
  induction l with
  | nil => simp [insertSeg]
  | cons c l ih =>
    rw [insertSeg]
    split <;> simp [ih, or_left_comm]

lemma ins (a : Segment) (l : List Segment) (h : Sorted l) :
    Sorted (insertSeg a l) := by
  unfold Sorted at *
  induction l with
  | nil => simp [insertSeg]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.mp h
    rw [insertSeg]
    split
    · rename_i he
      simp [segGe] at he
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hb, hl⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := hb c hc
        omega
    · rename_i he
      simp [segGe] at he
      refine List.pairwise_cons.mpr ⟨?_, ih hl⟩
      intro c hc
      rcases (memIns _ _ _).mp hc with rfl | hc
      · omega
      · exact hb c hc

lemma insCount (a : Segment) (l : List Segment) (x : Int) :
    msegContent (insertSeg a l) x = segCount a x + msegContent l x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [insertSeg]
    split <;> simp [msegContent, ih, Nat.add_left_comm]

lemma sorted (l : List Segment) : Sorted (sortLanglands l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact ins a _ ih

lemma sortCount (l : List Segment) (x : Int) :
    msegContent (sortLanglands l) x = msegContent l x := by
  induction l <;> simp_all [sortLanglands, insCount, msegContent]

lemma pick (e : Int) (b : Option Int) (l : List Segment) :
    match pickMaxStart e b l with
    | none => ∀ d ∈ l, isEligible e b d = false
    | some (d, r) => d.stop = e ∧ msegWeight l = segLen d + msegWeight r ∧
        ∀ x, msegContent l x = segCount d x + msegContent r x := by
  induction l with
  | nil => simp [pickMaxStart]
  | cons a l ih =>
    have ha : isEligible e b a = true → a.stop = e := by
      simp [isEligible]
      exact fun h _ => h
    rw [pickMaxStart]
    cases hp : pickMaxStart e b l with
    | none =>
      rw [hp] at ih
      cases he : isEligible e b a <;> simp [he, ha, msegWeight, msegContent]
      exact ih
    | some p =>
      obtain ⟨d,r⟩ := p
      rw [hp] at ih
      obtain ⟨hd, hw, hc⟩ := ih
      cases he : isEligible e b a
      · simp [hd, msegWeight, msegContent, hw, hc, Nat.add_left_comm]
      · have := ha he
        simp only [if_true]
        by_cases h : d.start < a.start <;>
          simp [h, this, hd, msegWeight, msegContent, hw, hc, Nat.add_left_comm]

lemma trunc (d : Segment) (r : List Segment) :
    segLen d + msegWeight r = 1 + msegWeight (truncateRight d r) ∧
    ∀ x, segCount d x + msegContent r x =
      (if x = d.stop then 1 else 0) + msegContent (truncateRight d r) x := by
  have := d.le
  unfold truncateRight
  split <;> constructor
  all_goals first | (simp [segLen, msegWeight]; omega) |
    (intro x; simp only [msegContent, segCount]; repeat' first | split | omega)

lemma chain (n : Nat) (e : Int) (b : Option Int) (l : List Segment) :
    let p := mwChainAux n e b l
    msegWeight l = p.1 + msegWeight p.2 ∧
    ∀ x, msegContent l x =
      (if e - (p.1 : Int) < x ∧ x ≤ e then 1 else 0) + msegContent p.2 x := by
  induction n generalizing e b l with
  | zero => simp [mwChainAux]
  | succ n ih =>
    dsimp only
    rw [mwChainAux]
    cases hp : pickMaxStart e b l with
    | none => simp
    | some p =>
      obtain ⟨d,r⟩ := p
      have h := pick e b l
      rw [hp] at h
      obtain ⟨he,hw,hc⟩ := h
      obtain ⟨tw,tc⟩ := trunc d r
      obtain ⟨iw,ic⟩ := ih (e-1) (some d.start) (truncateRight d r)
      dsimp only
      constructor
      · omega
      · intro x
        rw [hc, tc, he, ic]
        split <;> split <;> split <;> omega

lemma maximum (l : List Segment) (a : Int) :
    maxStopAux a l = a ∨ ∃ d ∈ l, d.stop = maxStopAux a l := by
  induction l generalizing a with
  | nil => exact .inl rfl
  | cons d l ih =>
    rw [maxStopAux]
    split
    · rcases ih d.stop with h | ⟨c,hc,he⟩
      · exact .inr ⟨d, by simp, h.symm⟩
      · exact .inr ⟨c, by simp [hc], he⟩
    · rcases ih a with h | ⟨c,hc,he⟩
      · exact .inl h
      · exact .inr ⟨c, by simp [hc], he⟩

lemma positive (l : List Segment) (h : l ≠ []) :
    0 < (mwChainAux (msegWeight l) (maxStop l h) none l).1 := by
  have hex : ∃ d ∈ l, d.stop = maxStop l h := by
    cases l with
    | nil => contradiction
    | cons a r =>
      rcases maximum r a.stop with he | ⟨d,hd,he⟩
      · exact ⟨a, by simp, he.symm⟩
      · exact ⟨d, by simp [hd], he⟩
  have hw : 0 < msegWeight l := by
    cases l with
    | nil => contradiction
    | cons a r => simp only [msegWeight, segLen]; omega
  cases hn : msegWeight l with
  | zero => omega
  | succ n =>
    rw [mwChainAux]
    cases hp : pickMaxStart (maxStop l h) none l with
    | some p => simp
    | none =>
      have hh := pick (maxStop l h) none l
      rw [hp] at hh
      obtain ⟨d,hd,he⟩ := hex
      have := hh d hd
      simp [isEligible, he] at this

lemma step (f : Nat) (l : List Segment) (h : l ≠ []) (k : Nat) (r : List Segment)
    (hp : mwChainAux (msegWeight l) (maxStop l h) none l = (k+1,r)) :
    mwDualAux (f+1) l =
      ⟨maxStop l h - (k : Int), maxStop l h, by omega⟩ :: mwDualAux f r := by
  rw [mwDualAux, dif_neg h]
  simp [hp]
  split <;> rename_i hh <;> rw [hp] at hh
  · contradiction
  · cases hh; rfl

lemma empty (f : Nat) : mwDualAux f [] = [] := by
  cases f <;> simp [mwDualAux]

lemma conserve (f : Nat) (l : List Segment) (hf : msegWeight l ≤ f) :
    (∀ x, msegContent (mwDualAux f l) x = msegContent l x) ∧
    msegWeight (mwDualAux f l) = msegWeight l := by
  induction f generalizing l with
  | zero =>
    cases l with
    | nil => simp [empty]
    | cons a r => simp only [msegWeight, segLen] at hf; omega
  | succ f ih =>
    by_cases h : l = []
    · subst l; simp [empty]
    have pos := positive l h
    have hc := chain (msegWeight l) (maxStop l h) none l
    generalize hp : mwChainAux (msegWeight l) (maxStop l h) none l = p at pos hc
    obtain ⟨n,r⟩ := p
    cases n with
    | zero => contradiction
    | succ k =>
      obtain ⟨hw,hx⟩ := hc
      dsimp only at hw hx
      obtain ⟨ic,iw⟩ := ih r (by omega)
      rw [step f l h k r hp]
      constructor
      · intro x
        rw [msegContent, ic, hx]
        simp only [segCount]
        split <;> split <;> omega
      · simp only [msegWeight, segLen, iw]
        omega

lemma blocked (f : Nat) (d : Segment) (e : Int) :
    mwChainAux f e (some d.start) [d] = (0,[d]) := by
  cases f <;> simp [mwChainAux, pickMaxStart, isEligible]

lemma singleStep (d : Segment) :
    mwChainAux (msegWeight [d]) (maxStop [d] (by simp)) none [d] =
      (0+1, truncateRight d []) := by
  simp only [msegWeight, segLen, Nat.add_zero, maxStop, maxStopAux]
  rw [mwChainAux]
  simp only [pickMaxStart, isEligible, decide_true, Bool.and_self, if_true]
  unfold truncateRight
  split
  · rw [show mwChainAux (d.stop - d.start).toNat (d.stop - 1) (some d.start)
        [⟨d.start, d.stop - 1, by omega⟩] = (0, [⟨d.start, d.stop - 1, by omega⟩]) from
        blocked _ ⟨d.start, d.stop-1, by omega⟩ _]
  · have := d.le
    rw [show (d.stop - d.start).toNat = 0 by omega]
    rfl

lemma forward (n : Nat) (d : Segment) (hn : (d.stop - d.start).toNat = n) :
    mwDualAux (n+1) [d] = singletonChainAux d.stop n := by
  induction n generalizing d with
  | zero =>
    rw [step 0 [d] (by simp) 0 _ (singleStep d)]
    simp [maxStop, maxStopAux, mwDualAux, singletonChainAux]
  | succ n ih =>
    rw [step (n+1) [d] (by simp) 0 _ (singleStep d), singletonChainAux]
    simp only [maxStop, maxStopAux, Int.ofNat_zero, Int.sub_zero]
    simp only [truncateRight, dif_pos (show d.start < d.stop by omega)]
    congr 1
    exact ih ⟨d.start,d.stop-1,by omega⟩ (by simp only; omega)

lemma below (b e : Int) (n : Nat) (h : b < e) (u : Option Int) :
    pickMaxStart e u (singletonChainAux b n) = none ∧
    maxStopAux e (singletonChainAux b n) = e := by
  induction n generalizing b with
  | zero => simp [singletonChainAux, pickMaxStart, isEligible, maxStopAux, show b ≠ e by omega,
      show ¬ e < b by omega]
  | succ n ih =>
    obtain ⟨hp,hm⟩ := ih (b-1) (by omega)
    simp [singletonChainAux, pickMaxStart, hp, isEligible, maxStopAux, show b ≠ e by omega,
      show ¬ e < b by omega, hm]

lemma extract (b : Int) (n : Nat) (u : Option Int)
    (hu : ∀ a, u = some a → b < a) :
    mwChainAux (n+1) b u (singletonChainAux b n) = (n+1,[]) := by
  induction n generalizing b u with
  | zero =>
    cases u <;> simp_all [singletonChainAux, mwChainAux, pickMaxStart, isEligible, truncateRight]
  | succ n ih =>
    have hp := (below (b-1) b n (by omega) u).1
    have hi := ih (b-1) (some b) (by simp; omega)
    rw [singletonChainAux, mwChainAux, pickMaxStart, hp]
    cases u <;> simp_all [isEligible, truncateRight]

lemma back (d : Segment) : mwDual (singletonChain d.start d.stop d.le) = [d] := by
  have wt (b : Int) (n : Nat) : msegWeight (singletonChainAux b n) = n+1 := by
    induction n generalizing b <;> simp_all [singletonChainAux, msegWeight, segLen, Nat.add_comm]
  have ne (b : Int) (n : Nat) : singletonChainAux b n ≠ [] := by
    cases n <;> simp [singletonChainAux]
  have mx (b : Int) (n : Nat) : maxStop (singletonChainAux b n) (ne b n) = b := by
    cases n with
    | zero => rfl
    | succ n => exact (below (b-1) b n (by omega) none).2
  unfold mwDual singletonChain
  generalize he : (d.stop - d.start).toNat = n
  rw [wt, step n _ (ne _ _) n [] (by rw [wt, mx]; exact extract _ _ _ (by simp)), empty]
  have := d.le
  cases d
  simp only [List.cons.injEq, Segment.mk.injEq, mx, and_true] at *
  omega

end MW
open MW

theorem OMA.solution : type_of% @OMA.S_mo_304564.main := by
  refine ⟨⟨?_, ?_, rev, ?_⟩, fun m => conserve (msegWeight m) m (Nat.le_refl _), ?_, ?_⟩
  · intro d
    unfold Precedes
    omega
  · intro a b
    unfold Precedes
    omega
  · intro l
    refine ⟨(lang _).mpr ?_, sortCount l⟩
    exact (sorted l).imp (by
      intro a b h hp
      exact Int.not_lt_of_ge h hp.2.2)
  · intro d
    have hf : mwDual [d] = singletonChain d.start d.stop d.le := by
      unfold mwDual singletonChain
      simp only [msegWeight, segLen, Nat.add_zero]
      exact forward _ d rfl
    exact ⟨hf, back d, by rw [hf, back]⟩
  · simp only [Precedes, IsLanglandsOrdered, IsZelevinskyOrdered, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, false_implies, implies_true, and_true]
    decide +kernel
