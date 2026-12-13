import OMAStatements.S_mo_323474
import Mathlib

open OMA.S_mo_323474 Finset
namespace Chromatic

variable {n m k : ℕ}

lemma digit (c : Fin (k ^ n)) (i : Fin n) :
    (finFunctionFinEquiv.symm c i).val = decodeColor k c i := by
  rfl

def bits (n m : ℕ) := univ.filter fun i : Fin n => m.testBit i
def code (s : Finset (Fin n)) := ∑ i ∈ s, 2 ^ i.val

lemma enc (s : Finset (Fin n)) :
    (finFunctionFinEquiv (fun i => if i ∈ s then (1 : Fin 2) else 0)).val = code s := by
  rw [finFunctionFinEquiv_apply, code]
  trans ∑ i : Fin n, if i ∈ s then 2 ^ i.val else 0
  · apply sum_congr rfl
    intro i _
    split <;> simp
  rw [← sum_filter]
  simp

lemma bound (s : Finset (Fin n)) : code s < 2 ^ n := by
  rw [← enc]
  exact Fin.isLt _

lemma mem_bits {i : Fin n} : i ∈ bits n m ↔ m.testBit i = true := by simp [bits]

lemma decode (s : Finset (Fin n)) : bits n (code s) = s := by
  ext i
  rw [mem_bits, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← enc]
  change decodeColor 2 _ _ = 1 ↔ _
  rw [← digit, Equiv.symm_apply_apply]
  by_cases h : i ∈ s <;> simp [h]

lemma encode (h : m < 2 ^ n) : code (bits n m) = m := by
  let c : Fin (2 ^ n) := ⟨m,h⟩
  have he : (fun i => if i ∈ bits n m then (1 : Fin 2) else 0) = finFunctionFinEquiv.symm c := by
    funext i
    have d := digit c i
    simp only [decodeColor, c] at d
    simp only [mem_bits, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← d, c]
    split <;> omega
  rw [← enc, he, Equiv.apply_symm_apply]

lemma pc (n m : ℕ) : popcount n m = (bits n m).card := by
  unfold bits
  have e := sum_boole (s := (univ : Finset (Fin n))) (R := ℕ) (fun i : Fin n => m.testBit i = true)
  simp only [Nat.cast_id] at e
  rw [← e]
  clear e
  induction n with
  | zero => simp [popcount]
  | succ n ih => rw [popcount, Fin.sum_univ_castSucc, ih]; rfl

lemma pc_le (n m : ℕ) : popcount n m ≤ n := by
  rw [pc]
  simpa using card_le_univ (bits n m)

lemma erase_bits (h : m < 2 ^ n) {i : Fin n} (hi : m.testBit i) :
    bits n (m - 2 ^ i.val) = (bits n m).erase i := by
  have e : code ((bits n m).erase i) + 2 ^ i.val = m := by
    rw [code, sum_erase_add _ _ (mem_bits.mpr hi)]
    exact encode h
  rw [← (show code ((bits n m).erase i) = m - 2 ^ i.val by omega), decode]

lemma sums {α M : Type} [DecidableEq α] [AddCommMonoid M] {l : List α}
    (h : l.Nodup) (f : α → M) :
    l.foldl (fun a x => a + f x) 0 = ∑ x ∈ l.toFinset, f x := by
  rw [List.sum_toFinset f h, List.sum_eq_foldl, List.foldl_map]

lemma rlist (n : ℕ) : (List.range n).toFinset = range n := by ext; simp

lemma sr (n : ℕ) (f : ℕ → ℤ) : sumInt (List.range n) f = ∑ i ∈ range n, f i := by
  rw [sumInt, sums List.nodup_range, rlist]

lemma sf (f : Fin n → ℤ) : sumInt (List.finRange n) f = ∑ i, f i := by
  simp [sumInt, sums (List.nodup_finRange n)]

lemma len {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).length = (l.toFinset.filter fun x => p x).card := by
  rw [← List.toFinset_card_of_nodup (h.filter p)]
  congr 1
  ext
  simp

lemma sign (n : ℕ) : negOnePow n = (-1 : ℤ)^n := by
  unfold negOnePow
  split
  next h => rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  next h => rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

variable {G : FinGraph} {S T U a b : ℕ}

abbrev V (G : FinGraph) := Fin G.numVerts
abbrev E (G : FinGraph) := Fin G.edges.length

def ball (G : FinGraph) (S : ℕ) (u : V G) (l : ℕ) :=
  univ.filter (fun v => reachN G S l u v)

lemma mb {u v : V G} {l : ℕ} : v ∈ ball G S u l ↔ reachN G S l u v := by
  simp [ball]

lemma step {u v : V G} {l : ℕ} :
    v ∈ ball G S u (l+1) ↔ v ∈ ball G S u l ∨
      ∃ w ∈ ball G S u l, stepReach G S w v := by
  simp [mb, reachN, List.any_eq_true]

lemma stable (G : FinGraph) (S : ℕ) (u : V G) :
    ball G S u (G.numVerts+1) = ball G S u G.numVerts := by
  suffices ∀ l, ball G S u (l+1) = ball G S u l ∨ l < (ball G S u l).card by
    exact (this _).resolve_right (not_lt.mpr (by simpa using card_le_univ (ball G S u G.numVerts)))
  intro l
  induction l with
  | zero =>
    right
    exact card_pos.mpr ⟨u, by simp [mb, reachN]⟩
  | succ l ih =>
    rcases ih with h | h
    · left
      ext v
      rw [step, h, ← step, h]
    by_cases he : ball G S u (l+1) = ball G S u l
    · left
      ext v
      rw [step, he, ← step, he]
    right
    have hs : ball G S u l ⊂ ball G S u (l+1) :=
      ⟨fun _ h => step.mpr (.inl h), fun h' => he (Subset.antisymm h' (fun _ q => step.mpr (.inl q)))⟩
    exact Nat.succ_lt_succ h |>.trans_le (card_lt_card hs)

lemma walk {P : V G → Prop} {u v : V G} (h : connected G S u v)
    (hu : P u) (hs : ∀ x y, P x → stepReach G S x y → P y) : P v := by
  suffices ∀ l, ∀ w ∈ ball G S u l, P w from this _ v (mb.mpr h)
  intro l
  induction l with
  | zero => simpa [mb, reachN] using hu
  | succ l ih =>
    intro w hw
    rcases step.mp hw with hh | ⟨x,hx,he⟩
    · exact ih _ hh
    exact hs x w (ih x hx) he

lemma reflC (u : V G) : connected G S u u := by
  unfold connected
  suffices ∀ l, reachN G S l u u from this _
  intro l
  induction l <;> simp_all [reachN]

lemma nextC {u v w : V G} (h : connected G S u v) (e : stepReach G S v w) :
    connected G S u w := by
  apply mb.mp
  rw [← stable]
  exact step.mpr (.inr ⟨_,mb.mpr h,e⟩)

lemma transC {u v w : V G} (h : connected G S u v) (e : connected G S v w) :
    connected G S u w :=
  walk (P := fun x => connected G S u x) e h (fun _ _ => nextC)

lemma step_iff {u v : V G} : stepReach G S u v ↔ u = v ∨
    ∃ i ∈ bits G.edges.length S,
      ((G.edges.get i).1 = u ∧ (G.edges.get i).2 = v) ∨
      ((G.edges.get i).2 = u ∧ (G.edges.get i).1 = v) := by
  simp [stepReach, mem_bits, List.any_eq_true]

lemma revC {u v : V G} (h : connected G S u v) : connected G S v u := by
  apply walk (P := fun x => connected G S x u) h (reflC _)
  intro x y hx he
  refine transC (nextC (reflC y) ?_) hx
  rw [step_iff] at he ⊢
  aesop

lemma monoC (h : bits G.edges.length S ⊆ bits G.edges.length T)
    {u v : V G} (e : connected G S u v) : connected G T u v := by
  apply walk (P := fun x => connected G T u x) e (reflC _)
  intro x y hx he
  apply nextC hx
  rw [step_iff] at he ⊢
  exact he.imp_right fun ⟨i,hi,hh⟩ => ⟨i,h hi,hh⟩

lemma rep_eq {u v : V G} (h : connected G S u v) : compRep G S u = compRep G S v := by
  have he : connected G S u = connected G S v := by
    funext w
    exact Bool.eq_iff_iff.mpr ⟨transC (revC h), transC h⟩
  have hm : v ∈ (List.finRange G.numVerts).filter (connected G S v) := by simp [reflC]
  unfold compRep
  rw [he]
  cases heq : (List.finRange G.numVerts).filter (connected G S v) with
  | nil => simp [heq] at hm
  | cons => rfl

lemma repConn (G : FinGraph) (S : ℕ) (u : V G) : connected G S u (compRep G S u) := by
  unfold compRep
  cases h : (List.finRange G.numVerts).filter (connected G S u) with
  | nil => exact reflC _
  | cons w l =>
    have : w ∈ (List.finRange G.numVerts).filter (connected G S u) := by simp [h]
    exact (List.mem_filter.mp this).2

def reps (G : FinGraph) (S : ℕ) := univ.filter fun u => isCompRep G S u

lemma mr {u : V G} : u ∈ reps G S ↔ compRep G S u = u := by simp [reps, isCompRep]

lemma rep_mem (G : FinGraph) (S : ℕ) (u : V G) : compRep G S u ∈ reps G S :=
  mr.mpr (rep_eq (repConn G S u)).symm

lemma nc (G : FinGraph) (S : ℕ) : numComponents G S = (reps G S).card := by
  simp [numComponents, len (List.nodup_finRange _), reps]

lemma subsets (r : Finset (Fin n)) (x : ℤ) :
    (∑ m ∈ range (2 ^ n), if bits n m ⊆ r then x ^ popcount n m else 0) =
      (1+x)^r.card := by
  rw [← sum_filter, ← prod_const, prod_one_add (f := fun _ => x)]
  refine sum_bij (fun m _ => bits n m) (fun _ h => mem_powerset.mpr (mem_filter.mp h).2)
    ?_ ?_ (fun _ _ => by rw [pc, prod_const])
  · intro a ha b hb he
    rw [← encode (mem_range.mp (mem_filter.mp ha).1), he,
      encode (mem_range.mp (mem_filter.mp hb).1)]
  intro s hs
  refine ⟨code s, mem_filter.mpr ⟨mem_range.mpr (bound s), ?_⟩, decode s⟩
  rw [decode]
  exact mem_powerset.mp hs

def bad (G : FinGraph) (f : V G → Fin k) : Finset (E G) :=
  univ.filter fun i => f (G.edges.get i).1 = f (G.edges.get i).2

lemma bad_mem {f : V G → Fin k} {i : E G} :
    i ∈ bad G f ↔ f (G.edges.get i).1 = f (G.edges.get i).2 := by simp [bad]

lemma proper (G : FinGraph) (c : Fin (k ^ G.numVerts)) :
    isProperColorCode G k c ↔ bad G (finFunctionFinEquiv.symm c) = ∅ := by
  rw [isProperColorCode, List.all_eq_true, eq_empty_iff_forall_notMem]
  simp only [decide_eq_true_eq, bad_mem, ← Fin.val_inj, digit]
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  intro h e he
  obtain ⟨i,rfl⟩ := List.get_of_mem he
  exact h i

lemma proper_count (G : FinGraph) (k : ℕ) :
    properColoringCount G k = (univ.filter fun f : V G → Fin k => bad G f = ∅).card := by
  rw [properColoringCount, len List.nodup_range, rlist]
  symm
  apply card_bij (fun f _ => (finFunctionFinEquiv f).val)
  · intro f hf
    exact mem_filter.mpr ⟨mem_range.mpr (Fin.isLt _), (proper G _).mpr
      (by rw [Equiv.symm_apply_apply]; exact (mem_filter.mp hf).2)⟩
  · intro f _ g _ he
    exact finFunctionFinEquiv.injective (Fin.ext he)
  intro c hc
  let d : Fin (k ^ G.numVerts) := ⟨c,mem_range.mp (mem_filter.mp hc).1⟩
  exact ⟨finFunctionFinEquiv.symm d,mem_filter.mpr ⟨mem_univ _,(proper G d).mp
    (mem_filter.mp hc).2⟩, by rw [Equiv.apply_symm_apply]⟩

lemma constant_on {f : V G → Fin k} (h : bits G.edges.length S ⊆ bad G f)
    (u : V G) : f (compRep G S u) = f u := by
  apply walk (P := fun x => f x = f u) (repConn G S u) rfl
  intro x y hx he
  rcases step_iff.mp he with rfl | ⟨i,hi,hh⟩
  · exact hx
  have eq := bad_mem.mp (h hi)
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact eq.trans hx | exact eq.symm.trans hx

def extendC (G : FinGraph) (S : ℕ) (g : ↥(reps G S) → Fin k) (v : V G) :=
  g ⟨_, rep_mem G S v⟩

lemma count_const (G : FinGraph) (S k : ℕ) :
    (univ.filter fun f : V G → Fin k => bits G.edges.length S ⊆ bad G f).card =
      k ^ numComponents G S := by
  rw [nc]
  symm
  trans (univ : Finset (↥(reps G S) → Fin k)).card
  · simp
  apply card_bij (fun g _ => extendC G S g)
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => bad_mem.mpr ?_⟩
    apply congrArg g
    apply Subtype.ext
    apply rep_eq
    exact nextC (reflC _) (step_iff.mpr (.inr ⟨i,hi,.inl ⟨rfl,rfl⟩⟩))
  · intro g _ l _ he
    funext v
    have e : (⟨_,rep_mem G S v.val⟩ : ↥(reps G S)) = v := Subtype.ext (mr.mp v.property)
    exact (congrArg g e).symm.trans ((congrFun he v.val).trans (congrArg l e))
  intro f hf
  exact ⟨fun v => f v.val, mem_univ _, funext (constant_on (mem_filter.mp hf).2)⟩

lemma whitney (G : FinGraph) (k : ℕ) : (properColoringCount G k : ℤ) = whitneyPoly G k := by
  rw [proper_count, ← sum_boole, whitneyPoly, sr]
  trans ∑ f : V G → Fin k, ∑ S ∈ range (2 ^ G.edges.length),
    if bits G.edges.length S ⊆ bad G f then (-1 : ℤ)^popcount G.edges.length S else 0
  · apply sum_congr rfl
    intro f _
    rw [subsets]
    by_cases h : bad G f = ∅
    · simp [h]
    simp [h, card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, sum_const, count_const, sign, nsmul_eq_mul, Nat.cast_pow, mul_comm]

lemma valid : isValidState G S a ↔ S < 2 ^ G.edges.length ∧
    a < 2 ^ G.numVerts ∧ bits G.numVerts a ⊆ reps G S := by
  simp only [isValidState, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, Bool.or_eq_true, Bool.not_eq_true', and_assoc,
    subset_iff, mem_bits, reps, mem_filter, mem_univ, true_and]
  grind

lemma fold_term (b : Bool) (x y : ℕ) : (if b then x+y else x) = x + (if b then y else 0) := by
  cases b <;> simp

lemma rank (G : FinGraph) (i j : ℕ) :
    (chainRank G i j : ℤ) =
      ∑ S ∈ range (2 ^ G.edges.length),
        if popcount G.edges.length S = i then
          ∑ a ∈ range (2 ^ G.numVerts),
            if isValidState G S a ∧ popcount G.numVerts a = j then (1 : ℤ) else 0
        else 0 := by
  unfold chainRank
  simp only [fold_term]
  rw [sums List.nodup_range, rlist, Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  simp only [apply_ite Nat.cast, Nat.cast_zero, len List.nodup_range, rlist, sum_boole,
    Bool.and_eq_true, beq_iff_eq]

lemma inner (G : FinGraph) (i d : ℕ) (t : ℤ) :
    (∑ j ∈ range (G.numVerts+1), t^(d*j) * (chainRank G i j : ℤ)) =
    ∑ S ∈ range (2^G.edges.length), if popcount G.edges.length S = i then
      (1+t^d)^numComponents G S else 0 := by
  simp_rw [rank, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  by_cases he : popcount G.edges.length S = i
  · simp only [he, if_true, mul_sum]
    rw [sum_comm, nc, ← subsets]
    apply sum_congr rfl
    intro a ha
    rw [sum_eq_single_of_mem (popcount G.numVerts a)
      (mem_range.mpr (Nat.lt_succ_of_le (pc_le _ _)))]
    · simp [valid, mem_range.mp hS, mem_range.mp ha, pow_mul]
    intro j _ hj
    simp [Ne.symm hj]
  simp [he]

lemma euler (G : FinGraph) (d : ℕ) (t : ℤ) :
    gradedEuler G d t = whitneyPoly G (1+t^d) := by
  unfold gradedEuler whitneyPoly
  simp_rw [sr, inner, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single_of_mem (popcount G.edges.length S)
    (mem_range.mpr (Nat.lt_succ_of_le (pc_le _ _)))]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

def labels (G : FinGraph) (T a : ℕ) :=
  (bits G.numVerts a).image (compRep G T)

lemma lab_sub (G : FinGraph) (T a : ℕ) : labels G T a ⊆ reps G T := by
  intro u hu
  obtain ⟨w,_,rfl⟩ := mem_image.mp hu
  exact rep_mem G T w

lemma fiber (h : isValidState G S a) (T : ℕ) (u : V G) :
    countXInTarget G S T a u =
      ((bits G.numVerts a).filter fun w => compRep G T w = u).card := by
  rw [countXInTarget, len (List.nodup_finRange _)]
  congr 1
  ext w
  have hh : a.testBit w → isCompRep G S w := fun hw =>
    (mem_filter.mp ((valid.mp h).2.2 (mem_bits.mpr hw))).2
  simp [mem_bits]
  tauto

lemma no_collision (h : isValidState G S a) (T : ℕ) :
    (∀ u ∈ reps G T, countXInTarget G S T a u ≤ 1) ↔
      (labels G T a).card = (bits G.numVerts a).card := by
  simp_rw [fiber h, card_le_one]
  rw [labels, card_image_iff]
  constructor
  · intro hn x hx y hy he
    exact hn _ (rep_mem G T y) x (mem_filter.mpr ⟨hx,he⟩) y (mem_filter.mpr ⟨hy,rfl⟩)
  intro hin u _ x hx y hy
  exact hin (mem_filter.mp hx).1 (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

lemma merge (h : isValidState G S a) (T : ℕ) : mergeMask G S T a =
    if (labels G T a).card = (bits G.numVerts a).card
    then some (code (labels G T a)) else none := by
  let l := (List.finRange G.numVerts).filter (isCompRep G T)
  have hl : l.toFinset = reps G T := by ext; simp [l,reps]
  have ok : l.any (fun u => decide (2 ≤ countXInTarget G S T a u)) = false ↔
      (labels G T a).card = (bits G.numVerts a).card := by
    rw [← no_collision h, ← hl, List.any_eq_false]
    simp only [List.mem_toFinset, decide_eq_true_eq]
    exact forall_congr' fun u => forall_congr' fun _ => by omega
  unfold mergeMask
  dsimp only
  by_cases hc : (labels G T a).card = (bits G.numVerts a).card
  · rw [if_pos hc, if_neg (by exact fun ht => Bool.false_ne_true ((ok.mpr hc).symm.trans ht))]
    congr 1
    simp only [fold_term]
    rw [sums ((List.nodup_finRange _).filter _), hl, ← sum_filter, code]
    congr 1
    ext u
    rw [mem_filter, beq_iff_eq]
    have he : u ∈ labels G T a ↔ 0 < countXInTarget G S T a u := by
      rw [fiber h, card_pos]
      simp [labels, Finset.Nonempty]
    constructor
    · exact fun ⟨_,hu⟩ => he.mpr (by omega)
    intro hu
    have hs := lab_sub G T a hu
    have hn := (no_collision h T).mpr hc u hs
    exact ⟨hs, by have := he.mp hu; omega⟩
  rw [if_neg hc, if_pos (by exact Bool.eq_true_of_not_eq_false (mt ok.mp hc))]

lemma merge_info (h : isValidState G S a) (ht : T < 2 ^ G.edges.length)
    (he : mergeMask G S T a = some b) :
    isValidState G T b ∧ popcount G.numVerts b = popcount G.numVerts a := by
  rw [merge h] at he
  split at he
  next hc =>
    cases he
    rw [valid, pc, pc, decode]
    exact ⟨⟨ht,bound _,lab_sub G T a⟩,hc⟩
  contradiction

lemma compose (h : isValidState G S a) (ht : T < 2 ^ G.edges.length)
    (hs : bits G.edges.length T ⊆ bits G.edges.length U) :
    (mergeMask G S T a).bind (mergeMask G T U) = mergeMask G S U a := by
  let b := code (labels G T a)
  have hb : bits G.numVerts b = labels G T a := decode _
  have hv : isValidState G T b := valid.mpr ⟨ht,bound _,hb ▸ lab_sub G T a⟩
  have eq : labels G U b = labels G U a := by
    unfold labels
    rw [hb, labels, image_image]
    have hh : compRep G U ∘ compRep G T = compRep G U := by
      funext x
      exact (rep_eq (monoC hs (repConn G T x))).symm
    rw [hh]
  have h₁ : (labels G T a).card ≤ (bits G.numVerts a).card := card_image_le
  have h₂ : (labels G U a).card ≤ (labels G T a).card := by
    rw [← eq, ← hb]
    exact card_image_le
  rw [merge h, merge h]
  split
  · change mergeMask G T U b = _
    rw [merge hv, eq, hb]
    split <;> split <;> first | rfl | omega
  split <;> first | rfl | omega

def push (G : FinGraph) (S T : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  ∑ a ∈ range (2 ^ G.numVerts),
    if isValidState G S a ∧ mergeMask G S T a = some b then f a else 0

lemma diff (v : Cochain) (h : isValidState G T b) :
    chromDiff G v T b =
      ∑ i ∈ bits G.edges.length T,
        negOnePow (popcount i.val (T-2^i.val)) * push G (T-2^i.val) T (v (T-2^i.val)) b := by
  rw [chromDiff, if_pos h, sf, bits, sum_filter]
  simp only [sr, push, Bool.and_eq_true, beq_iff_eq]

lemma push_comp (ht : T < 2 ^ G.edges.length)
    (hs : bits G.edges.length T ⊆ bits G.edges.length U) (f : ℕ → ℤ) (b : ℕ) :
    push G T U (push G S T f) b = push G S U f b := by
  unfold push
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : isValidState G S a
  · rw [← compose ha ht hs]
    cases he : mergeMask G S T a with
    | none => simp [ha]
    | some c =>
      have hc := (merge_info ha ht he).1
      rw [sum_eq_single_of_mem c (mem_range.mpr (valid.mp hc).2.1)]
      · simp [ha,hc]
      intro d _ hd
      simp [Ne.symm hd]
  simp [ha]

lemma twice (v : Cochain) (ht : T < 2 ^ G.edges.length)
    (hs : bits G.edges.length T ⊆ bits G.edges.length U) (b : ℕ) :
    push G T U (chromDiff G v T) b =
      ∑ j ∈ bits G.edges.length T,
        negOnePow (popcount j.val (T-2^j.val)) * push G (T-2^j.val) U (v (T-2^j.val)) b := by
  conv_rhs => enter [2,j,2]; rw [← push_comp ht hs]
  unfold push
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : isValidState G T a ∧ mergeMask G T U a = some b
  · rw [if_pos ha, diff v ha.1]
    simp only [if_pos ha, push]
  simp [ha]

lemma pc_sub (h : T < 2 ^ n) {i : Fin n} (hi : i ∈ bits n T)
    (l : ℕ) (hl : l ≤ n) :
    popcount l T = popcount l (T-2^i.val) + if i.val < l then 1 else 0 := by
  induction l with
  | zero => simp [popcount]
  | succ l ih =>
    have e : (T-2^i.val).testBit l = true ↔ l ≠ i.val ∧ T.testBit l = true := by
      let j : Fin n := ⟨l,hl⟩
      change (T-2^i.val).testBit j.val = true ↔ _
      rw [← mem_bits, erase_bits h (mem_bits.mp hi), mem_erase, mem_bits]
      simp [j, Fin.ext_iff]
    specialize ih (by omega)
    rw [popcount, popcount, ih]
    by_cases he : l = i.val
    · subst l
      have hh := mem_bits.mp hi
      simp [hh] at e
      simp [hh,e]
    have hr : i.val < l+1 ↔ i.val < l := by omega
    have hh := e.trans (and_iff_right he)
    simp only [hr, hh, add_right_comm]

lemma degree (G : FinGraph) (i j : ℕ) (v : Cochain)
    (hv : ∀ S a, (popcount G.edges.length S ≠ i ∨ popcount G.numVerts a ≠ j) → v S a = 0)
    (T b : ℕ) (ht : popcount G.edges.length T ≠ i+1 ∨ popcount G.numVerts b ≠ j) :
    chromDiff G v T b = 0 := by
  by_cases hb : isValidState G T b
  · rw [diff v hb]
    apply sum_eq_zero
    intro e he
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro a _
    split
    next h =>
      have hT := (valid.mp hb).1
      have hx := (merge_info h.1 hT h.2).2
      have hy := pc_sub hT he _ le_rfl
      rw [if_pos e.isLt] at hy
      apply hv
      omega
    rfl
  simp [chromDiff,hb]

def path (G : FinGraph) (v : Cochain) (U b : ℕ) (i j : E G) :=
  if j ≠ i then
    negOnePow (popcount i.val (U-2^i.val)) *
      (negOnePow (popcount j.val (U-2^i.val-2^j.val)) *
        push G (U-2^i.val-2^j.val) U (v (U-2^i.val-2^j.val)) b)
  else 0

lemma expand (v : Cochain) (h : isValidState G U b) :
    chromDiff G (chromDiff G v) U b =
    ∑ i ∈ bits G.edges.length U, ∑ j ∈ bits G.edges.length U, path G v U b i j := by
  rw [diff _ h]
  apply sum_congr rfl
  intro i hi
  have hu := (valid.mp h).1
  have ht := Nat.lt_of_le_of_lt (Nat.sub_le U (2^i.val)) hu
  have he := erase_bits hu (mem_bits.mp hi)
  have hs : bits G.edges.length (U-2^i.val) ⊆ bits G.edges.length U :=
    he.symm ▸ erase_subset _ _
  rw [twice v ht hs, he, mul_sum]
  unfold path
  rw [← sum_filter, filter_ne']

lemma same (h : U < 2 ^ n) {i : Fin n} (hi : i ∈ bits n U) :
    popcount i.val (U-2^i.val) = popcount i.val U := by
  simpa using (pc_sub h hi i.val i.isLt.le).symm

lemma opposite (h : U < 2 ^ G.edges.length) {i j : E G}
    (hi : i ∈ bits G.edges.length U) (hj : j ∈ bits G.edges.length U)
    (lt : i < j) (v : Cochain) (b : ℕ) :
    path G v U b i j + path G v U b j i = 0 := by
  have hi' : i ∈ bits G.edges.length (U-2^j.val) := by
    rw [erase_bits h (mem_bits.mp hj)]
    exact mem_erase.mpr ⟨lt.ne,hi⟩
  have hj' : j ∈ bits G.edges.length (U-2^i.val) := by
    rw [erase_bits h (mem_bits.mp hi)]
    exact mem_erase.mpr ⟨lt.ne',hj⟩
  have h₁ := pc_sub h hi j.val j.isLt.le
  have h₂ := pc_sub h hj i.val i.isLt.le
  rw [if_pos (show i.val < j.val from lt)] at h₁
  rw [if_neg (show ¬ j.val < i.val from not_lt.mpr lt.le), add_zero] at h₂
  unfold path
  rw [if_pos lt.ne', if_pos lt.ne, same h hi, same h hj,
    same (lt_of_le_of_lt (Nat.sub_le _ _) h) hj',
    same (lt_of_le_of_lt (Nat.sub_le _ _) h) hi',
    h₁, h₂, Nat.sub_right_comm U (2^i.val) (2^j.val)]
  simp only [sign, pow_succ]
  ring

lemma square (G : FinGraph) (v : Cochain) (U b : ℕ) :
    chromDiff G (chromDiff G v) U b = 0 := by
  by_cases hb : isValidState G U b
  · rw [expand v hb]
    have hu := (valid.mp hb).1
    suffices ∀ z : ℤ, z + z = 0 → z = 0 by
      apply this
      conv_lhs => arg 2; rw [sum_comm]
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro i hi
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      rcases lt_trichotomy i j with h | rfl | h
      · exact opposite hu hi hj h v b
      · simp [path]
      rw [add_comm]
      exact opposite hu hj hi h v b
    omega
  simp [chromDiff,hb]

lemma odd_case (G : FinGraph) (d : ℕ) (hd : d % 2 = 1) (hg : 1 ≤ G.numVerts) :
    gradedEuler G d (-1) = 0 := by
  rw [euler, Odd.neg_one_pow (Nat.odd_iff.mpr hd), add_neg_cancel, whitneyPoly, sr]
  apply sum_eq_zero
  intro S _
  have hn : (reps G S).Nonempty := ⟨_,rep_mem G S ⟨0,hg⟩⟩
  rw [nc, zero_pow (card_pos.mpr hn).ne', mul_zero]

lemma even_case (G : FinGraph) (d : ℕ) (hd : d % 2 = 0) :
    gradedEuler G d (-1) = (properColoringCount G 2 : ℤ) := by
  rw [euler, Even.neg_one_pow (Nat.even_iff.mpr hd), whitney]
  norm_num

lemma recover (G : FinGraph) (k : ℕ) :
    gradedEuler G 1 ((k : ℤ)-1) = (properColoringCount G k : ℤ) := by
  rw [euler, pow_one, add_sub_cancel, whitney]

lemma examples :
    gradedEuler graphK2 1 (-1) = 0 ∧
    gradedEuler graphK2 2 (-1) = 2 ∧
    gradedEuler graphK3 1 (-1) = 0 ∧
    gradedEuler graphK3 2 (-1) = 0 ∧
    gradedEuler graphK3 1 2 = 6 := by
  refine ⟨odd_case _ _ rfl (by decide), ?_, odd_case _ _ rfl (by decide), ?_, ?_⟩
  · rw [even_case _ _ rfl]
    decide
  · rw [even_case _ _ rfl]
    decide
  · rw [show (2 : ℤ) = (↑(3 : ℕ) : ℤ) - 1 by decide, recover]
    decide

end Chromatic

open Chromatic

theorem OMA.solution : type_of% @OMA.S_mo_323474.main :=
  ⟨whitney, degree, square, euler, recover, odd_case, even_case, examples⟩
