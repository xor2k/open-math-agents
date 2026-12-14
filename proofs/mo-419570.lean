import OMAStatements.S_mo_419570

open OMA.S_mo_419570
namespace OracleProof
open OracleProg

abbrev SetB := Nat → Bool

variable {X Y Z : SetB} {e : OracleProg} {x y s t : Nat}

lemma monoBoth (X : SetB) (s t : Nat) (hle : s ≤ t) :
    (∀ e x y, eval s e X x = some y → eval t e X x = some y) ∧
    (∀ e x n y, evalMu s e X x n = some y → evalMu t e X x n = some y) := by
  induction s generalizing t with
  | zero => simp [eval, evalMu]
  | succ s ih =>
    cases t with
    | zero => cases hle
    | succ t =>
      obtain ⟨he, hm⟩ := ih t (Nat.le_of_succ_le_succ hle)
      constructor
      · intro p a b h
        cases p <;> simp only [eval] at h ⊢ <;> grind
      · intro p a n b h
        simp only [evalMu] at h ⊢
        grind

def Runs (X : SetB) (e : OracleProg) (x y : Nat) :=
  ∃ s, eval s e X x = some y

lemma up (h : eval s e X x = some y) (l : s ≤ t) :
    eval t e X x = some y := (monoBoth X s t l).1 _ _ _ h

lemma unique {z : Nat} (h : Runs X e x y) (g : Runs X e x z) : y = z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact Option.some.inj ((up hi (Nat.le_max_left i j)).symm.trans
    (up hj (Nat.le_max_right i j)))

lemma together {f : OracleProg} {a b : Nat} (h : Runs X e x y)
    (g : Runs X f a b) :
    ∃ k, eval k e X x = some y ∧ eval k f X a = some b := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨_, up hi (Nat.le_max_left i j), up hj (Nat.le_max_right i j)⟩

def ask (p : Option OracleProg) (e : OracleProg) :=
  match p with
  | none => query e
  | some f => comp f e

def tr (p : Option OracleProg) : OracleProg → OracleProg
  | .zero => .zero
  | .succ => .succ
  | .id => .id
  | .pair a b => .pair (tr p a) (tr p b)
  | .fst a => .fst (tr p a)
  | .snd a => .snd (tr p a)
  | .cond a b c => .cond (tr p a) (tr p b) (tr p c)
  | .comp a b => .comp (tr p a) (tr p b)
  | .primrec a b => .primrec (tr p a) (tr p b)
  | .query a => ask p (tr p a)
  | .mu a => .mu (tr p a)

lemma plain (e : OracleProg) : tr none e = e := by
  induction e <;> simp_all [tr, ask]

def Implements (p : Option OracleProg) (X B : SetB) :=
  match p with
  | none => X = B
  | some f => ∀ x, Runs X f x (if B x then 1 else 0)

variable {p q : Option OracleProg} {B : SetB}

lemma askOut (hp : Implements p X B) (h : eval (s+1) (ask p e) X x = some y) :
    ∃ a, eval s e X x = some a ∧ y = (if B a then 1 else 0) := by
  cases p with
  | none =>
    change X = B at hp
    subst X
    simp only [ask, eval] at h
    grind
  | some f =>
    simp only [ask, eval] at h
    split at h
    · contradiction
    · rename_i a ha
      exact ⟨a, ha, unique ⟨s, h⟩ (hp a)⟩

lemma askIn (hp : Implements p X B) (h : Runs X e x y) :
    Runs X (ask p e) x (if B y then 1 else 0) := by
  cases p with
  | none =>
    change X = B at hp
    subst X
    obtain ⟨k, hk⟩ := h
    exact ⟨k+1, by simp [ask, eval, hk]⟩
  | some f =>
    obtain ⟨k, hk, hl⟩ := together h (hp y)
    exact ⟨k+1, by simp [ask, eval, hk, hl]⟩

lemma simulate (hp : Implements p X B) (hq : Implements q Y B) (s : Nat) :
    (∀ e x y, eval s (tr p e) X x = some y → Runs Y (tr q e) x y) ∧
    (∀ e x n y, evalMu s (tr p e) X x n = some y →
      ∃ t, evalMu t (tr q e) Y x n = some y) := by
  induction s with
  | zero => simp [eval, evalMu]
  | succ s ih =>
    obtain ⟨he, hm⟩ := ih
    constructor
    · intro r a b h
      cases r with
      | zero | id | succ => exact ⟨1, by simpa only [tr, eval] using h⟩
      | query r =>
        obtain ⟨v, hv, rfl⟩ := askOut hp (e := tr p r) h
        exact askIn hq (he r a v hv)
      | pair r u =>
        simp only [tr, eval] at h
        split at h
        · rename_i i j hi hj
          obtain ⟨k, hk, hl⟩ := together (he r a i hi) (he u a j hj)
          exact ⟨k+1, by simp only [tr, eval, hk, hl, h]⟩
        · contradiction
      | fst r | snd r =>
        simp only [tr, eval] at h
        split at h
        · rename_i i hi
          obtain ⟨k, hk⟩ := he r a i hi
          exact ⟨k+1, by simp only [tr, eval, hk, h]⟩
        · contradiction
      | cond r u v =>
        simp only [tr, eval] at h
        split at h
        · contradiction
        · rename_i hi
          obtain ⟨k, hk, hl⟩ := together (he r a 0 hi) (he u a b h)
          exact ⟨k+1, by simp [tr, eval, hk, hl]⟩
        · rename_i i hi
          obtain ⟨k, hk, hl⟩ := together (he r a (i+1) hi) (he v a b h)
          exact ⟨k+1, by simp [tr, eval, hk, hl]⟩
      | comp r u =>
        simp only [tr, eval] at h
        split at h
        · contradiction
        · rename_i i hi
          obtain ⟨k, hk, hl⟩ := together (he u a i hi) (he r i b h)
          exact ⟨k+1, by simp [tr, eval, hk, hl]⟩
      | primrec r u =>
        simp only [tr, eval] at h
        split at h
        · rename_i hi
          obtain ⟨k, hk⟩ := he r _ b h
          exact ⟨k+1, by simp [tr, eval, hi, hk]⟩
        · rename_i i hi
          split at h
          · contradiction
          · rename_i j hj
            obtain ⟨k, hk, hl⟩ := together (he (.primrec r u) _ j hj) (he u _ b h)
            simp only [tr] at hk
            exact ⟨k+1, by simp [tr, eval, hi, hk, hl]⟩
      | mu r =>
        rw [tr, eval] at h
        obtain ⟨k, hk⟩ := hm r a 0 b h
        exact ⟨k+1, by rw [tr, eval, hk]⟩
    · intro r a n b h
      rw [evalMu] at h
      split at h
      · contradiction
      · rename_i hi
        obtain ⟨k, hk⟩ := he r _ 0 hi
        exact ⟨k+1, by simp only [evalMu, hk, h]⟩
      · rename_i i hi
        obtain ⟨k, hk⟩ := he r _ (i+1) hi
        obtain ⟨l, hl⟩ := hm r a (n+1) b h
        refine ⟨max k l + 1, ?_⟩
        rw [evalMu, up hk (Nat.le_max_left k l)]
        exact (monoBoth Y l _ (Nat.le_max_right k l)).2 _ _ _ _ hl

lemma transfer (h : TuringRed B X) (e : OracleProg) :
    ∃ f, ∀ x y, Runs B e x y ↔ Runs X f x y := by
  obtain ⟨p, hp⟩ := h
  have h₁ : Implements none B B := rfl
  have h₂ : Implements (some p) X B := hp
  refine ⟨tr (some p) e, fun x y => ?_⟩
  conv_lhs => rw [← plain e]
  constructor
  · rintro ⟨s, hs⟩
    exact (simulate h₁ h₂ s).1 e x y hs
  · rintro ⟨s, hs⟩
    apply (simulate h₂ h₁ s).1 e x y
    exact hs

lemma transRed (h : TuringRed Z B) (g : TuringRed B X) : TuringRed Z X := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := transfer g e
  exact ⟨f, fun x => (hf x _).mp (he x)⟩

lemma ceUp (h : CEIn Z B) (g : TuringRed B X) : CEIn Z X := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := transfer g e
  refine ⟨f, fun x => (he x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, y, hs⟩
    obtain ⟨t, ht⟩ := (hf x y).mp ⟨s, hs⟩
    exact ⟨t, y, ht⟩
  · rintro ⟨s, y, hs⟩
    obtain ⟨t, ht⟩ := (hf x y).mpr ⟨s, hs⟩
    exact ⟨t, y, ht⟩

lemma reflRed (X : SetB) : TuringRed X X :=
  ⟨.query .id, fun x => ⟨2, by simp [eval]⟩⟩

lemma bottom (X : SetB) : TuringRed (fun _ => false) X :=
  ⟨.zero, fun _ => ⟨1, rfl⟩⟩

def join (X Y : SetB) (x : Nat) :=
  if x.unpair.1 = 0 then X x.unpair.2 else Y x.unpair.2

lemma leftRed (X Y : SetB) : TuringRed X (join X Y) :=
  ⟨.query (.pair .zero .id), fun x => ⟨3, by simp [eval, join]⟩⟩

lemma rightRed (X Y : SetB) : TuringRed Y (join X Y) :=
  ⟨.query (.pair (.comp .succ .zero) .id), fun x => ⟨4, by simp [eval, join]⟩⟩

def branch (e f : OracleProg) : OracleProg :=
  .cond (.fst .id) (.comp e (.snd .id)) (.comp f (.snd .id))

lemma branchRuns (e f : OracleProg) (x y : Nat) (X : SetB) :
    Runs X (branch e f) x y ↔
      Runs X (if x.unpair.1 = 0 then e else f) x.unpair.2 y := by
  constructor
  · rintro ⟨s, hs⟩
    match s with
    | 0 | 1 | 2 => simp [branch, eval] at hs
    | 3 => cases h : x.unpair.1 <;> simp [branch, eval, h] at hs
    | k+4 =>
      cases h : x.unpair.1 <;> exact ⟨k+2, by simpa [branch, eval, h] using hs⟩
  · rintro ⟨k, hk⟩
    have hu := up hk (Nat.le_add_right k 2)
    cases h : x.unpair.1 <;> exact ⟨k+4, by simpa [branch, eval, h] using hu⟩

lemma joinRed (h : TuringRed X Z) (g : TuringRed Y Z) : TuringRed (join X Y) Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨branch e f, fun x => (branchRuns e f x _ Z).mpr ?_⟩
  by_cases hx : x.unpair.1 = 0
  · simpa [join, hx, Runs] using he x.unpair.2
  · simpa [join, hx, Runs] using hf x.unpair.2

lemma loop (s x n : Nat) (X : SetB) : evalMu s .succ X x n = none := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [evalMu]
    cases s <;> simp only [eval, ih]

lemma ceSelf (X : SetB) : CEIn X X := by
  refine ⟨.cond (.query .id) (.mu .succ) .zero, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨3, 0, by simp [eval, hx]⟩
  · rintro ⟨s, y, hs⟩
    cases hx : X x with
    | true => rfl
    | false =>
      match s with
      | 0 | 1 | 2 | _+3 => simp [eval, hx, loop] at hs

lemma domain {C : SetB} (h : CEIn C X) :
    ∃ e, ∀ x, C x = true ↔ ∃ y, Runs X e x y := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x => (he x).trans (by unfold Runs; exact exists_comm)⟩

lemma joinCE (h : CEIn Y X) : CEIn (join X Y) X := by
  obtain ⟨e, he⟩ := domain (ceSelf X)
  obtain ⟨f, hf⟩ := domain h
  refine ⟨branch e f, fun x => ?_⟩
  rw [exists_comm]
  change join X Y x = true ↔ ∃ y, Runs X (branch e f) x y
  simp only [branchRuns]
  by_cases hx : x.unpair.1 = 0
  · simpa [join, hx] using he x.unpair.2
  · simpa [join, hx] using hf x.unpair.2

end OracleProof

open OracleProof

theorem OMA.solution : type_of% @OMA.S_mo_419570.main := by
  refine ⟨reflRed, fun _ _ _ => transRed, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · intro h B C hb hc ce
      by_contra hn
      exact h (join B C) (joinRed hb hc)
        ⟨B, leftRed B C, fun g => hn (transRed (rightRed B C) g), joinCE ce⟩
    · intro h D hd
      rintro ⟨B, hb, hn, ce⟩
      exact hn (h B D (transRed hb hd) hd ce)
  · intro A D h hd E he
    exact h E (transRed he hd)
  · intro A ha D hd
    rintro ⟨B, _, hn, _⟩
    exact hn (transRed (transRed hd ha) (bottom B))
  · intro A E he hn ce h
    exact h E he ⟨_, bottom E, hn, ce⟩
  · intro A h hn D hd
    rintro ⟨B, hb, hdb, ce⟩
    rcases h.2 D hd with d | d
    · exact hdb (transRed d (bottom B))
    rcases h.2 B (transRed hb hd) with b | b
    · exact hn ⟨D, d, hd, ceUp ce b⟩
    · exact hdb (transRed hd b)
