import OMAStatements.S_mo_355395

namespace OMA.P_mo_355395

open OMA.S_mo_355395

/-! ### Definable predicates -/

abbrev SP : Type := Set R → Set R → (ℕ → R) → Prop

def D (P : SP) : Prop := ∃ φ, ∀ X Y v, Sat X Y φ v ↔ P X Y v

lemma D.congr {P Q : SP} (h : D P) (h' : ∀ X Y v, P X Y v ↔ Q X Y v) : D Q := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨φ, fun X Y v => (hφ X Y v).trans (h' X Y v)⟩
lemma D.not {P : SP} (h : D P) : D fun X Y v => ¬ P X Y v := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨.neg φ, fun X Y v => not_congr (hφ X Y v)⟩
lemma D.and {P Q : SP} (h : D P) (h' : D Q) : D fun X Y v => P X Y v ∧ Q X Y v := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := h'; exact ⟨.and φ ψ, fun X Y v => and_congr (hφ X Y v) (hψ X Y v)⟩
lemma D.or {P Q : SP} (h : D P) (h' : D Q) : D fun X Y v => P X Y v ∨ Q X Y v :=
  (h.not.and h'.not).not.congr fun X Y v => by tauto
lemma D.imp {P Q : SP} (h : D P) (h' : D Q) : D fun X Y v => P X Y v → Q X Y v :=
  (h.and h'.not).not.congr fun X Y v => by tauto
lemma D.iff {P Q : SP} (h : D P) (h' : D Q) : D fun X Y v => P X Y v ↔ Q X Y v :=
  ((h.imp h').and (h'.imp h)).congr fun X Y v => by tauto
lemma D.all {P : R → SP} (h : D fun X Y w => P (w 0) X Y fun n => w (n + 1)) : D fun X Y v => ∀ x, P x X Y v := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨.all φ, fun X Y v => forall_congr' fun x => hφ X Y (cons x v)⟩
lemma D.ex {P : R → SP} (h : D fun X Y w => P (w 0) X Y fun n => w (n + 1)) : D fun X Y v => ∃ x, P x X Y v :=
  (D.all (P := fun x X Y v => ¬ P x X Y v) h.not).not.congr fun X Y v => by push Not; rfl
lemma D.alln {P : ℕ → SP} (h : D fun X Y w => P (w 0 0) X Y fun n => w (n + 1)) : D fun X Y v => ∀ n, P n X Y v :=
  (D.all (P := fun x X Y v => P (x 0) X Y v) h).congr fun X Y v => ⟨fun h n => h fun _ => n, fun h x => h _⟩
lemma D.exn {P : ℕ → SP} (h : D fun X Y w => P (w 0 0) X Y fun n => w (n + 1)) : D fun X Y v => ∃ n, P n X Y v :=
  (D.ex (P := fun x X Y v => P (x 0) X Y v) h).congr fun X Y v => ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨n, h⟩ => ⟨fun _ => n, h⟩⟩

lemma D.app (i j k : ℕ) : D fun _ _ v => v i (v j 0) = v k 0 := ⟨.app i j k, fun _ _ _ => Iff.rfl⟩
lemma D.add (i j k : ℕ) : D fun _ _ v => v i 0 + v j 0 = v k 0 := ⟨.add i j k, fun _ _ _ => Iff.rfl⟩
lemma D.mul (i j k : ℕ) : D fun _ _ v => v i 0 * v j 0 = v k 0 := ⟨.mul i j k, fun _ _ _ => Iff.rfl⟩
lemma D.memX (i : ℕ) : D fun X _ v => v i ∈ X := ⟨.memX i, fun _ _ _ => Iff.rfl⟩
lemma D.memY (i : ℕ) : D fun _ Y v => v i ∈ Y := ⟨.memY i, fun _ _ _ => Iff.rfl⟩

lemma D.ren {P : SP} (h : D P) (r : ℕ → ℕ) : D fun X Y v => P X Y fun i => v (r i) := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : ∀ φ : Fm, ∀ r : ℕ → ℕ, D fun X Y v => Sat X Y φ fun i => v (r i) := by
    intro φ
    induction φ with
    | app i j k => exact fun r => D.app (r i) (r j) (r k)
    | add i j k => exact fun r => D.add (r i) (r j) (r k)
    | mul i j k => exact fun r => D.mul (r i) (r j) (r k)
    | memX i => exact fun r => D.memX (r i)
    | memY i => exact fun r => D.memY (r i)
    | neg φ ih => exact fun r => (ih r).not
    | and φ ψ ih ih' => exact fun r => (ih r).and (ih' r)
    | all φ ih =>
      intro r
      refine D.all (P := fun x X Y v => Sat X Y φ (cons x fun i => v (r i))) ?_
      refine (ih fun i => Nat.casesOn i 0 fun i => r i + 1).congr fun X Y v => ?_
      refine Eq.to_iff (congrArg _ ?_)
      funext i; cases i <;> rfl
  exact (h1 φ r).congr fun X Y v => hφ X Y _

/-! ### Arithmetic -/

lemma D.le (i j : ℕ) : D fun _ _ v => v i 0 ≤ v j 0 :=
  (D.exn (P := fun n _ _ v => v i 0 + n = v j 0) (D.add (i + 1) 0 (j + 1))).congr fun _ _ v =>
    ⟨fun ⟨n, h⟩ => by omega, fun h => ⟨v j 0 - v i 0, by omega⟩⟩
lemma D.eq (i j : ℕ) : D fun _ _ v => v i 0 = v j 0 :=
  ((D.le i j).and (D.le j i)).congr fun _ _ v => by omega
lemma D.succ (i j : ℕ) : D fun _ _ v => v i 0 + 1 = v j 0 :=
  ((D.le j i).not.and (D.alln (P := fun n _ _ v => ¬ v j 0 ≤ n → n ≤ v i 0) ((D.le (j + 1) 0).not.imp (D.le 0 (i + 1))))).congr
    fun _ _ v => ⟨fun ⟨h1, h2⟩ => by
      by_contra h
      have := h2 (v i 0 + 1) (by omega)
      omega, fun h => ⟨by omega, fun n hn => by omega⟩⟩
lemma D.const (k : ℕ) : ∀ i, D fun _ _ v => v i 0 = k := by
  induction k with
  | zero => exact fun i => (D.add i i i).congr fun _ _ v => by omega
  | succ k ih =>
    intro i
    exact (D.exn (P := fun n _ _ v => n = k ∧ n + 1 = v i 0) ((ih 0).and (D.succ 0 (i + 1)))).congr fun _ _ v =>
      ⟨fun ⟨n, h1, h2⟩ => by omega, fun h => ⟨k, rfl, h.symm⟩⟩
lemma D.pr (i j k : ℕ) : D fun _ _ v => Nat.pair (v i 0) (v j 0) = v k 0 := by
  have h1 : D fun _ _ v => (¬ v j 0 ≤ v i 0 ∧ ∃ s, v j 0 * v j 0 = s ∧ s + v i 0 = v k 0) ∨
      (v j 0 ≤ v i 0 ∧ ∃ s, v i 0 * v i 0 = s ∧ ∃ t, s + v i 0 = t ∧ t + v j 0 = v k 0) :=
    ((D.le j i).not.and (D.exn ((D.mul (j + 1) (j + 1) 0).and (D.add 0 (i + 1) (k + 1))))).or
      ((D.le j i).and (D.exn ((D.mul (i + 1) (i + 1) 0).and (D.exn ((D.add 1 (i + 2) 0).and (D.add 0 (j + 2) (k + 2)))))))
  refine h1.congr fun _ _ v => ?_
  by_cases h : v i 0 < v j 0
  · simp [Nat.pair, h]
  · simp [Nat.pair, h, not_lt.1 h]
lemma D.appeq (i a j b : ℕ) : D fun _ _ v => v i (v a 0) = v j (v b 0) :=
  (D.exn (P := fun n _ _ v => v i (v a 0) = n ∧ v j (v b 0) = n) ((D.app (i + 1) (a + 1) 0).and (D.app (j + 1) (b + 1) 0))).congr
    fun _ _ v => ⟨fun ⟨n, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩
lemma D.ap2 (i a b c : ℕ) : D fun _ _ v => v i (Nat.pair (v a 0) (v b 0)) = v c 0 :=
  (D.exn (P := fun n _ _ v => Nat.pair (v a 0) (v b 0) = n ∧ v i n = v c 0) ((D.pr (a + 1) (b + 1) 0).and
    (D.app (i + 1) 0 (c + 1)))).congr fun _ _ v => ⟨by rintro ⟨n, rfl, h⟩; exact h, fun h => ⟨_, rfl, h⟩⟩

/-! ### Sections of sets of reals -/

def cns (e : ℕ) (x : R) : R := fun n => if n = 0 then e else x (n - 1)
def tl (x : R) : R := fun n => x (n + 1)
lemma tl_cns (e : ℕ) (x : R) : tl (cns e x) = x := by funext n; simp [tl, cns]
lemma cns_inj {e e' : ℕ} {x x' : R} (h : cns e x = cns e' x') : e = e' ∧ x = x' :=
  ⟨by simpa [cns] using congrFun h 0, by rw [← tl_cns e x, h, tl_cns]⟩

def S (k : ℕ) (X : Set R) : Set R := {x | cns k x ∈ X}
def mg (X X' : Set R) : Set R := {z | (z 0 = 0 ∧ tl z ∈ X) ∨ (z 0 = 1 ∧ tl z ∈ X')}
lemma S_mg0 (X X' : Set R) : S 0 (mg X X') = X := by ext x; simp [S, mg, tl_cns]; simp [cns]
lemma S_mg1 (X X' : Set R) : S 1 (mg X X') = X' := by ext x; simp [S, mg, tl_cns]; simp [cns]

lemma D.iscns (w j i : ℕ) : D fun _ _ v => v w = cns (v j 0) (v i) := by
  have h1 : D fun _ _ v => ∀ n, (n = 0 → v w n = v j 0) ∧ ∀ m, m + 1 = n → v w n = v i m :=
    D.alln (((D.const 0 0).imp (D.app (w + 1) 0 (j + 1))).and (D.alln ((D.succ 0 1).imp (D.appeq (w + 2) 1 (i + 2) 0))))
  refine h1.congr fun _ _ v => ⟨fun h => ?_, fun h n => ⟨fun h2 => by rw [h, h2]; simp [cns], fun m h2 => by rw [h, ← h2]; simp [cns]⟩⟩
  funext n
  cases n with
  | zero => simpa [cns] using (h 0).1 rfl
  | succ n => simpa [cns] using (h (n + 1)).2 n rfl
lemma D.cnsX (j i : ℕ) : D fun X _ v => cns (v j 0) (v i) ∈ X :=
  (D.ex (P := fun w X _ v => w = cns (v j 0) (v i) ∧ w ∈ X) ((D.iscns 0 (j + 1) (i + 1)).and (D.memX 0))).congr
    fun _ _ v => by simp only [exists_eq_left]
lemma D.cnsY (j i : ℕ) : D fun _ Y v => cns (v j 0) (v i) ∈ Y :=
  (D.ex (P := fun w _ Y v => w = cns (v j 0) (v i) ∧ w ∈ Y) ((D.iscns 0 (j + 1) (i + 1)).and (D.memY 0))).congr
    fun _ _ v => by simp only [exists_eq_left]
lemma D.SX (k i : ℕ) : D fun X _ v => v i ∈ S k X :=
  (D.exn (P := fun n X _ v => n = k ∧ cns n (v i) ∈ X) ((D.const k 0).and (D.cnsX 0 (i + 1)))).congr
    fun _ _ v => by simp only [exists_eq_left]; rfl
lemma D.SY (k i : ℕ) : D fun _ Y v => v i ∈ S k Y :=
  (D.exn (P := fun n _ Y v => n = k ∧ cns n (v i) ∈ Y) ((D.const k 0).and (D.cnsY 0 (i + 1)))).congr
    fun _ _ v => by simp only [exists_eq_left]; rfl

lemma D.sec {P : SP} (h : D P) (a b : ℕ) : D fun X Y v => P (S a X) (S b Y) v := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : ∀ φ : Fm, D fun X Y v => Sat (S a X) (S b Y) φ v := by
    intro φ
    induction φ with
    | app i j k => exact D.app i j k
    | add i j k => exact D.add i j k
    | mul i j k => exact D.mul i j k
    | memX i => exact D.SX a i
    | memY i => exact D.SY b i
    | neg φ ih => exact ih.not
    | and φ ψ ih ih' => exact ih.and ih'
    | all φ ih =>
      refine D.all (P := fun x X Y v => Sat (S a X) (S b Y) φ (cons x v)) (ih.congr fun X Y v => ?_)
      refine Eq.to_iff (congrArg _ ?_)
      funext i; cases i <;> rfl
  exact (h1 φ).congr fun X Y v => hφ _ _ _

lemma D.shift (i j k h : ℕ) : D fun _ _ v => v i = fun n => join (v j) (v k) (v h n) := by
  have h1 : D fun _ _ v => ∀ n m, v h n = m → ∀ l, (l + l = m → v i n = v j l) ∧ ∀ t, l + l = t → t + 1 = m → v i n = v k l :=
    D.alln (D.alln ((D.app (h + 2) 1 0).imp (D.alln (((D.add 0 0 1).imp (D.appeq (i + 3) 2 (j + 3) 0)).and
      (D.alln ((D.add 1 1 0).imp ((D.succ 0 2).imp (D.appeq (i + 4) 3 (k + 4) 1))))))))
  refine h1.congr fun _ _ v => ⟨fun h2 => ?_, ?_⟩
  · funext n
    rcases Nat.even_or_odd' (v h n) with ⟨l, h3 | h3⟩
    · rw [(h2 n _ rfl l).1 (by omega), h3]; simp [join]
    · rw [(h2 n _ rfl l).2 _ rfl (by omega), h3]
      have e1 : (2 * l + 1) % 2 ≠ 0 := by omega
      have e2 : (2 * l + 1) / 2 = l := by omega
      simp only [join, if_neg e1, e2]
  · rintro h2 n m rfl l
    constructor
    · intro h3
      have e1 : (v h n) % 2 = 0 := by omega
      have e2 : (v h n) / 2 = l := by omega
      rw [h2]; simp only [join, if_pos e1, e2]
    · rintro t rfl h3
      have e1 : (v h n) % 2 ≠ 0 := by omega
      have e2 : (v h n) / 2 = l := by omega
      rw [h2]; simp only [join, if_neg e1, e2]

lemma join_even (x y : R) (n : ℕ) : join x y (2 * n) = x n := by simp [join]
lemma join_odd (x y : R) (n : ℕ) : join x y (2 * n + 1) = y n := by
  have e1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  simp only [join, if_neg e1, e2]
lemma join_inj {x y x' y' : R} (h : join x y = join x' y') : x = x' ∧ y = y' :=
  ⟨funext fun n => by rw [← join_even x y, h, join_even], funext fun n => by rw [← join_odd x y, h, join_odd]⟩

/-! ### Closure properties of the pointclass -/

lemma sig_of {A : Set R} {P : SP} (hP : D P) (p : ℕ → R) (h : ∀ x, x ∈ A ↔ ∃ X, ∀ Y, P X Y (cons x p)) : Sigma22 A := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ, p, fun x => (h x).trans (by simp only [hφ])⟩

def two (p q : ℕ → R) : ℕ → R := fun i => if i % 2 = 0 then p (i / 2) else q (i / 2)
def r1 : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * i + 1
def r2 : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * i + 2
lemma two_r1 (x : R) (p q : ℕ → R) : (fun i => cons x (two p q) (r1 i)) = cons x p := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [r1, cons, two]
lemma two_r2 (x : R) (p q : ℕ → R) : (fun i => cons x (two p q) (r2 i)) = cons x q := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    have e1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have e2 : (2 * i + 1) / 2 = i := by omega
    simp only [r2, cons, two, if_neg e1, e2]

lemma sig_inter {A B : Set R} (hA : Sigma22 A) (hB : Sigma22 B) : Sigma22 (A ∩ B) := by
  obtain ⟨φ, p, h1⟩ := hA
  obtain ⟨ψ, q, h2⟩ := hB
  have e1 : D fun X Y v => Sat X Y φ v := ⟨φ, fun _ _ _ => Iff.rfl⟩
  have e2 : D fun X Y v => Sat X Y ψ v := ⟨ψ, fun _ _ _ => Iff.rfl⟩
  refine sig_of (((e1.sec 0 0).ren r1).and ((e2.sec 1 1).ren r2)) (two p q) fun x => ?_
  simp only [two_r1, two_r2]
  rw [Set.mem_inter_iff, h1, h2]
  constructor
  · rintro ⟨⟨X, hX⟩, X', hX'⟩
    exact ⟨mg X X', fun Y => by rw [S_mg0, S_mg1]; exact ⟨hX _, hX' _⟩⟩
  · rintro ⟨X, hX⟩
    refine ⟨⟨S 0 X, fun Y => ?_⟩, S 1 X, fun Y => ?_⟩
    · have := (hX (mg Y Y)).1; rwa [S_mg0] at this
    · have := (hX (mg Y Y)).2; rwa [S_mg1] at this

lemma sig_union {A B : Set R} (hA : Sigma22 A) (hB : Sigma22 B) : Sigma22 (A ∪ B) := by
  obtain ⟨φ, p, h1⟩ := hA
  obtain ⟨ψ, q, h2⟩ := hB
  have e1 : D fun X Y v => Sat X Y φ v := ⟨φ, fun _ _ _ => Iff.rfl⟩
  have e2 : D fun X Y v => Sat X Y ψ v := ⟨ψ, fun _ _ _ => Iff.rfl⟩
  refine sig_of (((e1.sec 0 0).ren r1).or ((e2.sec 1 1).ren r2)) (two p q) fun x => ?_
  simp only [two_r1, two_r2]
  rw [Set.mem_union, h1, h2]
  constructor
  · rintro (⟨X, hX⟩ | ⟨X, hX⟩)
    · exact ⟨mg X X, fun Y => by rw [S_mg0, S_mg1]; exact Or.inl (hX _)⟩
    · exact ⟨mg X X, fun Y => by rw [S_mg0, S_mg1]; exact Or.inr (hX _)⟩
  · rintro ⟨X, hX⟩
    by_contra h
    push Not at h
    obtain ⟨Y, hY⟩ := h.1 (S 0 X)
    obtain ⟨Y', hY'⟩ := h.2 (S 1 X)
    have := hX (mg Y Y')
    rw [S_mg0, S_mg1] at this
    exact this.elim hY hY'

lemma sig_sub {A : Set R} (hA : Sigma22 A) (c h : R) : Sigma22 {x | (fun n => join c x (h n)) ∈ A} := by
  obtain ⟨φ, p, h1⟩ := hA
  have e1 : D fun X Y v => Sat X Y φ v := ⟨φ, fun _ _ _ => Iff.rfl⟩
  have e2 : D fun X Y v => ∀ w : R, (w = fun n => join (v 1) (v 0) (v 2 n)) → Sat X Y φ (cons w fun i => v (i + 3)) := by
    refine D.all ((D.shift 0 2 1 3).imp ((e1.ren fun i => Nat.casesOn i 0 fun i => i + 4).congr fun X Y v => ?_))
    refine Eq.to_iff (congrArg _ ?_)
    funext i; cases i <;> rfl
  refine sig_of e2 (cons c (cons h p)) fun x => ?_
  rw [Set.mem_ofPred_eq, h1]
  simp only [forall_eq]
  rfl

lemma sig_of_D {P : SP} (hP : D P) (p : ℕ → R) : Sigma22 {x | P ∅ ∅ (cons x p)} ∧ Sigma22 {x | P ∅ ∅ (cons x p)}ᶜ := by
  have h1 : D fun _ _ v => P ∅ ∅ v := by
    have e : D fun _ _ v => v 0 ∈ (∅ : Set R) := (D.add 0 0 0).and (D.add 0 0 0).not |>.congr fun _ _ v => by simp
    obtain ⟨φ, hφ⟩ := hP
    have h1 : ∀ φ : Fm, D fun _ _ v => Sat ∅ ∅ φ v := by
      intro φ
      induction φ with
      | app i j k => exact D.app i j k
      | add i j k => exact D.add i j k
      | mul i j k => exact D.mul i j k
      | memX i => exact e.congr fun _ _ v => by simp [Sat]
      | memY i => exact e.congr fun _ _ v => by simp [Sat]
      | neg φ ih => exact ih.not
      | and φ ψ ih ih' => exact ih.and ih'
      | all φ ih =>
        refine D.all (P := fun x _ _ v => Sat ∅ ∅ φ (cons x v)) (ih.congr fun X Y v => ?_)
        refine Eq.to_iff (congrArg _ ?_)
        funext i; cases i <;> rfl
    exact (h1 φ).congr fun X Y v => hφ _ _ _
  exact ⟨sig_of h1 p fun x => by simp, sig_of h1.not p fun x => by simp⟩

lemma D.oddc (i : ℕ) : D fun _ _ v => ∀ n, v 0 (2 * n + 1) = i := by
  have h1 : D fun _ _ v => ∀ n m, n + n = m → ∀ k, m + 1 = k → ∀ l, v 0 k = l → l = i :=
    D.alln (D.alln ((D.add 1 1 0).imp (D.alln ((D.succ 1 0).imp (D.alln ((D.app 4 1 0).imp (D.const i 0)))))))
  exact h1.congr fun _ _ v => ⟨fun h n => h n (2 * n) (by omega) _ rfl _ rfl,
    by rintro h n _ rfl _ rfl _ rfl; rw [← h n, two_mul]⟩

/-! ### A universal set -/

def col (u : R) (i : ℕ) : R := fun k => u (Nat.pair i k)
def push (z u : R) : R := fun m => cons z (col u) m.unpair.1 m.unpair.2
def flat (v : ℕ → R) : R := fun m => v m.unpair.1 m.unpair.2
lemma col_flat (v : ℕ → R) : col (flat v) = v := by funext i k; simp [col, flat]
lemma col_push (z u : R) : col (push z u) = cons z (col u) := by funext i k; simp [col, push]

/-- The clauses of a truth definition. -/
def Cla (T X Y : Set R) (t e a b c : ℕ) (u : R) : Prop :=
  (t = 0 → (cns e u ∈ T ↔ u (Nat.pair a (u (Nat.pair b 0))) = u (Nat.pair c 0))) ∧
  (t = 1 → (cns e u ∈ T ↔ u (Nat.pair a 0) + u (Nat.pair b 0) = u (Nat.pair c 0))) ∧
  (t = 2 → (cns e u ∈ T ↔ u (Nat.pair a 0) * u (Nat.pair b 0) = u (Nat.pair c 0))) ∧
  (t = 3 → (cns e u ∈ T ↔ col u a ∈ X)) ∧
  (t = 4 → (cns e u ∈ T ↔ col u a ∈ Y)) ∧
  (t = 5 → (cns e u ∈ T ↔ ¬ cns a u ∈ T)) ∧
  (t = 6 → (cns e u ∈ T ↔ (cns a u ∈ T ∧ cns b u ∈ T))) ∧
  (t = 7 → (cns e u ∈ T ↔ ∀ z, cns a (push z u) ∈ T))

lemma D.T (j i : ℕ) : D fun _ Y v => cns (v j 0) (v i) ∈ S 1 Y :=
  (D.ex (P := fun w _ Y v => w = cns (v j 0) (v i) ∧ w ∈ S 1 Y) ((D.iscns 0 (j + 1) (i + 1)).and (D.SY 1 0))).congr
    fun _ _ v => by simp only [exists_eq_left]
lemma D.col (w u a : ℕ) : D fun _ _ v => v w = col (v u) (v a 0) := by
  have h1 : D fun _ _ v => ∀ n m, v u (Nat.pair (v a 0) n) = m → v w n = m :=
    D.alln (D.alln ((D.ap2 (u + 2) (a + 2) 1 0).imp (D.app (w + 2) 1 0)))
  exact h1.congr fun _ _ v => ⟨fun h => funext fun n => h n _ rfl, by rintro h n _ rfl; rw [h]; rfl⟩
lemma D.push (w z u : ℕ) : D fun _ _ v => v w = push (v z) (v u) := by
  have h1 : D fun _ _ v => ∀ i k, (i = 0 → ∀ m, v z k = m → v w (Nat.pair i k) = m) ∧
      ∀ j, j + 1 = i → ∀ m, v u (Nat.pair j k) = m → v w (Nat.pair i k) = m :=
    D.alln (D.alln (((D.const 0 1).imp (D.alln ((D.app (z + 3) 1 0).imp (D.ap2 (w + 3) 2 1 0)))).and
      (D.alln ((D.succ 0 2).imp (D.alln ((D.ap2 (u + 4) 1 2 0).imp (D.ap2 (w + 4) 3 2 0)))))))
  refine h1.congr fun _ _ v => ⟨fun h => funext fun n => ?_, ?_⟩
  · have h2 := h n.unpair.1 n.unpair.2
    rw [Nat.pair_unpair] at h2
    rw [OMA.P_mo_355395.push]
    generalize n.unpair.1 = i at *
    cases i with
    | zero => exact h2.1 rfl _ rfl
    | succ i => exact h2.2 i rfl _ rfl
  · intro h i k
    constructor
    · rintro rfl _ rfl; rw [h]; simp [OMA.P_mo_355395.push, cons]
    · rintro j rfl _ rfl; rw [h]; simp [OMA.P_mo_355395.push, cons, OMA.P_mo_355395.col]

lemma D.cla (t e a b c u : ℕ) : D fun X Y v => Cla (S 1 Y) X (S 0 Y) (v t 0) (v e 0) (v a 0) (v b 0) (v c 0) (v u) := by
  have hT := D.T e u
  have c0 : D fun _ _ v => v u (Nat.pair (v a 0) (v u (Nat.pair (v b 0) 0))) = v u (Nat.pair (v c 0) 0) :=
    (D.exn (P := fun z _ _ v => z = 0 ∧ ∃ m, v u (Nat.pair (v b 0) z) = m ∧ ∃ r, v u (Nat.pair (v c 0) z) = r ∧
      v u (Nat.pair (v a 0) m) = r) ((D.const 0 0).and (D.exn ((D.ap2 (u + 2) (b + 2) 1 0).and
        (D.exn ((D.ap2 (u + 3) (c + 3) 2 0).and (D.ap2 (u + 3) (a + 3) 1 0))))))).congr fun _ _ v => by
          simp only [exists_eq_left, exists_eq_left']
  have c1 : D fun _ _ v => v u (Nat.pair (v a 0) 0) + v u (Nat.pair (v b 0) 0) = v u (Nat.pair (v c 0) 0) :=
    (D.exn (P := fun z _ _ v => z = 0 ∧ ∃ p, v u (Nat.pair (v a 0) z) = p ∧ ∃ q, v u (Nat.pair (v b 0) z) = q ∧
      ∃ r, v u (Nat.pair (v c 0) z) = r ∧ p + q = r) ((D.const 0 0).and (D.exn ((D.ap2 (u + 2) (a + 2) 1 0).and
        (D.exn ((D.ap2 (u + 3) (b + 3) 2 0).and (D.exn ((D.ap2 (u + 4) (c + 4) 3 0).and (D.add 2 1 0))))))))).congr
          fun _ _ v => by simp only [exists_eq_left, exists_eq_left']
  have c2 : D fun _ _ v => v u (Nat.pair (v a 0) 0) * v u (Nat.pair (v b 0) 0) = v u (Nat.pair (v c 0) 0) :=
    (D.exn (P := fun z _ _ v => z = 0 ∧ ∃ p, v u (Nat.pair (v a 0) z) = p ∧ ∃ q, v u (Nat.pair (v b 0) z) = q ∧
      ∃ r, v u (Nat.pair (v c 0) z) = r ∧ p * q = r) ((D.const 0 0).and (D.exn ((D.ap2 (u + 2) (a + 2) 1 0).and
        (D.exn ((D.ap2 (u + 3) (b + 3) 2 0).and (D.exn ((D.ap2 (u + 4) (c + 4) 3 0).and (D.mul 2 1 0))))))))).congr
          fun _ _ v => by simp only [exists_eq_left, exists_eq_left']
  have c3 : D fun X _ v => OMA.P_mo_355395.col (v u) (v a 0) ∈ X :=
    (D.ex (P := fun w X _ v => w = OMA.P_mo_355395.col (v u) (v a 0) ∧ w ∈ X) ((D.col 0 (u + 1) (a + 1)).and (D.memX 0))).congr
      fun _ _ v => by simp only [exists_eq_left]
  have c4 : D fun _ Y v => OMA.P_mo_355395.col (v u) (v a 0) ∈ S 0 Y :=
    (D.ex (P := fun w _ Y v => w = OMA.P_mo_355395.col (v u) (v a 0) ∧ w ∈ S 0 Y) ((D.col 0 (u + 1) (a + 1)).and (D.SY 0 0))).congr
      fun _ _ v => by simp only [exists_eq_left]
  have c7 : D fun _ Y v => ∀ z, cns (v a 0) (OMA.P_mo_355395.push z (v u)) ∈ S 1 Y :=
    (D.all (P := fun z _ Y v => ∀ w, w = OMA.P_mo_355395.push z (v u) → cns (v a 0) w ∈ S 1 Y)
      (D.all ((D.push 0 1 (u + 2)).imp (D.T (a + 2) 0)))).congr fun _ _ v => by simp only [forall_eq]
  exact ((D.const 0 t).imp (hT.iff c0)).and (((D.const 1 t).imp (hT.iff c1)).and (((D.const 2 t).imp (hT.iff c2)).and
    (((D.const 3 t).imp (hT.iff c3)).and (((D.const 4 t).imp (hT.iff c4)).and (((D.const 5 t).imp (hT.iff (D.T a u).not)).and
      (((D.const 6 t).imp (hT.iff ((D.T a u).and (D.T b u)))).and ((D.const 7 t).imp (hT.iff c7))))))))

instance : Countable Fm := by
  let c : Fm → List ℕ := fun p => Fm.rec (fun i j k => [0, i, j, k]) (fun i j k => [1, i, j, k]) (fun i j k => [2, i, j, k])
    (fun i => [3, i]) (fun i => [4, i]) (fun _ l => 5 :: l) (fun _ _ l l' => 6 :: l.length :: (l ++ l')) (fun _ l => 7 :: l) p
  have hc : Function.Injective c := by
    intro p
    induction p with
    | app => intro q h; cases q <;> simp_all [c]
    | add => intro q h; cases q <;> simp_all [c]
    | mul => intro q h; cases q <;> simp_all [c]
    | memX => intro q h; cases q <;> simp_all [c]
    | memY => intro q h; cases q <;> simp_all [c]
    | and p p' h1 h2 =>
      intro q h; cases q with
      | and q q' =>
        simp only [c, List.cons.injEq, true_and] at h
        obtain ⟨h5, h6⟩ := List.append_inj h.2 h.1
        rw [h1 h5, h2 h6]
      | _ => simp [c] at h
    | neg p ih =>
      intro q h; cases q with
      | neg q => simp only [c, List.cons.injEq, true_and] at h; rw [ih h]
      | _ => simp [c] at h
    | all p ih =>
      intro q h; cases q with
      | all q => simp only [c, List.cons.injEq, true_and] at h; rw [ih h]
      | _ => simp [c] at h
  exact hc.countable

instance : Nonempty Fm := ⟨.memX 0⟩

noncomputable def g : ℕ → Fm := (exists_surjective_nat Fm).choose
noncomputable def ix (φ : Fm) : ℕ := ((exists_surjective_nat Fm).choose_spec φ).choose
lemma g_ix (φ : Fm) : g (ix φ) = φ := ((exists_surjective_nat Fm).choose_spec φ).choose_spec

noncomputable def tg (e : ℕ) : ℕ := match g e with
  | .app .. => 0 | .add .. => 1 | .mul .. => 2 | .memX _ => 3 | .memY _ => 4 | .neg _ => 5 | .and .. => 6 | .all _ => 7
noncomputable def aa (e : ℕ) : ℕ := match g e with
  | .app i _ _ => i | .add i _ _ => i | .mul i _ _ => i | .memX i => i | .memY i => i | .neg φ => ix φ | .and φ _ => ix φ
  | .all φ => ix φ
noncomputable def bb (e : ℕ) : ℕ := match g e with
  | .app _ j _ => j | .add _ j _ => j | .mul _ j _ => j | .and _ ψ => ix ψ | _ => 0
noncomputable def cc (e : ℕ) : ℕ := match g e with
  | .app _ _ k => k | .add _ _ k => k | .mul _ _ k => k | _ => 0

def TS (T X Y : Set R) : Prop := ∀ (e : ℕ) (u : R), Cla T X Y (tg e) e (aa e) (bb e) (cc e) u

lemma ts_sat {T X Y : Set R} (h : TS T X Y) : ∀ φ e u, g e = φ → (cns e u ∈ T ↔ Sat X Y φ (col u)) := by
  intro φ
  induction φ with
  | app i j k => intro e u he; have := (h e u).1; simp only [tg, aa, bb, cc, he, forall_const] at this; exact this
  | add i j k => intro e u he; have := (h e u).2.1; simp only [tg, aa, bb, cc, he, forall_const] at this; exact this
  | mul i j k => intro e u he; have := (h e u).2.2.1; simp only [tg, aa, bb, cc, he, forall_const] at this; exact this
  | memX i => intro e u he; have := (h e u).2.2.2.1; simp only [tg, aa, he, forall_const] at this; exact this
  | memY i => intro e u he; have := (h e u).2.2.2.2.1; simp only [tg, aa, he, forall_const] at this; exact this
  | neg φ ih =>
    intro e u he; have := (h e u).2.2.2.2.2.1; simp only [tg, aa, he, forall_const] at this
    rw [this, ih _ _ (g_ix φ)]; rfl
  | and φ ψ ih ih' =>
    intro e u he; have := (h e u).2.2.2.2.2.2.1; simp only [tg, aa, bb, he, forall_const] at this
    rw [this, ih _ _ (g_ix φ), ih' _ _ (g_ix ψ)]; rfl
  | all φ ih =>
    intro e u he; have := (h e u).2.2.2.2.2.2.2; simp only [tg, aa, he, forall_const] at this
    rw [this]
    simp only [ih _ _ (g_ix φ), col_push]; rfl

lemma ts_ex (X Y : Set R) : ∃ T, TS T X Y := by
  refine ⟨{w | Sat X Y (g (w 0)) (col (tl w))}, fun e u => ?_⟩
  have h1 : ∀ e u, cns e u ∈ {w | Sat X Y (g (w 0)) (col (tl w))} ↔ Sat X Y (g e) (col u) := fun e u => by
    rw [Set.mem_ofPred_eq, tl_cns, show cns e u 0 = e from rfl]
  simp only [Cla, h1]
  cases he : g e <;> simp [tg, aa, bb, cc, he, g_ix, Sat, col_push] <;> rfl

/-- The index map for the pair of a program and its input. -/
def HH : ℕ → ℕ
  | 0 => 0
  | m + 1 => match m.unpair.1 with
    | 0 => 2 * m.unpair.2 + 1
    | j + 1 => 2 * (Nat.pair j m.unpair.2 + 1)

lemma HH_eq (e : ℕ) (p : ℕ → R) (x : R) : (fun n => join (cns e (flat p)) x (HH n)) = cns e (flat (cons x p)) := by
  funext n
  cases n with
  | zero => simp [HH, join, cns]
  | succ m =>
    simp only [HH, cns, flat, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    generalize m.unpair.1 = i
    cases i with
    | zero => simp only [join_odd]; rfl
    | succ j => simp only [join_even]; simp [cns, flat, cons]

lemma universal : ∃ U, Sigma22 U ∧ ∀ A, Sigma22 A → ∃ r, ∀ x, x ∈ A ↔ join r x ∈ U := by
  let U : Set R := {z | ∃ X, ∀ Y, TS (S 1 Y) X (S 0 Y) → (fun n => z (HH n)) ∈ S 1 Y}
  refine ⟨U, ?_, ?_⟩
  · have e1 : D fun X Y v => (∀ (e : ℕ) (u : R) (t a b c : ℕ), v 3 e = t → v 4 e = a → v 5 e = b → v 6 e = c →
        Cla (S 1 Y) X (S 0 Y) t e a b c u) → ∀ w : R, (w = fun n => join (v 1) (v 0) (v 2 n)) → w ∈ S 1 Y :=
      (D.alln (D.all (D.alln (D.alln (D.alln (D.alln ((D.app 9 5 3).imp ((D.app 10 5 2).imp ((D.app 11 5 1).imp
        ((D.app 12 5 0).imp (D.cla 3 5 2 1 0 4))))))))))).imp (D.all ((D.shift 0 2 1 3).imp (D.SY 1 0)))
    refine sig_of e1 (cons (fun _ => 0) (cons (fun n => 2 * HH n + 1) (cons tg (cons aa (cons bb (cons cc fun _ => fun _ => 0))))))
      fun z => ?_
    simp only [forall_eq, cons, join_odd]
    refine exists_congr fun X => forall_congr' fun Y => imp_congr_left ⟨?_, fun h e u => h e u _ _ _ _ rfl rfl rfl rfl⟩
    rintro h e u _ _ _ _ rfl rfl rfl rfl
    exact h e u
  · rintro A ⟨φ, p, hA⟩
    refine ⟨cns (ix φ) (flat p), fun x => ?_⟩
    rw [hA]
    simp only [U, Set.mem_ofPred_eq, HH_eq]
    refine exists_congr fun X => ⟨fun h Y hT => ?_, fun h Y => ?_⟩
    · rw [ts_sat hT φ _ _ (g_ix φ), col_flat]; exact h _
    · obtain ⟨T, hT⟩ := ts_ex X Y
      have := h (mg Y T) (by rw [S_mg0, S_mg1]; exact hT)
      rw [S_mg1, ts_sat hT φ _ _ (g_ix φ), col_flat] at this
      exact this

/-! ### Reduction -/

/-- The closure properties of a pointclass that are used below. -/
structure Cl (G : Set R → Prop) : Prop where
  union : ∀ A B, G A → G B → G (A ∪ B)
  inter : ∀ A B, G A → G B → G (A ∩ B)
  sub : ∀ A, G A → ∀ c h : R, G {x | (fun n => join c x (h n)) ∈ A}
  zero : G {x | x 0 = 0}
  one : G {x | x 0 = 1}
  odd : ∀ i : ℕ, G {x | ∀ n, x (2 * n + 1) = i}

lemma Cl.pre {G : Set R → Prop} (h : Cl G) {A : Set R} (hA : G A) {f : R → R} (g : ℕ → ℕ ⊕ ℕ)
    (hf : ∀ x n, f x n = Sum.elim id x (g n)) : G {x | f x ∈ A} := by
  have h1 := h.sub A hA id fun n => Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1) (g n)
  have h2 : ∀ x, (fun n => join id x (Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1) (g n))) = f x := by
    intro x; funext n
    rw [hf]
    cases g n with
    | inl k => exact join_even _ _ _
    | inr k => exact join_odd _ _ _
  simpa only [h2] using h1

/-- The reduction property. -/
def Red (G : Set R → Prop) : Prop := ∀ A B, G A → G B → ∃ A' B', G A' ∧ G B' ∧ A' ⊆ A ∧ B' ⊆ B ∧
  (∀ x, x ∈ A ∨ x ∈ B → x ∈ A' ∨ x ∈ B') ∧ ∀ x, x ∈ A' → x ∉ B'

def ev (z : R) : R := fun n => z (2 * n)
def od (z : R) : R := fun n => z (2 * n + 1)
lemma ev_join (x y : R) : ev (join x y) = x := funext fun n => join_even x y n
lemma od_join (x y : R) : od (join x y) = y := funext fun n => join_odd x y n
lemma join_ev_od (z : R) : join (ev z) (od z) = z := by
  funext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [join_even]; rfl
  · rw [join_odd]; rfl

lemma rel_mem {r : R → R → Prop} {x y : R} : join x y ∈ {z | ∃ x y, z = join x y ∧ r x y} ↔ r x y :=
  ⟨fun ⟨x', y', h, h'⟩ => by obtain ⟨rfl, rfl⟩ := join_inj h; exact h', fun h => ⟨x, y, rfl, h⟩⟩

lemma red_of_pwo {G : Set R → Prop} (hG : Cl G) (h : Prewellordering G) : Red G := by
  intro A B hA hB
  have t (C : Set R) (hC : G C) : G {x | tl x ∈ C} := hG.pre hC (fun n => .inr (n + 1)) fun x n => rfl
  let W : Set R := ({x | x 0 = 0} ∩ {x | tl x ∈ A}) ∪ ({x | x 0 = 1} ∩ {x | tl x ∈ B})
  have hW : G W := hG.union _ _ (hG.inter _ _ hG.zero (t A hA)) (hG.inter _ _ hG.one (t B hB))
  have w0 : ∀ x, cns 0 x ∈ W ↔ x ∈ A := fun x => by
    simp only [W, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, tl_cns]; simp [cns]
  have w1 : ∀ x, cns 1 x ∈ W ↔ x ∈ B := fun x => by
    simp only [W, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, tl_cns]; simp [cns]
  obtain ⟨f, h1, h2⟩ := h W hW
  have key (i j : ℕ) (C : Set R) (hC : G C) : G {x | join (cns i x) (cns j x) ∈ C} := by
    refine hG.pre hC (fun n => if n % 2 = 0 then (if n / 2 = 0 then .inl i else .inr (n / 2 - 1))
      else (if n / 2 = 0 then .inl j else .inr (n / 2 - 1))) fun x n => ?_
    simp only [join, cns]
    split_ifs <;> rfl
  refine ⟨_, _, key 0 1 _ h1, key 1 0 _ h2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (w0 x).1 (rel_mem.1 hx).1
  · intro x hx
    exact (w1 x).1 (rel_mem.1 hx).1
  · intro x hx
    simp only [Set.mem_ofPred_eq, rel_mem (r := fun x y => x ∈ W ∧ (y ∉ W ∨ f x ≤ f y)),
      rel_mem (r := fun x y => x ∈ W ∧ (y ∉ W ∨ f x < f y))]
    rw [← w0, ← w1] at hx
    have := le_or_gt (f (cns 0 x)) (f (cns 1 x))
    by_cases a0 : cns 0 x ∈ W
    · by_cases a1 : cns 1 x ∈ W
      · exact this.imp (fun h => ⟨a0, Or.inr h⟩) fun h => ⟨a1, Or.inr h⟩
      · exact Or.inl ⟨a0, Or.inl a1⟩
    · exact Or.inr ⟨hx.resolve_left a0, Or.inl a0⟩
  · intro x hx hx'
    have h3 := rel_mem.1 hx
    have h4 := rel_mem.1 hx'
    have h5 := h3.2.resolve_left (not_not.2 h4.1)
    have h6 := h4.2.resolve_left (not_not.2 h3.1)
    exact absurd h5 (not_le.2 h6)

lemma red_of_unif {G : Set R → Prop} (hG : Cl G) (h : Uniformization G) : Red G := by
  intro A B hA hB
  have t (C : Set R) (hC : G C) : G {x | ev x ∈ C} := hG.pre hC (fun n => .inr (2 * n)) fun x n => rfl
  let W : Set R := ({x | ∀ n, x (2 * n + 1) = 0} ∩ {x | ev x ∈ A}) ∪ ({x | ∀ n, x (2 * n + 1) = 1} ∩ {x | ev x ∈ B})
  have hW : G W := hG.union _ _ (hG.inter _ _ (hG.odd 0) (t A hA)) (hG.inter _ _ (hG.odd 1) (t B hB))
  have w : ∀ x y, join x y ∈ W ↔ ((y = fun _ => 0) ∧ x ∈ A) ∨ ((y = fun _ => 1) ∧ x ∈ B) := fun x y => by
    simp only [W, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ev_join, join_odd, funext_iff]
  obtain ⟨C, h1, h2, h3⟩ := h W hW
  have key (i : ℕ) : G {x | join x (fun _ => i) ∈ C} := by
    refine hG.pre h2 (fun n => if n % 2 = 0 then .inr (n / 2) else .inl i) fun x n => ?_
    simp only [join]
    split_ifs <;> rfl
  have ne : (fun _ => 0 : R) ≠ fun _ => 1 := fun h => by simpa using congrFun h 0
  refine ⟨_, _, key 0, key 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (w _ _).1 (h1 hx) with h | h
    · exact h.2
    · exact absurd h.1 ne
  · intro x hx
    rcases (w _ _).1 (h1 hx) with h | h
    · exact absurd h.1.symm ne
    · exact h.2
  · intro x hx
    have h4 : ∃ y, join x y ∈ W := hx.elim (fun h => ⟨_, (w _ _).2 (Or.inl ⟨rfl, h⟩)⟩) fun h => ⟨_, (w _ _).2 (Or.inr ⟨rfl, h⟩)⟩
    obtain ⟨y, hy, -⟩ := h3 x h4
    rcases (w _ _).1 (h1 hy) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hy
    · exact Or.inr hy
  · intro x hx hx'
    have h4 : ∃ y, join x y ∈ W := ⟨_, h1 hx⟩
    exact ne ((h3 x h4).unique hx hx')

lemma red_of {G : Set R → Prop} (hG : Cl G) (h : ScaleProperty G ∨ Prewellordering G ∨ Uniformization G) : Red G := by
  rcases h with h | h | h
  · refine red_of_pwo hG fun A hA => ?_
    obtain ⟨f, h1, -⟩ := h A hA
    exact ⟨f 0, h1 0⟩
  · exact red_of_pwo hG h
  · exact red_of_unif hG h

lemma cl_sig : Cl Sigma22 where
  union _ _ := sig_union
  inter _ _ := sig_inter
  sub _ hA c h := sig_sub hA c h
  zero := (sig_of_D (D.const 0 0) fun _ => 0).1
  one := (sig_of_D (D.const 1 0) fun _ => 0).1
  odd i := (sig_of_D (D.oddc i) fun _ => 0).1

lemma cl_pi : Cl Pi22 where
  union A B hA hB := by rw [Pi22, Set.compl_union]; exact sig_inter hA hB
  inter A B hA hB := by rw [Pi22, Set.compl_inter]; exact sig_union hA hB
  sub _ hA c h := sig_sub hA c h
  zero := (sig_of_D (D.const 0 0) fun _ => 0).2
  one := (sig_of_D (D.const 1 0) fun _ => 0).2
  odd i := (sig_of_D (D.oddc i) fun _ => 0).2

theorem main : ¬ ((ScaleProperty Sigma22 ∨ Prewellordering Sigma22 ∨ Uniformization Sigma22) ∧
    (ScaleProperty Pi22 ∨ Prewellordering Pi22 ∨ Uniformization Pi22)) := by
  rintro ⟨h1, h2⟩
  have r1 := red_of cl_sig h1
  have r2 := red_of cl_pi h2
  obtain ⟨U, hU, hun⟩ := universal
  have g0 : Sigma22 {x | join (ev x) x ∈ U} := by
    refine cl_sig.pre hU (fun n => if n % 2 = 0 then .inr (2 * (n / 2)) else .inr (n / 2)) fun x n => ?_
    simp only [join, ev]
    split_ifs <;> rfl
  have g1 : Sigma22 {x | join (od x) x ∈ U} := by
    refine cl_sig.pre hU (fun n => if n % 2 = 0 then .inr (2 * (n / 2) + 1) else .inr (n / 2)) fun x n => ?_
    simp only [join, od]
    split_ifs <;> rfl
  obtain ⟨B0, B1, b0, b1, s0, s1, hc, hd⟩ := r1 _ _ g0 g1
  obtain ⟨C0, C1, c0, c1, t0, t1, tc, td⟩ := r2 B0ᶜ B1ᶜ (by rwa [Pi22, compl_compl]) (by rwa [Pi22, compl_compl])
  have e : ∀ x, x ∈ C0 ∨ x ∈ C1 := fun x => tc x (by by_cases h : x ∈ B0; exacts [Or.inr (hd x h), Or.inl h])
  have e1 : C0ᶜ = C1 := by
    ext x; have := e x; have := td x; simp only [Set.mem_compl_iff]; tauto
  rw [Pi22, e1] at c0
  obtain ⟨p, hp⟩ := hun _ c0
  obtain ⟨q, hq⟩ := hun _ c1
  let x := join q p
  have x0 : join (ev x) x ∈ U ↔ x ∉ C1 := by rw [show ev x = q from ev_join q p]; exact (hq x).symm
  have x1 : join (od x) x ∈ U ↔ x ∈ C1 := by rw [show od x = p from od_join q p]; exact (hp x).symm
  by_cases hx : x ∈ C1
  · have h3 : x ∉ B0 := fun h => (x0.1 (s0 h)) hx
    exact t1 hx ((hc x (Or.inr (x1.2 hx))).resolve_left h3)
  · have h3 : x ∉ B1 := fun h => hx (x1.1 (s1 h))
    exact t0 ((e x).resolve_right hx) ((hc x (Or.inl (x0.2 hx))).resolve_right h3)

end OMA.P_mo_355395

theorem OMA.solution : type_of% @OMA.S_mo_355395.main := by
  exact OMA.P_mo_355395.main
