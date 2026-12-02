import OMAStatements.S_mo_425043

/-!
A disjoint union of finite Boolean cubes with their ternary interval relation is minimal
when the one-point profiles of each quantifier depth eventually agree across the blocks.
The interval from the origin to a vertex contains precisely the coordinate directions
in the support of that vertex, yielding the independence property.
-/

namespace OMA.S_mo_425043.Proof

open FirstOrder Set

private abbrev Ternary (A : Type) := A → A → A → Prop

private def AddPair {A B : Type} (P : A → B → Prop) (a : A) (b : B) :
    A → B → Prop :=
  fun x y => P x y ∨ (x = a ∧ y = b)

private def Atomic {A B : Type} (r : Ternary A) (s : Ternary B)
    (P : A → B → Prop) : Prop :=
  (∀ a a' b b', P a b → P a' b' → (a = a' ↔ b = b')) ∧
  (∀ a₁ a₂ a₃ b₁ b₂ b₃, P a₁ b₁ → P a₂ b₂ → P a₃ b₃ →
    (r a₁ a₂ a₃ ↔ s b₁ b₂ b₃))

/-- A partial correspondence survives a given number of moves in both directions. -/
private def Game {A B : Type} (r : Ternary A) (s : Ternary B) :
    ℕ → (A → B → Prop) → Prop
  | 0, P => Atomic r s P
  | k + 1, P => Atomic r s P ∧
      (∀ a, ∃ b, Game r s k (AddPair P a b)) ∧
      (∀ b, ∃ a, Game r s k (AddPair P a b))

private theorem game_atomic {A B : Type} {r : Ternary A} {s : Ternary B}
    {k : ℕ} {P : A → B → Prop} (h : Game r s k P) : Atomic r s P := by
  cases k with
  | zero => exact h
  | succ => exact h.1

private theorem game_mono {A B : Type} {r : Ternary A} {s : Ternary B}
    {k : ℕ} {P Q : A → B → Prop} (h : Game r s k P)
    (inc : ∀ x y, Q x y → P x y) : Game r s k Q := by
  induction k generalizing P Q with
  | zero =>
    obtain ⟨he, hr⟩ := game_atomic h
    exact ⟨fun a a' b b' h₁ h₂ => he _ _ _ _ (inc _ _ h₁) (inc _ _ h₂),
      fun a₁ a₂ a₃ b₁ b₂ b₃ h₁ h₂ h₃ =>
        hr _ _ _ _ _ _ (inc _ _ h₁) (inc _ _ h₂) (inc _ _ h₃)⟩
  | succ k ih =>
    obtain ⟨he, hr⟩ := game_atomic h
    refine ⟨⟨fun _ _ _ _ h₁ h₂ => he _ _ _ _ (inc _ _ h₁) (inc _ _ h₂),
      fun _ _ _ _ _ _ h₁ h₂ h₃ => hr _ _ _ _ _ _ (inc _ _ h₁) (inc _ _ h₂)
        (inc _ _ h₃)⟩, ?_, ?_⟩
    · intro a
      obtain ⟨b, hb⟩ := h.2.1 a
      exact ⟨b, ih hb (fun x y hxy => hxy.elim (fun h' => Or.inl (inc _ _ h')) Or.inr)⟩
    · intro b
      obtain ⟨a, ha⟩ := h.2.2 b
      exact ⟨a, ih ha (fun x y hxy => hxy.elim (fun h' => Or.inl (inc _ _ h')) Or.inr)⟩

private theorem game_diagonal {A : Type} (r : Ternary A) (k : ℕ) :
    Game r r k (fun x y => x = y) := by
  have ha : Atomic r r (fun x y => x = y) := ⟨by aesop, by aesop⟩
  induction k with
  | zero => exact ha
  | succ k ih =>
    have step (a : A) : Game r r k (AddPair (fun x y => x = y) a a) :=
      game_mono ih (by intro x y h; exact h.elim id (fun h => h.1.trans h.2.symm))
    exact ⟨ha, fun a => ⟨a, step a⟩, fun a => ⟨a, step a⟩⟩

private def AtomicProfile (n : ℕ) :=
  (Fin n → Fin n → Prop) × (Fin n → Fin n → Fin n → Prop)
  deriving Finite

/-- A finite profile records atomic data and the set of profiles of one-point extensions. -/
private def Profile : ℕ → ℕ → Type
  | 0, n => AtomicProfile n
  | k + 1, n => AtomicProfile n × Set (Profile k (n + 1))

private instance (k n : ℕ) : Finite (Profile k n) := by
  induction k generalizing n with
  | zero => exact inferInstanceAs (Finite (AtomicProfile n))
  | succ k ih =>
    let := ih (n + 1)
    exact inferInstanceAs (Finite (AtomicProfile n × Set (Profile k (n + 1))))

private def atoms {A : Type} (r : Ternary A) {n : ℕ} (u : Fin n → A) :
    AtomicProfile n :=
  (fun i j => u i = u j, fun i j l => r (u i) (u j) (u l))

private def profile {A : Type} (r : Ternary A) :
    (k : ℕ) → {n : ℕ} → (Fin n → A) → Profile k n
  | 0, _, u => atoms r u
  | k + 1, _, u => (atoms r u, Set.range fun a : A => profile r k (Fin.snoc u a))

private def TuplePairs {A B : Type} {n : ℕ} (u : Fin n → A) (v : Fin n → B) :
    A → B → Prop :=
  fun a b => ∃ i, a = u i ∧ b = v i

private theorem tuplePairs_snoc {A B : Type} {n : ℕ} (u : Fin n → A) (v : Fin n → B)
    (a : A) (b : B) :
    TuplePairs (Fin.snoc u a) (Fin.snoc v b) = AddPair (TuplePairs u v) a b := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i, hx, hy⟩
    refine Fin.lastCases ?_ (fun j => ?_) i hx hy
    · intro hx hy
      exact Or.inr ⟨by simpa using hx, by simpa using hy⟩
    · intro hx hy
      exact Or.inl ⟨j, by simpa using hx, by simpa using hy⟩
  · rintro (⟨i, hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨i.castSucc, by simpa using hx, by simpa using hy⟩
    · exact ⟨Fin.last n, by simpa using hx, by simpa using hy⟩

private theorem atoms_game {A B : Type} {r : Ternary A} {s : Ternary B} {n : ℕ}
    {u : Fin n → A} {v : Fin n → B} (h : atoms r u = atoms s v) :
    Atomic r s (TuplePairs u v) := by
  constructor
  · rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact Iff.of_eq (congrArg (fun p : AtomicProfile n => p.1 i j) h)
  · rintro _ _ _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ ⟨l, rfl, rfl⟩
    exact Iff.of_eq (congrArg (fun p : AtomicProfile n => p.2 i j l) h)

private theorem profile_game {A B : Type} {r : Ternary A} {s : Ternary B} {k n : ℕ}
    {u : Fin n → A} {v : Fin n → B} (h : profile r k u = profile s k v) :
    Game r s k (TuplePairs u v) := by
  induction k generalizing n with
  | zero => exact atoms_game h
  | succ k ih =>
    change (atoms r u, Set.range fun a : A => profile r k (Fin.snoc u a)) =
      (atoms s v, Set.range fun b : B => profile s k (Fin.snoc v b)) at h
    obtain ⟨ha, he⟩ := Prod.mk.inj h
    refine ⟨atoms_game ha, ?_, ?_⟩
    · intro a
      have hm := Set.mem_range_self (f := fun a : A => profile r k (Fin.snoc u a)) a
      rw [he] at hm
      obtain ⟨b, hb⟩ := hm
      exact ⟨b, tuplePairs_snoc u v a b ▸ ih hb.symm⟩
    · intro b
      have hm := Set.mem_range_self (f := fun b : B => profile s k (Fin.snoc v b)) b
      rw [← he] at hm
      obtain ⟨a, ha'⟩ := hm
      exact ⟨a, tuplePairs_snoc u v a b ▸ ih ha'⟩

private theorem profile_equiv {A B : Type} {r : Ternary A} {s : Ternary B}
    (e : A ≃ B) (h : ∀ a b c, r a b c ↔ s (e a) (e b) (e c))
    (k : ℕ) {n : ℕ} (u : Fin n → A) :
    profile r k u = profile s k (e ∘ u) := by
  have ha (n : ℕ) (u : Fin n → A) : atoms r u = atoms s (e ∘ u) := by
    apply Prod.ext
    · funext i j
      exact propext e.injective.eq_iff.symm
    · funext i j l
      exact propext (h _ _ _)
  induction k generalizing n with
  | zero => exact ha _ _
  | succ k ih =>
    refine Prod.ext (ha _ _) ?_
    have hs (a : A) : e ∘ Fin.snoc u a = Fin.snoc (e ∘ u) (e a) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    apply Set.ext
    intro p
    change (∃ a : A, profile r k (Fin.snoc u a) = p) ↔
      ∃ b : B, profile s k (Fin.snoc (e ∘ u) b) = p
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, by rw [ih (Fin.snoc u a), hs]⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, by rw [ih (Fin.snoc u a), hs]⟩

private theorem game_prev {A B : Type} [Nonempty A] {r : Ternary A} {s : Ternary B}
    {k : ℕ} {P : A → B → Prop} (h : Game r s (k + 1) P) : Game r s k P := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b, hb⟩ := h.2.1 a
  exact game_mono hb (fun _ _ hp => Or.inl hp)

private def SumRel {C : ℕ → Type} (r : (i : ℕ) → Ternary (C i)) :
    Ternary (Sigma C) :=
  fun x y z => ∃ (i : ℕ) (a b c : C i),
    x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ z = ⟨i, c⟩ ∧ r i a b c

private theorem sumRel_same {C : ℕ → Type} (r : (i : ℕ) → Ternary (C i))
    {i : ℕ} {a b c : C i} : SumRel r ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩ ↔ r i a b c := by
  constructor
  · rintro ⟨j, x, y, z, ha, hb, hc, h⟩
    have hji := congrArg Sigma.fst ha
    change i = j at hji
    subst j
    cases ha
    cases hb
    cases hc
    exact h
  · intro h
    exact ⟨i, a, b, c, rfl, rfl, rfl, h⟩

private theorem sumRel_labels {C : ℕ → Type} {r : (i : ℕ) → Ternary (C i)}
    {x y z : Sigma C} (h : SumRel r x y z) : x.1 = y.1 ∧ x.1 = z.1 := by
  obtain ⟨i, a, b, c, rfl, rfl, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

private def Local {C : ℕ → Type} (σ : ℕ ≃ ℕ) (P : Sigma C → Sigma C → Prop)
    (i : ℕ) : C i → C (σ i) → Prop :=
  fun a b => P ⟨i, a⟩ ⟨σ i, b⟩

private theorem sum_atomic {C : ℕ → Type} {r : (i : ℕ) → Ternary (C i)}
    {σ : ℕ ≃ ℕ} {P : Sigma C → Sigma C → Prop}
    (labels : ∀ x y, P x y → y.1 = σ x.1)
    (localAtoms : ∀ i, Atomic (r i) (r (σ i)) (Local σ P i)) :
    Atomic (SumRel r) (SumRel r) P := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, a'⟩ ⟨u, b⟩ ⟨v, b'⟩ hp hp'
    obtain rfl : u = σ i := labels _ _ hp
    obtain rfl : v = σ j := labels _ _ hp'
    by_cases hij : i = j
    · subst j
      simpa using (localAtoms i).1 a a' b b' hp hp'
    · constructor
      · intro h
        exact (hij (congrArg Sigma.fst h)).elim
      · intro h
        exact (hij (σ.injective (congrArg Sigma.fst h))).elim
  · rintro ⟨i, a⟩ ⟨j, a'⟩ ⟨l, a''⟩ ⟨u, b⟩ ⟨v, b'⟩ ⟨w, b''⟩ hp hp' hp''
    obtain rfl : u = σ i := labels _ _ hp
    obtain rfl : v = σ j := labels _ _ hp'
    obtain rfl : w = σ l := labels _ _ hp''
    by_cases h : i = j ∧ i = l
    · obtain ⟨rfl, rfl⟩ := h
      simpa only [sumRel_same] using (localAtoms i).2 a a' a'' b b' b'' hp hp' hp''
    · constructor
      · exact fun hr => (h (sumRel_labels hr)).elim
      · intro hr
        obtain ⟨h₁, h₂⟩ := sumRel_labels hr
        exact (h ⟨σ.injective h₁, σ.injective h₂⟩).elim

private theorem sum_extend {C : ℕ → Type} [∀ i, Nonempty (C i)]
    {r : (i : ℕ) → Ternary (C i)} {σ : ℕ ≃ ℕ} {P : Sigma C → Sigma C → Prop}
    {k i : ℕ} {a : C i} {b : C (σ i)}
    (labels : ∀ x y, P x y → y.1 = σ x.1)
    (localGames : ∀ j, Game (r j) (r (σ j)) (k + 1) (Local σ P j))
    (step : Game (r i) (r (σ i)) k (AddPair (Local σ P i) a b)) :
    let Q := AddPair P ⟨i, a⟩ ⟨σ i, b⟩
    (∀ x y, Q x y → y.1 = σ x.1) ∧
      (∀ j, Game (r j) (r (σ j)) k (Local σ Q j)) := by
  dsimp only
  constructor
  · rintro x y (hp | ⟨rfl, rfl⟩)
    · exact labels _ _ hp
    · rfl
  · intro j
    by_cases hji : j = i
    · subst j
      apply game_mono step
      rintro x y (hp | ⟨hx, hy⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨by simpa using hx, by simpa using hy⟩
    · apply game_mono (game_prev (localGames j))
      rintro x y (hp | ⟨hx, _⟩)
      · exact hp
      · exact (hji (congrArg Sigma.fst hx)).elim

/-- Component correspondences combine when the component labels are matched by a permutation. -/
private theorem sum_game {C : ℕ → Type} [∀ i, Nonempty (C i)]
    {r : (i : ℕ) → Ternary (C i)} {σ : ℕ ≃ ℕ} {k : ℕ} {P : Sigma C → Sigma C → Prop}
    (labels : ∀ x y, P x y → y.1 = σ x.1)
    (localGames : ∀ i, Game (r i) (r (σ i)) k (Local σ P i)) :
    Game (SumRel r) (SumRel r) k P := by
  induction k generalizing P with
  | zero => exact sum_atomic labels localGames
  | succ k ih =>
    refine ⟨sum_atomic labels (fun i => game_atomic (localGames i)), ?_, ?_⟩
    · rintro ⟨i, a⟩
      obtain ⟨b, hb⟩ := (localGames i).2.1 a
      obtain ⟨hl, hg⟩ := sum_extend labels localGames hb
      exact ⟨⟨σ i, b⟩, ih hl hg⟩
    · rintro ⟨j, b⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      obtain ⟨a, ha⟩ := (localGames i).2.2 b
      obtain ⟨hl, hg⟩ := sum_extend labels localGames ha
      exact ⟨⟨i, a⟩, ih hl hg⟩

private inductive IntervalSymbol : ℕ → Type
  | interval : IntervalSymbol 3

private def L : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, IntervalSymbol⟩

private abbrev ternaryStructure {A : Type} (r : Ternary A) : L.Structure A where
  funMap f := f.elim
  RelMap := by
    intro n R v
    cases R
    exact r (v 0) (v 1) (v 2)

private def termIndex {α : Type} : L.Term α → α
  | .var i => i
  | .func f _ => f.elim

private theorem realize_termIndex {A α : Type} [L.Structure A] (v : α → A)
    (t : L.Term α) : t.realize v = v (termIndex t) := by
  cases t with
  | var => rfl
  | func f => exact f.elim

/- adapted from `quantDepth` in ShelahSpencerZeroOneLaw.zeroOne_irrational.lean -/
private def depth {α : Type} : {l : ℕ} → L.BoundedFormula α l → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (depth φ) (depth ψ)
  | _, .all φ => depth φ + 1

/- adapted from `ef_realize_iff` in ShelahSpencerZeroOneLaw.zeroOne_irrational.lean -/
private theorem game_realize {A B α : Type} {r : Ternary A} {s : Ternary B}
    {l k : ℕ} {P : A → B → Prop} (h : Game r s k P)
    {v : α → A} {w : α → B} {x : Fin l → A} {y : Fin l → B}
    (hv : ∀ i, P (v i) (w i)) (hx : ∀ i, P (x i) (y i))
    (φ : L.BoundedFormula α l) (hk : depth φ ≤ k) :
    @FirstOrder.Language.BoundedFormula.Realize L A (ternaryStructure r) α l φ v x ↔
    @FirstOrder.Language.BoundedFormula.Realize L B (ternaryStructure s) α l φ w y := by
  induction φ generalizing k P with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [FirstOrder.Language.BoundedFormula.Realize, realize_termIndex]
    have hp (i : α ⊕ Fin _) : P (Sum.elim v x i) (Sum.elim w y i) :=
      Sum.rec hv hx i
    exact (game_atomic h).1 _ _ _ _ (hp _) (hp _)
  | rel R ts =>
    cases R
    simp only [FirstOrder.Language.BoundedFormula.Realize, realize_termIndex]
    have hp (i : α ⊕ Fin _) : P (Sum.elim v x i) (Sum.elim w y i) :=
      Sum.rec hv hx i
    exact (game_atomic h).2 _ _ _ _ _ _ (hp _) (hp _) (hp _)
  | imp φ ψ ihφ ihψ =>
    simp only [depth] at hk
    have hφ := ihφ h hv hx (le_trans (le_max_left _ _) hk)
    have hψ := ihψ h hv hx (le_trans (le_max_right _ _) hk)
    simp only [FirstOrder.Language.BoundedFormula.Realize]
    exact imp_congr hφ hψ
  | @all l' φ ih =>
    cases k with
    | zero => simp [depth] at hk
    | succ k =>
      have hdepth : depth φ ≤ k := by simpa [depth] using hk
      have step (a : A) (b : B) (hab : Game r s k (AddPair P a b)) :=
        ih hab (fun i => Or.inl (hv i))
          (x := Fin.snoc x a) (y := Fin.snoc y b)
          (by
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [AddPair]
            · simpa [AddPair] using
                (Or.inl (b := x j = a ∧ y j = b) (hx j))) hdepth
      change (∀ a, _) ↔ (∀ b, _)
      constructor
      · intro hall b
        obtain ⟨a, hab⟩ := h.2.2 b
        exact (step a b hab).mp (hall a)
      · intro hall a
        obtain ⟨b, hab⟩ := h.2.1 a
        exact (step a b hab).mpr (hall b)

private abbrev Cube (n : ℕ) := Fin n → Bool

private def between (n : ℕ) : Ternary (Cube n) :=
  fun a b c => ∀ i, b i = a i ∨ b i = c i

private def origin (n : ℕ) : Cube n := fun _ => false

private def translate {n : ℕ} (v : Cube n) : Cube n ≃ Cube n where
  toFun a i := Bool.xor (v i) (a i)
  invFun a i := Bool.xor (v i) (a i)
  left_inv a := by
    funext i
    change Bool.xor (v i) (Bool.xor (v i) (a i)) = a i
    cases v i <;> cases a i <;> rfl
  right_inv a := by
    funext i
    change Bool.xor (v i) (Bool.xor (v i) (a i)) = a i
    cases v i <;> cases a i <;> rfl

private theorem translate_between {n : ℕ} (v a b c : Cube n) :
    between n a b c ↔ between n (translate v a) (translate v b) (translate v c) := by
  unfold between
  apply forall_congr'
  intro i
  change (b i = a i ∨ b i = c i) ↔
    (Bool.xor (v i) (b i) = Bool.xor (v i) (a i) ∨
      Bool.xor (v i) (b i) = Bool.xor (v i) (c i))
  cases v i <;> simp

private def pointProfile (k n : ℕ) : Profile k 1 :=
  profile (between n) k (fun _ => origin n)

private theorem pointProfile_eq {n : ℕ} (k : ℕ) (a : Cube n) :
    pointProfile k n = profile (between n) k (fun _ : Fin 1 => a) := by
  have h : translate a ∘ (fun _ : Fin 1 => origin n) = fun _ => a := by
    funext j i
    change Bool.xor (a i) false = a i
    cases a i <;> rfl
  unfold pointProfile
  rw [profile_equiv (translate a) (translate_between a), h]

private theorem infinite_color {α : Type} [Finite α] (f : ℕ → α)
    (s : Set ℕ) (hs : s.Infinite) :
    ∃ t : Set ℕ, t.Infinite ∧ t ⊆ s ∧ ∀ i ∈ t, ∀ j ∈ t, f i = f j := by
  let : Infinite s := hs.to_subtype
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber (fun i : s => f i)
  let t := {i ∈ s | f i = v}
  refine ⟨t, ?_, fun _ h => h.1, fun _ hi _ hj => hi.2.trans hj.2.symm⟩
  let g : ((fun i : s => f i) ⁻¹' {v} : Set s) → t :=
    fun i => ⟨i.1.1, i.1.2, i.2⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun i : t => i.val) h))
  let := hv
  exact Set.infinite_coe_iff.mp (Infinite.of_injective g hg)

/-- Successive infinite refinements stabilize every fixed depth along a diagonal sequence. -/
private theorem stable_dimensions :
    ∃ d : ℕ → ℕ, (∀ i, i ≤ d i) ∧
      ∀ k i j, k < i → k < j → pointProfile k (d i) = pointProfile k (d j) := by
  classical
  let refineSet (k : ℕ) (s : {s : Set ℕ // s.Infinite}) : {s : Set ℕ // s.Infinite} :=
    ⟨(infinite_color (pointProfile k) s.1 s.2).choose,
      (infinite_color (pointProfile k) s.1 s.2).choose_spec.1⟩
  let s : ℕ → {s : Set ℕ // s.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ refineSet
  have hs (k : ℕ) : (s (k + 1)).1 ⊆ (s k).1 ∧
      ∀ i ∈ (s (k + 1)).1, ∀ j ∈ (s (k + 1)).1,
        pointProfile k i = pointProfile k j :=
    (infinite_color (pointProfile k) (s k).1 (s k).2).choose_spec.2
  have hanti : Antitone (fun k => (s k).1) :=
    antitone_nat_of_succ_le fun k => (hs k).1
  have large (i : ℕ) : ∃ n ∈ (s i).1, i ≤ n := by
    obtain ⟨n, hn, hlarge⟩ := (s i).2.exists_notMem_finset (Finset.range i)
    exact ⟨n, hn, Nat.le_of_not_gt (fun h => hlarge (Finset.mem_range.mpr h))⟩
  choose d hd hlarge using large
  exact ⟨d, hlarge, fun k i j hi hj =>
    (hs k).2 _ (hanti hi (hd i)) _ (hanti hj (hd j))⟩

private abbrev Model (d : ℕ → ℕ) := (i : ℕ) × Cube (d i)

private abbrev modelRel (d : ℕ → ℕ) : Ternary (Model d) :=
  SumRel (fun i => between (d i))

private instance (d : ℕ → ℕ) : L.Structure (Model d) :=
  ternaryStructure (modelRel d)

private theorem point_game {n m k : ℕ} {x : Cube n} {y : Cube m}
    (h : pointProfile k n = pointProfile k m) :
    Game (between n) (between m) k (fun u v => u = x ∧ v = y) := by
  apply game_mono (profile_game ((pointProfile_eq k x).symm.trans (h.trans (pointProfile_eq k y))))
  intro u v huv
  exact ⟨0, huv.1, huv.2⟩

private theorem swap_game {d : ℕ → ℕ} {k : ℕ} {x y : Model d}
    (hxy : x.1 ≠ y.1) (h : pointProfile k (d x.1) = pointProfile k (d y.1)) :
    Game (modelRel d) (modelRel d) k
      (fun a b => (a = b ∧ a.1 ≠ x.1 ∧ a.1 ≠ y.1) ∨
        (a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  classical
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  let P : Model d → Model d → Prop := fun a b =>
    (a = b ∧ a.1 ≠ i ∧ a.1 ≠ j) ∨
      (a = ⟨i, x⟩ ∧ b = ⟨j, y⟩) ∨ (a = ⟨j, y⟩ ∧ b = ⟨i, x⟩)
  let σ := Equiv.swap i j
  apply sum_game (σ := σ) (P := P)
  · rintro a b (⟨rfl, hai, haj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (Equiv.swap_apply_of_ne_of_ne hai haj).symm
    · exact (Equiv.swap_apply_left i j).symm
    · exact (Equiv.swap_apply_right i j).symm
  · have transport (u v : ℕ) (huv : σ u = v)
        (hg : Game (between (d u)) (between (d v)) k
          (fun a b => P ⟨u, a⟩ ⟨v, b⟩)) :
        Game (between (d u)) (between (d (σ u))) k (Local σ P u) := by
      subst v
      exact hg
    intro u
    by_cases hi : u = i
    · subst u
      apply transport i j (Equiv.swap_apply_left i j)
      apply game_mono (point_game (x := x) (y := y) h)
      rintro a b (⟨_, hn, _⟩ | ⟨ha, hb⟩ | ⟨ha, _⟩)
      · exact (hn rfl).elim
      · exact ⟨by simpa using ha, by simpa using hb⟩
      · have heq := congrArg (fun a : Model d => a.1) ha
        exact (hxy heq).elim
    by_cases hj : u = j
    · subst u
      apply transport j i (Equiv.swap_apply_right i j)
      apply game_mono (point_game (x := y) (y := x) h.symm)
      rintro a b (⟨_, _, hn⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩)
      · exact (hn rfl).elim
      · have heq := congrArg (fun a : Model d => a.1) ha
        exact (hxy heq.symm).elim
      · exact ⟨by simpa using ha, by simpa using hb⟩
    apply transport u u (Equiv.swap_apply_of_ne_of_ne hi hj)
    apply game_mono (game_diagonal (between (d u)) k)
    rintro a b (⟨hab, _, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩)
    · simpa using hab
    · exact (hi (congrArg Sigma.fst ha)).elim
    · exact (hj (congrArg Sigma.fst ha)).elim

private theorem realize_swap {d : ℕ → ℕ} {x y : Model d} {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Unit)) (p : Fin n → Model d)
    (hxy : x.1 ≠ y.1) (hp : ∀ i, (p i).1 ≠ x.1 ∧ (p i).1 ≠ y.1)
    (h : pointProfile (depth φ) (d x.1) = pointProfile (depth φ) (d y.1)) :
    φ.Realize (Sum.elim p (fun _ => x)) ↔ φ.Realize (Sum.elim p (fun _ => y)) := by
  apply game_realize (swap_game hxy h) (hk := le_rfl)
  · intro i
    cases i with
    | inl i => exact Or.inl ⟨rfl, hp i⟩
    | inr _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro i
    exact i.elim0

private theorem model_minimal {d : ℕ → ℕ}
    (stable : ∀ k i j, k < i → k < j → pointProfile k (d i) = pointProfile k (d j)) :
    IsMinimal L (Model d) := by
  classical
  intro n φ p
  let N := max (depth φ) (∑ i : Fin n, (p i).1)
  let z : Model d := ⟨N + 1, origin _⟩
  let z' : Model d := ⟨N + 2, origin _⟩
  let holds (x : Model d) := φ.Realize (Sum.elim p (fun _ => x))
  have hdepth : depth φ ≤ N := le_max_left _ _
  have hp (i : Fin n) : (p i).1 ≤ N :=
    le_trans (Finset.single_le_sum (f := fun i : Fin n => (p i).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_max_right _ _)
  have agrees (x y : Model d) (hx : N < x.1) (hy : N < y.1) (hne : x.1 ≠ y.1) :
      holds x ↔ holds y :=
    realize_swap φ p hne (fun i => ⟨(ne_of_lt (lt_of_le_of_lt (hp i) hx)),
      (ne_of_lt (lt_of_le_of_lt (hp i) hy))⟩)
      (stable _ _ _ (lt_of_le_of_lt hdepth hx) (lt_of_le_of_lt hdepth hy))
  have hz : N < z.1 := by change N < N + 1; omega
  have hz' : N < z'.1 := by change N < N + 2; omega
  have hzz' : z.1 ≠ z'.1 := by change N + 1 ≠ N + 2; omega
  have tail (x : Model d) (hx : N < x.1) : holds x ↔ holds z := by
    by_cases h : x.1 = z.1
    · exact (agrees x z' hx hz' (h.trans_ne hzz')).trans (agrees z z' hz hz' hzz').symm
    · exact agrees x z hx hz h
  have finiteStart : {x : Model d | x.1 ≤ N}.Finite := by
    apply Set.Finite.of_finite_fibers Sigma.fst
    · exact (Set.finite_Iic N).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    · intro i _
      refine (Set.finite_range (fun v : Cube (d i) => (⟨i, v⟩ : Model d))).subset ?_
      rintro ⟨j, v⟩ ⟨_, hji⟩
      change j = i at hji
      subst j
      exact Set.mem_range_self v
  by_cases hzTrue : holds z
  · right
    apply finiteStart.subset
    intro x hx
    exact Nat.le_of_not_gt (fun h => hx ((tail x h).mpr hzTrue))
  · left
    apply finiteStart.subset
    intro x hx
    exact Nat.le_of_not_gt (fun h => hzTrue ((tail x h).mp hx))

private def ipFormula : L.Formula (Fin 1 ⊕ Fin 2) :=
  FirstOrder.Language.Relations.formula (L := L) IntervalSymbol.interval
    ![.var (.inr 0), .var (.inl 0), .var (.inr 1)]

private theorem model_ip {d : ℕ → ℕ} (large : ∀ i, i ≤ d i) : HasIP L (Model d) := by
  classical
  refine ⟨1, 2, ipFormula, ?_⟩
  intro k
  let direction (i : Fin k) : Cube (d k) := fun j => decide (j.val = i.val)
  let vertex (S : Set (Fin k)) : Cube (d k) :=
    fun j => decide (∃ i : Fin k, i.val = j.val ∧ i ∈ S)
  refine ⟨fun i _ => ⟨k, direction i⟩,
    fun S j => ⟨k, if j = 0 then origin _ else vertex S⟩, ?_⟩
  intro i S
  change SumRel (fun i => between (d i)) ⟨k, origin _⟩ ⟨k, direction i⟩ ⟨k, vertex S⟩ ↔ _
  rw [sumRel_same]
  constructor
  · intro h
    specialize h (i.castLE (large k))
    change direction i (i.castLE _) = origin _ (i.castLE _) ∨
      direction i (i.castLE _) = vertex S (i.castLE _) at h
    simp [direction, origin, vertex] at h
    obtain ⟨j, hji, hS⟩ := h
    obtain rfl : j = i := Fin.ext hji
    exact hS
  · intro h j
    by_cases hij : j.val = i.val
    · right
      change decide (j.val = i.val) = decide (∃ t : Fin k, t.val = j.val ∧ t ∈ S)
      simp only [hij, decide_true, true_eq_decide_iff]
      exact ⟨i, rfl, h⟩
    · left
      simp [direction, origin, hij]

private theorem construction :
    ∃ (M : Type) (s : L.Structure M), letI := s
      Infinite M ∧ IsMinimal L M ∧ HasIP L M := by
  obtain ⟨d, hlarge, hstable⟩ := stable_dimensions
  refine ⟨Model d, inferInstance, ?_, model_minimal hstable, model_ip hlarge⟩
  exact Infinite.of_injective (fun i : ℕ => (⟨i, origin _⟩ : Model d))
    (fun _ _ h => congrArg Sigma.fst h)

end OMA.S_mo_425043.Proof

theorem OMA.solution : type_of% @OMA.S_mo_425043.main := by
  obtain ⟨M, s, h⟩ := OMA.S_mo_425043.Proof.construction
  exact ⟨OMA.S_mo_425043.Proof.L, M, s, h⟩
