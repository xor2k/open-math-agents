import OMAStatements.S_mo_410652

open OMA.S_mo_410652

namespace CoverProof

variable {R : CommRingData} {M N : ModData R}

theorem az (M : ModData R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem cancel (M : ModData R) (x y : M.Carrier) :
    M.add (M.add x (M.neg y)) y = x := by
  rw [M.add_assoc, M.add_comm (M.neg y), M.add_neg, az]

theorem subZero (M : ModData R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    exact (cancel M x y).symm.trans ((congrArg (fun t => M.add t y) h).trans (M.zero_add y))
  · rintro rfl
    exact M.add_neg x

theorem invUnique (M : ModData R) (x y : M.Carrier) (h : M.add x y = M.zero) :
    y = M.neg x := by
  have e := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg, M.zero_add, az] at e
  exact e

theorem negZero (M : ModData R) : M.neg M.zero = M.zero :=
  (invUnique M _ _ (M.zero_add M.zero)).symm

theorem negAdd (M : ModData R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply invUnique
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      M.add_neg, az, M.add_neg]

theorem mapZero (f : ModHom M N) : f.toFun M.zero = N.zero := by
  have h := congrArg (fun t => N.add t (N.neg (f.toFun M.zero))) (f.map_add M.zero M.zero)
  rw [M.zero_add, N.add_neg, N.add_assoc, N.add_neg, az] at h
  exact h.symm

theorem mapNeg (f : ModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply invUnique
  rw [← f.map_add, M.add_neg, mapZero]

theorem mapComb (f : ModHom M N) (n : Nat) (c : Fin n → R.Carrier) (g : Fin n → M.Carrier) :
    f.toFun (finLinComb R M n c g) = finLinComb R N n c (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact mapZero f
  | succ k ih =>
    dsimp only [finLinComb]
    rw [f.map_add, f.map_smul, ih]

theorem imageFG (f : ModHom M N) (hf : ∀ y, ∃ x, f.toFun x = y)
    (h : ModData.IsFG R M) : ModData.IsFG R N := by
  rcases h with ⟨n, g, hg⟩
  refine ⟨n, fun i => f.toFun (g i), fun y => ?_⟩
  rcases hf y with ⟨x, rfl⟩
  rcases hg x with ⟨c, rfl⟩
  exact ⟨c, mapComb f n c g⟩

def prepend {α : Type} {n : Nat} (a : α) (g : Fin n → α) : Fin (n+1) → α
  | ⟨0, _⟩ => a
  | ⟨i+1, h⟩ => g ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem lifts (f : ModHom M N) (hf : ∀ y, ∃ x, f.toFun x = y)
    (h : ModData.IsFG R N) :
    ∃ (n : Nat) (g : Fin n → M.Carrier), ∀ x, ∃ c,
      f.toFun x = f.toFun (finLinComb R M n c g) := by
  have lift : ∀ (n : Nat) (b : Fin n → N.Carrier),
      ∃ g : Fin n → M.Carrier, (fun i => f.toFun (g i)) = b := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨Fin.elim0, funext fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro b
      obtain ⟨a, ha⟩ := hf (b ⟨0, by omega⟩)
      obtain ⟨g, hg⟩ := ih (fun i => b i.succ)
      refine ⟨prepend a g, ?_⟩
      funext i
      rcases i with ⟨_|i, hi⟩
      · exact ha
      · exact congrFun hg ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  obtain ⟨n, b, hb⟩ := h
  obtain ⟨g, hg⟩ := lift n b
  refine ⟨n, g, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hb (f.toFun x)
  exact ⟨c, by rw [mapComb, hg, hc]⟩

def join {α : Type} {b : Nat} (v : Fin b → α) :
    (a : Nat) → (Fin a → α) → Fin (b+a) → α
  | 0, _ => v
  | a+1, u => prepend (u ⟨0, Nat.zero_lt_succ a⟩) (join v a (fun i => u i.succ))

theorem joinComb (M : ModData R) {a b : Nat} (c : Fin a → R.Carrier) (d : Fin b → R.Carrier)
    (u : Fin a → M.Carrier) (v : Fin b → M.Carrier) :
    finLinComb R M (b+a) (join d a c) (join v a u) =
      M.add (finLinComb R M a c u) (finLinComb R M b d v) := by
  induction a with
  | zero => exact (M.zero_add _).symm
  | succ a ih =>
    change M.add (M.smul (c ⟨0, by omega⟩) (u ⟨0, by omega⟩))
      (finLinComb R M (b+a) (join d a (fun i => c i.succ)) (join v a (fun i => u i.succ))) = _
    rw [ih, ← M.add_assoc]
    rfl

variable (G : TwoCoverGluing R)

def proj : ModHom G.M01 (cechH1Mod G) := ⟨cechH1Proj G, fun _ _ => rfl, fun _ _ => rfl⟩

theorem diffZero : cechDiff0 G (G.M0.zero, G.M1.zero) = G.M01.zero := by
  dsimp only [cechDiff0]
  rw [mapZero, mapZero, negZero, G.M01.zero_add]

theorem diffAdd (a b : G.M0.Carrier × G.M1.Carrier) :
    cechDiff0 G (G.M0.add a.1 b.1, G.M1.add a.2 b.2) =
    G.M01.add (cechDiff0 G a) (cechDiff0 G b) := by
  dsimp only [cechDiff0]
  rw [G.rho0.map_add, G.rho1.map_add, negAdd, G.M01.add_assoc,
      ← G.M01.add_assoc (G.rho0.toFun b.1),
      G.M01.add_comm (G.rho0.toFun b.1) (G.M01.neg (G.rho1.toFun a.2)),
      G.M01.add_assoc (G.M01.neg (G.rho1.toFun a.2)), ← G.M01.add_assoc]

theorem related {x y : G.M01.Carrier} (h : cechH1Proj G x = cechH1Proj G y) :
    cechH1Rel G x y := by
  let s : Setoid G.M01.Carrier := {
    r := cechH1Rel G
    iseqv := by
      constructor
      · exact fun z => ⟨(_, _), (G.M01.add_neg z).trans (diffZero G).symm⟩
      · rintro u v ⟨p, hp⟩
        refine ⟨(G.M0.neg p.1, G.M1.neg p.2), ?_⟩
        have hn : cechDiff0 G (G.M0.neg p.1, G.M1.neg p.2) = G.M01.neg (cechDiff0 G p) := by
          apply invUnique
          rw [← diffAdd, G.M0.add_neg, G.M1.add_neg, diffZero]
        have hv : v = G.M01.neg (G.M01.neg v) :=
          invUnique _ _ _ ((G.M01.add_comm _ _).trans (G.M01.add_neg v))
        rw [hn, ← hp, negAdd, ← hv, G.M01.add_comm]
      · rintro u v w ⟨p, hp⟩ ⟨q, hq⟩
        refine ⟨(G.M0.add p.1 q.1, G.M1.add p.2 q.2), ?_⟩
        rw [diffAdd, ← hp, ← hq, ← G.M01.add_assoc, cancel]
  }
  exact Quotient.exact (s := s) (a := x) (b := y) h

theorem kernel (x : G.M01.Carrier) :
    cechH1Proj G x = (cechH1Mod G).zero ↔ ∃ p, cechDiff0 G p = x := by
  have e : G.M01.add x (G.M01.neg G.M01.zero) = x := by rw [negZero, az]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := related G (x := x) (y := G.M01.zero) h
    exact ⟨p, hp.symm.trans e⟩
  · rintro ⟨p, hp⟩
    exact Quot.sound (r := cechH1Rel G) (a := x) (b := G.M01.zero) ⟨p, e.trans hp.symm⟩

theorem quotientFG : ModData.IsFG R G.M01 → ModData.IsFG R (cechH1Mod G) :=
  imageFG (proj G) (fun c => Quot.exists_rep c)

theorem spanMod (h : ModData.IsFG R (cechH1Mod G)) :
    ∃ (n : Nat) (g : Fin n → G.M01.Carrier), ∀ x : G.M01.Carrier, ∃ c,
      cechH1Rel G x (finLinComb R G.M01 n c g) := by
  obtain ⟨n, g, hg⟩ := lifts (proj G) (fun c => Quot.exists_rep c) h
  refine ⟨n, g, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hg x
  exact ⟨c, related G hc⟩

theorem extendFG (h₀ : ModData.IsFG R G.M0) (h₁ : ModData.IsFG R G.M1)
    (h : ModData.IsFG R (cechH1Mod G)) : ModData.IsFG R G.M01 := by
  obtain ⟨a, u, hu⟩ := h₀
  obtain ⟨b, v, hv⟩ := h₁
  obtain ⟨n, g, hg⟩ := spanMod G h
  refine ⟨n+b+a, join (join g b (fun i => G.rho1.toFun (v i))) a
    (fun i => G.rho0.toFun (u i)), fun x => ?_⟩
  obtain ⟨c, p, hp⟩ := hg x
  obtain ⟨d, hd⟩ := hu p.1
  obtain ⟨e, he⟩ := hv (G.M1.neg p.2)
  refine ⟨join (join c b e) a d, ?_⟩
  rw [joinComb, joinComb, ← mapComb, ← mapComb, ← hd, ← he, mapNeg, ← G.M01.add_assoc]
  change x = G.M01.add (cechDiff0 G p) _
  rw [← hp, cancel]

theorem shift (S : MayerVietorisSystem R)
    (h : ∀ q, 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero)
    (q : Nat) (hq : 1 ≤ q) :
    (∀ x y, (S.delta q).toFun x = (S.delta q).toFun y → x = y) ∧
    (∀ z, ∃ x, (S.delta q).toFun x = z) ∧
    (ModData.IsFG R (S.inter q) ↔ ModData.IsFG R (S.total (q+1))) := by
  have inj : ∀ x y, (S.delta q).toFun x = (S.delta q).toFun y → x = y := by
    intro x y he
    apply (subZero _ _ _).mp
    have hz : (S.delta q).toFun ((S.inter q).add x ((S.inter q).neg y)) =
        (S.total (q+1)).zero := by
      rw [(S.delta q).map_add, mapNeg, he, (S.total (q+1)).add_neg]
    obtain ⟨z, hz'⟩ := (S.exact_inter q _).mp hz
    rw [h q hq z, mapZero] at hz'
    exact hz'.symm
  have sur : ∀ z, ∃ x, (S.delta q).toFun x = z :=
    fun z => (S.exact_total q z).mp (h _ (by omega) _)
  refine ⟨inj, sur, imageFG (S.delta q) sur, fun ht => ?_⟩
  obtain ⟨n, g, hg⟩ := lifts (S.delta q) sur ht
  refine ⟨n, g, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hg x
  exact ⟨c, inj _ _ hc⟩

theorem bounded (M : ModData R) (P : Nat → M.Carrier → Prop)
    (mono : ∀ a b, a ≤ b → ∀ x, P a x → P b x)
    (each : ∀ x, ∃ a, P a x) (zero : P 0 M.zero)
    (add : ∀ a x y, P a x → P a y → P a (M.add x y))
    (mul : ∀ a r x, P a x → P a (M.smul r x))
    (n : Nat) (g : Fin n → M.Carrier) :
    ∃ B, ∀ c, P B (finLinComb R M n c g) := by
  induction n with
  | zero => exact ⟨0, fun _ => zero⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := each (g ⟨0, by omega⟩)
    obtain ⟨b, hb⟩ := ih (fun i => g i.succ)
    refine ⟨max a b, fun c => ?_⟩
    dsimp only [finLinComb]
    exact add _ _ _ (mul _ _ _ (mono a _ (Nat.le_max_left _ _) _ ha))
      (mono b _ (Nat.le_max_right _ _) _ (hb _))

def one1 : poly1SubMod.Carrier :=
  ⟨⟨fun k => if k = 0 then 1 else 0, ⟨1, fun k hk => if_neg (by omega)⟩⟩,
   fun k hk => if_neg (by omega)⟩

def terms (f : Int → Int) : Nat → List (Nat × Int)
  | 0 => []
  | n+1 => (n, f n) :: terms f n

theorem act1 (f : Int → Int) (n : Nat) (k : Int) :
    poly1ActRaw (terms f n) one1.1.1 k =
    if 0 ≤ k ∧ k < (n : Int) then f k else 0 := by
  induction n with
  | zero => exact (if_neg (by omega)).symm
  | succ n ih =>
    dsimp only [terms, poly1ActRaw]
    rw [ih]
    dsimp only [one1]
    by_cases h : k = (n : Int)
    · subst k
      rw [if_pos (show (n : Int) - n = 0 by omega), Int.mul_one]
      split <;> split <;> omega
    · rw [if_neg (show k - (n : Int) ≠ 0 by omega), Int.mul_zero]
      split <;> split <;> omega

theorem fg1 : ModData.IsFG poly1Ring poly1SubMod := by
  refine ⟨1, fun _ => one1, fun f => ?_⟩
  obtain ⟨N, hN⟩ := f.1.2
  refine ⟨fun _ => Quot.mk poly1Rel (terms f.1.1 N), ?_⟩
  dsimp only [finLinComb]
  rw [az]
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change f.1.1 k = poly1ActRaw (terms f.1.1 N) one1.1.1 k
  rw [act1]
  split
  · rfl
  · by_cases hk : k < 0
    · exact f.2 k hk
    · exact hN k (by omega)

theorem infinite1 : ¬ ModData.IsFG poly1Ring laurent1Mod := by
  rintro ⟨n, g, hg⟩
  let P := fun (B : Nat) (f : Laurent1) => ∀ k : Int, k < -(B : Int) → f.1 k = 0
  have bound : ∃ B, ∀ c, P B (finLinComb poly1Ring laurent1Mod n c g) := by
    apply bounded laurent1Mod P
    · exact fun a b hab x hx k hk => hx k (by omega)
    · intro x
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, fun k hk => ha k (by omega)⟩
    · exact fun _ _ => rfl
    · intro a x y hx hy k hk
      change x.1 k + y.1 k = 0
      rw [hx k hk, hy k hk]
      rfl
    · intro a r x hx k hk
      refine Quot.inductionOn r fun L => ?_
      change poly1ActRaw L x.1 k = 0
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨d, v⟩ := hd
        dsimp only [poly1ActRaw]
        rw [hx (k - d) (by omega), Int.mul_zero, Int.zero_add, ih]
  obtain ⟨B, hB⟩ := bound
  let t : Int := -(B : Int) - 1
  let f : Laurent1 := ⟨fun k => if k = t then 1 else 0,
    ⟨B+2, fun k hk => if_neg (by omega)⟩⟩
  obtain ⟨c, hc⟩ := hg f
  have hf : P B f := hc.symm ▸ hB c
  have e : f.1 t = 1 := if_pos rfl
  exact absurd (e.symm.trans (hf t (by omega))) (by decide)

def one2 : poly2SubMod.Carrier :=
  ⟨⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, ⟨1, fun i j h => if_neg (by omega)⟩⟩,
   fun i j h => if_neg (by omega)⟩

theorem actAppend (A B : List (Nat × Nat × Int)) (g : Int → Int → Int) (i j : Int) :
    poly2ActRaw (A ++ B) g i j = poly2ActRaw A g i j + poly2ActRaw B g i j := by
  induction A with
  | nil => exact (Int.zero_add _).symm
  | cons hd tl ih =>
    obtain ⟨a, b, c⟩ := hd
    dsimp only [List.cons_append, poly2ActRaw]
    rw [ih, Int.add_assoc]

def row (a : Nat) (f : Int → Int → Int) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | m+1 => (a, m, f a m) :: row a f m

theorem actRow (a : Nat) (f : Int → Int → Int) (m : Nat) (i j : Int) :
    poly2ActRaw (row a f m) one2.1.1 i j =
    if i = (a : Int) ∧ 0 ≤ j ∧ j < (m : Int) then f a j else 0 := by
  induction m with
  | zero => exact (if_neg (by omega)).symm
  | succ m ih =>
    dsimp only [row, poly2ActRaw]
    rw [ih]
    dsimp only [one2]
    by_cases h : i = (a : Int) ∧ j = (m : Int)
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos (show (a : Int) - a = 0 ∧ (m : Int) - m = 0 by omega), Int.mul_one]
      split <;> split <;> omega
    · rw [if_neg (show ¬(i - (a : Int) = 0 ∧ j - (m : Int) = 0) by omega), Int.mul_zero]
      split <;> split <;> omega

def grid (f : Int → Int → Int) (m : Nat) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | n+1 => row n f m ++ grid f m n

theorem actGrid (f : Int → Int → Int) (m n : Nat) (i j : Int) :
    poly2ActRaw (grid f m n) one2.1.1 i j =
    if (0 ≤ i ∧ i < (n : Int)) ∧ (0 ≤ j ∧ j < (m : Int)) then f i j else 0 := by
  induction n with
  | zero => exact (if_neg (by omega)).symm
  | succ n ih =>
    rw [grid, actAppend, actRow, ih]
    by_cases h : i = (n : Int)
    · subst i
      split <;> split <;> split <;> omega
    · rw [if_neg (show ¬(i = (n : Int) ∧ 0 ≤ j ∧ j < (m : Int)) from fun p => h p.1)]
      split <;> split <;> omega

theorem fg2 : ModData.IsFG poly2Ring poly2SubMod := by
  refine ⟨1, fun _ => one2, fun f => ?_⟩
  obtain ⟨N, hN⟩ := f.1.2
  refine ⟨fun _ => Quot.mk poly2Rel (grid f.1.1 N N), ?_⟩
  dsimp only [finLinComb]
  rw [az]
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  change f.1.1 i j = poly2ActRaw (grid f.1.1 N N) one2.1.1 i j
  rw [actGrid]
  split
  · rfl
  · by_cases h : i < 0 ∨ j < 0
    · exact f.2 i j h
    · exact hN i j (by omega)

theorem infinite2 : ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing) := by
  intro h
  obtain ⟨n, g, hg⟩ := spanMod puncturedPlaneGluing h
  let P := fun (B : Nat) (f : Laurent2) =>
    ∀ i j : Int, i < -(B : Int) → j < -(B : Int) → f.1 i j = 0
  have bound : ∃ B, ∀ c, P B (finLinComb poly2Ring laurent2Mod n c g) := by
    apply bounded laurent2Mod P
    · exact fun a b hab x hx i j hi hj => hx i j (by omega) (by omega)
    · intro x
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, fun i j hi hj => ha i j (Or.inl (by omega))⟩
    · exact fun _ _ _ _ => rfl
    · intro a x y hx hy i j hi hj
      change x.1 i j + y.1 i j = 0
      rw [hx i j hi hj, hy i j hi hj]
      rfl
    · intro a r x hx i j hi hj
      refine Quot.inductionOn r fun L => ?_
      change poly2ActRaw L x.1 i j = 0
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨d, e, v⟩ := hd
        dsimp only [poly2ActRaw]
        rw [hx (i - d) (j - e) (by omega) (by omega), Int.mul_zero, Int.zero_add, ih]
  obtain ⟨B, hB⟩ := bound
  let t : Int := -(B : Int) - 1
  let f : Laurent2 := ⟨fun i j => if i = t ∧ j = t then 1 else 0,
    ⟨B+2, fun i j hij => if_neg (by omega)⟩⟩
  obtain ⟨c, ⟨x, y⟩, he⟩ := hg f
  have e := congrArg (fun z : Laurent2 => z.1 t t) he
  let z : Laurent2 := finLinComb poly2Ring laurent2Mod n c g
  change f.1 t t + -z.1 t t = x.1.1 t t + -y.1.1 t t at e
  have hf : f.1 t t = 1 := if_pos ⟨rfl, rfl⟩
  have hz : z.1 t t = 0 := hB c t t (by omega) (by omega)
  have hx : x.1.1 t t = 0 := x.2 t t (by omega)
  have hy : y.1.1 t t = 0 := y.2 t t (by omega)
  rw [hf, hz, hx, hy] at e
  omega

theorem hartogs (g : (globalSectionsMod puncturedPlaneGluing).Carrier) :
    ∃ a, planeToPunctured.toFun a = g := by
  obtain ⟨⟨x, y⟩, h⟩ := g
  change x.1 = y.1 at h
  refine ⟨⟨x.1, fun i j hij => ?_⟩, Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext h))⟩
  cases hij with
  | inl hi => exact (congrArg (fun z : Laurent2 => z.1 i j) h).trans (y.2 i j hi)
  | inr hj => exact x.2 i j hj

theorem trivialH (c : (cechH1Mod doubledPlaneGluing).Carrier) :
    c = (cechH1Mod doubledPlaneGluing).zero := by
  obtain ⟨g, rfl⟩ := Quot.exists_rep c
  obtain ⟨a, ha⟩ := hartogs g
  apply (kernel doubledPlaneGluing g).mpr
  refine ⟨(a, poly2SubMod.zero), ?_⟩
  dsimp only [cechDiff0, doubledPlaneGluing]
  rw [mapZero planeToPunctured, negZero, az]
  exact ha

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_410652.main := by
  have plane : ModData.IsFG poly2Ring doubledPlaneGluing.M01 :=
    imageFG planeToPunctured hartogs fg2
  refine ⟨?_, fun _ G => ⟨quotientFG G, extendFG G⟩, ?_,
    ⟨fg1, fg1, infinite1, fun h => infinite1 (extendFG doubledLineGluing fg1 fg1 h)⟩,
    ⟨?_, hartogs, plane, quotientFG doubledPlaneGluing plane, trivialH, infinite2⟩⟩
  · intro R G
    refine ⟨fun _ _ h => Subtype.ext h, ?_, fun c => Quot.exists_rep c, kernel G⟩
    intro p
    unfold cechDiff0
    rw [subZero]
    constructor
    · exact fun h => ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2
  · intro R S h
    exact ⟨fun z => (S.exact_total 0 z).mp (h 1 (Nat.le_refl 1) _), shift S h⟩
  · intro a b h
    exact Subtype.ext (congrArg (fun x => x.1.1.1) h)
