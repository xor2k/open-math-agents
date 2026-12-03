import OMAStatements.S_mo_201043

open OMA.S_mo_201043

namespace Mo201043Counterexample

def shape : Set Cell :=
  squareCells 3 (35, 0) ∪ squareCells 4 (12, 0) ∪ squareCells 6 (0, 0)

lemma shape_mem (x y : ℤ) :
    (x, y) ∈ shape ↔
      ((35 ≤ x ∧ x < 38 ∧ 0 ≤ y ∧ y < 3) ∨
       (12 ≤ x ∧ x < 16 ∧ 0 ≤ y ∧ y < 4)) ∨
      (0 ≤ x ∧ x < 6 ∧ 0 ≤ y ∧ y < 6) := by
  norm_num [shape, squareCells, Set.mem_union, Set.mem_setOf_eq]

lemma three_squares : ThreeSquares 3 4 6 shape := by
  refine ⟨(35, 0), (12, 0), (0, 0), ?_, ?_, ?_, rfl⟩
  all_goals
    apply Set.disjoint_left.mpr
    rintro ⟨x, y⟩ hx hy
    simp [squareCells] at hx hy
    omega

def base (n : ℤ) : Cell :=
  if n < 9 then (35 + n % 3, n / 3)
  else if n < 25 then (12 + (n - 9) % 4, (n - 9) / 4)
  else ((n - 25) % 6, (n - 25) / 6)

lemma base_mem (n : ℤ) (hn : 0 ≤ n) (hlt : n < 61) : base n ∈ shape := by
  by_cases ha : n < 9
  · rw [base, if_pos ha, shape_mem]
    left
    left
    exact ⟨by omega, by omega, by omega, by omega⟩
  · by_cases hb : n < 25
    · rw [base, if_neg ha, if_pos hb, shape_mem]
      left
      right
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rw [base, if_neg ha, if_neg hb, shape_mem]
      right
      exact ⟨by omega, by omega, by omega, by omega⟩

lemma base_complete (p : Cell) (hp : p ∈ shape) :
    ∃ n : ℤ, 0 ≤ n ∧ n < 61 ∧ base n = p := by
  rcases p with ⟨x, y⟩
  rw [shape_mem] at hp
  rcases hp with (⟨hx, hx', hy, hy'⟩ | ⟨hx, hx', hy, hy'⟩) |
    ⟨hx, hx', hy, hy'⟩
  · let n : ℤ := 3 * y + (x - 35)
    have h₀ : 0 ≤ n := by dsimp [n]; omega
    have h₉ : n < 9 := by dsimp [n]; omega
    refine ⟨n, h₀, by omega, ?_⟩
    rw [base, if_pos h₉]
    apply Prod.ext <;> dsimp [n] <;> omega
  · let n : ℤ := 9 + (4 * y + (x - 12))
    have h₉ : ¬ n < 9 := by dsimp [n]; omega
    have h₂₅ : n < 25 := by dsimp [n]; omega
    refine ⟨n, by omega, by omega, ?_⟩
    rw [base, if_neg h₉, if_pos h₂₅]
    apply Prod.ext <;> dsimp [n] <;> omega
  · let n : ℤ := 25 + (6 * y + x)
    have h₂₅ : ¬ n < 25 := by dsimp [n]; omega
    have h₉ : ¬ n < 9 := by omega
    have h₆₁ : n < 61 := by dsimp [n]; omega
    refine ⟨n, by omega, h₆₁, ?_⟩
    rw [base, if_neg h₉, if_neg h₂₅]
    apply Prod.ext <;> dsimp [n] <;> omega

def turn : Bool → Cell → Cell
  | false, p => p
  | true, p => (11 - p.1, 5 - p.2)

def flipped (i : Fin 122) : Bool :=
  if i.val < 61 then false else true

def coordinate (i : Fin 122) : ℤ :=
  if i.val < 61 then (i.val : ℤ) else (i.val : ℤ) - 61

def representative (i : Fin 122) : Cell :=
  turn (flipped i) (base (coordinate i))

lemma coordinate_bounds (i : Fin 122) : 0 ≤ coordinate i ∧ coordinate i < 61 := by
  have hi := i.isLt
  unfold coordinate
  split_ifs <;> constructor <;> omega

lemma get_index (f : Bool) (q : Cell) (hq : q ∈ shape) :
    ∃ i : Fin 122, flipped i = f ∧ representative i = turn f q := by
  obtain ⟨n, hn₀, hn₆₁, hn⟩ := base_complete q hq
  cases f
  · let i : Fin 122 := ⟨n.toNat, by omega⟩
    have hi : i.val < 61 := by
      change n.toNat < 61
      omega
    have hni : (i.val : ℤ) = n := by
      change (n.toNat : ℤ) = n
      omega
    refine ⟨i, by simp [flipped, hi], ?_⟩
    simp [representative, flipped, coordinate, hi, hni, hn]
  · let i : Fin 122 := ⟨(n + 61).toNat, by omega⟩
    have hi : ¬ i.val < 61 := by
      change ¬ (n + 61).toNat < 61
      omega
    have hni : (i.val : ℤ) - 61 = n := by
      change ((n + 61).toNat : ℤ) - 61 = n
      omega
    refine ⟨i, by simp [flipped, hi], ?_⟩
    simp [representative, flipped, coordinate, hi, hni, hn]

def linear (p : Cell) : ℤ :=
  2 * p.1 - 19 * p.2

def residue (p : Cell) : Fin 122 :=
  ⟨(linear p % 122).toNat, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma residues_injective : Function.Injective (fun i => residue (representative i)) := by
  decide

lemma residue_eq_iff (p q : Cell) :
    residue p = residue q ↔ linear p % 122 = linear q % 122 := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    change (linear p % 122).toNat = (linear q % 122).toNat at hval
    omega
  · intro h
    apply Fin.ext
    change (linear p % 122).toNat = (linear q % 122).toNat
    rw [h]

def delta (p q : Cell) : Cell :=
  (p.1 - q.1, p.2 - q.2)

lemma delta_add (p q : Cell) : delta p q + q = p := by
  apply Prod.ext
  · change p.1 - q.1 + q.1 = p.1
    omega
  · change p.2 - q.2 + q.2 = p.2
    omega

lemma linear_add (p q : Cell) : linear (p + q) = linear p + linear q := by
  change 2 * (p.1 + q.1) - 19 * (p.2 + q.2) = linear p + linear q
  unfold linear
  ring

lemma linear_delta (p q : Cell) : linear (delta p q) = linear p - linear q := by
  change 2 * (p.1 - q.1) - 19 * (p.2 - q.2) = linear p - linear q
  unfold linear
  ring

lemma residue_shift (d q : Cell) (hd : linear d % 122 = 0) :
    residue (d + q) = residue q := by
  apply (residue_eq_iff _ _).mpr
  rw [linear_add, Int.add_emod, hd, zero_add, Int.emod_emod]

lemma delta_period (p q : Cell) (h : residue p = residue q) :
    linear (delta p q) % 122 = 0 := by
  have hr := (residue_eq_iff p q).mp h
  rw [linear_delta, Int.sub_emod, hr, sub_self, Int.zero_emod]

def place (d : Cell) (f : Bool) : Set Cell :=
  (fun q : Cell => d + turn f q) '' shape

def family : Set (Set Cell) :=
  {tile | ∃ (d : Cell) (f : Bool), linear d % 122 = 0 ∧ tile = place d f}

lemma place_isCopy (d : Cell) (f : Bool) : IsCopy shape (place d f) := by
  cases f
  · exact ⟨d, false, false, false, rfl⟩
  · refine ⟨d + (11, 5), false, true, true, ?_⟩
    unfold place
    apply congrArg (fun g : Cell → Cell => g '' shape)
    funext p
    apply Prod.ext
    · change d.1 + (11 - p.1) = (d.1 + 11) + -p.1
      omega
    · change d.2 + (5 - p.2) = (d.2 + 5) + -p.2
      omega

lemma place_eq {d e p : Cell} {f g : Bool}
    (hd : linear d % 122 = 0) (he : linear e % 122 = 0)
    (hp : p ∈ place d f) (hp' : p ∈ place e g) :
    place d f = place e g := by
  change ∃ q ∈ shape, d + turn f q = p at hp
  change ∃ r ∈ shape, e + turn g r = p at hp'
  obtain ⟨q, hq, hqp⟩ := hp
  obtain ⟨r, hr, hrp⟩ := hp'
  obtain ⟨i, hif, hiq⟩ := get_index f q hq
  obtain ⟨j, hjg, hjr⟩ := get_index g r hr
  have hres : residue (representative i) = residue (representative j) := by
    rw [hiq, hjr, ← residue_shift d (turn f q) hd,
      ← residue_shift e (turn g r) he, hqp, hrp]
  have hij : i = j := residues_injective hres
  have hfg : f = g := by
    calc
      f = flipped i := hif.symm
      _ = flipped j := congrArg flipped hij
      _ = g := hjg
  have hqr : turn f q = turn g r := by
    calc
      turn f q = representative i := hiq.symm
      _ = representative j := congrArg representative hij
      _ = turn g r := hjr
  have hsum : d + turn g r = e + turn g r := by
    calc
      d + turn g r = d + turn f q := congrArg (fun t : Cell => d + t) hqr.symm
      _ = p := hqp
      _ = e + turn g r := hrp.symm
  have hde : d = e := add_right_cancel hsum
  rw [hde, hfg]

lemma tiles : TilesPlane shape := by
  refine ⟨family, ?_, ?_⟩
  · intro tile htile
    change ∃ (d : Cell) (f : Bool), linear d % 122 = 0 ∧ tile = place d f at htile
    obtain ⟨d, f, _, rfl⟩ := htile
    exact place_isCopy d f
  · intro p
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective residues_injective (residue p)
    let d := delta p (representative i)
    have hd : linear d % 122 = 0 := delta_period p (representative i) hi.symm
    have hp : p ∈ place d (flipped i) := by
      obtain ⟨h₀, h₆₁⟩ := coordinate_bounds i
      change ∃ q ∈ shape, d + turn (flipped i) q = p
      refine ⟨base (coordinate i), base_mem _ h₀ h₆₁, ?_⟩
      change d + representative i = p
      exact delta_add p (representative i)
    refine ⟨place d (flipped i), ⟨?_, hp⟩, ?_⟩
    · exact ⟨d, flipped i, hd, rfl⟩
    · intro other hother
      obtain ⟨hmem, hpoint⟩ := hother
      change ∃ (e : Cell) (f : Bool), linear e % 122 = 0 ∧ other = place e f at hmem
      obtain ⟨e, f, he, rfl⟩ := hmem
      exact place_eq he hd hpoint hp

lemma outside_condition : ¬ SideLengthCondition 3 4 6 := by
  intro h
  rcases h with h | ⟨l, m, hm, he⟩
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩ <;> norm_num at he

end Mo201043Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  exact Mo201043Counterexample.outside_condition
    (h 3 4 6 (by decide) (by decide) (by decide)
      ⟨Mo201043Counterexample.shape, Mo201043Counterexample.three_squares,
        Mo201043Counterexample.tiles⟩)
