import OMAStatements.S_mo_445687

namespace OMA.S_mo_445687
namespace Certificate

structure Entry where
  c : Fin 7
  rootX : ℤ
  rootY : ℤ
  stepX : ℤ
  stepY : ℤ
  rank : ℕ

private def res (z : ℤ) : Fin 15 :=
  ⟨(z % 15).toNat, by omega⟩

private def lookup (x y : Fin 15) : Entry :=
  match y.val with
  | 0 =>
    match x.val with
    | 0 => ⟨5, -1, -2, -1, 0, 3⟩
    | 1 => ⟨5, -2, -2, -1, 0, 4⟩
    | 2 => ⟨5, -3, -2, -1, 0, 5⟩
    | 3 => ⟨4, -1, -1, 0, -1, 2⟩
    | 4 => ⟨4, -2, -1, -1, 0, 3⟩
    | 5 => ⟨1, 0, -1, 0, -1, 1⟩
    | 6 => ⟨0, 0, 0, 0, 0, 0⟩
    | 7 => ⟨3, -1, -2, 0, -1, 3⟩
    | 8 => ⟨0, 0, 0, 0, 0, 0⟩
    | 9 => ⟨2, 0, 0, 0, 0, 0⟩
    | 10 => ⟨2, -1, 0, -1, 0, 1⟩
    | 11 => ⟨6, -3, -3, 0, -1, 10⟩
    | 12 => ⟨0, 0, 0, 0, 0, 0⟩
    | 13 => ⟨1, 0, -1, 0, -1, 1⟩
    | 14 => ⟨5, 0, -2, 0, -1, 2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 1 =>
    match x.val with
    | 0 => ⟨5, -1, -3, 0, -1, 4⟩
    | 1 => ⟨2, 0, 0, 0, 0, 0⟩
    | 2 => ⟨1, 0, 0, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨4, -2, -2, 0, -1, 4⟩
    | 5 => ⟨0, 0, 0, 0, 0, 0⟩
    | 6 => ⟨2, -1, 1, 0, 1, 2⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0⟩
    | 8 => ⟨1, 0, 0, 0, 0, 0⟩
    | 9 => ⟨1, -1, 0, -1, 0, 1⟩
    | 10 => ⟨2, -1, -1, 0, -1, 2⟩
    | 11 => ⟨0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨3, 0, 0, 0, 0, 0⟩
    | 13 => ⟨3, -1, 0, -1, 0, 1⟩
    | 14 => ⟨0, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 2 =>
    match x.val with
    | 0 => ⟨5, -1, -4, 0, -1, 5⟩
    | 1 => ⟨0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨3, 0, 0, 0, 0, 0⟩
    | 3 => ⟨3, -1, 0, -1, 0, 1⟩
    | 4 => ⟨3, -2, 0, -1, 0, 2⟩
    | 5 => ⟨2, 0, 0, 0, 0, 0⟩
    | 6 => ⟨2, -1, 0, -1, 0, 1⟩
    | 7 => ⟨2, -2, 0, -1, 0, 2⟩
    | 8 => ⟨5, -2, 2, 0, 1, 4⟩
    | 9 => ⟨0, 0, 0, 0, 0, 0⟩
    | 10 => ⟨4, -1, 1, 0, 1, 2⟩
    | 11 => ⟨4, -2, 1, 0, 1, 3⟩
    | 12 => ⟨3, 0, -1, 0, -1, 1⟩
    | 13 => ⟨0, 0, 0, 0, 0, 0⟩
    | 14 => ⟨1, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 3 =>
    match x.val with
    | 0 => ⟨0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨6, -1, 1, 1, 0, 6⟩
    | 2 => ⟨6, -2, 1, 0, 1, 5⟩
    | 3 => ⟨6, -3, 1, 0, 1, 6⟩
    | 4 => ⟨6, -4, 1, 0, 1, 7⟩
    | 5 => ⟨0, 0, 0, 0, 0, 0⟩
    | 6 => ⟨2, -1, -1, 0, -1, 2⟩
    | 7 => ⟨5, -1, 1, 0, 1, 2⟩
    | 8 => ⟨5, -2, 1, -1, 0, 3⟩
    | 9 => ⟨4, 0, 0, 0, 0, 0⟩
    | 10 => ⟨4, -1, 0, -1, 0, 1⟩
    | 11 => ⟨4, -2, 0, -1, 0, 2⟩
    | 12 => ⟨3, 0, -2, 0, -1, 2⟩
    | 13 => ⟨3, -1, -2, -1, 0, 3⟩
    | 14 => ⟨1, 0, -1, 0, -1, 1⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 4 =>
    match x.val with
    | 0 => ⟨6, 0, 0, 0, 0, 0⟩
    | 1 => ⟨4, 0, 0, 0, 0, 0⟩
    | 2 => ⟨6, -2, 0, 0, 1, 4⟩
    | 3 => ⟨6, -3, 0, -1, 0, 5⟩
    | 4 => ⟨6, -4, 0, -1, 0, 6⟩
    | 5 => ⟨1, 0, 0, 0, 0, 0⟩
    | 6 => ⟨5, 0, 0, 0, 0, 0⟩
    | 7 => ⟨5, -1, 0, -1, 0, 1⟩
    | 8 => ⟨1, 0, 0, 0, 0, 0⟩
    | 9 => ⟨4, 0, -1, 0, -1, 1⟩
    | 10 => ⟨4, -1, -1, 0, -1, 2⟩
    | 11 => ⟨0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨1, 0, 0, 0, 0, 0⟩
    | 13 => ⟨0, 0, 0, 0, 0, 0⟩
    | 14 => ⟨2, -1, 1, 0, 1, 2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 5 =>
    match x.val with
    | 0 => ⟨6, 0, -1, 0, -1, 1⟩
    | 1 => ⟨6, -1, -1, -1, 0, 2⟩
    | 2 => ⟨6, -2, -1, -1, 0, 3⟩
    | 3 => ⟨2, 0, 0, 0, 0, 0⟩
    | 4 => ⟨2, -1, 0, -1, 0, 1⟩
    | 5 => ⟨0, 0, 0, 0, 0, 0⟩
    | 6 => ⟨5, 0, -1, 0, -1, 1⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0⟩
    | 8 => ⟨2, 0, 0, 0, 0, 0⟩
    | 9 => ⟨2, -1, 0, -1, 0, 1⟩
    | 10 => ⟨4, -1, -2, 0, -1, 3⟩
    | 11 => ⟨4, -2, -2, -1, 0, 4⟩
    | 12 => ⟨1, 0, -1, 0, -1, 1⟩
    | 13 => ⟨2, 0, 0, 0, 0, 0⟩
    | 14 => ⟨2, -1, 0, -1, 0, 1⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 6 =>
    match x.val with
    | 0 => ⟨3, -1, 1, 0, 1, 2⟩
    | 1 => ⟨6, -1, -2, 0, -1, 3⟩
    | 2 => ⟨6, -2, -2, 0, -1, 4⟩
    | 3 => ⟨0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨2, -1, -1, 0, -1, 2⟩
    | 5 => ⟨4, -1, 1, 0, 1, 2⟩
    | 6 => ⟨0, 0, 0, 0, 0, 0⟩
    | 7 => ⟨1, 0, 0, 0, 0, 0⟩
    | 8 => ⟨2, 0, -1, 0, -1, 1⟩
    | 9 => ⟨0, 0, 0, 0, 0, 0⟩
    | 10 => ⟨1, 0, 0, 0, 0, 0⟩
    | 11 => ⟨0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨5, 0, 0, 0, 0, 0⟩
    | 13 => ⟨0, 0, 0, 0, 0, 0⟩
    | 14 => ⟨2, -1, -1, 0, -1, 2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 7 =>
    match x.val with
    | 0 => ⟨3, -1, 0, -1, 0, 1⟩
    | 1 => ⟨0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨6, -2, -3, 0, -1, 5⟩
    | 3 => ⟨6, -3, -3, -1, 0, 6⟩
    | 4 => ⟨4, 0, 0, 0, 0, 0⟩
    | 5 => ⟨4, -1, 0, -1, 0, 1⟩
    | 6 => ⟨4, -2, 0, -1, 0, 2⟩
    | 7 => ⟨1, 0, -1, 0, -1, 1⟩
    | 8 => ⟨3, 0, 0, 0, 0, 0⟩
    | 9 => ⟨3, -1, 0, -1, 0, 1⟩
    | 10 => ⟨0, 0, 0, 0, 0, 0⟩
    | 11 => ⟨2, -1, 1, 0, 1, 2⟩
    | 12 => ⟨5, 0, -1, 0, -1, 1⟩
    | 13 => ⟨5, -1, -1, -1, 0, 2⟩
    | 14 => ⟨3, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 8 =>
    match x.val with
    | 0 => ⟨0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨2, 0, 0, 0, 0, 0⟩
    | 2 => ⟨2, -1, 0, -1, 0, 1⟩
    | 3 => ⟨1, 0, 0, 0, 0, 0⟩
    | 4 => ⟨0, 0, 0, 0, 0, 0⟩
    | 5 => ⟨4, -1, -1, 0, -1, 2⟩
    | 6 => ⟨4, -2, -1, 0, -1, 3⟩
    | 7 => ⟨4, -3, -1, -1, 0, 4⟩
    | 8 => ⟨0, 0, 0, 0, 0, 0⟩
    | 9 => ⟨3, -1, -1, 0, -1, 2⟩
    | 10 => ⟨2, 0, 0, 0, 0, 0⟩
    | 11 => ⟨2, -1, 0, -1, 0, 1⟩
    | 12 => ⟨2, -2, 0, -1, 0, 2⟩
    | 13 => ⟨0, 0, 0, 0, 0, 0⟩
    | 14 => ⟨3, 0, -1, 0, -1, 1⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 9 =>
    match x.val with
    | 0 => ⟨1, 0, 0, 0, 0, 0⟩
    | 1 => ⟨2, 0, -1, 0, -1, 1⟩
    | 2 => ⟨0, 0, 0, 0, 0, 0⟩
    | 3 => ⟨1, 0, -1, 0, -1, 1⟩
    | 4 => ⟨4, 0, -2, 1, 0, 4⟩
    | 5 => ⟨4, -1, -2, 0, -1, 3⟩
    | 6 => ⟨1, 0, 0, 0, 0, 0⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0⟩
    | 8 => ⟨3, 0, -2, 1, 0, 4⟩
    | 9 => ⟨3, -1, -2, 0, -1, 3⟩
    | 10 => ⟨0, 0, 0, 0, 0, 0⟩
    | 11 => ⟨2, -1, -1, 0, -1, 2⟩
    | 12 => ⟨0, 0, 0, 0, 0, 0⟩
    | 13 => ⟨4, -1, 1, 0, 1, 2⟩
    | 14 => ⟨0, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 10 =>
    match x.val with
    | 0 => ⟨1, 0, -1, 0, -1, 1⟩
    | 1 => ⟨0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨3, -1, 1, 0, 1, 2⟩
    | 3 => ⟨3, -2, 1, 0, 1, 3⟩
    | 4 => ⟨0, 0, 0, 0, 0, 0⟩
    | 5 => ⟨4, -1, -3, 0, -1, 4⟩
    | 6 => ⟨2, 0, 0, 0, 0, 0⟩
    | 7 => ⟨2, -1, 0, -1, 0, 1⟩
    | 8 => ⟨2, -2, 0, -1, 0, 2⟩
    | 9 => ⟨0, 0, 0, 0, 0, 0⟩
    | 10 => ⟨1, 0, 0, 0, 0, 0⟩
    | 11 => ⟨0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨4, 0, 0, 0, 0, 0⟩
    | 13 => ⟨4, -1, 0, -1, 0, 1⟩
    | 14 => ⟨4, -2, 0, -1, 0, 2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 11 =>
    match x.val with
    | 0 => ⟨0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨3, 0, 0, 0, 0, 0⟩
    | 2 => ⟨3, -1, 0, -1, 0, 1⟩
    | 3 => ⟨3, -2, 0, -1, 0, 2⟩
    | 4 => ⟨1, 0, 0, 0, 0, 0⟩
    | 5 => ⟨1, -1, 0, -1, 0, 1⟩
    | 6 => ⟨0, 0, 0, 0, 0, 0⟩
    | 7 => ⟨2, -1, -1, 0, -1, 2⟩
    | 8 => ⟨1, 0, 0, 0, 0, 0⟩
    | 9 => ⟨6, -1, 1, 0, 1, 2⟩
    | 10 => ⟨6, -2, 1, -1, 0, 3⟩
    | 11 => ⟨6, -3, 1, -1, 0, 4⟩
    | 12 => ⟨1, 0, 0, 0, 0, 0⟩
    | 13 => ⟨1, -1, 0, -1, 0, 1⟩
    | 14 => ⟨4, -2, -1, 0, -1, 3⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 12 =>
    match x.val with
    | 0 => ⟨2, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨3, -1, -1, 0, -1, 2⟩
    | 3 => ⟨0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨2, -1, 1, 0, 1, 2⟩
    | 5 => ⟨0, 0, 0, 0, 0, 0⟩
    | 6 => ⟨5, 0, 0, 0, 0, 0⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0⟩
    | 8 => ⟨6, 0, 0, 0, 0, 0⟩
    | 9 => ⟨6, -1, 0, -1, 0, 1⟩
    | 10 => ⟨0, 0, 0, 0, 0, 0⟩
    | 11 => ⟨6, -3, 0, 0, -1, 5⟩
    | 12 => ⟨6, -4, 0, -1, 0, 6⟩
    | 13 => ⟨6, -5, 0, -1, 0, 7⟩
    | 14 => ⟨6, -6, 0, -1, 0, 8⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 13 =>
    match x.val with
    | 0 => ⟨5, -1, 0, -1, 0, 1⟩
    | 1 => ⟨1, 0, 0, 0, 0, 0⟩
    | 2 => ⟨0, 0, 0, 0, 0, 0⟩
    | 3 => ⟨2, 0, 0, 0, 0, 0⟩
    | 4 => ⟨2, -1, 0, -1, 0, 1⟩
    | 5 => ⟨2, -2, 0, -1, 0, 2⟩
    | 6 => ⟨3, 0, 0, 0, 0, 0⟩
    | 7 => ⟨3, -1, 0, -1, 0, 1⟩
    | 8 => ⟨4, 0, 0, 0, 0, 0⟩
    | 9 => ⟨1, 0, 0, 0, 0, 0⟩
    | 10 => ⟨1, -1, 0, -1, 0, 1⟩
    | 11 => ⟨0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨6, -4, -1, 0, -1, 7⟩
    | 13 => ⟨6, -5, -1, 0, -1, 8⟩
    | 14 => ⟨5, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | 14 =>
    match x.val with
    | 0 => ⟨0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨1, 0, -1, 0, -1, 1⟩
    | 2 => ⟨4, 0, 0, 0, 0, 0⟩
    | 3 => ⟨4, -1, 0, -1, 0, 1⟩
    | 4 => ⟨2, -1, -1, 0, -1, 2⟩
    | 5 => ⟨1, 0, 0, 0, 0, 0⟩
    | 6 => ⟨3, 0, -1, 0, -1, 1⟩
    | 7 => ⟨3, -1, -1, 0, -1, 2⟩
    | 8 => ⟨3, -2, -1, -1, 0, 3⟩
    | 9 => ⟨0, 0, 0, 0, 0, 0⟩
    | 10 => ⟨2, -1, 1, 0, 1, 2⟩
    | 11 => ⟨6, -3, -2, 1, 0, 9⟩
    | 12 => ⟨6, -4, -2, 0, -1, 8⟩
    | 13 => ⟨1, 0, 0, 0, 0, 0⟩
    | 14 => ⟨5, 0, -1, 0, -1, 1⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0⟩

private def entry (p : Site) : Entry := lookup (res p.1) (res p.2)
private def color (p : Site) : Fin 7 := (entry p).c

private def shift (p : Site) (dx dy : ℤ) : Site := (p.1 + dx, p.2 + dy)

private theorem res_add (z t : ℤ) : res (z + t) = res ((res z).val + t) := by
  apply Fin.ext
  change ((z + t) % 15).toNat = (((((z % 15).toNat : ℕ) : ℤ) + t) % 15).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (15 : ℤ) ≠ 0))]
  rw [Int.add_emod z t, Int.add_emod (z % 15) t, Int.emod_emod]

private theorem entry_shift (p : Site) (dx dy : ℤ) :
    entry (shift p dx dy) =
      lookup (res ((res p.1).val + dx)) (res ((res p.2).val + dy)) := by
  unfold entry shift
  rw [res_add p.1 dx, res_add p.2 dy]

private def root (p : Site) : Site := shift p (entry p).rootX (entry p).rootY

private def offset (i : Fin 15) : ℤ := i.val - 7

private def localPair (x y i j : Fin 15) : Bool :=
  let a := lookup x y
  let dx := offset i
  let dy := offset j
  let b := lookup (res (x.val + dx)) (res (y.val + dy))
  let d := dx.natAbs + dy.natAbs
  let c := a.c.val + 1
  decide (d ≤ c → a.c = b.c → d ≠ c ∧ (d < c →
    a.rootX = dx + b.rootX ∧ a.rootY = dy + b.rootY))

private def localStep (x y : Fin 15) : Bool :=
  let a := lookup x y
  let b := lookup (res (x.val + a.stepX)) (res (y.val + a.stepY))
  decide (if a.rank = 0 then a.rootX = 0 ∧ a.rootY = 0 else
    a.stepX.natAbs + a.stepY.natAbs = 1 ∧ a.c = b.c ∧ b.rank < a.rank)

private def all15 (f : Fin 15 → Bool) : Bool :=
  (List.finRange 15).all f

private theorem all15_apply {f : Fin 15 → Bool} (h : all15 f = true) (i : Fin 15) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private theorem stepCertificate (x y : Fin 15) : localStep x y = true := by
  have h : all15 (fun y => all15 (fun x => localStep x y)) = true := by decide +kernel
  exact all15_apply (all15_apply h y) x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem pairCertificate (x y i j : Fin 15) : localPair x y i j = true := by
  suffices h : all15 (fun x => all15 (fun i => all15 (fun j => localPair x y i j))) = true
  · exact all15_apply (all15_apply (all15_apply h x) i) j
  fin_cases y <;> decide +kernel

private theorem shifted_dist (p : Site) (dx dy : ℤ) :
    gridDist p (shift p dx dy) = dx.natAbs + dy.natAbs := by
  unfold gridDist shift
  simp only
  rw [show p.1 - (p.1 + dx) = -dx by omega, show p.2 - (p.2 + dy) = -dy by omega]
  simp

private theorem represent (d : ℤ) (h : d.natAbs ≤ 7) : ∃ i : Fin 15, offset i = d := by
  refine ⟨⟨(d + 7).toNat, by omega⟩, ?_⟩
  unfold offset
  dsimp
  omega

set_option maxRecDepth 4000 in
private theorem pairFacts (p q : Site) (same : color p = color q)
    (bound : gridDist p q ≤ (color p).val + 1) :
    gridDist p q ≠ (color p).val + 1 ∧ root p = root q := by
  have wide : gridDist p q ≤ 7 := by have := (color p).isLt; omega
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  have eq : shift p dx dy = q := by
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    simp [shift, dx, dy]
  have metric : gridDist p q = dx.natAbs + dy.natAbs := by
    rw [← eq, shifted_dist]
  obtain ⟨i, hi⟩ := represent dx (by omega)
  obtain ⟨j, hj⟩ := represent dy (by omega)
  have cert := pairCertificate (res p.1) (res p.2) i j
  unfold localPair at cert
  have cert := of_decide_eq_true cert
  rw [hi, hj, ← entry_shift p dx dy, eq] at cert
  change (dx.natAbs + dy.natAbs ≤ (color p).val + 1 → color p = color q → _) at cert
  obtain ⟨hne, hroot⟩ := cert (by rw [← metric]; exact bound) same
  change dx.natAbs + dy.natAbs ≠ (color p).val + 1 at hne
  refine ⟨by simpa only [metric] using hne, ?_⟩
  change (dx.natAbs + dy.natAbs < (color p).val + 1 → _) at hroot
  obtain ⟨hx, hy⟩ := hroot (by rw [← metric]; omega)
  change (entry p).rootX = dx + (entry q).rootX at hx
  change (entry p).rootY = dy + (entry q).rootY at hy
  apply Prod.ext
  · change p.1 + (entry p).rootX = q.1 + (entry q).rootX
    dsimp [dx] at hx
    omega
  · change p.2 + (entry p).rootY = q.2 + (entry q).rootY
    dsimp [dy] at hy
    omega

private theorem islandSymm {p q : Site} (h : SameIsland color p q) :
    SameIsland color q p := by
  induction h with
  | refl => exact .refl
  | @tail u v _ edge ih =>
    have rev : gridDist v u = 1 := by
      rw [← edge.1]
      unfold gridDist
      have hx : (v.1 - u.1).natAbs = (u.1 - v.1).natAbs := by
        calc
          _ = (-(u.1 - v.1)).natAbs := by congr 1; omega
          _ = _ := Int.natAbs_neg _
      have hy : (v.2 - u.2).natAbs = (u.2 - v.2).natAbs := by
        calc
          _ = (-(u.2 - v.2)).natAbs := by congr 1; omega
          _ = _ := Int.natAbs_neg _
      rw [hx, hy]
    exact (Relation.ReflTransGen.single ⟨rev, edge.2.symm⟩).trans ih

set_option maxRecDepth 4000 in
private theorem pathRoot (p : Site) : SameIsland color p (root p) := by
  generalize hr : (entry p).rank = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have cert := stepCertificate (res p.1) (res p.2)
    unfold localStep at cert
    have facts := of_decide_eq_true cert
    change (if (entry p).rank = 0 then _ else _) at facts
    by_cases hz : (entry p).rank = 0
    · rw [if_pos hz] at facts
      obtain ⟨hx, hy⟩ := facts
      change (entry p).rootX = 0 at hx
      change (entry p).rootY = 0 at hy
      have eq : root p = p := by simp [root, shift, hx, hy]
      rw [eq]
      exact .refl
    · rw [if_neg hz] at facts
      let q := shift p (entry p).stepX (entry p).stepY
      have lookup_eq := entry_shift p (entry p).stepX (entry p).stepY
      change entry q = _ at lookup_eq
      obtain ⟨d, hc, less⟩ := facts
      change (entry p).c = (lookup (res ((res p.1).val + (entry p).stepX))
        (res ((res p.2).val + (entry p).stepY))).c at hc
      change (lookup (res ((res p.1).val + (entry p).stepX))
        (res ((res p.2).val + (entry p).stepY))).rank < (entry p).rank at less
      rw [← lookup_eq] at hc less
      change color p = color q at hc
      have hd : gridDist p q = 1 := (shifted_dist _ _ _).trans d
      have same := (pairFacts p q hc (by rw [hd]; omega)).2
      have sub := ih (entry q).rank (by omega) q rfl
      rw [← same] at sub
      exact (Relation.ReflTransGen.single ⟨hd, hc⟩).trans sub

private theorem triangle (p q r : Site) :
    gridDist p r ≤ gridDist p q + gridDist q r := by
  have hx := Int.natAbs_add_le (p.1 - q.1) (q.1 - r.1)
  have hy := Int.natAbs_add_le (p.2 - q.2) (q.2 - r.2)
  rw [show p.1 - q.1 + (q.1 - r.1) = p.1 - r.1 by omega] at hx
  rw [show p.2 - q.2 + (q.2 - r.2) = p.2 - r.2 by omega] at hy
  unfold gridDist
  omega

private theorem islandBound {p q : Site} (h : SameIsland color p q) :
    color p = color q ∧ gridDist p q < (color p).val + 1 := by
  induction h with
  | refl => simp [gridDist]
  | @tail u v _ edge ih =>
    obtain ⟨hc, close⟩ := ih
    have equal := hc.trans edge.2
    have tri := triangle p u v
    have bound : gridDist p v ≤ (color p).val + 1 := by omega
    exact ⟨equal, lt_of_le_of_ne bound (pairFacts p v equal bound).1⟩

theorem witness :
    ∃ color : Site → Fin 7,
      ∀ u v : Site, color u = color v →
        (SameIsland color u v ∧ gridDist u v < (color u).val + 1) ∨
        (¬ SameIsland color u v ∧ (color u).val + 1 < gridDist u v) := by
  refine ⟨color, ?_⟩
  intro u v same
  by_cases close : gridDist u v ≤ (color u).val + 1
  · obtain ⟨hne, eq⟩ := pairFacts u v same close
    have hv := pathRoot v
    rw [← eq] at hv
    exact Or.inl ⟨(pathRoot u).trans (islandSymm hv), lt_of_le_of_ne close hne⟩
  · exact Or.inr ⟨fun h => close (Nat.le_of_lt (islandBound h).2), by omega⟩

end Certificate
end OMA.S_mo_445687

theorem OMA.solution : type_of% @OMA.S_mo_445687.main :=
  OMA.S_mo_445687.Certificate.witness
