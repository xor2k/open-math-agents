import OMAStatements.S_oeis_a285766

namespace A285766

open OMA.S_oeis_a285766 Finset PowerSeries
open scoped Pointwise

private noncomputable def bend (n : ℕ) (x y : ℤ) : Finset Cell :=
  Icc 1 ((n : ℤ) - 1) ×ˢ {y} ∪ {x} ×ˢ Icc 1 ((n : ℤ) - 1)

private lemma mem_square {a b : ℤ} {p : Cell} :
    p ∈ square a b ↔ (a ≤ p.1 ∧ p.1 ≤ b) ∧ (a ≤ p.2 ∧ p.2 ≤ b) := by
  simp [square, mem_product]

private lemma mem_bend {n : ℕ} {x y : ℤ} {p : Cell} :
    p ∈ bend n x y ↔
      ((1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - 1) ∧ p.2 = y) ∨
      (p.1 = x ∧ (1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1)) := by
  simp only [bend, mem_union, mem_product, mem_Icc, mem_singleton]

private lemma mem_banks {n : ℕ} {W : Finset Cell} {p : Cell} :
    p ∈ banks n W ↔ (p ∈ board n ∧ p ∉ W) ∧ ∃ w ∈ W, Rook w p := by
  classical
  simp [banks]

private lemma banks_subset (n : ℕ) (W : Finset Cell) : banks n W ⊆ board n :=
  fun _ hp => (mem_banks.mp hp).1.1

private lemma card_board (n : ℕ) : (board n).card = (n + 1)^2 := by
  simp [square, card_product, Int.card_Icc, pow_two]

private lemma bend_of_oneBend {n : ℕ} {W : Finset Cell} (hW : OneBend n W) :
    ∃ x y : ℤ, (x = 1 ∨ x = (n : ℤ) - 1) ∧
      (y = 1 ∨ y = (n : ℤ) - 1) ∧ W = bend n x y := by
  obtain ⟨x,x',y,y',hx,hx',hy,hy',h⟩ := hW
  refine ⟨x,y,?_,?_,?_⟩
  · rcases le_total x x' with hle | hle
    · exact Or.inl (by simpa only [min_eq_left hle] using hx)
    · exact Or.inr (by simpa only [max_eq_left hle] using hx')
  · rcases le_total y y' with hle | hle
    · exact Or.inl (by simpa only [min_eq_left hle] using hy)
    · exact Or.inr (by simpa only [max_eq_left hle] using hy')
  · simpa only [hx,hx',hy,hy',bend] using h

private def reflect (n : ℕ) (a : ℤ) : ℤ ≃ ℤ where
  toFun t := if a = 1 then t else (n : ℤ) - t
  invFun t := if a = 1 then t else (n : ℤ) - t
  left_inv t := by by_cases ha : a = 1 <;> simp [ha]
  right_inv t := by by_cases ha : a = 1 <;> simp [ha]

private lemma reflect_zero_Icc (n : ℕ) (a t : ℤ) :
    (0 ≤ reflect n a t ∧ reflect n a t ≤ (n : ℤ)) ↔ (0 ≤ t ∧ t ≤ (n : ℤ)) := by
  change (0 ≤ (if a = 1 then t else (n : ℤ) - t) ∧
    (if a = 1 then t else (n : ℤ) - t) ≤ (n : ℤ)) ↔ _
  split_ifs <;> omega

private lemma reflect_one_Icc (n : ℕ) (a t : ℤ) :
    (1 ≤ reflect n a t ∧ reflect n a t ≤ (n : ℤ) - 1) ↔
      (1 ≤ t ∧ t ≤ (n : ℤ) - 1) := by
  change (1 ≤ (if a = 1 then t else (n : ℤ) - t) ∧
    (if a = 1 then t else (n : ℤ) - t) ≤ (n : ℤ) - 1) ↔ _
  split_ifs <;> omega

private lemma reflect_one (n : ℕ) {a : ℤ} (ha : a = 1 ∨ a = (n : ℤ) - 1) :
    reflect n a 1 = a := by
  change (if a = 1 then 1 else (n : ℤ) - 1) = a
  split_ifs <;> omega

private lemma reflect_adj (n : ℕ) (a s t : ℤ) :
    (reflect n a s + 1 = reflect n a t ∨ reflect n a t + 1 = reflect n a s) ↔
      (s + 1 = t ∨ t + 1 = s) := by
  change ((if a = 1 then s else (n : ℤ) - s) + 1 = (if a = 1 then t else (n : ℤ) - t) ∨
    (if a = 1 then t else (n : ℤ) - t) + 1 = (if a = 1 then s else (n : ℤ) - s)) ↔ _
  split_ifs <;> omega

private lemma card_banks_bend (n : ℕ) {x y : ℤ}
    (hx : x = 1 ∨ x = (n : ℤ) - 1) (hy : y = 1 ∨ y = (n : ℤ) - 1) :
    (banks n (bend n x y)).card = (banks n (bend n 1 1)).card := by
  let e : Cell ≃ Cell := (reflect n x).prodCongr (reflect n y)
  have efst (p : Cell) : (e p).1 = reflect n x p.1 := rfl
  have esnd (p : Cell) : (e p).2 = reflect n y p.2 := rfl
  have hboard (p : Cell) : e p ∈ board n ↔ p ∈ board n := by
    simp only [mem_square, efst, esnd, reflect_zero_Icc]
  have hbend (p : Cell) : e p ∈ bend n x y ↔ p ∈ bend n 1 1 := by
    have hx' (t : ℤ) : reflect n x t = x ↔ t = 1 := by
      simpa only [reflect_one n hx] using
        (show reflect n x t = reflect n x 1 ↔ t = 1 by simp)
    have hy' (t : ℤ) : reflect n y t = y ↔ t = 1 := by
      simpa only [reflect_one n hy] using
        (show reflect n y t = reflect n y 1 ↔ t = 1 by simp)
    simp only [mem_bend, efst, esnd,
      reflect_one_Icc, hx', hy']
  have hrook (p q : Cell) : Rook (e p) (e q) ↔ Rook p q := by
    simp only [Rook, efst, esnd, Equiv.apply_eq_iff_eq, reflect_adj]
  have hb (p : Cell) : e p ∈ banks n (bend n x y) ↔ p ∈ banks n (bend n 1 1) := by
    simp only [mem_banks, hboard, hbend]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨w, hw, hr⟩
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ⟨v, (hbend v).mp hw, (hrook v p).mp hr⟩
    · rintro ⟨w, hw, hr⟩
      exact ⟨e w, (hbend w).mpr hw, (hrook w p).mpr hr⟩
  have he : (banks n (bend n 1 1)).map e.toEmbedding = banks n (bend n x y) := by
    ext p
    obtain ⟨q, rfl⟩ := e.surjective p
    simpa only [mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, exists_eq_right] using
      (hb q).symm
  rw [← he, card_map]

/-- The outer banks consist of two strips and two end cells, and the inner
banks consist of two strips meeting at one cell when both are present. -/
private lemma card_banks_standard {n : ℕ} (hn : 2 ≤ n) :
    (banks n (bend n 1 1)).card = 2 * (n - 1) + 2 + (n - 2) + (n - 3) := by
  let A : Finset Cell := Icc 1 ((n : ℤ) - 1) ×ˢ {0}
  let B : Finset Cell := {0} ×ˢ Icc 1 ((n : ℤ) - 1)
  let C : Finset Cell := {((n : ℤ), 1)}
  let D : Finset Cell := {(1, (n : ℤ))}
  let E : Finset Cell := Icc 2 ((n : ℤ) - 1) ×ˢ {2}
  let F : Finset Cell := {2} ×ˢ Icc 3 ((n : ℤ) - 1)
  have hb : banks n (bend n 1 1) = A ∪ B ∪ C ∪ D ∪ E ∪ F := by
    ext ⟨a,b⟩
    simp only [A, B, C, D, E, F, mem_banks, mem_square, mem_bend, mem_union, mem_product,
      mem_Icc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, hw⟩, ⟨⟨i,j⟩, hi, hr⟩⟩
      simp only [Rook] at hr
      omega
    · intro hp
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hp with (((((ha | hb) | hc) | hd) | he) | hf)
      · exact ⟨(a,1), Or.inl ⟨ha.1,rfl⟩, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      · exact ⟨(1,b), Or.inr ⟨rfl,hb.2⟩, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩
      · exact ⟨((n : ℤ)-1,1), Or.inl ⟨⟨by omega,le_rfl⟩,rfl⟩,
          Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
      · exact ⟨(1,(n : ℤ)-1), Or.inr ⟨rfl,⟨by omega,le_rfl⟩⟩,
          Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
      · exact ⟨(a,1), Or.inl ⟨⟨by omega,he.1.2⟩,rfl⟩, Or.inl ⟨rfl, Or.inl (by omega)⟩⟩
      · exact ⟨(1,b), Or.inr ⟨rfl,⟨by omega,hf.2.2⟩⟩, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩
  rw [hb]
  repeat rw [card_union_of_disjoint]
  all_goals try
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb'
    simp only [A, B, C, D, E, F, mem_union, mem_product, mem_Icc, mem_singleton,
      Prod.mk.injEq] at ha hb'
    omega
  simp only [A, B, C, D, E, F, card_product, card_singleton, mul_one, one_mul, Int.card_Icc]
  omega

private lemma interval_constant {g : ℤ → Bool} {m : ℤ}
    (h : ∀ i, 1 ≤ i → i < m → g i = g (i + 1)) :
    ∀ i, 1 ≤ i → i ≤ m → g i = g 1 := by
  intro i hi
  refine Int.leInduction (m := 1)
    (motive := fun j _ => j ≤ m → g j = g 1) (fun _ => rfl) ?_ i hi
  intro j hj ih hj'
  exact (h j hj (by omega)).symm.trans (ih (by omega))

private lemma linked_bend (n : ℕ) : Linked Rook (bend n 1 1) := by
  intro f hf p hp q hq
  have hor : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 1 → f (i,1) = f (1,1) := by
    apply interval_constant
    intro i hi hi'
    exact hf (i,1) (mem_bend.mpr (Or.inl ⟨⟨hi,by omega⟩,rfl⟩))
      (i+1,1) (mem_bend.mpr (Or.inl ⟨⟨by omega,by omega⟩,rfl⟩))
      (Or.inr ⟨rfl,Or.inl rfl⟩)
  have ver : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 1 → f (1,i) = f (1,1) := by
    apply interval_constant
    intro i hi hi'
    exact hf (1,i) (mem_bend.mpr (Or.inr ⟨rfl,⟨hi,by omega⟩⟩))
      (1,i+1) (mem_bend.mpr (Or.inr ⟨rfl,⟨by omega,by omega⟩⟩))
      (Or.inl ⟨rfl,Or.inl rfl⟩)
  have hcorner : ∀ v ∈ bend n 1 1, f v = f (1,1) := by
    rintro ⟨a,b⟩ hv
    rcases mem_bend.mp hv with ⟨⟨ha,ha'⟩,hb⟩ | ⟨ha,⟨hb,hb'⟩⟩
    · change b = 1 at hb
      subst b
      exact hor a ha ha'
    · change a = 1 at ha
      subst a
      exact ver b hb hb'
  exact (hcorner p hp).trans (hcorner q hq).symm

private noncomputable def rank (S : Finset Cell) : {p // p ∈ S} ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (by simp)

private lemma terrain_with_spill (n : ℕ) {W : Finset Cell} {s : Cell}
    (hs : s ∈ banks n W) :
    ∃ h, Terrain n h ∧
      (∀ p ∈ board n \ banks n W, h p < (board n \ banks n W).card + 1) ∧
      (∀ p ∈ banks n W, (board n \ banks n W).card + 1 ≤ h p) ∧
      h s = (board n \ banks n W).card + 1 := by
  classical
  let A := board n \ banks n W
  let B := (banks n W).erase s
  let H := A.card + 1
  let h (p : Cell) : ℕ :=
    if hp : p ∈ A then (rank A ⟨p,hp⟩).val + 1
    else if hp : p ∈ B then H + (rank B ⟨p,hp⟩).val + 1
    else H
  have hA (p : Cell) (hp : p ∈ A) : h p = (rank A ⟨p,hp⟩).val + 1 := by
    simp [h, hp]
  have hAnot {p : Cell} (hp : p ∈ banks n W) : p ∉ A :=
    fun hpa => (mem_sdiff.mp hpa).2 hp
  have hB (p : Cell) (hp : p ∈ B) : h p = H + (rank B ⟨p,hp⟩).val + 1 := by
    simp [h, hp, hAnot (mem_erase.mp hp).2]
  have hS : h s = H := by simp [h, hAnot hs, B]
  have hA_lt (p : Cell) (hp : p ∈ A) : h p < H := by
    rw [hA p hp]
    exact Nat.succ_lt_succ (rank A ⟨p,hp⟩).isLt
  have hB_gt (p : Cell) (hp : p ∈ B) : H < h p := by
    rw [hB p hp]
    omega
  have htotal : H + B.card = (n + 1)^2 := by
    have hb := card_sdiff_add_card_eq_card (banks_subset n W)
    have he := card_erase_of_mem hs
    have hpos := card_pos.mpr ⟨s,hs⟩
    rw [card_board] at hb
    dsimp [H, A, B]
    omega
  have partition (p : Cell) (hp : p ∈ board n) : p ∈ A ∨ p = s ∨ p ∈ B := by
    by_cases hbank : p ∈ banks n W
    · by_cases heq : p = s
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (mem_erase.mpr ⟨heq,hbank⟩))
    · exact Or.inl (mem_sdiff.mpr ⟨hp,hbank⟩)
  refine ⟨h, ⟨?_, ?_⟩, hA_lt, ?_, hS⟩
  · intro p hp
    rcases partition p hp with ha | rfl | hb
    · rw [hA p ha]
      have := (rank A ⟨p,ha⟩).isLt
      dsimp [H] at htotal
      omega
    · rw [hS]
      dsimp [H] at *
      omega
    · rw [hB p hb]
      have := (rank B ⟨p,hb⟩).isLt
      omega
  · intro p hp q hq heq
    rcases partition p hp with ha | rfl | hb <;>
      rcases partition q hq with ha' | rfl | hb'
    · rw [hA p ha, hA q ha'] at heq
      have he : (rank A ⟨p,ha⟩).val = (rank A ⟨q,ha'⟩).val := by omega
      exact congrArg Subtype.val ((rank A).injective (Fin.ext he))
    · exact (ne_of_lt (hA_lt p ha)) (heq.trans hS) |>.elim
    · have := hA_lt p ha
      have := hB_gt q hb'
      omega
    · exact (ne_of_lt (hA_lt q ha')) (heq.symm.trans hS) |>.elim
    · rfl
    · have := hB_gt q hb'
      omega
    · have := hB_gt p hb
      have := hA_lt q ha'
      omega
    · have := hB_gt p hb
      omega
    · rw [hB p hb, hB q hb'] at heq
      have he : (rank B ⟨p,hb⟩).val = (rank B ⟨q,hb'⟩).val := by omega
      exact congrArg Subtype.val ((rank B).injective (Fin.ext he))
  · intro p hp
    by_cases he : p = s
    · subst p
      exact hS.ge
    · exact (hB_gt p (mem_erase.mpr ⟨he,hp⟩)).le

private lemma attain_standard {n : ℕ} (hn : 2 ≤ n) :
    (board n \ banks n (bend n 1 1)).card + 1 ∈ spillLevels n := by
  let W := bend n 1 1
  let s : Cell := (1,0)
  have hcorner : (1,1) ∈ W := mem_bend.mpr (Or.inl ⟨⟨le_rfl,by omega⟩,rfl⟩)
  have hs : s ∈ banks n W := by
    apply mem_banks.mpr
    refine ⟨⟨mem_square.mpr ?_, ?_⟩, (1,1), hcorner, ?_⟩
    · dsimp [s]
      omega
    · intro hm
      have := mem_bend.mp hm
      dsimp [s] at this
      omega
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
  obtain ⟨h, ht, hlo, hhi, hh⟩ := terrain_with_spill n hs
  right
  refine ⟨h, W, ht, ?_, ⟨⟨(1,1),hcorner⟩, ?_, linked_bend n, ?_, hhi, ?_⟩⟩
  · refine ⟨1,(n : ℤ)-1,1,(n : ℤ)-1,?_,?_,?_,?_,?_⟩
    all_goals simp [W, bend, min_eq_left (show (1 : ℤ) ≤ (n : ℤ) - 1 by omega),
      max_eq_right (show (1 : ℤ) ≤ (n : ℤ) - 1 by omega)]
  · intro p hp
    have := mem_bend.mp hp
    exact mem_square.mpr (by omega)
  · intro p hp
    apply hlo p
    have := mem_bend.mp hp
    exact mem_sdiff.mpr ⟨mem_square.mpr (by omega), fun hp' => (mem_banks.mp hp').1.2 hp⟩
  · refine ⟨s, hs, hh, s, mem_sdiff.mpr ⟨banks_subset n W hs, ?_⟩, Relation.ReflTransGen.refl⟩
    intro hsi
    have := mem_square.mp hsi
    dsimp [s] at this
    omega

private lemma zero_mem (n : ℕ) : 0 ∈ spillLevels n := Or.inl rfl

/-- The distinct bank elevations all lie in the interval from the spill
elevation to the maximum terrain elevation. -/
private lemma spill_upper {n v : ℕ} {W : Finset Cell} {h : Cell → ℕ}
    (ht : Terrain n h) (hl : LakeAt n v h W) :
    v ≤ (board n \ banks n W).card + 1 := by
  classical
  obtain ⟨_, _, _, _, hhi, s, hs, hspill, _⟩ := hl
  have hv : v ≤ (n+1)^2 := hspill ▸ (ht.range s (banks_subset n W hs)).2
  have hsub : (banks n W).image h ⊆ Icc v ((n+1)^2) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hhi p hp,(ht.range p (banks_subset n W hp)).2⟩
  have hinj : Set.InjOn h (banks n W : Set Cell) :=
    fun _ hp _ hq he => ht.inj (banks_subset n W hp) (banks_subset n W hq) he
  have hc := card_mono hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hc
  have hd := card_sdiff_add_card_eq_card (banks_subset n W)
  rw [card_board] at hd
  omega

private lemma highest_standard {n : ℕ} (hn : 2 ≤ n) :
    highestSpill n = (board n \ banks n (bend n 1 1)).card + 1 := by
  have hupper (v : ℕ) (hv : v ∈ spillLevels n) :
      v ≤ (board n \ banks n (bend n 1 1)).card + 1 := by
    rcases hv with rfl | ⟨h,W,ht,hw,hl⟩
    · exact Nat.zero_le _
    · obtain ⟨x,y,hx,hy,rfl⟩ := bend_of_oneBend hw
      have hc := spill_upper ht hl
      rw [card_sdiff_of_subset (banks_subset n _), card_banks_bend n hx hy,
        ← card_sdiff_of_subset (banks_subset n _)] at hc
      exact hc
  exact le_antisymm (csSup_le ⟨0,zero_mem n⟩ hupper)
    (le_csSup ⟨_,hupper⟩ (attain_standard hn))

private lemma highest_small {n : ℕ} (hn : n < 2) : highestSpill n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le ⟨0,zero_mem n⟩
  rintro v (rfl | ⟨h,W,ht,hw,hl⟩)
  · exact le_rfl
  · obtain ⟨p,hp⟩ := hl.1
    have := mem_square.mp (hl.2.1 hp)
    omega

private lemma highest_two : highestSpill 2 = 6 := by
  rw [highest_standard (by decide), card_sdiff_of_subset (banks_subset _ _),
    card_board, card_banks_standard (by decide)]
  decide

private lemma highest_formula (n : ℕ) (hn : 2 < n) :
    (highestSpill n : ℤ) = (n : ℤ)^2 - 2*n + 7 := by
  have hd := card_sdiff_add_card_eq_card (banks_subset n (bend n 1 1))
  rw [card_board, card_banks_standard (by omega)] at hd
  have hd' := congrArg (fun k : ℕ => (k : ℤ)) hd
  rw [highest_standard (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)] at hd' ⊢
  linear_combination hd'

private lemma highest_recurrence (n : ℕ) (hn : 5 < n) :
    (highestSpill n : ℤ) = 3*(highestSpill (n-1):ℤ) -
      3*(highestSpill (n-2):ℤ) + highestSpill (n-3) := by
  rw [highest_formula n (by omega), highest_formula (n-1) (by omega),
    highest_formula (n-2) (by omega), highest_formula (n-3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

-- adapted from `Rule526.solve` in proofs/oeis-a282912.lean
private lemma highest_series :
    series highestSpill * (1-X)^3 = X^2 * (6 - 8*X + 3*X^2 + X^3) := by
  let S := series highestSpill
  change S * (1-X)^3 = _
  have hden : S * (1-X)^3 = S - C 3 * (S * X^1) + C 3 * (S * X^2) - S * X^3 := by
    simp only [map_ofNat]
    ring
  have hnum : X^2 * (6 - 8*X + 3*X^2 + X^3 : Series) =
      C 6 * X^2 - C 8 * X^3 + C 3 * X^4 + X^5 := by
    simp only [map_ofNat]
    ring
  rw [hden, hnum]
  ext i
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', S, series, coeff_mk]
  by_cases hi : i < 6
  · have h0 := highest_small (n := 0) (by decide)
    have h1 := highest_small (n := 1) (by decide)
    have h3 := highest_formula 3 (by decide)
    have h4 := highest_formula 4 (by decide)
    have h5 := highest_formula 5 (by decide)
    interval_cases i <;> norm_num [h0, h1, highest_two, h3, h4, h5]
  · simp (disch := omega) only [if_pos, if_neg, add_zero, sub_zero]
    linarith only [highest_recurrence i (by omega)]

end A285766

open A285766 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main :=
  ⟨highest_formula, highest_recurrence, highest_series⟩
