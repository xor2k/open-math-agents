import OMAStatements.S_mo_488172

open OMA.S_mo_488172
open CelticTransfer CelticColors Polynomial
open scoped BigOperators

namespace Mo488172Proof

lemma pairingsAux_count {α : Type*} [DecidableEq α] (k : ℕ) (l : List α)
    (hk : l.length < k) :
    (pairingsAux k l).length = matchingCount l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        rw [pairingsAux, List.length_flatMap]
        have hm :
            ((b :: ys).map fun x =>
              ((pairingsAux k ((b :: ys).erase x)).map ((a, x) :: ·)).length) =
              List.replicate (b :: ys).length (matchingCount ys.length) := by
          apply List.map_eq_replicate_iff.mpr
          intro x hx
          have hlen : ((b :: ys).erase x).length = ys.length := by
            rw [List.length_erase_of_mem hx]
            simp
          have hfuel : ((b :: ys).erase x).length < k := by
            rw [hlen]
            simp only [List.length_cons] at hk
            omega
          rw [List.length_map, ih _ hfuel, hlen]
        rw [hm, List.sum_replicate, Nat.nsmul_eq_mul] <;> rfl

lemma pairings_count {α : Type*} [DecidableEq α] (l : List α) :
    (pairings l).length = matchingCount l.length := by
  unfold pairings
  exact pairingsAux_count _ _ (by omega)

lemma configurations_count {α : Type*} [DecidableEq α] (ts : List (List α)) :
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [configurations, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate,
      Nat.nsmul_eq_mul, pairings_count, List.map_cons, List.prod_cons, ih]

lemma square_configurations_count (n : ℕ) :
    (configurations (CelticSquare.tiles n)).length = 3 ^ (n * n) := by
  have hlen : (CelticSquare.tiles n).length = n * n := by
    simp only [CelticSquare.tiles, List.length_flatten, List.map_ofFn,
      Function.comp_def, List.length_ofFn, List.ofFn_const,
      List.sum_replicate, Nat.nsmul_eq_mul]
  have hm :
      ((CelticSquare.tiles n).map fun t => matchingCount t.length) =
        List.replicate (CelticSquare.tiles n).length 3 := by
    apply List.map_eq_replicate_iff.mpr
    intro t ht
    unfold CelticSquare.tiles at ht
    obtain ⟨row, hrow, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  rw [configurations_count, hm, List.prod_replicate, hlen]

lemma sum_map_flatMap {A B R : Type*} [AddMonoid R]
    (l : List A) (f : A → List B) (g : B → R) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

lemma mul_sum_map {A R : Type*} [Semiring R] (q : R) (l : List A) (f : A → R) :
    q * (l.map f).sum = (l.map (fun a => q * f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]

lemma transfer_as_sum {α : Type*} [DecidableEq α] (b : Finset α)
    (γ w : α → α) (ts : List (List α)) :
    transfer b γ ts w =
      ((configurations ts).map (fun ps => (X : Polynomial ℕ) ^ score b γ w ps)).sum := by
  induction ts generalizing w with
  | nil => simp [transfer, configurations, score]
  | cons t ts ih =>
    simp only [transfer, configurations, sum_map_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [List.map_map, Function.comp_def, score]
    rw [ih, mul_sum_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ps _
    exact (pow_add _ _ _).symm

lemma power_sum_coeff {A : Type*} (l : List A) (d : A → ℕ) (g : ℕ) :
    ((l.map (fun a => (X : Polynomial ℕ) ^ d a)).sum).coeff g =
      (l.filter (fun a => d a = g)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : d a = g
    · simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, h, ih, Nat.add_comm]
    · simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, h, Ne.symm h, ih]

lemma transfer_coeff {α : Type*} [DecidableEq α] (b : Finset α)
    (γ w : α → α) (ts : List (List α)) (g : ℕ) :
    (transfer b γ ts w).coeff g =
      ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  rw [transfer_as_sum]
  exact power_sum_coeff _ _ _

lemma power_sum_eval {A : Type*} (l : List A) (d : A → ℕ) :
    ((l.map (fun a => (X : Polynomial ℕ) ^ d a)).sum).eval 1 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [Polynomial.eval_add, Polynomial.eval_pow, ih, Nat.add_comm]

lemma extension_card {B C Q : Type*} [Finite C] (f : B → C) (c : B → Q)
    [Decidable (agrees f c)] :
    Nat.card (Extension f c) =
      if agrees f c then (Nat.card Q) ^ Nat.card {z : C // z ∉ Set.range f} else 0 := by
  classical
  by_cases hc : agrees f c
  · rw [if_pos hc]
    let Outside := {z : C // z ∉ Set.range f}
    let fill (k : Outside → Q) (z : C) : Q :=
      if hz : z ∈ Set.range f then c (Classical.choose hz) else k ⟨z, hz⟩
    have hfill (k : Outside → Q) (b : B) : fill k (f b) = c b := by
      have hz : f b ∈ Set.range f := ⟨b, rfl⟩
      simp only [fill, dif_pos hz]
      exact hc (Classical.choose hz) b (Classical.choose_spec hz)
    let e : Extension f c ≃ (Outside → Q) :=
      { toFun := fun h z => h.val z.val
        invFun := fun k => ⟨fill k, hfill k⟩
        left_inv := by
          intro h
          apply Subtype.ext
          funext z
          change fill (fun x => h.val x.val) z = h.val z
          by_cases hz : z ∈ Set.range f
          · simp only [fill, dif_pos hz]
            exact (h.property (Classical.choose hz)).symm.trans
              (congrArg h.val (Classical.choose_spec hz))
          · simp only [fill, dif_neg hz]
        right_inv := by
          intro k
          funext z
          change fill k z.val = k z
          simp only [fill, dif_neg z.property] <;>
            exact congrArg k (Subtype.ext rfl) }
    exact (Nat.card_congr e).trans Nat.card_fun
  · rw [if_neg hc]
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun h => hc ?_⟩
    intro i j hij
    exact (h.property i).symm.trans ((congrArg h.val hij).trans (h.property j))

abbrev CompatibleColor {V E B Q : Type*} {P : V → Type*}
    (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P) :=
  {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)}

lemma color_respects_components {V E Q : Type*} {P : V → Type*}
    (edge : (v : V) → P v → E) (s : Routing P) (χ : E → Q)
    (h : ∀ v, localOK edge χ v (s v)) {a b : E}
    (hab : Relation.EqvGen (adjacent edge s) a b) : χ a = χ b := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, i, hx, hy⟩ := hxy
    exact (congrArg χ hx).symm.trans ((h v i).trans (congrArg χ hy))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma compatibleColor_card {V E B Q : Type*} {P : V → Type*}
    (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P) :
    Nat.card (CompatibleColor edge bd c s) =
      Nat.card (Extension (component edge s ∘ bd) c) := by
  have matched (v : V) (i : P v) :
      component edge s (edge v i) = component edge s (edge v ((s v).val i)) := by
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩
  let descend (χ : CompatibleColor edge bd c s) : Extension (component edge s ∘ bd) c :=
    ⟨Quotient.lift χ.val.val (fun a b hab =>
      color_respects_components edge s χ.val.val χ.property hab),
      by
        intro b
        exact χ.val.property b⟩
  let pull (h : Extension (component edge s ∘ bd) c) : CompatibleColor edge bd c s :=
    ⟨⟨fun a => h.val (component edge s a), h.property⟩,
      fun v i => congrArg h.val (matched v i)⟩
  let e : CompatibleColor edge bd c s ≃ Extension (component edge s ∘ bd) c :=
    { toFun := descend
      invFun := pull
      left_inv := by
        intro χ
        apply Subtype.ext
        apply Subtype.ext
        funext a
        rfl
      right_inv := by
        intro h
        apply Subtype.ext
        funext z
        refine Quotient.inductionOn z ?_
        intro a
        rfl }
  exact Nat.card_congr e

end Mo488172Proof

open Mo488172Proof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    rw [CelticSquare.distribution, transfer_coeff, square_configurations_count,
      Nat.cast_pow] <;> norm_num
  · intro n
    rw [CelticSquare.distribution, transfer_as_sum, power_sum_eval,
      square_configurations_count]
  · intro α inst b γ w ts g
    exact ⟨transfer_coeff b γ w ts g, configurations_count ts⟩
  · intro V E B Q P instV instP instE instQ edge bd c
    classical
    let regroup :
        (Σ χ : FixedColor bd c, (v : V) → LocalMatch edge χ.val v) ≃
          (Σ s : Routing P, CompatibleColor edge bd c s) :=
      { toFun := fun x => ⟨fun v => (x.2 v).val, ⟨x.1, fun v => (x.2 v).property⟩⟩
        invFun := fun y => ⟨y.2.val, fun v => ⟨y.1 v, y.2.property v⟩⟩
        left_inv := by
          rintro ⟨χ, m⟩
          rfl
        right_inv := by
          rintro ⟨s, χ, h⟩
          rfl }
    calc
      (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
          Nat.card (Σ χ : FixedColor bd c, (v : V) → LocalMatch edge χ.val v) := by
        rw [Nat.card_sigma]
        apply Finset.sum_congr rfl
        intro χ _
        symm
        exact Nat.card_pi
      _ = Nat.card (Σ s : Routing P, CompatibleColor edge bd c s) :=
        Nat.card_congr regroup
      _ = _ := by
        rw [Nat.card_sigma]
        apply Finset.sum_congr rfl
        intro s _
        rw [compatibleColor_card edge bd c s]
        exact extension_card (component edge s ∘ bd) c
