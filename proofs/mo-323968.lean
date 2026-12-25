import OMAStatements.S_mo_323968

/-!
Source: https://mathoverflow.net/questions/323968
Credit: @Kay0k1

The joint embedding puts the critical points of X below those of Y.
-/

namespace OMA.S_mo_323968

/-- left products along a sequence -/
def P {X : Type} (op : X → X → X) (x : X) (y : ℕ → X) : ℕ → X
  | 0 => x
  | k + 1 => op (P op x y k) (y k)

lemma P_eq {X : Type} (op : X → X → X) (x : X) (y : ℕ → X) (n : ℕ) :
    ((List.range n).map y).foldl op x = P op x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, ih]; rfl

lemma P_add {X : Type} (op : X → X → X) (x : X) (y : ℕ → X) (a b : ℕ) :
    P op x y (a + b) = P op (P op x y a) (fun i => y (a + i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [P]; rw [ih]

lemma P_shift {X : Type} (op : X → X → X) (x : X) (y : ℕ → X) (b : ℕ) :
    P op x y (b + 1) = P op (op x (y 0)) (fun i => y (i + 1)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [P, ih]; rfl

lemma P_map {X Y : Type} {op : X → X → X} {op' : Y → Y → Y} {f : X → Y}
    (h : ∀ x y, f (op x y) = op' (f x) (f y)) (x : X) (y : ℕ → X) (n : ℕ) :
    f (P op x y n) = P op' (f x) (fun i => f (y i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P]; rw [h, ih]

lemma iter_map {X Y : Type} {op : X → X → X} {op' : Y → Y → Y} {f : X → Y}
    (h : ∀ x y, f (op x y) = op' (f x) (f y)) (x y : X) (n : ℕ) :
    f ((op x)^[n] y) = (op' (f x))^[n] (f y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

lemma crit_map {X Y : Type} {op : X → X → X} {op' : Y → Y → Y} {f : X → Y} {e : X} {e' : Y}
    (h : IsEmb op e op' e' f) (x y : X) : CritLE op' e' (f x) (f y) ↔ CritLE op e x y := by
  unfold CritLE
  refine exists_congr fun n => ?_
  rw [← iter_map h.2.2, ← h.2.1]
  exact h.1.eq_iff

lemma pull {X Y : Type} {op : X → X → X} {e : X} {op' : Y → Y → Y} {e' : Y} {f : X → Y}
    (h : IsEmb op e op' e' f) (hY : Laver op' e') : Laver op e where
  ld x y z := h.1 (by simp only [h.2.2]; exact hY.ld _ _ _)
  one_op x := h.1 (by rw [h.2.2, h.2.1]; exact hY.one_op _)
  op_one x := h.1 (by rw [h.2.2, h.2.1]; exact hY.op_one _)
  nilp x y := by
    obtain ⟨n, hn⟩ := hY.nilp (f x) (fun i => f (y i))
    refine ⟨n, h.1 ?_⟩
    rw [P_eq] at hn ⊢
    rw [P_map h.2.2, hn, h.2.1]
  crit_total x y := by
    rw [← crit_map h, ← crit_map h]; exact hY.crit_total _ _
  crit_trans x y z := by
    rw [← crit_map h, ← crit_map h, ← crit_map h]; exact hY.crit_trans _ _ _
  crit_left z x y := by
    rw [← crit_map h, ← crit_map h, h.2.2, h.2.2]; exact hY.crit_left _ _ _

lemma iter_fix {X : Type} {g : X → X} {y : X} (h : g y = y) (n : ℕ) : g^[n] y = y :=
  Function.iterate_fixed h n

section glue
open Classical
variable {X Y : Type} (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y)

abbrev Zt (X Y : Type) (e : X) : Type := {x : X // x ≠ e} ⊕ Y

noncomputable def em (x : X) : Zt X Y e := if h : x = e then Sum.inr e' else Sum.inl ⟨x, h⟩

noncomputable def opZ : Zt X Y e → Zt X Y e → Zt X Y e
  | .inl x, .inl y => em e e' (op x.1 y.1)
  | .inl _, .inr _ => .inr e'
  | .inr _, .inl x => .inl x
  | .inr y, .inr z => .inr (op' y z)

variable {op e op' e'}

lemma em_e : em (Y := Y) e e' e = Sum.inr e' := by simp [em]

lemma em_ne {x : X} (h : x ≠ e) : em (Y := Y) e e' x = Sum.inl ⟨x, h⟩ := by simp [em, h]

lemma em_eq_u {x : X} : em (Y := Y) e e' x = Sum.inr e' ↔ x = e := by
  by_cases h : x = e
  · simp [h, em_e]
  · simp [em_ne h, h]

lemma cases_Z (z : Zt X Y e) : (∃ x, x ≠ e ∧ z = em e e' x) ∨ ∃ y, z = Sum.inr y := by
  rcases z with ⟨x, hx⟩ | y
  · exact Or.inl ⟨x, hx, (em_ne hx).symm⟩
  · exact Or.inr ⟨y, rfl⟩

lemma o_er {x : X} (hx : x ≠ e) (y : Y) : opZ op e op' e' (em e e' x) (.inr y) = .inr e' := by
  rw [em_ne hx]; rfl

lemma o_rr (y z : Y) : opZ op e op' e' (.inr y) (.inr z) = .inr (op' y z) := rfl

variable (hX : Laver op e) (hY : Laver op' e')
include hX hY

omit hX in
lemma o_re (y : Y) (x : X) : opZ op e op' e' (.inr y) (em e e' x) = em e e' x := by
  by_cases h : x = e
  · rw [h, em_e, o_rr, hY.op_one]
  · rw [em_ne h]; rfl

lemma o_ee (x y : X) : opZ op e op' e' (em e e' x) (em e e' y) = em e e' (op x y) := by
  by_cases hx : x = e
  · rw [hx, em_e, o_re hY, hX.one_op]
  by_cases hy : y = e
  · rw [hy, em_e, o_er hx, hX.op_one, em_e]
  rw [em_ne hx, em_ne hy]; rfl

lemma emb_X : IsEmb op e (opZ op e op' e') (.inr e') (em (Y := Y) e e') := by
  refine ⟨?_, em_e, fun x y => (o_ee hX hY x y).symm⟩
  intro x y hxy
  by_cases hx : x = e
  · rw [hx, em_e] at hxy
    rw [hx, em_eq_u.1 hxy.symm]
  · by_cases hy : y = e
    · rw [hy, em_e] at hxy
      rw [hy, em_eq_u.1 hxy]
    · rw [em_ne hx, em_ne hy] at hxy
      simpa using hxy

omit hX hY in
lemma emb_Y : IsEmb op' e' (opZ op e op' e') (.inr e') (Sum.inr : Y → Zt X Y e) :=
  ⟨Sum.inr_injective, rfl, fun _ _ => rfl⟩

omit hX in
lemma o_u (z : Zt X Y e) : opZ op e op' e' z (.inr e') = .inr e' := by
  rcases cases_Z (e' := e') z with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact o_er hx _
  · rw [o_rr, hY.op_one]

omit hX in
lemma u_o (z : Zt X Y e) : opZ op e op' e' (.inr e') z = z := by
  rcases cases_Z (e' := e') z with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact o_re hY _ _
  · rw [o_rr, hY.one_op]

lemma nilA (x : X) (y : ℕ → Zt X Y e) : ∃ n, P (opZ op e op' e') (em e e' x) y n = .inr e' := by
  by_cases h : ∀ i, ∃ x', y i = em e e' x'
  · choose y' hy' using h
    obtain ⟨n, hn⟩ := hX.nilp x y'
    refine ⟨n, ?_⟩
    rw [P_eq] at hn
    have : y = fun i => em e e' (y' i) := funext hy'
    rw [this, ← P_map (fun a b => (o_ee hX hY a b).symm), hn, em_e]
  · push Not at h
    have hs := Nat.find_spec h
    have hm : ∀ i < Nat.find h, ∃ x', y i = em e e' x' := by
      intro i hi
      have := Nat.find_min h hi
      push Not at this
      exact this
    have hst : ∀ i ≤ Nat.find h, ∃ w, P (opZ op e op' e') (em e e' x) y i = em e e' w := by
      intro i
      induction i with
      | zero => intro _; exact ⟨x, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨w, hw⟩ := ih (by omega)
        obtain ⟨x', hx'⟩ := hm i (by omega)
        exact ⟨op w x', by simp only [P]; rw [hw, hx', o_ee hX hY]⟩
    obtain ⟨w, hw⟩ := hst _ le_rfl
    by_cases hwe : w = e
    · exact ⟨_, by rw [hw, hwe, em_e]⟩
    · refine ⟨Nat.find h + 1, ?_⟩
      simp only [P]
      rw [hw]
      rcases cases_Z (e' := e') (y (Nat.find h)) with ⟨x', _, h'⟩ | ⟨v, h'⟩
      · exact (hs x' h').elim
      · rw [h', o_er hwe]

lemma nilZ (z : Zt X Y e) (y : ℕ → Zt X Y e) : ∃ n, P (opZ op e op' e') z y n = .inr e' := by
  rcases cases_Z (e' := e') z with ⟨x, _, rfl⟩ | ⟨v, rfl⟩
  · exact nilA hX hY x y
  by_cases h : ∀ i, ∃ w, y i = .inr w
  · choose y' hy' using h
    obtain ⟨n, hn⟩ := hY.nilp v y'
    refine ⟨n, ?_⟩
    rw [P_eq] at hn
    have : y = fun i => .inr (y' i) := funext hy'
    rw [this, ← P_map (f := (Sum.inr : Y → Zt X Y e)) (op := op') (fun a b => rfl), hn]
  · push Not at h
    have hs := Nat.find_spec h
    have hm : ∀ i < Nat.find h, ∃ w, y i = .inr w := by
      intro i hi
      have := Nat.find_min h hi
      push Not at this
      exact this
    have hst : ∀ i ≤ Nat.find h, ∃ w, P (opZ op e op' e') (.inr v) y i = .inr w := by
      intro i
      induction i with
      | zero => intro _; exact ⟨v, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨w, hw⟩ := ih (by omega)
        obtain ⟨x', hx'⟩ := hm i (by omega)
        exact ⟨op' w x', by simp only [P]; rw [hw, hx', o_rr]⟩
    obtain ⟨w, hw⟩ := hst _ le_rfl
    rcases cases_Z (e' := e') (y (Nat.find h)) with ⟨x', _, h'⟩ | ⟨v', h'⟩
    · obtain ⟨n, hn⟩ := nilA hX hY x' (fun i => y (Nat.find h + 1 + i))
      refine ⟨Nat.find h + 1 + n, ?_⟩
      rw [P_add]
      have : P (opZ op e op' e') (.inr v) y (Nat.find h + 1) = em e e' x' := by
        simp only [P]; rw [hw, h', o_re hY]
      rw [this, hn]
    · exact (hs v' h').elim

lemma le_u (z : Zt X Y e) : CritLE (opZ op e op' e') (.inr e') z (.inr e') := ⟨0, rfl⟩

lemma le_er {x : X} (hx : x ≠ e) (y : Y) :
    CritLE (opZ op e op' e') (.inr e') (em e e' x) (.inr y) := ⟨1, o_er hx y⟩

lemma not_re {x : X} (hx : x ≠ e) (y : Y) :
    ¬ CritLE (opZ op e op' e') (.inr e') (.inr y) (em e e' x) := by
  rintro ⟨n, hn⟩
  rw [iter_fix (o_re hY y x)] at hn
  exact hx (em_eq_u.1 hn)

lemma laverZ : Laver (opZ op e op' e') (.inr e' : Zt X Y e) where
  ld a b c := by
    rcases cases_Z (e' := e') a with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cases_Z (e' := e') b with ⟨y, hy, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases cases_Z (e' := e') c with ⟨z, hz, rfl⟩ | ⟨z, rfl⟩
    · simp only [o_ee hX hY]; rw [hX.ld]
    · rw [o_er hy, o_er hx, o_er hx, o_u hY]
    · rw [o_re hY, o_er hx, u_o hY]
    · rw [o_rr, o_er hx, o_er hx, o_er hx, o_u hY]
    · rw [o_ee hX hY, o_re hY, o_re hY, o_re hY, o_ee hX hY]
    · rw [o_er hy, o_u hY, o_re hY, o_rr, o_er hy]
    · rw [o_re hY, o_re hY, o_rr, o_re hY]
    · simp only [o_rr]; rw [hY.ld]
  one_op := u_o hY
  op_one := o_u hY
  nilp z y := by
    obtain ⟨n, hn⟩ := nilZ hX hY z y
    exact ⟨n, by rw [P_eq, hn]⟩
  crit_total a b := by
    rcases cases_Z (e' := e') a with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cases_Z (e' := e') b with ⟨y, hy, rfl⟩ | ⟨y, rfl⟩
    · rw [crit_map (emb_X hX hY), crit_map (emb_X hX hY)]; exact hX.crit_total _ _
    · exact Or.inl (le_er hX hY hx y)
    · exact Or.inr (le_er hX hY hy x)
    · rw [crit_map emb_Y, crit_map emb_Y]; exact hY.crit_total _ _
  crit_trans a b c := by
    rcases cases_Z (e' := e') a with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cases_Z (e' := e') b with ⟨y, hy, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases cases_Z (e' := e') c with ⟨z, hz, rfl⟩ | ⟨z, rfl⟩
    · rw [crit_map (emb_X hX hY), crit_map (emb_X hX hY), crit_map (emb_X hX hY)]
      exact hX.crit_trans _ _ _
    · exact fun _ _ => le_er hX hY hx z
    · exact fun _ h => (not_re hX hY hz y h).elim
    · exact fun _ _ => le_er hX hY hx z
    · exact fun h _ => (not_re hX hY hy x h).elim
    · exact fun h _ => (not_re hX hY hy x h).elim
    · exact fun _ h => (not_re hX hY hz y h).elim
    · rw [crit_map emb_Y, crit_map emb_Y, crit_map emb_Y]
      exact hY.crit_trans _ _ _
  crit_left c a b := by
    rcases cases_Z (e' := e') a with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cases_Z (e' := e') b with ⟨y, hy, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases cases_Z (e' := e') c with ⟨z, hz, rfl⟩ | ⟨z, rfl⟩
    · rw [o_ee hX hY, o_ee hX hY, crit_map (emb_X hX hY), crit_map (emb_X hX hY)]
      exact hX.crit_left _ _ _
    · rw [o_re hY, o_re hY]; exact id
    · intro _; rw [o_er hz]; exact le_u hX hY _
    · intro _; rw [o_re hY, o_rr]; exact le_er hX hY hx _
    · exact fun h => (not_re hX hY hy x h).elim
    · exact fun h => (not_re hX hY hy x h).elim
    · intro _; rw [o_er hz, o_er hz]; exact le_u hX hY _
    · rw [o_rr, o_rr, crit_map emb_Y, crit_map emb_Y]
      exact hY.crit_left _ _ _

end glue

lemma nil_measure {X : Type} {op : X → X → X} {e : X} (μ : X → ℕ)
    (h : ∀ x y, x ≠ e → op x y = e ∨ μ (op x y) < μ x) (n : ℕ) :
    ∀ (x : X) (y : ℕ → X), μ x ≤ n → ∃ k, P op x y k = e := by
  induction n with
  | zero =>
    intro x y hx
    by_cases hxe : x = e
    · exact ⟨0, hxe⟩
    · rcases h x (y 0) hxe with h | h
      · exact ⟨1, h⟩
      · omega
  | succ n ih =>
    intro x y hx
    by_cases hxe : x = e
    · exact ⟨0, hxe⟩
    · rcases h x (y 0) hxe with h | h
      · exact ⟨1, h⟩
      · obtain ⟨k, hk⟩ := ih (op x (y 0)) (fun i => y (i + 1)) (by omega)
        exact ⟨k + 1, by rw [P_shift]; exact hk⟩

lemma chain_le (n : ℕ) (x y : Fin (n + 1)) : CritLE (chainOp n) (Fin.last n) x y ↔ x ≤ y := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra h
    have : chainOp n x y = y := by simp [chainOp, h]
    rw [iter_fix this] at hk
    exact h (hk ▸ Fin.le_last x)
  · intro h
    exact ⟨1, by simp [chainOp, h]⟩

lemma chain_laver (n : ℕ) : Laver (chainOp n) (Fin.last n) where
  ld x y z := by
    have hle : ∀ a b : Fin (n + 1), a ≤ b → chainOp n a b = Fin.last n := by
      intro a b h; simp [chainOp, h]
    have hgt : ∀ a b : Fin (n + 1), b < a → chainOp n a b = b := by
      intro a b h; simp [chainOp, not_le.2 h]
    rcases le_or_gt y z with h1 | h1
    · rw [hle y z h1, hle x _ (Fin.le_last _)]
      rcases le_or_gt x y with h2 | h2
      · rw [hle x z (h2.trans h1), hle _ _ (Fin.le_last _)]
      · rw [hgt x y h2]
        rcases le_or_gt x z with h3 | h3
        · rw [hle x z h3, hle _ _ (Fin.le_last _)]
        · rw [hgt x z h3, hle y z h1]
    · rw [hgt y z h1]
      rcases le_or_gt x z with h3 | h3
      · rw [hle x z h3, hle _ _ (Fin.le_last _)]
      · rw [hgt x z h3]
        rcases le_or_gt x y with h2 | h2
        · rw [hle x y h2, hgt _ _ (h1.trans_le (Fin.le_last _))]
        · rw [hgt x y h2, hgt y z h1]
  one_op x := by
    unfold chainOp
    split_ifs with h
    · exact (Fin.last_le_iff.1 h).symm
    · rfl
  op_one x := by simp [chainOp, Fin.le_last]
  nilp x y := by
    obtain ⟨k, hk⟩ := nil_measure (op := chainOp n) (e := Fin.last n) (fun x => x.val) (by
      intro x y _
      unfold chainOp
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr (Fin.lt_def.1 (not_le.1 h))) x.val x y le_rfl
    exact ⟨k, by rw [P_eq, hk]⟩
  crit_total x y := by rw [chain_le, chain_le]; exact le_total x y
  crit_trans x y z := by rw [chain_le, chain_le, chain_le]; exact le_trans
  crit_left z x y := by
    rw [chain_le, chain_le]
    intro h
    unfold chainOp
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (h2 (h1.trans h)).elim
    · exact Fin.le_last _
    · exact h

/-- the Laver table with 4 elements -/
def t4 : Fin 4 → Fin 4 → Fin 4 := ![![1, 3, 1, 3], ![2, 3, 2, 3], ![3, 3, 3, 3], ![0, 1, 2, 3]]
def c4 : Fin 4 → ℕ := ![0, 1, 0, 2]

lemma t4_le (x y : Fin 4) : CritLE t4 3 x y ↔ c4 x ≤ c4 y := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra h
    have hinv : ∀ x y : Fin 4, c4 y < c4 x → c4 (t4 x y) < c4 x := by decide
    have : ∀ k, c4 ((t4 x)^[k] y) < c4 x := by
      intro k
      induction k with
      | zero => exact not_le.1 h
      | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ _ ih
    have h1 := this k
    rw [hk] at h1
    have h2 : ∀ x : Fin 4, c4 x ≤ c4 3 := by decide
    exact absurd h1 (not_lt.2 (h2 x))
  · intro h
    have : ∀ x y : Fin 4, c4 x ≤ c4 y → (t4 x)^[2] y = 3 := by decide
    exact ⟨2, this x y h⟩

lemma t4_laver : Laver t4 3 where
  ld := by decide
  one_op := by decide
  op_one := by decide
  nilp x y := by
    obtain ⟨k, hk⟩ := nil_measure (op := t4) (e := 3) (fun x => 3 - x.val) (by decide)
      _ x y le_rfl
    exact ⟨k, by rw [P_eq, hk]⟩
  crit_total x y := by rw [t4_le, t4_le]; exact le_total _ _
  crit_trans x y z := by rw [t4_le, t4_le, t4_le]; exact le_trans
  crit_left := by
    have : ∀ z x y : Fin 4, c4 x ≤ c4 y → c4 (t4 z x) ≤ c4 (t4 z y) := by decide
    intro z x y
    rw [t4_le, t4_le]; exact this z x y

end OMA.S_mo_323968

open OMA.S_mo_323968 in
theorem OMA.solution : type_of% @OMA.S_mo_323968.main := by
  refine ⟨fun X Y op e op' e' f h hY => pull h hY, ?_, ?_, chain_laver, ?_⟩
  · intro X Y _ _ op e op' e' hX hY
    refine ⟨Zt X Y e, opZ op e op' e', .inr e', em e e', Sum.inr, inferInstance,
      laverZ hX hY, emb_X hX hY, emb_Y, ?_, ?_, ?_⟩
    · intro z
      rcases cases_Z (e' := e') z with ⟨x, _, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
    · intro x y h
      by_cases hx : x = e
      · rw [hx, em_e]
      · rw [em_ne hx] at h; cases h
    · intro x y hx
      exact o_er hx y
  · intro Z op e x y hL h1 h2
    rcases hL.crit_total x y with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [iter_fix h1] at hn; exact Or.inr hn
    · rw [iter_fix h2] at hn; exact Or.inl hn
  · refine ⟨Fin 4, Fin 4, t4, 3, chainOp 3, Fin.last 3, inferInstance, inferInstance, t4_laver,
      chain_laver 3, ?_, ?_⟩
    · rintro ⟨f, hf, he, hop⟩
      have h1 : f (t4 0 0) = f 3 := by rw [hop, he]; simp [chainOp]
      exact absurd (hf h1) (by decide)
    · rintro ⟨f, hf, he, hop⟩
      obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hf) 0
      have h1 := hop x x
      have h2 : chainOp 3 x x = Fin.last 3 := by simp [chainOp]
      rw [h2, he, hx] at h1
      exact absurd h1 (by decide)
