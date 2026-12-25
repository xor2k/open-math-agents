import OMAStatements.S_mo_51817
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_51817 unitInterval Topology Filter

lemma nhds_cons' {α : Type} [TopologicalSpace α] (a : α) (l : List α) :
    𝓝 (a :: l) = (𝓝 a ×ˢ 𝓝 l).map fun p : α × List α => p.1 :: p.2 := by
  simp only [nhds_cons, Filter.prod_eq, (Filter.map_def _ _).symm,
    (Filter.seq_eq_filter_seq _ _).symm]
  simp [-Filter.map_def, Function.comp_def, functor_norm]

lemma cAt_cons {P α Z : Type} [TopologicalSpace P] [TopologicalSpace α] [TopologicalSpace Z]
    (F : P × List α → Z) (p : P) (a : α) (l : List α)
    (h : ContinuousAt (fun q : P × α × List α => F (q.1, q.2.1 :: q.2.2)) (p, a, l)) :
    ContinuousAt F (p, a :: l) := by
  have e : 𝓝 (p, a :: l) = (𝓝 (p, a, l)).map
      (fun q : P × α × List α => (q.1, q.2.1 :: q.2.2)) := by
    rw [nhds_prod_eq, nhds_cons', nhds_prod_eq, nhds_prod_eq]
    conv_lhs => rw [← Filter.map_id (f := 𝓝 p), Filter.prod_map_map_eq]
    rfl
  unfold ContinuousAt
  rw [e, tendsto_map'_iff]
  exact h

lemma cAt_nil {P α Z : Type} [TopologicalSpace P] [TopologicalSpace α] [TopologicalSpace Z]
    (F : P × List α → Z) (p : P) (h : Continuous (fun p => F (p, []))) :
    ContinuousAt F (p, []) := by
  unfold ContinuousAt
  rw [nhds_prod_eq, nhds_nil, prod_pure, tendsto_map'_iff]
  exact h.continuousAt

lemma cont_foldr {P α Z : Type} [TopologicalSpace P] [TopologicalSpace α] [TopologicalSpace Z]
    (n : P → Z) (c : P × α × Z → Z) (hn : Continuous n) (hc : Continuous c) :
    Continuous (fun q : P × List α => q.2.foldr (fun a z => c (q.1, a, z)) (n q.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, l⟩
  induction l with
  | nil => exact cAt_nil _ _ hn
  | cons a l ih =>
    apply cAt_cons
    simp only [List.foldr_cons]
    refine hc.continuousAt.comp (continuousAt_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk ?_))
    exact ContinuousAt.comp (f := fun q : P × α × List α => (q.1, q.2.2)) (x := (p, a, l)) ih
      (by fun_prop)

lemma cont_total {X : Type} [Semigroup X] [TopologicalSpace X] [ContinuousMul X] :
    Continuous (total : Chain X → X) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, l⟩
  induction l generalizing p with
  | nil => exact cAt_nil _ _ continuous_id
  | cons a l ih =>
    apply cAt_cons
    exact ContinuousAt.comp (f := fun q : X × (I × X) × List (I × X) => (q.1 * q.2.1.2, q.2.2))
      (x := (p, a, l)) (ih (p * a.2)) (by fun_prop)

lemma foldl_mul {X : Type} [Semigroup X] (a x : X) (l : List (I × X)) :
    l.foldl (fun a p => a * p.2) (a * x) = a * l.foldl (fun a p => a * p.2) x := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, mul_assoc, ih]

lemma total_ainf {X Y : Type} [Semigroup X] [Semigroup Y] (f : X → Y)
    (hf : ∀ x y, f (x * y) = f x * f y) : IsAInf (fun c : Chain X => f (total c)) := by
  refine ⟨fun x l y m => ?_, fun x y m => ?_, fun x l t y z m => ?_⟩
  · simp only [total, List.foldl_append, List.foldl_cons, foldl_mul, hf]
  · simp only [total, List.foldl_cons]
  · simp only [total, List.foldl_append, List.foldl_cons, mul_assoc]

def J {X Y : Type} [Semigroup X] [TopologicalSpace X] [ContinuousMul X] [Semigroup Y]
    [TopologicalSpace Y] (f : Strict X Y) : AInf X Y :=
  ⟨f.1.comp ⟨total, cont_total⟩, total_ainf f.1 f.2⟩

lemma J_cont {X Y : Type} [Semigroup X] [TopologicalSpace X] [ContinuousMul X] [Semigroup Y]
    [TopologicalSpace Y] : Continuous (J : Strict X Y → AInf X Y) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

lemma J_emb {X Y : Type} [Semigroup X] [TopologicalSpace X] [ContinuousMul X] [Semigroup Y]
    [TopologicalSpace Y] : IsEmbedding (J : Strict X Y → AInf X Y) := by
  have h1 : Continuous (fun h : AInf X Y =>
      h.1.comp (⟨fun x => (x, []), by fun_prop⟩ : C(X, Chain X))) :=
    (ContinuousMap.continuous_precomp _).comp continuous_subtype_val
  refine IsEmbedding.of_comp J_cont h1 ?_
  exact IsEmbedding.subtypeVal

lemma cont_comp {C D Y : Type} [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace Y]
    (φ : I × C → D) (hφ : Continuous φ) :
    Continuous (fun q : I × C(D, Y) =>
      q.2.comp (⟨fun c => φ (q.1, c), by fun_prop⟩ : C(C, D))) := by
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s, h⟩ hs
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ c ∈ K, h (φ (s', c)) ∈ U := by
    apply hK.eventually_forall_of_forall_eventually
    intro c hc
    have : Continuous (fun z : I × C => h (φ z)) := by fun_prop
    exact this.continuousAt.eventually (hU.mem_nhds (hs hc))
  obtain ⟨V, hV, hVs, hVc⟩ := local_compact_nhds h1
  have h2 := ContinuousMap.eventually_mapsTo (f := h) ((hVc.prod hK).image hφ) hU (by
    rintro _ ⟨⟨s', c⟩, ⟨h3, h4⟩, rfl⟩
    exact hVs h3 c h4)
  filter_upwards [prod_mem_nhds hV h2]
  rintro ⟨s', h'⟩ ⟨h3, h4⟩ c hc
  exact h4 ⟨(s', c), ⟨h3, hc⟩, rfl⟩

section free
variable {A : Type}

def mk (a : A) (u : List A) : Free A := (a, u)
def sng (a : A) : Free A := (a, [])
def exW (s : I) (w : List A) (z : List (I × Free A)) : List (I × Free A) :=
  w.foldr (fun a z => (s, sng a) :: z) z
def exL (s : I) (m : List (I × Free A)) : List (I × Free A) :=
  m.foldr (fun p z => (max p.1 s, sng p.2.1) :: exW s p.2.2 z) []
def ex (s : I) (c : Chain (Free A)) : Chain (Free A) := (sng c.1.1, exW s c.1.2 (exL s c.2))

lemma mk_app (a : A) (u w : List A) (b : A) : mk a (u ++ [b] ++ w) = mk a (u ++ b :: w) := by
  rw [List.append_assoc]; rfl
lemma exW_app (s : I) (u v : List A) (z) : exW s (u ++ v) z = exW s u (exW s v z) :=
  List.foldr_append
lemma exW_app' (s : I) (u : List A) (z z') : exW s u (z ++ z') = exW s u z ++ z' := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons (s, sng a)) ih
lemma exL_cons (s : I) (p) (m : List (I × Free A)) :
    exL s (p :: m) = (max p.1 s, sng p.2.1) :: exW s p.2.2 (exL s m) := rfl
lemma exL_app (s : I) (l m : List (I × Free A)) : exL s (l ++ m) = exL s l ++ exL s m := by
  induction l with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, exL_cons, ih, exW_app']

lemma ex_merge (s t : I) (h : max t s = s) (x y : Free A) (m) :
    ex s (x, (t, y) :: m) = ex s (x * y, m) := by
  change (sng x.1, exW s x.2 (exL s ((t, y) :: m))) = (sng x.1, exW s (x.2 ++ y.1 :: y.2) (exL s m))
  rw [exW_app, exL_cons, h]
  rfl

lemma exL_merge (s t : I) (y z : Free A) (m) :
    exL s ((t, y) :: (0, z) :: m) = exL s ((t, y * z) :: m) := by
  change _ = (max t s, sng y.1) :: exW s (y.2 ++ z.1 :: z.2) (exL s m)
  rw [exW_app, exL_cons, exL_cons, max_eq_right (show (0 : I) ≤ s from s.2.1)]
  rfl

lemma ex_ainf {Y : Type} [Semigroup Y] (h : Chain (Free A) → Y) (hh : IsAInf h) (s : I) :
    IsAInf (fun c => h (ex s c)) := by
  refine ⟨fun x l y m => ?_, fun x y m => ?_, fun x l t y z m => ?_⟩
  · simp only [ex, exL_app, exL_cons, exW_app']
    rw [max_eq_left (show s ≤ (1 : I) from s.2.2), hh.1]
  · simp only [ex_merge s 0 (max_eq_right (show (0 : I) ≤ s from s.2.1))]
  · simp only [ex, exL_app, exL_merge]

lemma ex_one (x : Free A) (m) : ex 1 (x, m) = ex 1 (total (x, m), []) := by
  induction m generalizing x with
  | nil => rfl
  | cons p m ih =>
    exact (ex_merge 1 p.1 (max_eq_right p.1.2.2) x p.2 m).trans (ih _)

lemma collapse_head {Y : Type} [Semigroup Y] (h : Chain (Free A) → Y) (hh : IsAInf h)
    (a : A) (u w : List A) (m) : h (mk a u, exW 0 w m) = h (mk a (u ++ w), m) := by
  induction w generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons b w ih =>
    exact (hh.2.1 (mk a u) (sng b) _).trans ((ih (u ++ [b])).trans (by rw [mk_app]))

lemma collapse_in {Y : Type} [Semigroup Y] (h : Chain (Free A) → Y) (hh : IsAInf h)
    (x : Free A) (l) (t : I) (a : A) (u w : List A) (m) :
    h (x, l ++ (t, mk a u) :: exW 0 w m) = h (x, l ++ (t, mk a (u ++ w)) :: m) := by
  induction w generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons b w ih =>
    exact (hh.2.2 x l t (mk a u) (sng b) _).trans ((ih (u ++ [b])).trans (by rw [mk_app]))

lemma collapse_all {Y : Type} [Semigroup Y] (h : Chain (Free A) → Y) (hh : IsAInf h)
    (x : Free A) (l m) : h (x, l ++ exL 0 m) = h (x, l ++ m) := by
  induction m generalizing l with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨t, a, w⟩ := p
    rw [exL_cons, max_eq_left (show (0 : I) ≤ t from t.2.1)]
    refine (collapse_in h hh x l t a [] w _).trans ?_
    have := ih (l ++ [(t, mk a w)])
    rw [List.append_assoc, List.append_assoc] at this
    exact this

lemma ex_zero {Y : Type} [Semigroup Y] (h : Chain (Free A) → Y) (hh : IsAInf h)
    (c) : h (ex 0 c) = h c := by
  obtain ⟨⟨a, w⟩, m⟩ := c
  exact (collapse_head h hh a [] w _).trans (collapse_all h hh _ [] m)

lemma total_exW (s : I) (w : List A) (a : A) (u : List A) (m) :
    total (mk a u, exW s w m) = total (mk a (u ++ w), m) := by
  induction w generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons b w ih => exact (ih (u ++ [b])).trans (by rw [mk_app])

lemma total_exL (s : I) (x : Free A) (m) : total (x, exL s m) = total (x, m) := by
  induction m generalizing x with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨t, b, w⟩ := p
    obtain ⟨a, u⟩ := x
    exact (total_exW s w a (u ++ [b]) _).trans ((ih _).trans (by rw [mk_app]; rfl))

lemma total_ex (s : I) (c : Chain (Free A)) : total (ex s c) = total c := by
  obtain ⟨⟨a, w⟩, m⟩ := c
  exact (total_exW s w a [] _).trans (total_exL s _ m)

variable [TopologicalSpace A]

lemma cont_sng : Continuous (sng : A → Free A) :=
  show Continuous (fun a : A => ((a, []) : A × List A)) by fun_prop
lemma cont_fst : Continuous (fun x : Free A => x.1) :=
  show Continuous (fun x : A × List A => x.1) from continuous_fst
lemma cont_snd : Continuous (fun x : Free A => x.2) :=
  show Continuous (fun x : A × List A => x.2) from continuous_snd

lemma cont_cons {α : Type} [TopologicalSpace α] :
    Continuous (fun q : α × List α => q.1 :: q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, l⟩
  unfold ContinuousAt
  rw [nhds_cons', nhds_prod_eq]
  exact tendsto_map

lemma cont_append {α : Type} [TopologicalSpace α] :
    Continuous (fun q : List α × List α => q.1 ++ q.2) := by
  have := (cont_foldr (P := List α) (α := α) (fun p => p) (fun q => q.2.1 :: q.2.2)
    continuous_id (cont_cons.comp continuous_snd)).comp continuous_swap
  refine this.congr fun q => ?_
  simp

instance : ContinuousMul (Free A) := ⟨by
  change Continuous (fun q : (A × List A) × (A × List A) => (q.1.1, q.1.2 ++ q.2.1 :: q.2.2))
  exact (by fun_prop : Continuous fun q : (A × List A) × (A × List A) => q.1.1).prodMk
    (cont_append.comp ((by fun_prop : Continuous fun q : (A × List A) × (A × List A) =>
      q.1.2).prodMk (cont_cons.comp continuous_snd)))⟩

lemma cont_exW : Continuous (fun q : (I × List (I × Free A)) × List A => exW q.1.1 q.2 q.1.2) :=
  cont_foldr (P := I × List (I × Free A)) (α := A) (fun p => p.2)
    (fun q => (q.1.1, sng q.2.1) :: q.2.2) continuous_snd
    (cont_cons.comp (((continuous_fst.comp continuous_fst).prodMk
      (cont_sng.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)))

lemma cont_exL : Continuous (fun q : I × List (I × Free A) => exL q.1 q.2) := by
  refine cont_foldr (P := I) (α := I × Free A) (fun _ => [])
    (fun q => (max q.2.1.1 q.1, sng q.2.1.2.1) :: exW q.1 q.2.1.2.2 q.2.2) continuous_const ?_
  have h2 : Continuous (fun q : I × (I × Free A) × List (I × Free A) => q.2.1.2) := by fun_prop
  refine cont_cons.comp (Continuous.prodMk (Continuous.prodMk ?_
    (cont_sng.comp (cont_fst.comp h2)))
    (cont_exW.comp (Continuous.prodMk (Continuous.prodMk continuous_fst ?_) (cont_snd.comp h2))))
  · exact (continuous_fst.comp (continuous_fst.comp continuous_snd)).max continuous_fst
  · exact continuous_snd.comp continuous_snd

lemma cont_ex : Continuous (fun q : I × Chain (Free A) => ex q.1 q.2) := by
  have h2 : Continuous (fun q : I × Chain (Free A) => q.2.1) := by fun_prop
  have h3 : Continuous (fun q : I × Chain (Free A) => (q.1, q.2.2)) := by fun_prop
  exact (cont_sng.comp (cont_fst.comp h2)).prodMk
    (cont_exW.comp ((continuous_fst.prodMk (cont_exL.comp h3)).prodMk (cont_snd.comp h2)))

lemma cont_ex' (s : I) : Continuous (fun c : Chain (Free A) => ex s c) :=
  cont_ex.comp (continuous_const.prodMk continuous_id)

variable {Y : Type} [Semigroup Y] [TopologicalSpace Y]

def HH : C(I × AInf (Free A) Y, AInf (Free A) Y) where
  toFun q := ⟨q.2.1.comp ⟨fun c => ex q.1 c, cont_ex' q.1⟩, ex_ainf q.2.1 q.2.2 q.1⟩
  continuous_toFun := ((cont_comp (Y := Y) (fun q : I × Chain (Free A) => ex q.1 q.2) cont_ex).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def R (h : AInf (Free A) Y) : Strict (Free A) Y :=
  ⟨(HH (1, h)).1.comp ⟨fun x => (x, []), by fun_prop⟩, fun x y => by
    have h1 := (HH (1, h)).2.1 x [] y []
    have h2 : ex 1 (x, [((1 : I), y)]) = ex 1 (x * y, []) := ex_merge 1 1 (max_self _) x y []
    refine Eq.trans ?_ h1
    exact congrArg h.1 h2.symm⟩

lemma R_cont : Continuous (R : AInf (Free A) Y → Strict (Free A) Y) :=
  ((ContinuousMap.continuous_precomp _).comp (continuous_subtype_val.comp
    (HH.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _

lemma HH_zero (h : AInf (Free A) Y) : HH (0, h) = h :=
  Subtype.ext (ContinuousMap.ext fun c => ex_zero h.1 h.2 c)
lemma HH_one (h : AInf (Free A) Y) : HH (1, h) = J (R h) :=
  Subtype.ext (ContinuousMap.ext fun c => congrArg h.1 (ex_one c.1 c.2))
lemma HH_J (s : I) (f : Strict (Free A) Y) : HH (s, J f) = J f :=
  Subtype.ext (ContinuousMap.ext fun c => congrArg f.1 (total_ex s c))
lemma R_J (f : Strict (Free A) Y) : R (J f) = f :=
  J_emb.injective (by rw [← HH_one, HH_J])

def E : ContinuousMap.HomotopyEquiv (Strict (Free A) Y) (AInf (Free A) Y) where
  toFun := ⟨J, J_cont⟩
  invFun := ⟨R, R_cont⟩
  left_inv := by
    have : (⟨R, R_cont⟩ : C(AInf (Free A) Y, Strict (Free A) Y)).comp ⟨J, J_cont⟩
        = ContinuousMap.id _ := ContinuousMap.ext R_J
    rw [this]
  right_inv := ContinuousMap.Homotopic.symm ⟨⟨HH, HH_zero, HH_one⟩⟩
end free

lemma add_mem' {x y : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) (hy : y ∈ Set.Ioi (0 : ℝ)) :
    x + y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (add_pos (Set.mem_Ioi.1 hx) (Set.mem_Ioi.1 hy))

def Pos : Type := Set.Ioi (0 : ℝ)
instance : TopologicalSpace Pos := inferInstanceAs (TopologicalSpace (Set.Ioi (0 : ℝ)))
instance : Semigroup Pos where
  mul x y := ⟨x.1 + y.1, add_mem' x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)

def S (l : List (I × Unit)) : ℝ := l.foldr (fun p z => (p.1 : ℝ) + z) 1
lemma S_cons (p l) : S (p :: l) = p.1 + S l := rfl
lemma S_pos (l) : 0 < S l := by
  induction l with
  | nil => exact one_pos
  | cons p l ih => rw [S_cons]; have := p.1.2.1; linarith
lemma S_app (l m) : S (l ++ m) = S l + S m - 1 := by
  induction l with
  | nil => simp [S]
  | cons p l ih => rw [List.cons_append, S_cons, S_cons, ih]; ring
lemma S_cont : Continuous S :=
  (cont_foldr (P := Unit) (α := I × Unit) (fun _ => (1 : ℝ)) (fun q => (q.2.1.1 : ℝ) + q.2.2)
    continuous_const (by fun_prop)).comp (continuous_const (y := ()) |>.prodMk continuous_id)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_51817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ _ _ _ _
    exact ⟨J, fun _ _ => rfl, J_emb⟩
  · intro A Y _ _ _ _
    exact ⟨inferInstance, ⟨J, J_cont⟩, fun _ _ => rfl,
      ⟨HH, HH_zero, fun h => ⟨R h, (HH_one h).symm⟩, HH_J⟩, E, rfl⟩
  · refine ⟨Pos, inferInstance, inferInstance, ⟨?_⟩, ?_,
      ⟨⟨⟨fun c => ⟨S c.2, Set.mem_Ioi.2 (S_pos _)⟩, ?_⟩, ?_⟩⟩, ⟨?_⟩⟩
    · change Continuous (fun q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
        (⟨q.1.1 + q.2.1, add_mem' q.1.2 q.2.2⟩ : Set.Ioi (0 : ℝ)))
      fun_prop
    · exact (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, Set.mem_Ioi.2 one_pos⟩
    · exact (S_cont.comp continuous_snd).subtype_mk _
    · refine ⟨fun x l y m => Subtype.ext ?_, fun x y m => Subtype.ext ?_,
        fun x l t y z m => Subtype.ext ?_⟩
      · change S _ = S _ + S _
        rw [S_app, S_cons]; simp; ring
      · change S _ = S _
        rw [S_cons]; simp
      · change S _ = S _
        rw [S_app, S_app, S_cons, S_cons, S_cons]; simp
    · intro f
      have h := congrArg Subtype.val (f.2 () ())
      have h2 : (f.1 ()).1 = (f.1 ()).1 + (f.1 ()).1 := h
      have h3 : 0 < (f.1 ()).1 := Set.mem_Ioi.1 (f.1 ()).2
      linarith
