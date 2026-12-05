import OMAStatements.S_mo_306209
open OMA.S_mo_306209
open private coboundary locallyZero isBoundary Cocycles cohomologous AlexanderSpanier pullback from OMAStatements.S_mo_306209

namespace OrbitExample

abbrev A := Multiplicative (ZMod 2)
abbrev G := ℕ → A
abbrev I := {p : ℕ × ℕ // p.1 ≠ p.2}
abbrev X := Option (I × ℝ)

def pt (i : I) (t : ℝ) : X := some (i,t)
def good (F : Finset G) (i : I) : Prop := ∀ g ∈ F, g i.val.1 = g i.val.2

lemma good_exists (F : Finset G) : ∃ i : I, good F i := by
  classical
  let f : ℕ → (↥F → A) := fun j g => g.val j
  have hn : ¬ Function.Injective f := fun h => @not_finite ℕ inferInstance (Finite.of_injective f h)
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  exact ⟨⟨(a,b),hne⟩, fun g hg => congrFun hab ⟨g,hg⟩⟩

instance : TopologicalSpace X where
  IsOpen U := (∀ i : I, IsOpen (pt i ⁻¹' U)) ∧
    (none ∈ U → ∃ (F : Finset G) (r : ℝ), ∀ i, good F i → ∀ t, r < |t| → pt i t ∈ U)
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ => ⟨∅,0,fun _ _ _ _ => Set.mem_univ _⟩⟩
  isOpen_inter U V hU hV := by
    classical
    refine ⟨fun i => (hU.1 i).inter (hV.1 i), ?_⟩
    rintro ⟨hu,hv⟩
    obtain ⟨F,r,hF⟩ := hU.2 hu
    obtain ⟨K,s,hK⟩ := hV.2 hv
    refine ⟨F ∪ K, max r s, fun i hi t ht => ⟨?_,?_⟩⟩
    · exact hF i (fun g hg => hi g (Finset.mem_union_left _ hg)) t ((le_max_left _ _).trans_lt ht)
    · exact hK i (fun g hg => hi g (Finset.mem_union_right _ hg)) t ((le_max_right _ _).trans_lt ht)
  isOpen_sUnion S hS := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_iUnion (fun U => isOpen_iUnion (fun h => (hS U h).1 i))
    · rintro ⟨U,hU,hu⟩
      obtain ⟨F,r,hF⟩ := (hS U hU).2 hu
      exact ⟨F,r,fun i hi t ht => ⟨U,hU,hF i hi t ht⟩⟩

def tail (F : Finset G) (r : ℝ) : Set X :=
  {x | match x with | none => True | some (i,t) => good F i ∧ r < |t|}

lemma tail_open (F : Finset G) (r : ℝ) : IsOpen (tail F r) := by
  classical
  refine ⟨fun i => ?_, fun _ => ⟨F,r,fun i hi t ht => ⟨hi,ht⟩⟩⟩
  by_cases h : good F i
  · have he : pt i ⁻¹' tail F r = {t : ℝ | r < |t|} := by
      ext t
      change (good F i ∧ r < |t|) ↔ r < |t|
      simp [h]
    rw [he]
    exact isOpen_lt continuous_const continuous_abs
  · have he : pt i ⁻¹' tail F r = ∅ := by
      ext t
      change (good F i ∧ r < |t|) ↔ False
      simp [h]
    rw [he]
    exact isOpen_empty

lemma pt_cont (i : I) : Continuous (pt i) :=
  continuous_def.mpr fun _ h => h.1 i

lemma pt_open (i : I) : IsOpenMap (pt i) := by
  classical
  intro U hU
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst j
      have he : pt i ⁻¹' (pt i '' U) = U := by
        ext t
        simp [pt]
      rwa [he]
    · have he : pt j ⁻¹' (pt i '' U) = ∅ := by
        ext t
        simp [pt, Ne.symm h]
      rw [he]
      exact isOpen_empty
  · rintro ⟨t,ht,he⟩
    cases he

lemma pt_inj (i : I) : Function.Injective (pt i) := by
  intro t s h
  simpa [pt] using h

lemma fibre_open (i : I) : IsOpen (Set.range (pt i)) := by
  rw [← Set.image_univ]
  exact pt_open i _ isOpen_univ

instance : T2Space X := by
  constructor
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some p =>
      obtain ⟨i,t⟩ := p
      refine ⟨tail ∅ (|t|+1), pt i '' {s : ℝ | |s| < |t|+1}, tail_open _ _,
        pt_open _ _ (isOpen_lt continuous_abs continuous_const), trivial,
        ⟨t, by dsimp; linarith, rfl⟩, ?_⟩
      refine Set.disjoint_left.mpr ?_
      rintro x hx ⟨s,hs,rfl⟩
      exact (not_lt_of_ge (le_of_lt hs)) hx.2
  | some p =>
    obtain ⟨i,t⟩ := p
    cases y with
    | none =>
      refine ⟨pt i '' {s : ℝ | |s| < |t|+1}, tail ∅ (|t|+1),
        pt_open _ _ (isOpen_lt continuous_abs continuous_const), tail_open _ _,
        ⟨t, by dsimp; linarith, rfl⟩, trivial, ?_⟩
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨s,hs,rfl⟩ hx
      exact (not_lt_of_ge (le_of_lt hs)) hx.2
    | some q =>
      obtain ⟨j,s⟩ := q
      by_cases hij : i = j
      · subst j
        have hts : t ≠ s := fun e => h (congrArg (pt i) e)
        obtain ⟨U,V,hU,hV,ht,hs,hd⟩ := t2_separation hts
        exact ⟨pt i '' U, pt i '' V, pt_open _ _ hU, pt_open _ _ hV,
          ⟨t,ht,rfl⟩, ⟨s,hs,rfl⟩, Set.disjoint_left.mpr (by
            rintro x ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
            obtain rfl := pt_inj i he
            exact Set.disjoint_left.mp hd ha hb)⟩
      · refine ⟨Set.range (pt i), Set.range (pt j), fibre_open _, fibre_open _,
          ⟨t,rfl⟩, ⟨s,rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro x ⟨a,rfl⟩ ⟨b,hb⟩
        exact hij (by simpa [pt] using congrArg (Option.map Prod.fst) hb.symm)

instance : ParacompactSpace X := by
  classical
  constructor
  intro α U hU hcov
  have hc := Set.iUnion_eq_univ_iff.mp hcov
  obtain ⟨a,ha⟩ := hc none
  obtain ⟨F,r,hr⟩ := (hU a).2 ha
  have ht : tail F r ⊆ U a := by
    rintro (_ | ⟨i,t⟩) hx
    · exact ha
    · exact hr i hx.1 t hx.2
  have href (i : I) := precise_refinement (fun a => pt i ⁻¹' U a)
    (fun a => (hU a).1 i) (Set.iUnion_eq_univ_iff.mpr fun t => hc (pt i t))
  choose V hVo hVc hVf hVs using href
  let W (i : I) : Set ℝ := if good F i then {t | |t| < r+1} else Set.univ
  have hWo (i : I) : IsOpen (W i) := by
    dsimp [W]
    split_ifs
    · exact isOpen_lt continuous_abs continuous_const
    · exact isOpen_univ
  let P (p : I × α) : Set X := pt p.1 '' (V p.1 p.2 ∩ W p.1)
  have hl : LocallyFinite P := by
    intro x
    cases x with
    | none =>
      refine ⟨tail F (r+1), (tail_open _ _).mem_nhds trivial, Set.finite_empty.subset ?_⟩
      rintro ⟨i,b⟩ ⟨x, ⟨t, ⟨_,hw⟩, rfl⟩, hx⟩
      change good F i ∧ r+1 < |t| at hx
      simp only [W, if_pos hx.1, Set.mem_ofPred_eq] at hw
      exact (not_lt_of_ge hx.2.le hw).elim
    | some p =>
      obtain ⟨i,t⟩ := p
      obtain ⟨N,hN,hfin⟩ := hVf i t
      obtain ⟨M,hMN,hMo,htM⟩ := mem_nhds_iff.mp hN
      refine ⟨pt i '' M, (pt_open _ _ hMo).mem_nhds ⟨t,htM,rfl⟩,
        (hfin.image (fun b => (i,b))).subset ?_⟩
      rintro ⟨j,b⟩ ⟨x, ⟨s,⟨hs,_⟩,rfl⟩,z,hz,he⟩
      have hh : (i,z) = (j,s) := Option.some.inj he
      cases hh
      exact ⟨b,⟨_,hs,hMN hz⟩,rfl⟩
  let Q : Option (I × α) → Set X := fun p => p.elim (tail F r) P
  refine ⟨_, Q, ?_, Set.iUnion_eq_univ_iff.mpr ?_, ?_, ?_⟩
  · rintro (_ | p)
    · exact tail_open _ _
    · exact pt_open _ _ ((hVo _ _).inter (hWo _))
  · rintro (_ | ⟨i,t⟩)
    · exact ⟨none,trivial⟩
    · by_cases hh : pt i t ∈ tail F r
      · exact ⟨none,hh⟩
      · obtain ⟨b,hb⟩ := Set.iUnion_eq_univ_iff.mp (hVc i) t
        refine ⟨some (i,b), t, ⟨hb,?_⟩,rfl⟩
        dsimp [W]
        split_ifs with h
        · have ht' : ¬ r < |t| := fun ht' => hh ⟨h,ht'⟩
          apply lt_of_le_of_lt (le_of_not_gt ht')
          linarith
        · trivial
  · intro x
    obtain ⟨N,hN,hfin⟩ := hl x
    refine ⟨N,hN,((hfin.image some).insert none).subset ?_⟩
    rintro (_ | p) hp
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩
  · rintro (_ | ⟨i,b⟩)
    · exact ⟨a,ht⟩
    · exact ⟨b,by rintro x ⟨t,⟨hh,_⟩,rfl⟩; exact hVs i b hh⟩

instance : TopologicalSpace A := ⊥
instance : DiscreteTopology A := ⟨rfl⟩
instance : CompactSpace A := Finite.compactSpace
instance : IsTopologicalGroup A where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

def char (i : I) (g : G) : A := g i.val.1 / g i.val.2

lemma char_mul (i : I) (g h : G) : char i (g*h) = char i g * char i h := by
  simp [char, Pi.mul_apply, mul_div_mul_comm]

lemma char_eq (i : I) (g : G) : char i g = 1 ↔ g i.val.1 = g i.val.2 :=
  div_eq_one

lemma char_cont (i : I) : Continuous (char i) :=
  (continuous_apply _).div' (continuous_apply _)

lemma binary_mul (a b : A) : (a*b = 1) ↔ ((a = 1) ↔ (b = 1)) := by
  revert a b
  decide

def motion (g : G) (i : I) (t : ℝ) : ℝ :=
  if char i g = 1 then t else -t

lemma abs_motion (g : G) (i : I) (t : ℝ) : |motion g i t| = |t| := by
  unfold motion
  split_ifs <;> simp

lemma motion_dist (g : G) (i : I) (s t : ℝ) :
    |motion g i s - motion g i t| = |s-t| := by
  unfold motion
  split_ifs
  · rfl
  · rw [show -s - -t = -(s-t) by ring, abs_neg]

lemma motion_cont (i : I) : Continuous (fun p : G × ℝ => motion p.1 i p.2) := by
  apply Continuous.if _ continuous_snd continuous_snd.neg
  have hc : IsClopen {p : G × ℝ | char i p.1 = 1} :=
    (isClopen_discrete {a : A | a = 1}).preimage ((char_cont i).comp continuous_fst)
  rw [frontier, hc.isClosed.closure_eq, hc.isOpen.interior_eq, Set.sdiff_self]
  simp

instance : MulAction G X where
  smul g x := x.map fun p => (p.1, motion g p.1 p.2)
  one_smul x := by
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨i,t⟩ := p
      change pt i (motion 1 i t) = pt i t
      simp [motion, char]
  mul_smul g h x := by
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨i,t⟩ := p
      change pt i (motion (g*h) i t) = pt i (motion g i (motion h i t))
      congr 1
      simp only [motion, char_mul, binary_mul]
      by_cases hg : char i g = 1 <;> by_cases hh : char i h = 1 <;> simp [hg,hh]

lemma act_pt (g : G) (i : I) (t : ℝ) : g • pt i t = pt i (motion g i t) := rfl
lemma act_none (g : G) : g • (none : X) = none := rfl

instance : ContinuousSMul G X where
  continuous_smul := by
    apply continuous_def.mpr
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨g,(_ | ⟨i,t⟩)⟩ hp
    · obtain ⟨F,r,hr⟩ := hU.2 (show none ∈ U from hp)
      apply Filter.mem_of_superset ((isOpen_univ.prod (tail_open F r)).mem_nhds
        (show (g,none) ∈ (Set.univ : Set G) ×ˢ tail F r from ⟨trivial,trivial⟩))
      rintro ⟨h,(_ | ⟨j,s⟩)⟩ ⟨_,hx⟩
      · exact hp
      · exact hr j hx.1 _ (by rw [abs_motion]; exact hx.2)
    · have hpre : IsOpen ((fun p : G × ℝ => p.1 • pt i p.2) ⁻¹' U) :=
        hU.preimage ((pt_cont i).comp (motion_cont i))
      obtain ⟨D,E,hD,hE,hg,ht,hDE⟩ := isOpen_prod_iff.mp hpre g t hp
      apply Filter.mem_of_superset ((hD.prod (pt_open i _ hE)).mem_nhds
        (show (g,pt i t) ∈ D ×ˢ (pt i '' E) from ⟨hg,t,ht,rfl⟩))
      rintro ⟨h,x⟩ ⟨hh,s,hs,rfl⟩
      exact hDE (show (h,s) ∈ D ×ˢ E from ⟨hh,hs⟩)

lemma exists_flip (i : I) : ∃ g : G, ∀ t, g • pt i t = pt i (-t) := by
  let g : G := fun j => if j = i.val.1 then Multiplicative.ofAdd 1 else 1
  refine ⟨g,fun t => ?_⟩
  rw [act_pt, motion, if_neg]
  rw [char_eq]
  simp [g,i.property.symm]

def pair {Y : Type*} (x y : Y) : Fin 2 → Y := ![x,y]

lemma delta_one {Y : Type*} (b : Y → ℚ) (t : Fin 2 → Y) :
    coboundary 0 (fun s => b (s 0)) t = b (t 1) - b (t 0) := by
  simp [coboundary, Fin.sum_univ_two, Fin.succAbove, sub_eq_add_neg]

lemma delta_two {Y : Type*} (f : (Fin 2 → Y) → ℚ) (t : Fin 3 → Y) :
    coboundary 1 f t = f (pair (t 1) (t 2)) - f (pair (t 0) (t 2)) +
      f (pair (t 0) (t 1)) := by
  have ha : (fun j : Fin 2 => t ((0 : Fin 3).succAbove j)) = pair (t 1) (t 2) := by
    funext j
    fin_cases j <;> rfl
  have hb : (fun j : Fin 2 => t ((1 : Fin 3).succAbove j)) = pair (t 0) (t 2) := by
    funext j
    fin_cases j <;> rfl
  have hc : (fun j : Fin 2 => t ((2 : Fin 3).succAbove j)) = pair (t 0) (t 1) := by
    funext j
    fin_cases j <;> rfl
  change (∑ i : Fin 3, (-1 : ℚ)^i.val * f (fun j => t (i.succAbove j))) = _
  rw [Fin.sum_univ_three, ha, hb, hc]
  norm_num
  ring

lemma pair_eta {Y : Type*} (t : Fin 2 → Y) : pair (t 0) (t 1) = t := by
  funext j
  fin_cases j <;> rfl

def localEq {Y : Type*} [TopologicalSpace Y] (f : Y → Y → ℚ) (b : Y → ℚ) : Prop :=
  ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
    ∀ a ∈ U, ∀ d ∈ U, f a d = b d - b a

lemma boundary_pair {Y : Type*} [TopologicalSpace Y] (c d : Cocycles Y ℚ 1) :
    cohomologous c d ↔ ∃ b : Y → ℚ,
      localEq (fun x y => c.val (pair x y) - d.val (pair x y)) b := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun x => b (fun _ => x), fun x => ?_⟩
    obtain ⟨U,hU,hx,h⟩ := hb x
    refine ⟨U,hU,hx,fun a ha d hd => ?_⟩
    have hfun : (fun s : Fin 1 → Y => b (fun _ => s 0)) = b := by
      funext s
      congr 1
      funext j
      fin_cases j
      rfl
    have he := h (pair a d) (by intro j; fin_cases j <;> assumption)
    change c.val (pair a d) - _ - coboundary 0 b (pair a d) = 0 at he
    rw [← hfun, delta_one (fun x => b (fun _ => x)) (pair a d)] at he
    exact sub_eq_zero.mp he
  · rintro ⟨b,hb⟩
    refine ⟨fun s => b (s 0), fun x => ?_⟩
    obtain ⟨U,hU,hx,h⟩ := hb x
    refine ⟨U,hU,hx,fun t ht => ?_⟩
    change c.val t - d.val t - coboundary 0 (fun s => b (s 0)) t = 0
    rw [delta_one, sub_eq_zero]
    simpa only [pair_eta] using h (t 0) (ht 0) (t 1) (ht 1)

lemma exact_pair {Y : Type*} [TopologicalSpace Y] (c d : Cocycles Y ℚ 1)
    (h : (Quot.mk _ c : AlexanderSpanier Y ℚ 1) = Quot.mk _ d) : cohomologous c d := by
  let S : Setoid (Cocycles Y ℚ 1) :=
    ⟨cohomologous, by
      constructor
      · intro a
        apply (boundary_pair _ _).mpr
        exact ⟨fun _ => 0, fun x => ⟨Set.univ,isOpen_univ,trivial, by simp⟩⟩
      · intro a b hab
        obtain ⟨p,hp⟩ := (boundary_pair _ _).mp hab
        apply (boundary_pair _ _).mpr
        refine ⟨fun x => -p x, fun x => ?_⟩
        obtain ⟨U,hU,hx,hh⟩ := hp x
        refine ⟨U,hU,hx,fun y hy z hz => ?_⟩
        have := hh y hy z hz
        linarith
      · intro a b c hab hbc
        obtain ⟨p,hp⟩ := (boundary_pair _ _).mp hab
        obtain ⟨q,hq⟩ := (boundary_pair _ _).mp hbc
        apply (boundary_pair _ _).mpr
        refine ⟨fun x => p x + q x, fun x => ?_⟩
        obtain ⟨U,hU,hx,hu⟩ := hp x
        obtain ⟨V,hV,hx',hv⟩ := hq x
        refine ⟨U ∩ V,hU.inter hV,⟨hx,hx'⟩,fun y hy z hz => ?_⟩
        have h₁ := hu y hy.1 z hz.1
        have h₂ := hv y hy.2 z hz.2
        linarith⟩
  let f : AlexanderSpanier Y ℚ 1 → Quotient S :=
    Quot.lift (fun a => Quotient.mk S a) (fun _ _ h => Quotient.sound h)
  exact Quotient.exact (congrArg f h)

noncomputable def step (t : ℝ) : ℚ := if t < 0 then -1 else 1

noncomputable def primitive : X → ℚ
  | none => 0
  | some (_,t) => step t

noncomputable def edgeVal : X → X → ℚ
  | some (i,s), some (j,t) => by
    classical
    exact if i = j ∧ |s-t| < 1 then step t - step s else 0
  | _,_ => 0

noncomputable def raw (t : Fin 2 → X) : ℚ := edgeVal (t 0) (t 1)

lemma edge_near (i : I) (s t : ℝ) (h : |s-t| < 1) :
    edgeVal (pt i s) (pt i t) = step t - step s := by
  change (if i = i ∧ |s-t| < 1 then _ else _) = _
  rw [if_pos ⟨rfl,h⟩]

lemma edge_tail (F : Finset G) {a b : X} (ha : a ∈ tail F 1) (hb : b ∈ tail F 1) :
    edgeVal a b = 0 := by
  classical
  cases a with
  | none => rfl
  | some p =>
    cases b with
    | none => rfl
    | some q =>
      obtain ⟨i,s⟩ := p
      obtain ⟨j,t⟩ := q
      change good F i ∧ 1 < |s| at ha
      change good F j ∧ 1 < |t| at hb
      change (if i = j ∧ |s-t| < 1 then _ else _) = _
      split_ifs with h
      · have hst := abs_lt.mp h.2
        simp only [step]
        by_cases hs : s < 0 <;> by_cases ht : t < 0
        · simp [hs,ht]
        · rw [abs_of_neg hs] at ha
          rw [abs_of_nonneg (le_of_not_gt ht)] at hb
          linarith [ha.2,hb.2,hst.1]
        · rw [abs_of_nonneg (le_of_not_gt hs)] at ha
          rw [abs_of_neg ht] at hb
          linarith [ha.2,hb.2,hst.2]
        · simp [hs,ht]
      · rfl

def small (t : ℝ) : Set ℝ := Set.Ioo (t - 1/3) (t + 1/3)

lemma small_open (t : ℝ) : IsOpen (small t) := isOpen_Ioo

lemma small_mem (t : ℝ) : t ∈ small t := by
  change t - 1/3 < t ∧ t < t+1/3
  constructor <;> linarith

lemma small_dist {r s t : ℝ} (hs : s ∈ small r) (ht : t ∈ small r) : |s-t| < 1 := by
  exact abs_lt.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩

lemma raw_pair (a b : X) : raw (pair a b) = edgeVal a b := rfl

noncomputable def coc : Cocycles X ℚ 1 :=
  ⟨raw, by
    rintro (_ | ⟨i,t⟩)
    · refine ⟨tail ∅ 1,tail_open _ _,trivial,fun s hs => ?_⟩
      rw [delta_two]
      simp only [raw_pair, edge_tail _ (hs _) (hs _), sub_zero, add_zero]
    · refine ⟨pt i '' small t,pt_open _ _ (small_open _),⟨t,small_mem _,rfl⟩,fun s hs => ?_⟩
      obtain ⟨a,ha,ha'⟩ := hs 0
      obtain ⟨b,hb,hb'⟩ := hs 1
      obtain ⟨d,hd,hd'⟩ := hs 2
      rw [delta_two, ← ha', ← hb', ← hd']
      simp only [raw_pair, edge_near _ _ _ (small_dist ha hb),
        edge_near _ _ _ (small_dist ha hd), edge_near _ _ _ (small_dist hb hd)]
      ring⟩

def action (g : G) : ContinuousMap X X := ⟨fun x => g • x, continuous_const_smul g⟩

abbrev Y := Quotient (MulAction.orbitRel G X)

def orbit : ContinuousMap X Y :=
  ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩

lemma orbit_act (g : G) (x : X) : orbit (g • x) = orbit x := by
  apply Quotient.sound
  exact ⟨g, rfl⟩

noncomputable def cls : AlexanderSpanier X ℚ 1 := Quot.mk _ coc

lemma cls_fixed (g : G) : pullback (action g) ℚ 1 cls = cls := by
  apply Quot.sound
  apply (boundary_pair _ _).mpr
  refine ⟨fun x => primitive (g • x) - primitive x, ?_⟩
  rintro (_ | ⟨i,t⟩)
  · refine ⟨tail {g} 1, tail_open _ _,trivial, ?_⟩
    have hg : ∀ x ∈ tail {g} 1, g • x = x := by
      rintro (_ | ⟨i,t⟩) hx
      · rfl
      · have h : char i g = 1 := (char_eq i g).mpr (hx.1 g (Finset.mem_singleton_self g))
        change g • pt i t = pt i t
        simp [act_pt,motion,h]
    intro a ha b hb
    change edgeVal (g • a) (g • b) - edgeVal a b = _
    simp only [hg a ha,hg b hb,sub_self]
  · refine ⟨pt i '' small t, pt_open _ _ (small_open _),⟨t,small_mem _,rfl⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    change edgeVal (g • pt i a) (g • pt i b) - edgeVal (pt i a) (pt i b) = _
    rw [act_pt,act_pt,edge_near _ _ _ (by rw [motion_dist]; exact small_dist ha hb),
      edge_near _ _ _ (small_dist ha hb)]
    change (step (motion g i b) - step (motion g i a)) - (step b - step a) =
      (step (motion g i b) - step b) - (step (motion g i a) - step a)
    ring

lemma pair_map {S T : Type*} (f : S → T) (x y : S) :
    (fun j => f (pair x y j)) = pair (f x) (f y) := by
  funext j
  fin_cases j <;> rfl

lemma primitive_even (d : Cocycles Y ℚ 1) (b : X → ℚ)
    (hb : localEq (fun x y => edgeVal x y - d.val (pair (orbit x) (orbit y))) b)
    (i : I) (t : ℝ) :
    step t - b (pt i t) = step (-t) - b (pt i (-t)) := by
  obtain ⟨g,hg⟩ := exists_flip i
  have he (s : ℝ) : orbit (pt i (-s)) = orbit (pt i s) := by
    rw [← hg s, orbit_act]
  let q (s : ℝ) := (step s - b (pt i s)) - (step (-s) - b (pt i (-s)))
  have hq : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro s
    obtain ⟨U,hU,hs,h⟩ := hb (pt i s)
    obtain ⟨V,hV,hs',h'⟩ := hb (pt i (-s))
    let W := (pt i ⁻¹' U) ∩ ((fun t : ℝ => pt i (-t)) ⁻¹' V) ∩ small s
    refine ⟨W, ((hU.preimage (pt_cont i)).inter
      (hV.preimage ((pt_cont i).comp continuous_neg))).inter (small_open _),
      ⟨⟨hs,hs'⟩,small_mem _⟩, ?_⟩
    intro a ha
    have hu := h (pt i s) hs (pt i a) ha.1.1
    have hv := h' (pt i (-s)) hs' (pt i (-a)) ha.1.2
    have hab := small_dist (small_mem s) ha.2
    have hab' : |(-s)-(-a)| < 1 := by
      rwa [show (-s)-(-a) = -(s-a) by ring, abs_neg]
    dsimp only at hu hv
    rw [edge_near _ _ _ hab] at hu
    rw [edge_near _ _ _ hab', he s, he a] at hv
    dsimp [q]
    linarith
  have := hq.apply_eq_of_preconnectedSpace t 0
  have hzero : q 0 = 0 := by simp [q]
  rw [hzero] at this
  exact sub_eq_zero.mp this

lemma cls_not_range : cls ∉ Set.range (pullback orbit ℚ 1) := by
  rintro ⟨a,ha⟩
  induction a using Quot.ind with
  | mk d =>
    have hh := exact_pair _ _ ha.symm
    obtain ⟨b,hb⟩ := (boundary_pair _ _).mp hh
    have h : localEq (fun x y => edgeVal x y - d.val (pair (orbit x) (orbit y))) b := by
      simpa only [cls, coc, raw_pair, pullback, pair_map] using hb
    obtain ⟨U,hU,hn,hUeq⟩ := h none
    obtain ⟨F,r,hr⟩ := hU.2 hn
    obtain ⟨i,hi⟩ := good_exists F
    obtain ⟨g,hg⟩ := exists_flip i
    let t := max r 1 + 1
    have ht : 1 < t := by dsimp [t]; linarith [le_max_right r (1 : ℝ)]
    have hrt : r < t := by dsimp [t]; linarith [le_max_left r (1 : ℝ)]
    have ht0 : 0 ≤ t := by linarith
    have hta : r < |t| := by rwa [abs_of_nonneg ht0]
    have htb : r < |-t| := by rwa [abs_neg]
    have hx := hr i hi t hta
    have hy := hr i hi (-t) htb
    have hxy := hUeq _ hx _ hy
    have hxx := hUeq _ hx _ hx
    have hx' : pt i t ∈ tail F 1 := ⟨hi,by rwa [abs_of_nonneg ht0]⟩
    have hy' : pt i (-t) ∈ tail F 1 := ⟨hi,by rwa [abs_neg,abs_of_nonneg ht0]⟩
    have horb : orbit (pt i (-t)) = orbit (pt i t) := by rw [← hg t, orbit_act]
    dsimp only at hxy hxx
    rw [edge_tail F hx' hy',horb] at hxy
    rw [edge_tail F hx' hx'] at hxx
    have he := primitive_even d b h i t
    have hnt : -t < 0 := by linarith
    simp only [step, if_neg (not_lt_of_ge ht0), if_pos hnt] at he
    linarith

universe u v w

instance : TotallyDisconnectedSpace (ULift.{u} G) :=
  ⟨(Homeomorph.ulift : ULift.{u} G ≃ₜ G).isEmbedding.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance : ParacompactSpace (ULift.{v} X) :=
  (Homeomorph.ulift : ULift.{v} X ≃ₜ X).paracompactSpace_iff.mpr inferInstance

instance : ContinuousSMul (ULift.{u} G) (ULift.{v} X) where
  continuous_smul :=
    Homeomorph.ulift.symm.continuous.comp
      (continuous_smul.comp (Homeomorph.ulift.continuous.prodMap Homeomorph.ulift.continuous))

instance : CharZero (ULift.{w} ℚ) where
  cast_injective := fun a b h => Nat.cast_injective
    (by simpa only [map_natCast] using congrArg (ULift.ringEquiv : ULift.{w} ℚ ≃+* ℚ) h)

def upMap {T : Type*} [TopologicalSpace T] : ContinuousMap T (ULift.{v} T) :=
  ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩

def downMap {T : Type*} [TopologicalSpace T] : ContinuousMap (ULift.{v} T) T :=
  ⟨ULift.down, Homeomorph.ulift.continuous⟩

lemma map_cob {S T K L : Type*} [Ring K] [Ring L] (f : S → T) (φ : K →+* L)
    (n : ℕ) (c : (Fin (n+1) → T) → K) (t : Fin (n+2) → S) :
    coboundary n (fun a => φ (c (fun i => f (a i)))) t =
      φ (coboundary n c (fun i => f (t i))) := by
  simp [coboundary, map_sum, map_mul, map_pow]

lemma map_zeroLoc {S T K L : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [Ring K] [Ring L] (f : ContinuousMap S T) (φ : K →+* L)
    {m : ℕ} (a : (Fin m → T) → K) (h : locallyZero a) :
    locallyZero (fun t : Fin m → S => φ (a (fun i => f (t i)))) := by
  intro x
  obtain ⟨U,hU,hx,hh⟩ := h (f x)
  exact ⟨f ⁻¹' U,hU.preimage f.continuous,hx,
    fun t ht => by
      change φ (a (fun i => f (t i))) = 0
      rw [hh _ ht,map_zero]⟩

def coeffMap {S T K L : Type*} [TopologicalSpace S] [TopologicalSpace T] [Ring K] [Ring L]
    (f : ContinuousMap S T) (φ : K →+* L) :
    AlexanderSpanier T K 1 → AlexanderSpanier S L 1 := by
  let cMap (a : Cocycles T K 1) : Cocycles S L 1 :=
    ⟨fun t => φ (a.val (fun i => f (t i))), by
      have he := funext (map_cob f φ 1 a.val)
      rw [he]
      exact map_zeroLoc f φ _ a.property⟩
  apply Quot.lift (fun a => Quot.mk _ (cMap a))
  intro a d h
  apply Quot.sound
  obtain ⟨b,hb⟩ := h
  refine ⟨fun t => φ (b (fun i => f (t i))), ?_⟩
  simpa only [cMap, map_cob, map_sub] using map_zeroLoc f φ _ hb

abbrev LX := ULift.{v} X
abbrev LG := ULift.{u} G
abbrev LK := ULift.{w} ℚ
abbrev LY := Quotient (MulAction.orbitRel LG.{u} LX.{v})

def liftOrbit : ContinuousMap LX.{v} (LY.{u,v}) :=
  ⟨Quotient.mk (MulAction.orbitRel LG LX), continuous_quotient_mk'⟩

def liftAction (g : LG.{u}) : ContinuousMap LX.{v} LX.{v} :=
  ⟨fun x => g • x, continuous_const_smul g⟩

lemma up_respects (a b : X) (h : (MulAction.orbitRel G X).r a b) :
    (MulAction.orbitRel LG.{u} LX.{v}).r (ULift.up a) (ULift.up b) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨ULift.up g, congrArg ULift.up hg⟩

def liftQ : ContinuousMap Y (LY.{u,v}) :=
  ⟨Quotient.map ULift.up up_respects,
    continuous_def.mpr fun U hU =>
      hU.preimage (liftOrbit.continuous.comp (upMap : ContinuousMap X LX.{v}).continuous)⟩

noncomputable def liftCls : AlexanderSpanier LX.{v} LK.{w} 1 :=
  coeffMap downMap ULift.ringEquiv.symm.toRingHom cls

lemma lift_fixed (g : LG.{u}) :
    pullback (liftAction g : ContinuousMap LX.{v} LX.{v}) LK.{w} 1 liftCls = liftCls := by
  have hh := congrArg (coeffMap (downMap : ContinuousMap LX.{v} X)
    (ULift.ringEquiv.symm.toRingHom : ℚ →+* LK.{w})) (cls_fixed g.down)
  exact hh

lemma lift_not_range :
    liftCls ∉ Set.range (pullback (liftOrbit : ContinuousMap LX.{v} LY.{u,v}) LK.{w} 1) := by
  rintro ⟨a,ha⟩
  let lower := coeffMap (upMap : ContinuousMap X LX.{v})
    (ULift.ringEquiv.toRingHom : LK.{w} →+* ℚ)
  have hc : lower liftCls = cls := rfl
  have hh := congrArg lower ha
  have he (d : AlexanderSpanier LY.{u,v} LK.{w} 1) :
      lower (pullback liftOrbit LK.{w} 1 d) =
        pullback orbit ℚ 1 (coeffMap liftQ ULift.ringEquiv.toRingHom d) := by
    induction d using Quot.ind
    rfl
  rw [hc,he] at hh
  exact cls_not_range ⟨_,hh⟩

end OrbitExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306209.main) := by
  intro h
  have hh := (h OrbitExample.LG OrbitExample.LX OrbitExample.LK 1).2
  change Set.range (pullback OrbitExample.liftOrbit OrbitExample.LK 1) =
    {c | ∀ g, pullback (OrbitExample.liftAction g) OrbitExample.LK 1 c = c} at hh
  apply OrbitExample.lift_not_range
  rw [hh]
  exact OrbitExample.lift_fixed
