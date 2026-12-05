import OMAStatements.S_mo_18752

open OMA.S_mo_18752
open Set Topology

namespace Arrangement18752

abbrev E := Fin 4 → ℝ
def Z : Set ℝ := range (fun k : ℤ => (k : ℝ))
def space : Set E := ({p : E | p 2 ∈ Z ∧ p 3 ∈ Z} ∪ {p : E | p 0 ∈ Z ∧ p 3 ∈ Z} ∪
  {p : E | p 1 ∈ Z ∧ p 2 ∈ Z} ∪ {p : E | p 0 ∈ Z ∧ p 1 ∈ Z})ᶜ
abbrev X := ↥space
abbrev Idx := Bool × ℤ × ℤ

def a (b : Bool) : Fin 4 := if b then 1 else 0
def b (t : Bool) : Fin 4 := if t then 3 else 2
def box (i : Idx) : Set E := (fun p : E => p (a i.1)) ⁻¹' Ioo (i.2.1 : ℝ) (i.2.1 + 1) ∩
  (fun p : E => p (b i.1)) ⁻¹' Ioo (i.2.2 : ℝ) (i.2.2 + 1)

lemma int_box {x : ℝ} {k : ℤ} (h : x ∈ Ioo (k : ℝ) (k + 1)) : x ∉ Z := by
  rintro ⟨j, rfl⟩
  change (k : ℝ) < (j : ℝ) ∧ (j : ℝ) < (k : ℝ) + 1 at h
  have h₁ : k < j := by exact_mod_cast h.1
  have h₂ : j < k + 1 := by exact_mod_cast h.2
  omega

lemma has_int_box {x : ℝ} (h : x ∉ Z) : ∃ k : ℤ, x ∈ Ioo (k : ℝ) (k + 1) := by
  refine ⟨⌊x⌋, lt_of_le_of_ne (Int.floor_le x) ?_, Int.lt_floor_add_one x⟩
  exact fun e => h ⟨_, e⟩

lemma box_sub (i : Idx) : box i ⊆ space := by
  rcases i with ⟨t, k, l⟩
  intro p hp
  rcases hp with ⟨hp, hq⟩
  have h := int_box hp
  have h' := int_box hq
  cases t <;> change p _ ∉ Z at h <;> change p _ ∉ Z at h' <;>
    simp [a, b] at h h' <;> change ¬ (((_ ∨ _) ∨ _) ∨ _) <;> simp only [mem_ofPred_eq] <;> tauto

lemma box_cover (x : X) : ∃ i, (x : E) ∈ box i := by
  have h := x.property
  change ¬ ((((x.val 2 ∈ Z ∧ x.val 3 ∈ Z) ∨ (x.val 0 ∈ Z ∧ x.val 3 ∈ Z)) ∨
    (x.val 1 ∈ Z ∧ x.val 2 ∈ Z)) ∨ (x.val 0 ∈ Z ∧ x.val 1 ∈ Z)) at h
  have h' : (x.val 0 ∉ Z ∧ x.val 2 ∉ Z) ∨ (x.val 1 ∉ Z ∧ x.val 3 ∉ Z) := by tauto
  rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨k,hk⟩ := has_int_box h₁
    obtain ⟨l,hl⟩ := has_int_box h₂
    exact ⟨(false,k,l), hk, hl⟩
  · obtain ⟨k,hk⟩ := has_int_box h₁
    obtain ⟨l,hl⟩ := has_int_box h₂
    exact ⟨(true,k,l), hk, hl⟩

lemma box_open (i : Idx) : IsOpen (box i) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage (continuous_apply _))

lemma box_conv (i : Idx) : Convex ℝ (box i) :=
  ((convex_Ioo _ _).linear_preimage (LinearMap.proj _)).inter
    ((convex_Ioo _ _).linear_preimage (LinearMap.proj _))

lemma equal_floor {x : ℝ} {k : ℤ} (h : x ∈ Ioo (k : ℝ) (k + 1)) : ⌊x⌋ = k := by
  exact (Int.floor_eq_iff).2 ⟨h.1.le, h.2⟩

lemma box_eq {i j : Idx} {p : E} (hi : p ∈ box i) (hj : p ∈ box j) (e : i.1 = j.1) :
    i = j := by
  rcases i with ⟨t,k,l⟩
  rcases j with ⟨s,m,n⟩
  change t = s at e
  subst s
  exact Prod.ext rfl (Prod.ext ((equal_floor hi.1).symm.trans (equal_floor hj.1))
    ((equal_floor hi.2).symm.trans (equal_floor hj.2)))

lemma box_two {i j k : Idx} {p : E} (hi : p ∈ box i) (hj : p ∈ box j)
    (hk : p ∈ box k) (hij : i ≠ j) : k = i ∨ k = j := by
  by_cases e : k.1 = i.1
  · exact Or.inl (box_eq hk hi e)
  · right
    apply box_eq hk hj
    have ne := fun h => hij (box_eq hi hj h)
    revert e ne
    generalize i.1 = u
    generalize j.1 = v
    generalize k.1 = w
    decide +revert

def Valid (r i : Idx) : List Idx → Prop
  | [] => i = r
  | j :: l => i.1 ≠ j.1 ∧ l.head? ≠ some i ∧ Valid r j l

abbrev Word (r i : Idx) := {l // Valid r i l}

def jump (i j : Idx) (l : List Idx) : List Idx :=
  if l.head? = some j then l.tail else i :: l

lemma jump_valid {r i j : Idx} {l : List Idx} (h : Valid r i l) (e : i.1 ≠ j.1) :
    Valid r j (jump i j l) := by
  cases l with
  | nil => simpa [jump, Valid, ne_comm] using And.intro e.symm h
  | cons k l =>
    by_cases q : k = j
    · subst k
      simpa [jump] using h.2.2
    · simpa [jump, q, Valid] using And.intro e.symm (And.intro q h)

lemma jump_inv {r i j : Idx} {l : List Idx} (h : Valid r i l) :
    jump j i (jump i j l) = l := by
  cases l with
  | nil => simp [jump]
  | cons k l =>
    have hn := h.2.1
    by_cases q : k = j
    · subst k
      simp [jump, hn]
    · simp [jump, q]

def U (i : Idx) : Set X := Subtype.val ⁻¹' box i

lemma U_open (i : Idx) : IsOpen (U i) := (box_open i).preimage continuous_subtype_val

structure Cover (r : Idx) where
  pt : X
  code : ∀ i, pt ∈ U i → Word r i
  agree : ∀ i j hi hj, i ≠ j → (code j hj).val = jump i j (code i hi).val

lemma Cover.ext_at {r i : Idx} {y z : Cover r} (h : y.pt = z.pt)
    (hy : y.pt ∈ U i) (hz : z.pt ∈ U i) (e : y.code i hy = z.code i hz) : y = z := by
  cases y with
  | mk p f hf =>
    cases z with
    | mk q g hg =>
      dsimp at h
      subst q
      suffices f = g by subst g; rfl
      funext j hj
      by_cases hj' : i = j
      · subst j
        exact e
      · apply Subtype.ext
        exact (hf i j hy hj hj').trans ((congrArg (jump i j ∘ Subtype.val) e).trans
          (hg i j hz hj hj').symm)

def putCode {r i : Idx} (w : Word r i) (j : Idx) (h : i = j ∨ i.1 ≠ j.1) : Word r j :=
  if e : i = j then e ▸ w else ⟨jump i j w.val, jump_valid w.property (h.resolve_left e)⟩

@[simp] lemma putCode_self {r i : Idx} (w : Word r i) (h : i = i ∨ i.1 ≠ i.1) :
    putCode w i h = w := by simp [putCode]

lemma putCode_ne {r i j : Idx} (w : Word r i) (h : i.1 ≠ j.1)
    (e : i = j ∨ i.1 ≠ j.1) : (putCode w j e).val = jump i j w.val := by
  have hn : i ≠ j := fun q => h (congrArg Prod.fst q)
  simp [putCode, hn]

lemma compatible {i j : Idx} {p : E} (hi : p ∈ box i) (hj : p ∈ box j) :
    i = j ∨ i.1 ≠ j.1 := by
  by_cases e : i.1 = j.1
  · exact Or.inl (box_eq hi hj e)
  · exact Or.inr e

def sheet {r i : Idx} (w : Word r i) (x : U i) : Cover r where
  pt := x.val
  code := fun j hj => putCode w j (compatible x.property hj)
  agree := by
    intro j k hj hk e
    by_cases q : i = j
    · subst j
      rw [putCode_self, putCode_ne _ ((compatible x.property hk).resolve_left e)]
    · have h := box_two x.property hj hk q
      rcases h with h | h
      · subst k
        rw [putCode_self, putCode_ne _ ((compatible x.property hj).resolve_left q), jump_inv w.property]
      · exact (e h.symm).elim

instance coverTop (r : Idx) : TopologicalSpace (Cover r) :=
  ⨆ w : Σ i, Word r i, TopologicalSpace.coinduced (sheet w.2) inferInstance

lemma sheet_cont {r i : Idx} (w : Word r i) : Continuous (sheet w) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun v : Σ j, Word r j =>
    TopologicalSpace.coinduced (sheet v.2) inferInstance) ⟨i,w⟩)

lemma pt_cont (r : Idx) : Continuous (Cover.pt (r := r)) := by
  apply continuous_iSup_dom.mpr
  intro w
  exact continuous_coinduced_dom.mpr continuous_subtype_val

def layer {r i : Idx} (w : Word r i) : Set (Cover r) := range (sheet w)

lemma mem_layer {r i : Idx} {w : Word r i} {y : Cover r} :
    y ∈ layer w ↔ ∃ h : y.pt ∈ U i, y.code i h = w := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.property, putCode_self w (Or.inl rfl)⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨y.pt,h⟩, Cover.ext_at rfl h h ((putCode_self w (Or.inl rfl)).trans e.symm)⟩

lemma layer_open {r i : Idx} (w : Word r i) : IsOpen (layer w) := by
  apply isOpen_iSup_iff.mpr
  rintro ⟨j,v⟩
  change IsOpen ((sheet v) ⁻¹' layer w)
  by_cases q : j = i ∨ j.1 ≠ i.1
  · by_cases e : putCode v i q = w
    · convert (U_open i).preimage (continuous_subtype_val : Continuous ((↑) : U j → X)) using 1
      ext x
      simp [mem_layer, sheet, e]
    · have he : (sheet v) ⁻¹' layer w = ∅ := by
        ext x
        simp [mem_layer, sheet, e]
      rw [he]
      exact isOpen_empty
  · have he : (sheet v) ⁻¹' layer w = ∅ := by
      ext x
      simp only [mem_preimage, mem_layer, mem_empty_iff_false, iff_false]
      rintro ⟨h, _⟩
      exact q (compatible x.property h)
    rw [he]
    exact isOpen_empty

instance wordTop (r i : Idx) : TopologicalSpace (Word r i) := ⊥

instance wordDisc (r i : Idx) : DiscreteTopology (Word r i) := ⟨rfl⟩

noncomputable def chart {r : Idx} (i : Idx) :
    ↥(Cover.pt (r := r) ⁻¹' U i) ≃ₜ U i × Word r i := by
  refine
    { toFun := fun y => (⟨y.val.pt,y.property⟩, y.val.code i y.property)
      invFun := fun z => ⟨sheet z.2 z.1,z.1.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro y
    apply Subtype.ext
    exact Cover.ext_at (y := sheet (y.val.code i y.property) ⟨y.val.pt,y.property⟩)
      (z := y.val) rfl y.property y.property (putCode_self _ (Or.inl rfl))
  · intro z
    exact Prod.ext rfl (putCode_self _ (Or.inl rfl))
  · apply Continuous.prodMk
    · exact ((pt_cont r).comp continuous_subtype_val).subtype_mk _
    · apply continuous_def.mpr
      intro s hs
      have hh : (fun y : ↥(Cover.pt (r := r) ⁻¹' U i) => y.val.code i y.property) ⁻¹' s =
          ⋃ w ∈ s, Subtype.val ⁻¹' layer w := by
        ext y
        constructor
        · intro hy
          exact mem_iUnion.mpr ⟨y.val.code i y.property, mem_iUnion.mpr
            ⟨hy, mem_layer.mpr ⟨y.property,rfl⟩⟩⟩
        · intro hy
          rcases mem_iUnion.mp hy with ⟨w, hw⟩
          rcases mem_iUnion.mp hw with ⟨hw, hy⟩
          obtain ⟨h, e⟩ := mem_layer.mp hy
          change y.val.code i y.property ∈ s
          rw [show y.val.code i y.property = w from e]
          exact hw
      rw [hh]
      exact isOpen_iUnion (fun w => isOpen_iUnion (fun _ => (layer_open w).preimage continuous_subtype_val))
  · apply Continuous.subtype_mk
    exact continuous_prod_of_discrete_right.mpr sheet_cont

lemma cover_isCovering (r : Idx) : IsCoveringMap (Cover.pt (r := r)) := by
  intro x
  obtain ⟨i,hi⟩ := box_cover x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Word r i)
  exact ⟨inferInstance, U i, hi, U_open i, (U_open i).preimage (pt_cont r), chart i, fun y => show y.val.pt = y.val.pt from rfl⟩

abbrev Node (r : Idx) := Σ i, Word r i

def root (r : Idx) : Node r := ⟨r, ⟨[], rfl⟩⟩
def depth {r : Idx} (w : Node r) : ℕ := w.2.val.length

def parent {r : Idx} (w : Node r) : Node r :=
  match w with
  | ⟨_, ⟨[], _⟩⟩ => w
  | ⟨_, ⟨j :: l, h⟩⟩ => ⟨j, ⟨l, h.2.2⟩⟩

lemma depth_zero {r : Idx} {w : Node r} (h : depth w = 0) : w = root r := by
  rcases w with ⟨i,⟨l,hl⟩⟩
  cases l with
  | nil => cases (show i = r from hl); rfl
  | cons j l => simp [depth] at h

lemma parent_info {r : Idx} {w : Node r} (h : 0 < depth w) :
    depth (parent w) + 1 = depth w ∧ w.1.1 ≠ (parent w).1.1 := by
  rcases w with ⟨i,⟨l,hl⟩⟩
  cases l with
  | nil => simp [depth] at h
  | cons j l => exact ⟨rfl, hl.1⟩

lemma layers_adj {r : Idx} {w v : Node r} {y : Cover r} (hw : y ∈ layer w.2)
    (hv : y ∈ layer v.2) : w = v ∨ v = parent w ∨ w = parent v := by
  obtain ⟨hi, ei⟩ := mem_layer.mp hw
  obtain ⟨hj, ej⟩ := mem_layer.mp hv
  rcases w with ⟨i,⟨l,hl⟩⟩
  rcases v with ⟨j,⟨m,hm⟩⟩
  by_cases e : i = j
  · subst j
    left
    cases ei.symm.trans ej
    rfl
  · have eq := y.agree i j hi hj e
    rw [ei,ej] at eq
    change m = jump i j l at eq
    subst m
    by_cases q : l.head? = some j
    · right; left
      cases l with
      | nil => simp at q
      | cons k l =>
        have hkj : k = j := by simpa using q
        subst k
        simp [jump, parent]
    · right; right
      simp only [jump, if_neg q]
      rfl

lemma point_layers {r : Idx} (y : Cover r) : ∃ w : Node r, y ∈ layer w.2 := by
  obtain ⟨i,hi⟩ := box_cover y.pt
  exact ⟨⟨i,y.code i hi⟩, mem_layer.mpr ⟨hi,rfl⟩⟩

lemma compact_clip {D : Type*} [TopologicalSpace D] {S : Set D} (hS : IsCompact S)
    {f : D → ℝ} (hf : Continuous f) {k : ℤ} (h : MapsTo f S (Ioo (k : ℝ) (k + 1))) :
    ∃ u v : ℝ, (k : ℝ) < u ∧ u ≤ v ∧ v < (k : ℝ) + 1 ∧ MapsTo f S (Icc u v) := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hs hf.continuousOn
    obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn hs hf.continuousOn
    exact ⟨f x, f y, (h hx).1, hmin hy, (h hy).2, fun z hz => ⟨hmin hz,hmax hz⟩⟩
  · refine ⟨(k : ℝ) + 1/2, (k : ℝ) + 1/2, by linarith, le_rfl, by linarith, ?_⟩
    exact fun z hz => (hs ⟨z,hz⟩).elim

lemma clamp_box {D : Type*} [TopologicalSpace D] {A B : Set D} (hc : IsCompact (A ∩ B))
    {f : D → E} (hf : Continuous f) {i j : Idx} (hij : i.1 ≠ j.1)
    (hi : MapsTo f A (box i)) (hj : MapsTo f (A ∩ B) (box j)) :
    ∃ g : D → E, Continuous g ∧ MapsTo g A (box i ∩ box j) ∧ EqOn g f (A ∩ B) := by
  obtain ⟨u,v,hu,huv,hv,h₁⟩ := compact_clip hc ((continuous_apply (a j.1)).comp hf)
    (fun x hx => (hj hx).1)
  obtain ⟨s,t,hs,hst,ht,h₂⟩ := compact_clip hc ((continuous_apply (b j.1)).comp hf)
    (fun x hx => (hj hx).2)
  let g (x : D) (c : Fin 4) :=
    if c = a j.1 then max u (min v (f x c))
    else if c = b j.1 then max s (min t (f x c)) else f x c
  have ab : a j.1 ≠ b j.1 := by cases j.1 <;> decide
  have dis : a i.1 ≠ a j.1 ∧ a i.1 ≠ b j.1 ∧ b i.1 ≠ a j.1 ∧ b i.1 ≠ b j.1 := by
    revert hij
    generalize i.1 = p
    generalize j.1 = q
    decide +revert
  refine ⟨g, continuous_pi ?_, ?_, ?_⟩
  · intro c
    dsimp [g]
    split_ifs <;> fun_prop
  · intro x hx
    refine ⟨⟨?_,?_⟩, ?_, ?_⟩
    · simpa [g, dis.1, dis.2.1] using (hi hx).1
    · simpa [g, dis.2.2.1, dis.2.2.2] using (hi hx).2
    · change g x (a j.1) ∈ Ioo _ _
      simp only [g, if_pos rfl]
      exact ⟨hu.trans_le (le_max_left _ _),
        (max_le huv (min_le_left _ _)).trans_lt hv⟩
    · change g x (b j.1) ∈ Ioo _ _
      simp only [g, Ne.symm ab, if_false, if_true]
      exact ⟨hs.trans_le (le_max_left _ _),
        (max_le hst (min_le_left _ _)).trans_lt ht⟩
  · intro x hx
    funext c
    by_cases h : c = a j.1
    · subst c
      have h' : f x (a j.1) ∈ Icc u v := h₁ hx
      simp [g, min_eq_right h'.2, max_eq_right h'.1]
    · by_cases h' : c = b j.1
      · subst c
        have h'' : f x (b j.1) ∈ Icc s t := h₂ hx
        simp [g, h, min_eq_right h''.2, max_eq_right h''.1]
      · simp [g,h,h']

open scoped unitInterval

def mix (t : I) (x y : E) : E := (1 - (t : ℝ)) • x + (t : ℝ) • y

lemma mix_mem {s : Set E} (hc : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (t : I) : mix t x y ∈ s :=
  hc hx hy (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)

@[simp] lemma mix_zero (x y : E) : mix 0 x y = x := by simp [mix]
@[simp] lemma mix_one (x y : E) : mix 1 x y = y := by simp [mix]
@[simp] lemma mix_same (t : I) (x : E) : mix t x x = x := by
  rw [mix, ← add_smul, sub_add_cancel, one_smul]

structure Assignment {D : Type*} [TopologicalSpace D] (r : Idx) (K : Set D) (f : C(D,X)) where
  S : Finset (Node r)
  C : Node r → Set D
  closed : ∀ w, IsClosed (C w)
  outside : ∀ w ∉ S, C w = ∅
  covers : ∀ x, ∃ w ∈ S, x ∈ C w
  inside : ∀ w x, x ∈ C w → (f x).val ∈ box w.1
  adjacent : ∀ w v x, x ∈ C w → x ∈ C v → w = v ∨ v = parent w ∨ w = parent v
  base : K ⊆ C (root r)

def weight {D : Type*} [TopologicalSpace D] {r : Idx} {K : Set D} {f : C(D,X)}
    (d : Assignment r K f) : ℕ := ∑ w ∈ d.S, (depth w + 1)

set_option maxHeartbeats 800000 in
lemma collapse_leaf {D : Type*} [TopologicalSpace D] [CompactSpace D] {r : Idx}
    {K : Set D} {f : C(D,X)} (d : Assignment r K f) {w : Node r} (hw : w ∈ d.S)
    (hpos : 0 < depth w) (hmax : ∀ v ∈ d.S, depth v ≤ depth w) :
    ∃ (g : C(D,X)) (e : Assignment r K g), weight e < weight d ∧ f.HomotopicRel g K := by
  classical
  let p := parent w
  have hp := parent_info hpos
  change depth p + 1 = depth w ∧ w.1.1 ≠ p.1.1 at hp
  have pn : p ≠ w := fun eq => by rw [← eq] at hp; omega
  have wn : w ≠ root r := fun eq => by subst w; exact (Nat.lt_irrefl 0 hpos)
  let A := d.C w
  let B := ⋃ v ∈ d.S.erase w, d.C v
  have hA : IsClosed A := d.closed w
  have hB : IsClosed B := isClosed_biUnion_finset (fun v _ => d.closed v)
  have both : ∀ x ∈ A ∩ B, x ∈ d.C p := by
    intro x hx
    rcases mem_iUnion.mp hx.2 with ⟨v,hv⟩
    rcases mem_iUnion.mp hv with ⟨hv,hxv⟩
    have hv' := Finset.mem_erase.mp hv
    rcases d.adjacent w v x hx.1 hxv with e | e | e
    · exact (hv'.1 e.symm).elim
    · simpa [e, p] using hxv
    · have hq := hmax v hv'.2
      have hvpos : 0 < depth v := by
        by_contra hn
        have ee := depth_zero (show depth v = 0 by omega)
        subst v
        have ew : w = root r := e
        exact wn ew
      have hpar := (parent_info hvpos).1
      rw [← e] at hpar
      omega
  have total : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    obtain ⟨v,hv,hx⟩ := d.covers x
    by_cases q : v = w
    · subst v; exact Or.inl hx
    · exact Or.inr (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨q,hv⟩,hx⟩⟩)
  have baseB : K ⊆ B := by
    intro x hx
    have hr : root r ∈ d.S := by
      by_contra hn
      have hC := d.base hx
      rw [d.outside _ hn] at hC
      exact hC
    exact mem_iUnion.mpr ⟨root r, mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨wn.symm,hr⟩, d.base hx⟩⟩
  let F : D → E := fun x => (f x).val
  have hF : Continuous F := continuous_subtype_val.comp f.continuous
  obtain ⟨l,hl,hlbox,hle⟩ := clamp_box (hA.inter hB).isCompact hF hp.2
    (fun x hx => d.inside w x hx) (fun x hx => d.inside p x (both x hx))
  let H (z : I × D) : E := if z.2 ∈ A then mix z.1 (F z.2) (l z.2) else F z.2
  have onA (t : I) (x : D) (hx : x ∈ A) : H (t,x) = mix t (F x) (l x) := if_pos hx
  have onB (t : I) (x : D) (hx : x ∈ B) : H (t,x) = F x := by
    by_cases q : x ∈ A
    · rw [onA t x q, hle (show x ∈ A ∩ B from ⟨q,hx⟩), mix_same]
    · exact if_neg q
  have hH : Continuous H := by
    rw [← continuousOn_univ]
    have hu : (Prod.snd ⁻¹' A : Set (I × D)) ∪ Prod.snd ⁻¹' B = univ := by
      ext z
      exact iff_true_intro (total z.2)
    rw [← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage continuous_snd) (hB.preimage continuous_snd)
    · have hc : Continuous (fun z : I × D => mix z.1 (F z.2) (l z.2)) := by
        unfold mix
        fun_prop
      exact hc.continuousOn.congr (fun z hz => onA z.1 z.2 hz)
    · exact (hF.comp continuous_snd).continuousOn.congr (fun z hz => onB z.1 z.2 hz)
  have hX (z : I × D) : H z ∈ space := by
    rcases total z.2 with h | h
    · rw [onA z.1 z.2 h]
      exact box_sub w.1 (mix_mem (box_conv w.1) (d.inside w z.2 h) (hlbox h).1 z.1)
    · rw [onB z.1 z.2 h]
      exact (f z.2).property
  let G : C(I × D,X) := ⟨fun z => ⟨H z,hX z⟩, hH.subtype_mk _⟩
  let g : C(D,X) := ⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have gA (x : D) (hx : x ∈ A) : (g x).val = l x := by
    change H (1,x) = l x
    rw [onA 1 x hx, mix_one]
  have gB (x : D) (hx : x ∈ B) : (g x).val = (f x).val := onB 1 x hx
  let S' := insert p (d.S.erase w)
  let C' (v : Node r) := if v = w then ∅ else if v = p then d.C p ∪ A else d.C v
  have cp : C' p = d.C p ∪ A := by simp [C',pn]
  have cn (v : Node r) (hv : v ≠ w) (hvp : v ≠ p) : C' v = d.C v := by simp [C',hv,hvp]
  have old_to_new (v : Node r) (hv : v ≠ w) : d.C v ⊆ C' v := by
    by_cases q : v = p
    · subst v; rw [cp]; exact subset_union_left
    · rw [cn v hv q]
  have otherB (v : Node r) (hv : v ≠ w) : d.C v ⊆ B := by
    intro x hx
    by_cases hm : v ∈ d.S
    · exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hv,hm⟩,hx⟩⟩
    · rw [d.outside v hm] at hx
      exact hx.elim
  let e : Assignment r K g :=
    { S := S'
      C := C'
      closed := by
        intro v
        unfold C'
        split_ifs
        · exact isClosed_empty
        · exact (d.closed p).union hA
        · exact d.closed v
      outside := by
        intro v hv
        by_cases q : v = w
        · simp [C',q]
        · have hv' : v ≠ p ∧ v ∉ d.S.erase w := by simpa [S'] using hv
          rw [cn v q hv'.1, d.outside]
          exact fun h => hv'.2 (Finset.mem_erase.mpr ⟨q,h⟩)
      covers := by
        intro x
        obtain ⟨v,hv,hx⟩ := d.covers x
        by_cases q : v = w
        · subst v
          exact ⟨p,Finset.mem_insert_self _ _, by rw [cp]; exact Or.inr hx⟩
        · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨q,hv⟩),old_to_new v q hx⟩
      inside := by
        intro v x hx
        by_cases q : v = w
        · simp [C',q] at hx
        by_cases q' : v = p
        · subst v
          rw [cp] at hx
          rcases hx with hx | hx
          · rw [gB x (otherB p pn hx)]
            exact d.inside p x hx
          · rw [gA x hx]
            exact (hlbox hx).2
        · rw [cn v q q'] at hx
          rw [gB x (otherB v q hx)]
          exact d.inside v x hx
      adjacent := by
        intro v u x hx hy
        by_cases qv : v = w
        · simp [C',qv] at hx
        by_cases qu : u = w
        · simp [C',qu] at hy
        by_cases vp : v = p
        · subst v
          by_cases up : u = p
          · exact Or.inl up.symm
          · rw [cp] at hx
            rw [cn u qu up] at hy
            rcases hx with hx | hx
            · exact d.adjacent p u x hx hy
            · have h := both x ⟨hx,otherB u qu hy⟩
              exact d.adjacent p u x h hy
        · by_cases up : u = p
          · subst u
            rw [cn v qv vp] at hx
            rw [cp] at hy
            rcases hy with hy | hy
            · exact d.adjacent v p x hx hy
            · exact d.adjacent v p x hx (both x ⟨hy,otherB v qv hx⟩)
          · exact d.adjacent v u x ((cn v qv vp) ▸ hx) ((cn u qu up) ▸ hy)
      base := (d.base.trans (old_to_new _ wn.symm)) }
  refine ⟨g,e,?_,?_⟩
  · have hs := Finset.sum_erase_add d.S (fun v : Node r => depth v + 1) hw
    change (∑ v ∈ S', (depth v + 1)) < ∑ v ∈ d.S, (depth v + 1)
    by_cases hh : p ∈ d.S.erase w
    · rw [show S' = d.S.erase w from Finset.insert_eq_of_mem hh]
      omega
    · rw [Finset.sum_insert hh]
      have hp' := hp.1
      omega
  · refine ⟨⟨⟨G, ?_, fun _ => rfl⟩, ?_⟩⟩
    · intro x
      apply Subtype.ext
      change H (0,x) = F x
      rcases total x with h | h
      · rw [onA 0 x h, mix_zero]
      · exact onB 0 x h
    · intro t x hx
      exact Subtype.ext (onB t x (baseB hx))

set_option maxHeartbeats 500000 in
lemma finish_assignment {D : Type*} [TopologicalSpace D] [CompactSpace D] {r : Idx}
    {K : Set D} {f : C(D,X)} (d : Assignment r K f) (x : X) (hx : x.val ∈ box r)
    (hbase : ∀ z ∈ K, f z = x) : f.HomotopicRel (ContinuousMap.const D x) K := by
  classical
  generalize hm : weight d = m
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases hz : ∀ w ∈ d.S, depth w = 0
    · have hroot (z : D) : (f z).val ∈ box r := by
        obtain ⟨w,hw,hzw⟩ := d.covers z
        have e := depth_zero (hz w hw)
        exact d.inside (root r) z (e ▸ hzw)
      let H (z : I × D) := mix z.1 (f z.2).val x.val
      have hH : Continuous H := by unfold H mix; fun_prop
      have hmem (z : I × D) : H z ∈ space :=
        box_sub r (mix_mem (box_conv r) (hroot z.2) hx z.1)
      refine ⟨⟨⟨⟨fun z => ⟨H z,hmem z⟩,hH.subtype_mk _⟩, ?_, ?_⟩, ?_⟩⟩
      · intro z; exact Subtype.ext (mix_zero _ _)
      · intro z; exact Subtype.ext (mix_one _ _)
      · intro t z hz
        apply Subtype.ext
        change mix t (f z).val x.val = (f z).val
        rw [hbase z hz, mix_same]
    · push_neg at hz
      obtain ⟨v,hv,hvpos⟩ := hz
      obtain ⟨w,hw,hmax⟩ := d.S.exists_max_image depth ⟨v,hv⟩
      obtain ⟨g,e,he,hfg⟩ := collapse_leaf d hw (by have := hmax v hv; omega) hmax
      have hb (z : D) (hz : z ∈ K) : g z = x := by
        obtain ⟨H⟩ := hfg
        exact (H.toHomotopy.map_one_left z).symm.trans ((H.prop' 1 z hz).trans (hbase z hz))
      obtain ⟨H⟩ := hfg
      obtain ⟨J⟩ := ih (weight e) (hm ▸ he) e hb rfl
      exact ⟨H.trans J⟩

set_option maxHeartbeats 600000 in
lemma make_assignment {D : Type*} [MetricSpace D] [CompactSpace D] {r : Idx}
    {K : Set D} (hK : IsClosed K) (f : C(D,X)) (F : C(D,Cover r))
    (hf : Cover.pt ∘ F = f) (hroot : MapsTo F K (layer (root r).2)) :
    Nonempty (Assignment r K f) := by
  classical
  have H (x : D) : ∃ (w : Node r) (ε : ℝ), 0 < ε ∧
      Metric.ball x ε ⊆ F ⁻¹' layer w.2 := by
    obtain ⟨w,hw⟩ := point_layers (F x)
    obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp ((layer_open w.2).preimage F.continuous) x hw
    exact ⟨w,ε,hε,h⟩
  choose w ε hε hsub using H
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Metric.ball x (ε x / 2)) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [hε x])⟩)
  let C₀ (v : Node r) := ⋃ y ∈ T, if w y = v then Metric.closedBall y (ε y / 2) else ∅
  let C (v : Node r) := C₀ v ∪ (if v = root r then K else ∅)
  have hc (v : Node r) : MapsTo F (C v) (layer v.2) := by
    intro x hx
    rcases hx with hx | hx
    · rcases mem_iUnion.mp hx with ⟨y,hy⟩
      rcases mem_iUnion.mp hy with ⟨_,hy⟩
      by_cases e : w y = v
      · simp only [e, if_true] at hy
        rw [← e]
        exact hsub y (Metric.closedBall_subset_ball (by linarith [hε y]) hy)
      · simp [e] at hy
    · by_cases e : v = root r
      · subst v
        exact hroot (by simpa using hx)
      · simp [e] at hx
  refine ⟨{
    S := insert (root r) (T.image w)
    C := C
    closed := ?_
    outside := ?_
    covers := ?_
    inside := ?_
    adjacent := fun v u x hv hu => layers_adj (hc v hv) (hc u hu)
    base := ?_ }⟩
  · intro v
    apply IsClosed.union
    · apply isClosed_biUnion_finset
      intro y _
      split_ifs
      · exact Metric.isClosed_closedBall
      · exact isClosed_empty
    · split_ifs
      · exact hK
      · exact isClosed_empty
  · intro v hv
    have hh : v ≠ root r ∧ v ∉ T.image w := by simpa using hv
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with hx | hx
    · rcases mem_iUnion.mp hx with ⟨y,hy⟩
      rcases mem_iUnion.mp hy with ⟨hm,hy⟩
      have hn : w y ≠ v := fun e => hh.2 (Finset.mem_image.mpr ⟨y,hm,e⟩)
      simp [hn] at hy
    · simp [hh.1] at hx
  · intro x
    rcases mem_iUnion.mp (hT (mem_univ x)) with ⟨y,hy⟩
    rcases mem_iUnion.mp hy with ⟨hTy,hy⟩
    refine ⟨w y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hTy), Or.inl ?_⟩
    refine mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hTy,?_⟩⟩
    simp only [if_true]
    exact Metric.ball_subset_closedBall hy
  · intro v x hx
    obtain ⟨h,_⟩ := mem_layer.mp (hc v hx)
    exact (congrFun hf x) ▸ h
  · intro x hx
    exact Or.inr (by simpa using hx)

lemma box_meet (i j : Idx) (h : i.1 ≠ j.1) : (box i ∩ box j).Nonempty := by
  let p (c : Fin 4) : ℝ :=
    if c = a i.1 then (i.2.1 : ℝ) + 1/2 else if c = b i.1 then (i.2.2 : ℝ) + 1/2
    else if c = a j.1 then (j.2.1 : ℝ) + 1/2 else (j.2.2 : ℝ) + 1/2
  have e : b i.1 ≠ a i.1 ∧ a j.1 ≠ a i.1 ∧ a j.1 ≠ b i.1 ∧
      b j.1 ≠ a i.1 ∧ b j.1 ≠ b i.1 ∧ b j.1 ≠ a j.1 := by
    revert h
    generalize i.1 = u
    generalize j.1 = v
    decide +revert
  refine ⟨p,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change p (a i.1) ∈ Ioo _ _
    simp only [p, if_true, mem_Ioo]
    constructor <;> linarith
  · change p (b i.1) ∈ Ioo _ _
    simp only [p, e.1, if_false, if_true, mem_Ioo]
    constructor <;> linarith
  · change p (a j.1) ∈ Ioo _ _
    simp only [p, e.2.1, e.2.2.1, if_false, if_true, mem_Ioo]
    constructor <;> linarith
  · change p (b j.1) ∈ Ioo _ _
    simp only [p, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, if_false, mem_Ioo]
    constructor <;> linarith

lemma joined_box {i : Idx} {x y : E} (hx : x ∈ box i) (hy : y ∈ box i) :
    JoinedIn space x y :=
  (((box_conv i).isPathConnected ⟨x,hx⟩).joinedIn x hx y hy).mono (box_sub i)

lemma path_space : PathConnectedSpace X := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  obtain ⟨z,hz,_⟩ := box_meet (false,0,0) (true,0,0) (by decide)
  refine ⟨z,box_sub _ hz,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := box_cover ⟨x,hx⟩
  by_cases h : i.1 = true
  · obtain ⟨y,hy,hy'⟩ := box_meet (false,0,0) i (by simp [h])
    exact (joined_box hz hy).trans (joined_box hy' hi)
  · obtain ⟨y,hy,hy'⟩ := box_meet (true,0,0) i (by exact fun e => h e.symm)
    obtain ⟨v,hv,hv'⟩ := box_meet (false,0,0) (true,0,0) (by decide)
    exact ((joined_box hz hv).trans (joined_box hv' hy)).trans (joined_box hy' hi)

abbrev Cub (n : ℕ) := Fin n → I
def realCube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => unitInterval)

def cubeHomeo (n : ℕ) : Cub n ≃ₜ ↥(realCube n) where
  toFun := fun x => ⟨fun j => (x j).val, fun j _ => (x j).property⟩
  invFun := fun x j => ⟨x.val j, x.property j (mem_univ j)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).subtype_mk _
  continuous_invFun := continuous_pi fun j => ((continuous_apply j).comp continuous_subtype_val).subtype_mk _

lemma realCube_conv (n : ℕ) : Convex ℝ (realCube n) :=
  convex_pi (fun _ _ => convex_Icc _ _)

def cubeLine {n : ℕ} (x y : Cub n) : Path x y where
  toFun := fun t j => ⟨(1 - (t : ℝ)) * (x j : ℝ) + (t : ℝ) * (y j : ℝ),
    (convex_Icc (0 : ℝ) 1) (x j).property (y j).property
      (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)⟩
  continuous_toFun := continuous_pi fun j => Continuous.subtype_mk (by fun_prop) _
  source' := by funext j; apply Subtype.ext; simp
  target' := by funext j; apply Subtype.ext; simp

lemma cubeLine_fixed {n : ℕ} (x y : Cub n) (j : Fin n) (e : x j = y j) (t : I) :
    cubeLine x y t j = x j := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (x j : ℝ) + (t : ℝ) * (y j : ℝ) = (x j : ℝ)
  rw [← e]
  ring

lemma boundary_closed (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have h : Cube.boundary (Fin n) =
      ⋃ j : Fin n, {p : Cub n | p j = 0} ∪ {p : Cub n | p j = 1} := by
    ext p
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite (fun j => (isClosed_eq (continuous_apply j) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const))

lemma boundary_zero {n : ℕ} (hn : 2 ≤ n) : (fun _ : Fin n => (0 : I)) ∈ Cube.boundary (Fin n) :=
  ⟨⟨0,by omega⟩,Or.inl rfl⟩

lemma boundary_conn {n : ℕ} (hn : 2 ≤ n) : IsPreconnected (Cube.boundary (Fin n)) := by
  classical
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  let z : Cub n := fun _ => 0
  refine ⟨z,boundary_zero hn,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := hy
  let k : Fin n := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have kj : k ≠ j := by
    intro e
    have h := congrArg Fin.val e
    unfold k at h
    split_ifs at h with hj0
    · change 1 = j.val at h
      omega
    · change 0 = j.val at h
      omega
  let c : Cub n := fun l => if l = j then y j else 0
  have hc : c j = y j := by simp [c]
  have hc' : c k = 0 := by simp [c,kj]
  apply JoinedIn.trans (y := c)
  · refine ⟨cubeLine z c, fun t => ?_⟩
    exact ⟨k,Or.inl (cubeLine_fixed z c k hc'.symm t)⟩
  · refine ⟨cubeLine c y, fun t => ?_⟩
    exact ⟨j, by rw [cubeLine_fixed c y j hc t, hc]; exact hj⟩

set_option maxHeartbeats 600000 in
lemma loop_contract {n : ℕ} (hn : 2 ≤ n) {x : X} (l : ↥(GenLoop (Fin n) X x)) :
    l.val.HomotopicRel (ContinuousMap.const (Cub n) x) (Cube.boundary (Fin n)) := by
  let z : Cub n := fun _ => 0
  have hz : z ∈ Cube.boundary (Fin n) := boundary_zero hn
  obtain ⟨r,hr⟩ := box_cover x
  let e : Cover r := sheet (root r).2 ⟨x,hr⟩
  let : ContractibleSpace ↥(realCube n) := (realCube_conv n).contractibleSpace ⟨_, (cubeHomeo n z).property⟩
  let : ContractibleSpace (Cub n) := (cubeHomeo n).contractibleSpace
  let : SimplyConnectedSpace (Cub n) := SimplyConnectedSpace.ofContractible _
  let : LocallyPathConnectedSpace ↥(realCube n) := (realCube_conv n).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (Cub n) := (cubeHomeo n).symm.isQuotientMap.locallyPathConnectedSpace
  have he : e.pt = l.val z := (GenLoop.boundary l z hz).symm
  obtain ⟨F, ⟨hF,hproj⟩, _⟩ := (cover_isCovering r).existsUnique_continuousMap_lifts l.val z e he
  have hconst : EqOn F (fun _ => e) (Cube.boundary (Fin n)) := by
    apply (cover_isCovering r).eqOn_of_comp_eqOn (boundary_conn hn)
      F.continuous.continuousOn continuous_const.continuousOn _ hz hF
    intro y hy
    exact (congrFun hproj y).trans (GenLoop.boundary l y hy)
  have heL : e ∈ layer (root r).2 := ⟨⟨x,hr⟩,rfl⟩
  obtain ⟨d⟩ := make_assignment (boundary_closed n) l.val F hproj
    (fun y hy => by rw [hconst hy]; exact heL)
  exact finish_assignment d x hr (GenLoop.boundary l)

lemma higher (n : ℕ) (hn : 2 ≤ n) (x : X) : Subsingleton (HomotopyGroup.Pi n X x) := by
  have h (u : HomotopyGroup.Pi n X x) :
      u = Quotient.mk _ (GenLoop.const (N := Fin n) (x := x)) := by
    refine Quotient.inductionOn u ?_
    intro l
    exact Quotient.sound (loop_contract hn l)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

end Arrangement18752
theorem OMA.solution : type_of% @OMA.S_mo_18752.main := by
  exact ⟨Arrangement18752.path_space, Arrangement18752.higher⟩
