import OMAStatements.S_mo_375449
import Mathlib

open OMA.S_mo_375449
open scoped BigOperators Topology
open Filter

namespace OMA.Mo375449

universe u

variable {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
  [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
  {n : ℕ} {K : TypedGSimplicialComplex G Y T n}

private theorem mem_pos (a : GeomRealization K) (y : Y) :
    y ∈ a.supp ↔ 0 < a.val y := by
  refine ⟨a.pos_of_mem y, fun h => ?_⟩
  by_contra hn
  rw [a.zero_of_not_mem y hn] at h
  exact (lt_irrefl 0) h

private theorem geom_ext {a b : GeomRealization K} (hb : a.base = b.base)
    (hv : a.val = b.val) : a = b := by
  have hs : a.supp = b.supp := by
    ext y
    rw [mem_pos, mem_pos, hv]
  cases a
  cases b
  cases hb
  cases hv
  cases hs
  rfl

private theorem continuous_geom {X : Type*} [TopologicalSpace X]
    (f : X → GeomRealization K) :
    Continuous f ↔ Continuous (GeomRealization.base ∘ f) ∧
      ∀ U : LocalPatch K.p, Continuous (patchWeight U ∘ f) := by
  simp only [continuous_iff_le_induced]
  change _ ≤ TopologicalSpace.induced f
      (TopologicalSpace.induced GeomRealization.base inferInstance ⊓
        ⨅ U : LocalPatch K.p, TopologicalSpace.induced (patchWeight U) inferInstance) ↔ _
  rw [induced_inf, le_inf_iff, induced_iInf, le_iInf_iff]
  simp only [induced_compose]

private theorem cont_base : Continuous (GeomRealization.base : GeomRealization K → Obj) :=
  ((continuous_geom id).mp continuous_id).1

private theorem cont_patch (U : LocalPatch K.p) : Continuous (patchWeight U) :=
  ((continuous_geom id).mp continuous_id).2 U

private theorem patch_single (U : LocalPatch K.p) (a : GeomRealization K)
    {y : Y} (hy : y ∈ a.supp) (hU : y ∈ U.carrier) : patchWeight U a = a.val y := by
  classical
  unfold patchWeight
  rw [Finset.sum_eq_single y]
  · simp [hU]
  · intro z hz hzy
    have hn : z ∉ U.carrier := fun hzU => hzy
      (U.injOn hzU hU ((a.supp_fiber z hz).trans (a.supp_fiber y hy).symm))
    simp [hn]
  · exact fun hn => (hn hy).elim

private theorem patch_pos (U : LocalPatch K.p) (a : GeomRealization K) :
    0 < patchWeight U a ↔ ∃ y ∈ a.supp, y ∈ U.carrier := by
  classical
  constructor
  · intro h
    by_contra! hn
    have hz : patchWeight U a = 0 := by
      unfold patchWeight
      exact Finset.sum_eq_zero fun y hy => if_neg (hn y hy)
    linarith
  · rintro ⟨y, hy, hU⟩
    rw [patch_single U a hy hU]
    exact a.pos_of_mem y hy

private def restrictPatch (U : LocalPatch K.p) {A : Set Y}
    (hA : IsClopen A) : LocalPatch K.p where
  carrier := U.carrier ∩ A
  isCompact_carrier := U.isCompact_carrier.inter_right hA.isClosed
  isOpen_carrier := U.isOpen_carrier.inter hA.isOpen
  isOpen_image := by
    have hc : IsClosed (K.p '' (U.carrier ∩ Aᶜ)) :=
      ((U.isCompact_carrier.inter_right hA.compl.isClosed).image K.continuous_p).isClosed
    have heq : K.p '' (U.carrier ∩ A) = (K.p '' U.carrier) \ (K.p '' (U.carrier ∩ Aᶜ)) := by
      ext b
      constructor
      · rintro ⟨y, ⟨hyU, hyA⟩, rfl⟩
        refine ⟨⟨y, hyU, rfl⟩, ?_⟩
        rintro ⟨z, ⟨hzU, hzA⟩, hzp⟩
        have hyz : y = z := U.injOn hyU hzU hzp.symm
        exact hzA (hyz ▸ hyA)
      · rintro ⟨⟨y, hyU, rfl⟩, hn⟩
        refine ⟨y, ⟨hyU, ?_⟩, rfl⟩
        by_contra hyA
        exact hn ⟨y, ⟨hyU, hyA⟩, rfl⟩
    rw [heq]
    exact U.isOpen_image.sdiff hc
  injOn := U.injOn.mono Set.inter_subset_left

private theorem clopen_type (t : T) : IsClopen (K.typeMap ⁻¹' ({t} : Set T)) :=
  ⟨(isClosed_discrete {t}).preimage K.continuous_typeMap,
    (isOpen_discrete {t}).preimage K.continuous_typeMap⟩

private theorem act_congr {g g' : Mor} (hg : g = g') {y z : Y} (h : y = z)
    (hy : K.p y = G.src g) (hz : K.p z = G.src g') :
    K.act g y hy = K.act g' z hz := by
  subst g'
  subst z
  rfl

private def back (g : Mor) (z : Y) (hz : K.p z = G.rng g) : Y :=
  K.act (G.inv g) z (hz.trans (G.src_inv g).symm)

private theorem back_src (g : Mor) (z : Y) (hz : K.p z = G.rng g) :
    K.p (back (K := K) g z hz) = G.src g :=
  (K.p_act (G.inv g) z _).trans (G.rng_inv g)

private theorem back_act (g : Mor) (y : Y) (hy : K.p y = G.src g) :
    back (K := K) g (K.act g y hy) (K.p_act g y hy) = y :=
  K.act_inv g y hy

private theorem act_back (g : Mor) (z : Y) (hz : K.p z = G.rng g) :
    K.act g (back (K := K) g z hz) (back_src g z hz) = z :=
  (act_congr (G.inv_inv g).symm rfl _ _).trans (K.act_inv (G.inv g) z _)

private theorem act_inj {g : Mor} {y z : Y} (hy : K.p y = G.src g)
    (hz : K.p z = G.src g) (he : K.act g y hy = K.act g z hz) : y = z :=
  (back_act g y hy).symm.trans ((act_congr rfl he _ _).trans (back_act g z hz))

private theorem gAct_existsUnique (g : Mor) (a : GeomRealization K) (ha : a.base = G.src g) :
    ∃! b : GeomRealization K, IsGAct K g a b := by
  classical
  have hf : ∀ y ∈ a.supp, K.p y = G.src g := fun y hy => (a.supp_fiber y hy).trans ha
  obtain ⟨s, hs, hsf, hmem⟩ := K.simplex_act g a.supp a.supp_mem hf
  let v : Y → ℝ := fun z => if hz : K.p z = G.rng g then a.val (back g z hz) else 0
  have hv (y : Y) (hy : K.p y = G.src g) : v (K.act g y hy) = a.val y := by
    simp only [v, dif_pos (K.p_act g y hy), back_act]
  have hb (z : Y) (hz : K.p z = G.rng g) : back (K := K) g z hz ∈ a.supp ↔ z ∈ s := by
    simpa only [act_back] using hmem (back g z hz) (back_src g z hz)
  let b : GeomRealization K :=
    { val := v
      supp := s
      base := G.rng g
      supp_mem := hs
      supp_fiber := hsf
      pos_of_mem := by
        intro z hz
        simpa only [v, dif_pos (hsf z hz)] using
          a.pos_of_mem _ ((hb z (hsf z hz)).mpr hz)
      zero_of_not_mem := by
        intro z hz
        by_cases he : K.p z = G.rng g
        · simpa only [v, dif_pos he] using a.zero_of_not_mem _ (mt (hb z he).mp hz)
        · exact dif_neg he
      sum_eq_one := by
        rw [← a.sum_eq_one]
        symm
        refine Finset.sum_bij (fun y hy => K.act g y (hf y hy)) ?_ ?_ ?_ ?_
        · exact fun y hy => (hmem y (hf y hy)).mp hy
        · exact fun y hy z hz => act_inj (hf y hy) (hf z hz)
        · intro z hz
          exact ⟨back g z (hsf z hz), (hb z (hsf z hz)).mpr hz, act_back g z (hsf z hz)⟩
        · exact fun y hy => (hv y (hf y hy)).symm }
  refine ⟨b, ⟨ha, rfl, hv⟩, ?_⟩
  rintro c ⟨_, hc, hcv⟩
  refine geom_ext (b := b) hc (funext fun z => ?_)
  by_cases hz : K.p z = G.rng g
  · change c.val z = v z
    calc
      c.val z = c.val (K.act g (back g z hz) (back_src g z hz)) :=
        congrArg c.val (act_back g z hz).symm
      _ = a.val (back g z hz) := hcv _ _
      _ = v z := by simp only [v, dif_pos hz]
  · exact (c.zero_of_not_mem z (fun h => hz ((c.supp_fiber z h).trans hc))).trans
      ((dif_neg hz : v z = 0)).symm

private theorem gAct_mem {g : Mor} {a b : GeomRealization K}
    (h : IsGAct K g a b) {y : Y} (hy : K.p y = G.src g) :
    y ∈ a.supp ↔ K.act g y hy ∈ b.supp := by
  rw [mem_pos, mem_pos, h.2.2 y hy]

private theorem gAct_back_mem {g : Mor} {a b : GeomRealization K}
    (h : IsGAct K g a b) {z : Y} (hz : K.p z = G.rng g) (hm : z ∈ b.supp) :
    back (K := K) g z hz ∈ a.supp := by
  apply (gAct_mem h (back_src g z hz)).mpr
  rwa [act_back]

private theorem gAct_card {g : Mor} {a b : GeomRealization K}
    (h : IsGAct K g a b) : b.supp.card = a.supp.card := by
  symm
  refine Finset.card_bij (fun y hy => K.act g y ((a.supp_fiber y hy).trans h.1)) ?_ ?_ ?_
  · exact fun y hy => (gAct_mem h _).mp hy
  · exact fun _ _ _ _ => act_inj _ _
  · intro z hz
    have he := (b.supp_fiber z hz).trans h.2.1
    exact ⟨back g z he, gAct_back_mem h he hz, act_back g z he⟩

private theorem closed_skeleton (j : ℕ) : IsClosed (skeleton K j) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro a ha
  change ¬ a.supp.card ≤ j + 1 at ha
  choose U hU using K.local_patch
  let V : Y → LocalPatch K.p := fun y => restrictPatch (K := K) (U y) (clopen_type (K := K) (K.typeMap y))
  let W : Set (GeomRealization K) := ⋂ y ∈ a.supp, {b | 0 < patchWeight (V y) b}
  refine ⟨W, ?_, ?_, ?_⟩
  · intro b hb
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hb
    have hex (y : Y) (hy : y ∈ a.supp) : ∃ z ∈ b.supp, K.typeMap z = K.typeMap y := by
      obtain ⟨z, hz, hzV⟩ := (patch_pos (V y) b).mp (hb y hy)
      exact ⟨z, hz, hzV.2⟩
    choose f hf using hex
    have hcard : a.supp.card ≤ b.supp.card := by
      refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ a.supp then f y hy else y) ?_ ?_
      · intro y hy
        change y ∈ a.supp at hy
        change (if h : y ∈ a.supp then f y h else y) ∈ b.supp
        rw [dif_pos hy]
        exact (hf y hy).1
      · intro y hy z hz he
        change y ∈ a.supp at hy
        change z ∈ a.supp at hz
        simp only [dif_pos hy, dif_pos hz] at he
        exact K.typeMap_inj a.supp a.supp_mem hy hz
          ((hf y hy).2.symm.trans ((congrArg K.typeMap he).trans (hf z hz).2))
    change ¬ b.supp.card ≤ j + 1
    omega
  · exact isOpen_biInter_finset (s := a.supp)
      (fun y _ => isOpen_lt continuous_const (cont_patch (V y)))
  · simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun y hy => (patch_pos (V y) a).mpr ⟨y, hy, hU y, rfl⟩

private theorem exact_card {j : ℕ} {a : GeomRealization K} (ha : a ∈ stratum K j) :
    a.supp.card = j + 1 := by
  cases j with
  | zero =>
    change a.supp.card ≤ 0 + 1 at ha
    have := Finset.card_pos.mpr (K.simplex_nonempty _ a.supp_mem)
    omega
  | succ j =>
    change a.supp.card ≤ j + 1 + 1 ∧ ¬ a.supp.card ≤ j + 1 at ha
    omega

private theorem stratum_of_card {j : ℕ} {a : GeomRealization K}
    (h : a.supp.card = j + 1) : a ∈ stratum K j := by
  cases j with
  | zero => exact h.le
  | succ j =>
    change a.supp.card ≤ j + 1 + 1 ∧ ¬ a.supp.card ≤ j + 1
    omega

section OrderedTypes

variable [LinearOrder T]

private theorem types_card (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k) :
    (a.supp.image K.typeMap).card = k :=
  (Finset.card_image_of_injOn (K.typeMap_inj a.supp a.supp_mem)).trans h

private noncomputable def supportTypes (a : GeomRealization K) :
    (a.supp : Type u) ≃ (a.supp.image K.typeMap : Type u) :=
  Equiv.ofBijective
    (fun y => ⟨K.typeMap y, Finset.mem_image_of_mem _ y.2⟩) (by
      constructor
      · intro y z he
        exact Subtype.ext (K.typeMap_inj a.supp a.supp_mem y.2 z.2
          (congrArg Subtype.val he))
      · rintro ⟨t, ht⟩
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ht
        exact ⟨⟨y, hy⟩, Subtype.ext he⟩)

private noncomputable def verts (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k) :
    Fin k ≃ (a.supp : Type u) :=
  ((a.supp.image K.typeMap).orderIsoOfFin (types_card a h)).toEquiv.trans
    (supportTypes a).symm

private theorem type_vert (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k) (i : Fin k) :
    K.typeMap (verts a h i).1 = ((a.supp.image K.typeMap).orderIsoOfFin (types_card a h) i).1 :=
  congrArg Subtype.val ((supportTypes a).apply_symm_apply _)

private theorem ordered_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ} (he : s = t)
    (hs : s.card = k) (ht : t.card = k) (i : Fin k) :
    (s.orderIsoOfFin hs i).1 = (t.orderIsoOfFin ht i).1 := by
  subst t
  rfl

private theorem type_vert_eq {a b : GeomRealization K} {k : ℕ}
    (ha : a.supp.card = k) (hb : b.supp.card = k)
    (he : a.supp.image K.typeMap = b.supp.image K.typeMap) (i : Fin k) :
    K.typeMap (verts a ha i).1 = K.typeMap (verts b hb i).1 := by
  rw [type_vert, type_vert]
  exact ordered_congr he _ _ i

private theorem vert_eq {a b : GeomRealization K} {k : ℕ}
    (ha : a.supp.card = k) (hb : b.supp.card = k) (he : a.supp = b.supp) (i : Fin k) :
    (verts a ha i).1 = (verts b hb i).1 := by
  apply K.typeMap_inj b.supp b.supp_mem (he ▸ (verts a ha i).2) (verts b hb i).2
  exact type_vert_eq ha hb (congrArg (fun s => s.image K.typeMap) he) i

private theorem sum_verts (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k) (f : Y → ℝ) :
    (∑ i : Fin k, f (verts a h i).1) = ∑ y ∈ a.supp, f y := by
  refine Finset.sum_bij (fun i _ => (verts a h i).1) ?_ ?_ ?_ ?_
  · exact fun i _ => (verts a h i).2
  · exact fun i _ l _ he => (verts a h).injective (Subtype.ext he)
  · intro y hy
    obtain ⟨i, hi⟩ := (verts a h).surjective ⟨y, hy⟩
    exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  · intros
    rfl

private theorem eventually_verts {X : Type*} [TopologicalSpace X] {k : ℕ}
    (a : X → GeomRealization K) (h : ∀ x, (a x).supp.card = k) (x₀ : X)
    (hc : Continuous a) (V : Fin k → LocalPatch K.p)
    (hV : ∀ i, (verts (a x₀) (h x₀) i).1 ∈ (V i).carrier) :
    ∀ᶠ x in 𝓝 x₀, ∀ i, (verts (a x) (h x) i).1 ∈ (V i).carrier := by
  classical
  let W : Fin k → LocalPatch K.p := fun i =>
    restrictPatch (K := K) (V i) (clopen_type (K := K) (K.typeMap (verts (a x₀) (h x₀) i).1))
  let N : Set X := ⋂ i : Fin k, {x | 0 < patchWeight (W i) (a x)}
  have ho : IsOpen N := isOpen_iInter_of_finite
    (fun i : Fin k => isOpen_lt continuous_const ((cont_patch (W i)).comp hc))
  have hm : x₀ ∈ N := Set.mem_iInter.mpr fun i =>
    (patch_pos (W i) (a x₀)).mpr
      ⟨(verts (a x₀) (h x₀) i).1, (verts (a x₀) (h x₀) i).2, hV i, rfl⟩
  filter_upwards [ho.mem_nhds hm] with x hx
  have hex (i : Fin k) : ∃ y ∈ (a x).supp, y ∈ (W i).carrier :=
    (patch_pos (W i) (a x)).mp (Set.mem_iInter.mp hx i)
  choose y hy hyW using hex
  have htype (i : Fin k) : K.typeMap (y i) = K.typeMap (verts (a x₀) (h x₀) i).1 :=
    (hyW i).2
  have he : (a x₀).supp.image K.typeMap = (a x).supp.image K.typeMap := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i, hi⟩ := (verts (a x₀) (h x₀)).surjective ⟨z, hz⟩
      have hi' : (verts (a x₀) (h x₀) i).1 = z := congrArg Subtype.val hi
      rw [← hi', ← htype i]
      exact Finset.mem_image_of_mem _ (hy i)
    · rw [types_card _ (h x), types_card _ (h x₀)]
  intro i
  have hv : y i = (verts (a x) (h x) i).1 :=
    K.typeMap_inj (a x).supp (a x).supp_mem (hy i) (verts (a x) (h x) i).2
      ((htype i).trans (type_vert_eq (h x₀) (h x) he i))
  exact hv ▸ (hyW i).1

private theorem eventually_mem {X : Type*} [TopologicalSpace X] {k : ℕ}
    (a : X → GeomRealization K) (h : ∀ x, (a x).supp.card = k) (x₀ : X)
    (hc : Continuous a) (U : LocalPatch K.p) :
    ∀ᶠ x in 𝓝 x₀, ∀ i,
      (verts (a x) (h x) i).1 ∈ U.carrier ↔ (verts (a x₀) (h x₀) i).1 ∈ U.carrier := by
  classical
  have hu : IsClopen U.carrier := ⟨U.isCompact_carrier.isClosed, U.isOpen_carrier⟩
  have hp (i : Fin k) : ∃ V : LocalPatch K.p, (verts (a x₀) (h x₀) i).1 ∈ V.carrier ∧
      ∀ y ∈ V.carrier, y ∈ U.carrier ↔ (verts (a x₀) (h x₀) i).1 ∈ U.carrier := by
    obtain ⟨V, hV⟩ := K.local_patch (verts (a x₀) (h x₀) i).1
    by_cases hi : (verts (a x₀) (h x₀) i).1 ∈ U.carrier
    · exact ⟨restrictPatch V hu, ⟨hV, hi⟩, fun y hy => iff_of_true hy.2 hi⟩
    · exact ⟨restrictPatch V hu.compl, ⟨hV, hi⟩, fun y hy => iff_of_false hy.2 hi⟩
  choose V hV hside using hp
  filter_upwards [eventually_verts a h x₀ hc V hV] with x hx i
  exact hside i _ (hx i)

private noncomputable def reweight (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k)
    (t : Fin k → ℝ) (hp : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) : GeomRealization K := by
  classical
  refine
    { val := fun y => if hy : y ∈ a.supp then t ((verts a h).symm ⟨y, hy⟩) else 0
      supp := a.supp
      base := a.base
      supp_mem := a.supp_mem
      supp_fiber := a.supp_fiber
      pos_of_mem := ?_
      zero_of_not_mem := fun _ hy => dif_neg hy
      sum_eq_one := ?_ }
  · intro y hy
    rw [dif_pos hy]
    exact hp _
  · rw [← sum_verts a h]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hs
    rw [dif_pos (verts a h i).2]
    exact congrArg t ((verts a h).symm_apply_apply i)

private theorem reweight_at (a : GeomRealization K) {k : ℕ} (h : a.supp.card = k)
    (t : Fin k → ℝ) (hp : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (i : Fin k) :
    (reweight a h t hp hs).val (verts a h i).1 = t i := by
  classical
  change (if hi : (verts a h i).1 ∈ a.supp then
      t ((verts a h).symm ⟨(verts a h i).1, hi⟩) else 0) = t i
  rw [dif_pos (verts a h i).2]
  exact congrArg t ((verts a h).symm_apply_apply i)

private theorem patch_reweight (U : LocalPatch K.p) (a : GeomRealization K)
    {k : ℕ} (h : a.supp.card = k) (t : Fin k → ℝ) (hp : ∀ i, 0 < t i)
    (hs : ∑ i, t i = 1) :
    patchWeight U (reweight a h t hp hs) =
      (letI := Classical.decPred (· ∈ U.carrier)
       ∑ i : Fin k, if (verts a h i).1 ∈ U.carrier then t i else 0) := by
  classical
  unfold patchWeight
  change (∑ y ∈ a.supp, if y ∈ U.carrier then (reweight a h t hp hs).val y else 0) = _
  rw [← sum_verts a h]
  simp only [reweight_at]

private theorem uniform_pos (j : ℕ) : 0 < ((j + 1 : ℕ) : ℝ)⁻¹ := by
  positivity

private theorem uniform_sum (j : ℕ) : (∑ _ : Fin (j + 1), ((j + 1 : ℕ) : ℝ)⁻¹) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

private noncomputable def bary {j : ℕ} (a : GeomRealization K) (h : a.supp.card = j + 1) :
    Barycenters K j := by
  refine ⟨reweight a h (fun _ => ((j + 1 : ℕ) : ℝ)⁻¹)
    (fun _ => uniform_pos j) (uniform_sum j), h, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := (verts a h).surjective ⟨y, hy⟩
  have he : (verts a h i).1 = y := congrArg Subtype.val hi
  rw [← he]
  exact reweight_at a h _ (fun _ => uniform_pos j) (uniform_sum j) i

private noncomputable def coords {j : ℕ} (a : stratum K j) : OpenSimplex j :=
  ⟨fun i => a.1.val (verts a.1 (exact_card a.2) i).1,
    fun i => a.1.pos_of_mem _ (verts a.1 (exact_card a.2) i).2,
    (sum_verts a.1 (exact_card a.2) a.1.val).trans a.1.sum_eq_one⟩

private noncomputable def fromProduct {j : ℕ} (p : OpenSimplex j × Barycenters K j) :
    stratum K j :=
  ⟨reweight p.2.1 p.2.2.1 p.1.1 p.1.2.1 p.1.2.2, stratum_of_card p.2.2.1⟩

private theorem from_to {j : ℕ} (a : stratum K j) :
    fromProduct (coords a, bary a.1 (exact_card a.2)) = a := by
  apply Subtype.ext
  refine geom_ext (show (fromProduct (coords a, bary a.1 (exact_card a.2))).1.base = a.1.base from rfl) ?_
  funext y
  let b := bary a.1 (exact_card a.2)
  change (reweight b.1 b.2.1 (coords a).1 (coords a).2.1 (coords a).2.2).val y = a.1.val y
  by_cases hy : y ∈ b.1.supp
  · obtain ⟨i, hi⟩ := (verts b.1 b.2.1).surjective ⟨y, hy⟩
    have hi' : (verts b.1 b.2.1 i).1 = y := congrArg Subtype.val hi
    rw [← hi', reweight_at]
    change a.1.val (verts a.1 (exact_card a.2) i).1 = _
    rw [vert_eq (exact_card a.2) b.2.1 (show a.1.supp = b.1.supp from rfl)]
  · exact ((reweight b.1 b.2.1 _ _ _).zero_of_not_mem y hy).trans
      (a.1.zero_of_not_mem y hy).symm

private theorem to_from {j : ℕ} (p : OpenSimplex j × Barycenters K j) :
    (coords (fromProduct p), bary (fromProduct p).1 (exact_card (fromProduct p).2)) = p := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change (fromProduct p).1.val (verts (fromProduct p).1 (exact_card (fromProduct p).2) i).1 = p.1.1 i
    rw [vert_eq (exact_card (fromProduct p).2) p.2.2.1 (show (fromProduct p).1.supp = p.2.1.supp from rfl)]
    exact reweight_at p.2.1 p.2.2.1 p.1.1 p.1.2.1 p.1.2.2 i
  · apply Subtype.ext
    let b := bary (fromProduct p).1 (exact_card (fromProduct p).2)
    refine geom_ext (show b.1.base = p.2.1.base from rfl) (funext fun y => ?_)
    by_cases hy : y ∈ b.1.supp
    · exact (b.2.2 y hy).trans (p.2.2.2 y hy).symm
    · exact (b.1.zero_of_not_mem y hy).trans (p.2.1.zero_of_not_mem y hy).symm

private theorem continuous_reweight {X : Type*} [TopologicalSpace X] {k : ℕ}
    (a : X → GeomRealization K) (h : ∀ x, (a x).supp.card = k) (hc : Continuous a)
    (t : X → Fin k → ℝ) (hp : ∀ x i, 0 < t x i) (hs : ∀ x, ∑ i, t x i = 1)
    (ht : ∀ i, Continuous fun x => t x i) :
    Continuous fun x => reweight (a x) (h x) (t x) (hp x) (hs x) := by
  classical
  apply (continuous_geom _).mpr
  refine ⟨?_, fun U => ?_⟩
  · change Continuous (GeomRealization.base ∘ a)
    exact cont_base.comp hc
  rw [continuous_iff_continuousAt]
  intro x₀
  let f : X → ℝ := fun x =>
    ∑ i : Fin k, if (verts (a x₀) (h x₀) i).1 ∈ U.carrier then t x i else 0
  have hf : Continuous f := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    by_cases hi : (verts (a x₀) (h x₀) i).1 ∈ U.carrier
    · simpa only [if_pos hi] using ht i
    · simp only [if_neg hi]
      exact continuous_const
  apply hf.continuousAt.congr
  filter_upwards [eventually_mem a h x₀ hc U] with x hx
  change f x = patchWeight U (reweight (a x) (h x) (t x) (hp x) (hs x))
  rw [patch_reweight]
  exact Finset.sum_congr rfl fun i _ => by simp only [hx i]

private theorem continuous_coords (j : ℕ) : Continuous (coords (K := K) (j := j)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro x₀
  let a : stratum K j → GeomRealization K := Subtype.val
  have h (x : stratum K j) : (a x).supp.card = j + 1 := exact_card x.2
  have hex (l : Fin (j + 1)) : ∃ U : LocalPatch K.p, (verts (a x₀) (h x₀) l).1 ∈ U.carrier :=
    K.local_patch _
  choose V hV using hex
  have hc : Continuous a := continuous_subtype_val
  apply ((cont_patch (V i)).comp hc).continuousAt.congr
  filter_upwards [eventually_verts a h x₀ hc V hV] with x hx
  exact patch_single (V i) (a x) (verts (a x) (h x) i).2 (hx i)

private theorem continuous_bary (j : ℕ) :
    Continuous (fun x : stratum K j => bary x.1 (exact_card x.2)) := by
  apply continuous_induced_rng.mpr
  exact continuous_reweight (fun x : stratum K j => x.1) (fun x => exact_card x.2)
    continuous_subtype_val (fun _ _ => ((j + 1 : ℕ) : ℝ)⁻¹)
    (fun _ _ => uniform_pos j) (fun _ => uniform_sum j) (fun _ => continuous_const)

private theorem continuous_from (j : ℕ) : Continuous (fromProduct (K := K) (j := j)) := by
  apply continuous_induced_rng.mpr
  exact continuous_reweight (fun p : OpenSimplex j × Barycenters K j => p.2.1)
    (fun p => p.2.2.1) (continuous_subtype_val.comp continuous_snd)
    (fun p => p.1.1) (fun p => p.1.2.1) (fun p => p.1.2.2)
    (fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

private noncomputable def phi (j : ℕ) : stratum K j ≃ₜ OpenSimplex j × Barycenters K j where
  toFun := fun a => (coords a, bary a.1 (exact_card a.2))
  invFun := fromProduct
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := (continuous_coords j).prodMk (continuous_bary j)
  continuous_invFun := continuous_from j

private theorem phi_equivariant {j : ℕ} (g : Mor) (a b : stratum K j)
    (h : IsGAct K g a.1 b.1) :
    (phi j b).1 = (phi j a).1 ∧ IsGAct K g (phi j a).2.1 (phi j b).2.1 := by
  have ha := exact_card a.2
  have hb := exact_card b.2
  have he : a.1.supp.image K.typeMap = b.1.supp.image K.typeMap := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      have hyp := (a.1.supp_fiber y hy).trans h.1
      exact Finset.mem_image.mpr
        ⟨K.act g y hyp, (gAct_mem h hyp).mp hy, K.typeMap_inv g y hyp⟩
    · rw [types_card _ hb, types_card _ ha]
  constructor
  · change coords b = coords a
    apply Subtype.ext
    funext i
    change b.1.val (verts b.1 hb i).1 = a.1.val (verts a.1 ha i).1
    have hyp := (a.1.supp_fiber _ (verts a.1 ha i).2).trans h.1
    have hv : K.act g (verts a.1 ha i).1 hyp = (verts b.1 hb i).1 :=
      K.typeMap_inj b.1.supp b.1.supp_mem ((gAct_mem h hyp).mp (verts a.1 ha i).2)
        (verts b.1 hb i).2 ((K.typeMap_inv g _ hyp).trans (type_vert_eq ha hb he i))
    rw [← hv]
    exact h.2.2 _ hyp
  · change IsGAct K g (bary a.1 ha).1 (bary b.1 hb).1
    refine ⟨h.1, h.2.1, fun y hy => ?_⟩
    by_cases hm : y ∈ a.1.supp
    · exact ((bary b.1 hb).2.2 _ ((gAct_mem h hy).mp hm)).trans
        ((bary a.1 ha).2.2 y hm).symm
    · exact ((bary b.1 hb).1.zero_of_not_mem _ (mt (gAct_mem h hy).mpr hm)).trans
        ((bary a.1 ha).1.zero_of_not_mem y hm).symm

end OrderedTypes

end OMA.Mo375449

theorem OMA.solution : type_of% @OMA.S_mo_375449.main := by
  intro Obj Mor Y T _ _ _ G _ _ _ _ n K
  refine ⟨OMA.Mo375449.gAct_existsUnique, ?_, ?_, OMA.Mo375449.closed_skeleton, ?_,
    fun _ _ h => OMA.Mo375449.exact_card h, ?_⟩
  · intro j a ha
    change a.supp.card ≤ j + 1 at ha
    change a.supp.card ≤ j + 1 + 1
    omega
  · ext a
    simp only [Set.mem_univ, iff_true]
    exact K.simplex_card_le a.supp a.supp_mem
  · intro j g a b h ha
    change b.supp.card ≤ j + 1
    rw [OMA.Mo375449.gAct_card h]
    exact ha
  · intro j _
    classical
    let : LinearOrder T := linearOrderOfSTO WellOrderingRel
    exact ⟨OMA.Mo375449.phi j, OMA.Mo375449.phi_equivariant⟩
