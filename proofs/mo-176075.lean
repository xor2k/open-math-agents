import OMAStatements.S_mo_176075

/-!
Constructs a Hausdorff Heisenberg-type topological group on (ℤ/2ℤ)^ℕ × (ℤ/2ℤ)^(ℕ) × ℤ/2ℤ
via the canonical evaluation pairing. The projection onto the first two factors is continuous
and conjugation-invariant, separating every non-central element from the identity, whereas
conjugating small basis elements in (ℤ/2ℤ)^ℕ by basis elements in (ℤ/2ℤ)^(ℕ) shows that
the nontrivial central element (0, 0, 1) belongs to K. Hence K = {1, (0, 0, 1)}, which is
strictly larger than {1} while meeting the open identity neighbourhood {z = 0} only at 1.
-/

namespace MO176075

def D2 : Type := ZMod 2

instance : CommRing D2 := inferInstanceAs (CommRing (ZMod 2))
instance : DecidableEq D2 := inferInstanceAs (DecidableEq (ZMod 2))
instance : Fintype D2 := inferInstanceAs (Fintype (ZMod 2))
instance : TopologicalSpace D2 := ⊥
instance : DiscreteTopology D2 := ⟨rfl⟩
instance : ContinuousAdd D2 := ⟨continuous_of_discreteTopology⟩
instance : ContinuousNeg D2 := ⟨continuous_of_discreteTopology⟩

lemma D2_add_self (a : D2) : a + a = 0 := by
  fin_cases a <;> decide

lemma D2_one_ne_zero : (1 : D2) ≠ 0 := by
  change (1 : ZMod 2) ≠ 0
  decide

abbrev X : Type := ℕ → D2

lemma X_add_self (x : X) : x + x = 0 := by
  funext n
  exact D2_add_self (x n)

def Y : Type := ℕ →₀ D2

noncomputable instance : AddCommGroup Y := inferInstanceAs (AddCommGroup (ℕ →₀ D2))
instance : TopologicalSpace Y := ⊥
instance : DiscreteTopology Y := ⟨rfl⟩
instance : ContinuousAdd Y := ⟨continuous_of_discreteTopology⟩

lemma Y_add_self (y : Y) : y + y = 0 := by
  let y' : ℕ →₀ D2 := y
  change y' + y' = 0
  exact Finsupp.ext fun n => D2_add_self (y' n)

noncomputable def pair (x : X) (y : Y) : D2 :=
  Finsupp.sum (y : ℕ →₀ D2) (fun n c => x n * c)

lemma pair_zero_left (y : Y) : pair 0 y = 0 := by
  simp [pair, Finsupp.sum]

lemma pair_zero_right (x : X) : pair x 0 = 0 := by
  change Finsupp.sum (0 : ℕ →₀ D2) (fun n c => x n * c) = 0
  exact Finsupp.sum_zero_index

lemma pair_add_left (x₁ x₂ : X) (y : Y) : pair (x₁ + x₂) y = pair x₁ y + pair x₂ y := by
  simp only [pair, Finsupp.sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair_add_right (x : X) (y₁ y₂ : Y) : pair x (y₁ + y₂) = pair x y₁ + pair x y₂ := by
  change Finsupp.sum ((y₁ : ℕ →₀ D2) + y₂) (fun n c => x n * c) =
    Finsupp.sum (y₁ : ℕ →₀ D2) (fun n c => x n * c) +
    Finsupp.sum (y₂ : ℕ →₀ D2) (fun n c => x n * c)
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma pair_single (x : X) (m : ℕ) :
    pair x ((Finsupp.single m (1 : D2) : ℕ →₀ D2) : Y) = x m := by
  change Finsupp.sum (Finsupp.single m (1 : D2)) (fun n c => x n * c) = x m
  rw [Finsupp.sum_single_index (mul_zero _), mul_one]

lemma continuous_pair : Continuous (fun p : X × Y => pair p.1 p.2) := by
  rw [continuous_def]
  intro T _
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hp
  let S : Set X := ⋂ n ∈ (y₀ : ℕ →₀ D2).support, (fun x : X => x n) ⁻¹' {x₀ n}
  have hS_open : IsOpen S := by
    refine isOpen_biInter_finset fun n _ => ?_
    exact (isOpen_discrete {x₀ n}).preimage (continuous_apply n)
  have hx₀S : x₀ ∈ S := by
    simp [S]
  have hprod_nhds : S ×ˢ ({y₀} : Set Y) ∈ nhds (x₀, y₀) :=
    (hS_open.prod (isOpen_discrete {y₀})).mem_nhds ⟨hx₀S, rfl⟩
  refine Filter.mem_of_superset hprod_nhds ?_
  rintro ⟨x, y⟩ ⟨hxS, hy⟩
  rw [Set.mem_preimage]
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  have hxy : pair x y₀ = pair x₀ y₀ := by
    simp only [pair, Finsupp.sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hxS
    rw [hxS n hn]
  rw [hxy]
  exact hp

structure G : Type where
  x : X
  y : Y
  z : D2

lemma G_ext {a b : G} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; cases hx; cases hy; cases hz; rfl

noncomputable instance : Group G where
  one := ⟨0, 0, 0⟩
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + pair g.x h.y⟩
  inv g := ⟨g.x, g.y, g.z + pair g.x g.y⟩
  mul_assoc a b c := by
    apply G_ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · change a.z + b.z + pair a.x b.y + c.z + pair (a.x + b.x) c.y =
        a.z + (b.z + c.z + pair b.x c.y) + pair a.x (b.y + c.y)
      rw [pair_add_left, pair_add_right]
      ring
  one_mul a := by
    apply G_ext
    · exact zero_add a.x
    · exact zero_add a.y
    · change 0 + a.z + pair 0 a.y = a.z
      rw [pair_zero_left, zero_add, add_zero]
  mul_one a := by
    apply G_ext
    · exact add_zero a.x
    · exact add_zero a.y
    · change a.z + 0 + pair a.x 0 = a.z
      rw [pair_zero_right, add_zero, add_zero]
  inv_mul_cancel a := by
    apply G_ext
    · exact X_add_self a.x
    · exact Y_add_self a.y
    · change a.z + pair a.x a.y + a.z + pair a.x a.y = 0
      calc
        a.z + pair a.x a.y + a.z + pair a.x a.y
            = (a.z + a.z) + (pair a.x a.y + pair a.x a.y) := by ring
        _ = 0 + 0 := by rw [D2_add_self, D2_add_self]
        _ = 0 := zero_add 0

lemma one_def : (1 : G) = ⟨0, 0, 0⟩ := rfl
lemma mul_def (g h : G) : g * h = ⟨g.x + h.x, g.y + h.y, g.z + h.z + pair g.x h.y⟩ := rfl
lemma inv_def (g : G) : g⁻¹ = ⟨g.x, g.y, g.z + pair g.x g.y⟩ := rfl

lemma conj_eq (g h : G) :
    g * h * g⁻¹ = ⟨h.x, h.y, h.z + pair g.x h.y + pair h.x g.y⟩ := by
  apply G_ext <;> dsimp [mul_def, inv_def]
  · calc
      g.x + h.x + g.x = (g.x + g.x) + h.x := by abel
      _ = 0 + h.x := by rw [X_add_self]
      _ = h.x := zero_add _
  · calc
      g.y + h.y + g.y = (g.y + g.y) + h.y := by abel
      _ = 0 + h.y := by rw [Y_add_self]
      _ = h.y := zero_add _
  · rw [pair_add_left]
    calc
      g.z + h.z + pair g.x h.y + (g.z + pair g.x g.y) + (pair g.x g.y + pair h.x g.y)
          = h.z + pair g.x h.y + pair h.x g.y + (g.z + g.z) + (pair g.x g.y + pair g.x g.y) := by
            ring
      _ = h.z + pair g.x h.y + pair h.x g.y + 0 + 0 := by rw [D2_add_self, D2_add_self]
      _ = h.z + pair g.x h.y + pair h.x g.y := by ring

def toProd (g : G) : X × Y × D2 := (g.x, g.y, g.z)

instance : TopologicalSpace G :=
  TopologicalSpace.induced toProd inferInstance

lemma toProd_inj : Function.Injective toProd := by
  intro a b h
  cases a; cases b; cases h; rfl

lemma continuous_toProd : Continuous toProd :=
  continuous_induced_dom

lemma continuous_x : Continuous G.x :=
  continuous_fst.comp continuous_toProd

lemma continuous_y : Continuous G.y :=
  continuous_fst.comp (continuous_snd.comp continuous_toProd)

lemma continuous_z : Continuous G.z :=
  continuous_snd.comp (continuous_snd.comp continuous_toProd)

instance : T2Space G := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hdisj⟩ := t2_separation (toProd_inj.ne hab)
  exact ⟨toProd ⁻¹' U, toProd ⁻¹' V, hU.preimage continuous_toProd,
    hV.preimage continuous_toProd, haU, hbV, hdisj.preimage toProd⟩

instance : IsTopologicalGroup G where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hx : Continuous (fun p : G × G => (p.1 * p.2).x) :=
      (continuous_x.comp continuous_fst).add (continuous_x.comp continuous_snd)
    have hy : Continuous (fun p : G × G => (p.1 * p.2).y) :=
      (continuous_y.comp continuous_fst).add (continuous_y.comp continuous_snd)
    have hz : Continuous (fun p : G × G => (p.1 * p.2).z) :=
      ((continuous_z.comp continuous_fst).add (continuous_z.comp continuous_snd)).add
        (continuous_pair.comp ((continuous_x.comp continuous_fst).prodMk
          (continuous_y.comp continuous_snd)))
    exact hx.prodMk (hy.prodMk hz)
  continuous_inv := by
    rw [continuous_induced_rng]
    have hz : Continuous (fun g : G => g⁻¹.z) :=
      continuous_z.add (continuous_pair.comp (continuous_x.prodMk continuous_y))
    exact continuous_x.prodMk (continuous_y.prodMk hz)

lemma not_mem_K_of_xy_ne {h : G} (hxy : (h.x, h.y) ≠ (0, 0)) :
    h ∉ OMA.S_mo_176075.K G := by
  intro hK
  apply hK
  let π : G → X × Y := fun g => (g.x, g.y)
  have hπ_cont : Continuous π := continuous_x.prodMk continuous_y
  have hπ_conj : ∀ g w : G, π (g * w * g⁻¹) = π w := by
    intro g w
    dsimp [π]
    rw [conj_eq]
  have hne : π h ≠ π (1 : G) := hxy
  obtain ⟨U₀, V₀, hU₀, hV₀, hhU, h1V, hdisj⟩ := t2_separation hne
  refine ⟨π ⁻¹' U₀, π ⁻¹' V₀, hU₀.preimage hπ_cont, hV₀.preimage hπ_cont,
    hhU, h1V, hdisj.preimage π, ?_, ?_⟩
  · intro g w hw
    rw [Set.mem_preimage, hπ_conj]
    exact hw
  · intro g w hw
    rw [Set.mem_preimage, hπ_conj]
    exact hw

lemma exists_finset_of_open_mem (c : D2) {U : Set G} (hU : IsOpen U)
    (hc : (⟨0, 0, c⟩ : G) ∈ U) :
    ∃ F : Finset ℕ, ∀ x : X, (∀ k ∈ F, x k = 0) → (⟨x, 0, c⟩ : G) ∈ U := by
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, hVU⟩ := hU
  have hmemV : (0, (0, c)) ∈ V := by
    rw [← hVU] at hc
    exact hc
  have hV_nhds : V ∈ nhds (0, ((0 : Y), c)) := hV_open.mem_nhds hmemV
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV_nhds
  obtain ⟨A, hA, B, hB, hAB⟩ := hV_nhds
  have h0cB : ((0 : Y), c) ∈ B := mem_of_mem_nhds hB
  rw [nhds_pi, Filter.mem_pi'] at hA
  obtain ⟨F, t, ht, hFA⟩ := hA
  refine ⟨F, fun x hx => ?_⟩
  have hxF : x ∈ (F : Set ℕ).pi t := by
    intro k hk
    rw [hx k hk]
    exact mem_of_mem_nhds (ht k)
  have hxA : x ∈ A := hFA hxF
  have hxV : (x, ((0 : Y), c)) ∈ V := hAB (Set.mk_mem_prod hxA h0cB)
  rw [← hVU]
  exact hxV

lemma z0_mem_K : (⟨0, 0, 1⟩ : G) ∈ OMA.S_mo_176075.K G := by
  intro hsep
  obtain ⟨U, V, hU, hV, hzU, h1V, hdisj, _, hconjV⟩ := hsep
  obtain ⟨F₁, hF₁⟩ := exists_finset_of_open_mem 1 hU hzU
  obtain ⟨F₂, hF₂⟩ := exists_finset_of_open_mem 0 hV h1V
  let m : ℕ := (F₁ ∪ F₂).sup id + 1
  have hm_lt : ∀ k ∈ F₁ ∪ F₂, k < m := by
    intro k hk
    have hle : k ≤ (F₁ ∪ F₂).sup id := Finset.le_sup (f := id) hk
    omega
  have hm₁ : m ∉ F₁ := fun hm => (hm_lt m (Finset.mem_union_left F₂ hm)).false
  have hm₂ : m ∉ F₂ := fun hm => (hm_lt m (Finset.mem_union_right F₁ hm)).false
  let em : X := fun k => if k = m then 1 else 0
  have hemU : (⟨em, 0, 1⟩ : G) ∈ U := by
    refine hF₁ em fun k hk => ?_
    have hne : k ≠ m := fun h => hm₁ (h ▸ hk)
    simp [em, hne]
  have hemV : (⟨em, 0, 0⟩ : G) ∈ V := by
    refine hF₂ em fun k hk => ?_
    have hne : k ≠ m := fun h => hm₂ (h ▸ hk)
    simp [em, hne]
  let bm : Y := (Finsupp.single m (1 : D2) : ℕ →₀ D2)
  let g : G := ⟨0, bm, 0⟩
  have hconj_eq : g * ⟨em, 0, 0⟩ * g⁻¹ = ⟨em, 0, 1⟩ := by
    rw [conj_eq]
    apply G_ext <;> dsimp [g]
    · rw [pair_zero_right, zero_add, zero_add, pair_single]
      simp [em]
  have hem1V : (⟨em, 0, 1⟩ : G) ∈ V := by
    rw [← hconj_eq]
    exact hconjV g ⟨em, 0, 0⟩ hemV
  exact Set.disjoint_left.mp hdisj hemU hem1V

lemma K_ne_singleton : OMA.S_mo_176075.K G ≠ {1} := by
  intro hEq
  have hmem : (⟨0, 0, 1⟩ : G) ∈ ({1} : Set G) := by
    rw [← hEq]
    exact z0_mem_K
  rw [Set.mem_singleton_iff] at hmem
  have hz : (1 : D2) = 0 := congrArg G.z hmem
  exact D2_one_ne_zero hz

lemma one_mem_K : (1 : G) ∈ OMA.S_mo_176075.K G := by
  intro hsep
  obtain ⟨U, V, _, _, h1U, h1V, hdisj, _, _⟩ := hsep
  exact Set.disjoint_left.mp hdisj h1U h1V

lemma exists_nhds_inter_eq_singleton :
    ∃ W ∈ nhds (1 : G), OMA.S_mo_176075.K G ∩ W = {1} := by
  let W : Set G := G.z ⁻¹' {0}
  have hW_open : IsOpen W := (isOpen_discrete {0}).preimage continuous_z
  have h1W : (1 : G) ∈ W := rfl
  refine ⟨W, hW_open.mem_nhds h1W, ?_⟩
  ext h
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hhK, hhW⟩
    have hxy : (h.x, h.y) = (0, 0) := by
      by_contra hne
      exact not_mem_K_of_xy_ne hne hhK
    have hx : h.x = 0 := congrArg Prod.fst hxy
    have hy : h.y = 0 := congrArg Prod.snd hxy
    have hz : h.z = 0 := hhW
    apply G_ext
    · exact hx
    · exact hy
    · exact hz
  · rintro rfl
    exact ⟨one_mem_K, h1W⟩

end MO176075

theorem OMA.solution : type_of% @OMA.S_mo_176075.main := by
  refine ⟨MO176075.G, inferInstance, inferInstance, inferInstance, inferInstance,
    MO176075.K_ne_singleton, MO176075.exists_nhds_inter_eq_singleton⟩
