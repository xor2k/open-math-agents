import OMAStatements.S_mo_252506
open OMA.S_mo_252506
open Set Filter Topology
open scoped Pointwise

namespace OMA.Mo252506

def G := ℝ × ℝ × ℝ

def coordX (a : G) : ℝ := (show ℝ × ℝ × ℝ from a).1
def coordY (a : G) : ℝ := (show ℝ × ℝ × ℝ from a).2.1
def coordT (a : G) : ℝ := (show ℝ × ℝ × ℝ from a).2.2
def triple (x y t : ℝ) : G := (x, y, t)

instance : One G := ⟨triple 0 0 0⟩
instance : Mul G := ⟨fun a b =>
  triple (coordX a + coordX b + coordT a * coordY b)
    (coordY a + coordY b) (coordT a + coordT b)⟩
instance : Inv G := ⟨fun a =>
  triple (-coordX a + coordT a * coordY a) (-coordY a) (-coordT a)⟩

@[local simp] lemma triple_x (x y t : ℝ) : coordX (triple x y t) = x := rfl
@[local simp] lemma triple_y (x y t : ℝ) : coordY (triple x y t) = y := rfl
@[local simp] lemma triple_t (x y t : ℝ) : coordT (triple x y t) = t := rfl

lemma mul_def (a b : G) : a * b =
    triple (coordX a + coordX b + coordT a * coordY b)
      (coordY a + coordY b) (coordT a + coordT b) := rfl

lemma inv_def (a : G) : a⁻¹ =
    triple (-coordX a + coordT a * coordY a) (-coordY a) (-coordT a) := rfl

lemma one_def : (1 : G) = triple 0 0 0 := rfl

instance : Group G := Group.ofLeftAxioms
  (by
    intro a b c
    simp only [mul_def, triple_x, triple_y, triple_t]
    congr 1 <;> ring)
  (by
    intro a
    have ha : a = triple (coordX a) (coordY a) (coordT a) := rfl
    conv_rhs => rw [ha]
    simp [mul_def, one_def])
  (by
    intro a
    simp only [mul_def, inv_def, one_def, triple_x, triple_y, triple_t]
    congr 1 <;> ring)

instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))
instance : T2Space G := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))
instance : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ))

lemma continuous_x : Continuous coordX := continuous_fst
lemma continuous_y : Continuous coordY := continuous_fst.comp continuous_snd
lemma continuous_t : Continuous coordT := continuous_snd.comp continuous_snd

lemma continuous_triple {A : Type*} [TopologicalSpace A] {x y t : A → ℝ}
    (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun a => triple (x a) (y a) (t a)) :=
  hx.prodMk (hy.prodMk ht)

instance : IsTopologicalGroup G where
  continuous_mul := by
    change Continuous (fun p : G × G =>
      triple (coordX p.1 + coordX p.2 + coordT p.1 * coordY p.2)
        (coordY p.1 + coordY p.2) (coordT p.1 + coordT p.2))
    apply continuous_triple
    · exact ((continuous_x.comp continuous_fst).add (continuous_x.comp continuous_snd)).add
        ((continuous_t.comp continuous_fst).mul (continuous_y.comp continuous_snd))
    · exact (continuous_y.comp continuous_fst).add (continuous_y.comp continuous_snd)
    · exact (continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd)
  continuous_inv := by
    change Continuous (fun a : G =>
      triple (-coordX a + coordT a * coordY a) (-coordY a) (-coordT a))
    exact continuous_triple (continuous_x.neg.add (continuous_t.mul continuous_y))
      continuous_y.neg continuous_t.neg

def H : Subgroup G where
  carrier := {a | coordX a = 0 ∧ coordY a = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ha hb
    change coordX a = 0 ∧ coordY a = 0 at ha
    change coordX b = 0 ∧ coordY b = 0 at hb
    change (coordX a + coordX b + coordT a * coordY b = 0) ∧
      (coordY a + coordY b = 0)
    simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' := by
    intro a ha
    change coordX a = 0 ∧ coordY a = 0 at ha
    change (-coordX a + coordT a * coordY a = 0) ∧ (-coordY a = 0)
    simp [ha.1, ha.2]

lemma closed_H : IsClosed (H : Set G) :=
  (isClosed_eq continuous_x continuous_const).inter
    (isClosed_eq continuous_y continuous_const)

abbrev Q := G ⧸ H

lemma rel_coords (a b : G) :
    a⁻¹ * b ∈ H ↔ coordX a = coordX b ∧ coordY a = coordY b := by
  change (-coordX a + coordT a * coordY a + coordX b +
    -coordT a * coordY b = 0) ∧ (-coordY a + coordY b = 0) ↔ _
  constructor
  · intro ⟨hx, hy⟩
    have he : coordY a = coordY b := by linarith
    rw [← he] at hx
    exact ⟨by linarith, he⟩
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    constructor <;> ring

def qX : Q → ℝ :=
  Quotient.lift coordX (fun a b h =>
    ((rel_coords a b).mp (QuotientGroup.leftRel_apply.mp h)).1)

def qY : Q → ℝ :=
  Quotient.lift coordY (fun a b h =>
    ((rel_coords a b).mp (QuotientGroup.leftRel_apply.mp h)).2)

lemma continuous_qX : Continuous qX :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr continuous_x

lemma continuous_qY : Continuous qY :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr continuous_y

lemma q_coords {u v : Q} (hx : qX u = qX v) (hy : qY u = qY v) : u = v := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective v
  exact QuotientGroup.eq.mpr ((rel_coords a b).mpr ⟨hx, hy⟩)

lemma qX_smul (g : G) (u : Q) :
    qX (g • u) = coordX g + qX u + coordT g * qY u := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  rfl

lemma qY_smul (g : G) (u : Q) : qY (g • u) = coordY g + qY u := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  rfl

lemma eq_of_accPt {u v z : Q} {f : Q → ℝ} (hf : Continuous f)
    (hinv : ∀ g : G, f (g • u) - f (g • v) = f u - f v)
    (ha : AccPt (z, z) (𝓟 (Set.range fun g : G => (g • u, g • v)))) :
    f u = f v := by
  let S : Set (Q × Q) := {p | f p.1 - f p.2 = f u - f v}
  have hclosed : IsClosed S :=
    isClosed_eq ((hf.comp continuous_fst).sub (hf.comp continuous_snd)) continuous_const
  have hsub : (Set.range fun g : G => (g • u, g • v)) ⊆ S := by
    rintro _ ⟨g, rfl⟩
    exact hinv g
  have hz : (z, z) ∈ S :=
    hclosed.closure_subset (closure_mono hsub (mem_closure_iff_clusterPt.mpr ha.clusterPt))
  change f z - f z = f u - f v at hz
  linarith

lemma codistal_H : IsCodistal G H := by
  intro u v huv z ha
  have hy : qY u = qY v := by
    apply eq_of_accPt continuous_qY _ ha
    intro g
    simp only [qY_smul]
    ring
  have hx : qX u = qX v := by
    apply eq_of_accPt continuous_qX _ ha
    intro g
    simp only [qX_smul, hy]
    ring
  exact huv (q_coords hx hy)

lemma no_small_invariant_nhds : ¬ HasSmallInvariantNhds G H := by
  rintro ⟨B, hG, hQ⟩
  let V : Set Q := qX ⁻¹' Iio 1
  have hV : V ∈ 𝓝 (QuotientGroup.mk (1 : G) : Q) :=
    (isOpen_Iio.preimage continuous_qX).mem_nhds (by
      change (0 : ℝ) < 1
      norm_num)
  obtain ⟨U, hU, hUV⟩ := hQ.mem_iff.mp hV
  have hUn : U ∈ 𝓝 (1 : G) := hG.mem_iff.mpr ⟨U, hU, subset_rfl⟩
  let curve : ℝ → G := fun r => triple 0 r 0
  have hc : Continuous curve := continuous_triple continuous_const continuous_id continuous_const
  have hcU : curve ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt (x := 0) hUn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hcU
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrball : r ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    linarith
  have ha : curve r ∈ U := hball hrball
  let g : G := triple 0 0 r⁻¹
  have hg : g ∈ H := ⟨rfl, rfl⟩
  have hmem : (QuotientGroup.mk ((g * curve r) * 1) : Q) ∈
      (QuotientGroup.mk : G → Q) '' ((H : Set G) * U * (H : Set G)) :=
    ⟨_, Set.mul_mem_mul (Set.mul_mem_mul hg ha) H.one_mem, rfl⟩
  have hbad := hUV hmem
  change coordX ((g * curve r) * 1) < 1 at hbad
  rw [mul_one] at hbad
  have hval : coordX (g * curve r) = 1 := by
    change 0 + 0 + r⁻¹ * r = 1
    simp [hr.ne']
  rw [hval] at hbad
  exact (lt_irrefl _) hbad

end OMA.Mo252506

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252506.main) := by
  intro h
  exact OMA.Mo252506.no_small_invariant_nhds
    (h OMA.Mo252506.G OMA.Mo252506.H OMA.Mo252506.closed_H OMA.Mo252506.codistal_H)
