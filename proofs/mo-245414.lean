import OMAStatements.S_mo_245414
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_245414

namespace SchubertAux

variable {G : Type} [Group G] {B P : SubgroupData G}

lemma cancelAct (h : G) (x : CosetSpace P) : lAct h (lAct h⁻¹ x) = x := by
  refine Quot.inductionOn x fun t => ?_
  change qCoset P (h * (h⁻¹ * t)) = qCoset P t
  rw [mul_inv_cancel_left]

lemma translate {X : CosetSpace P → Prop} (s : BStable B P X)
    (g h b : G) (hb : B.mem b) (x : CosetSpace P) :
    X (lAct (h * g * b)⁻¹ (lAct h x)) ↔ X (lAct g⁻¹ x) := by
  have e : lAct (h * g * b)⁻¹ (lAct h x) = lAct b⁻¹ (lAct g⁻¹ x) := by
    refine Quot.inductionOn x fun t => ?_
    change qCoset P ((h * g * b)⁻¹ * (h * t)) = qCoset P (b⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left]
  rw [e]
  exact ⟨fun u => (cancelAct b (lAct g⁻¹ x)) ▸ s b hb _ u, s _ (B.inv_mem hb) _⟩

lemma rep (x : CosetSpace P) : ∃ t, x = qCoset P t :=
  Quot.inductionOn x fun t => ⟨t, rfl⟩

variable (K : Type) [Field K]

def I3 : GL3 K :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def XZ : GL3 K :=
  ⟨fun v => (v.2.2, v.2.1, v.1), fun v => (v.2.2, v.2.1, v.1),
    fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def YZ : GL3 K :=
  ⟨fun v => (v.1, v.2.2, v.2.1), fun v => (v.1, v.2.2, v.2.1),
    fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def A : ProjPlane K :=
  mkP2 (K := K) ⟨(1, 0, 0), fun e => one_ne_zero (congrArg Prod.fst e)⟩

def C : ProjPlane K :=
  mkP2 (K := K) ⟨(0, 1, 0), fun e => one_ne_zero (congrArg (fun v => v.2.1) e)⟩

end SchubertAux

open SchubertAux

theorem OMA.solution : type_of% @OMA.S_mo_245414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G inst B P X Y Z sx sy sz
    have equiv (a b c h i j k : G) (hi : B.mem i) (hj : B.mem j) (hk : B.mem k)
        (x : CosetSpace P) :
        TripleInter X Y Z (h * a * i) (h * b * j) (h * c * k) (lAct h x) ↔
          TripleInter X Y Z a b c x :=
      and_congr (translate sx a h i hi x)
        (and_congr (translate sy b h j hj x) (translate sz c h k hk x))
    have locus (a b c h i j k : G) (hi : B.mem i) (hj : B.mem j) (hk : B.mem k) :
        NonEmptyLocus X Y Z (h * a * i) (h * b * j) (h * c * k) ↔
          NonEmptyLocus X Y Z a b c := by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨lAct h⁻¹ x, (equiv a b c h i j k hi hj hk _).mp ?_⟩
        rwa [cancelAct]
      · rintro ⟨x, hx⟩
        exact ⟨_, (equiv a b c h i j k hi hj hk x).mpr hx⟩
    intro a b c h i j k hi hj hk
    refine ⟨equiv a b c h i j k hi hj hk, locus a b c h i j k hi hj hk, ?_⟩
    simpa only [mul_one, inv_mul_cancel] using
      (locus a b c a⁻¹ 1 1 1 B.one_mem B.one_mem B.one_mem).symm
  · intro G inst P X Y Z
    have inc (a b c : G) :
        NonEmptyLocus X Y Z a b c ↔ IncidenceImage X Y Z a b c := by
      constructor
      · rintro ⟨p, hp⟩
        obtain ⟨t, rfl⟩ := rep p
        refine ⟨t, a⁻¹ * t, b⁻¹ * t, c⁻¹ * t, hp.1, hp.2.1, hp.2.2, ?_, ?_, ?_⟩
        all_goals rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      · rintro ⟨t, u, v, w, hu, hv, hw, rfl, rfl, rfl⟩
        have e (y : G) : lAct (t * y⁻¹)⁻¹ (qCoset P t) = qCoset P y := by
          change qCoset P ((t * y⁻¹)⁻¹ * t) = _
          rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        refine ⟨qCoset P t, ?_⟩
        unfold TripleInter
        rw [e, e, e]
        exact ⟨hu, hv, hw⟩
    refine ⟨inc, ?_⟩
    rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩
    obtain ⟨u, rfl⟩ := rep p
    obtain ⟨v, rfl⟩ := rep q
    obtain ⟨w, rfl⟩ := rep r
    exact ⟨1 * u⁻¹, 1 * v⁻¹, 1 * w⁻¹, (inc _ _ _).mpr
      ⟨1, u, v, w, hp, hq, hr, rfl, rfl, rfl⟩⟩
  · intro G W inst P D w₁ w₂ w₃ a b c x
    rintro ⟨⟨i, li, hi⟩, ⟨j, lj, hj⟩, ⟨k, lk, hk⟩⟩
    refine ⟨i, j, k, li, lj, lk, ⟨hi, hj, hk⟩, ?_⟩
    rintro u v w ⟨hu, hv, hw⟩
    exact ⟨D.cell_disjoint hu hi, D.cell_disjoint hv hj, D.cell_disjoint hw hk⟩
  · intro K inst
    refine ⟨⟨XZ K, YZ K, I3 K, ?_⟩,
      ⟨I3 K, YZ K, I3 K, A K, ⟨rfl, rfl, rfl⟩, ?_⟩,
      ⟨I3 K, I3 K, I3 K, A K, C K, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    · intro p
      refine Quot.inductionOn p fun v h => ?_
      exact v.2 (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    · intro p
      refine Quot.inductionOn p fun v h => ?_
      have hy : v.1.2.1 = 0 := h.2.1
      have hz : v.1.2.2 = 0 := h.1
      have hx : v.1.1 ≠ 0 := fun e => v.2 (Prod.ext e (Prod.ext hy hz))
      symm
      apply Quot.sound
      refine ⟨v.1.1, hx, (mul_one _).symm, hy.trans (mul_zero _).symm,
        hz.trans (mul_zero _).symm⟩
    · intro e
      have h : schubertLine K (actP2Inv (XZ K) (C K)) := rfl
      rw [← e] at h
      exact one_ne_zero (show (1 : K) = 0 from h)
    · intro p
      refine Quot.inductionOn p fun v => ?_
      exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩
