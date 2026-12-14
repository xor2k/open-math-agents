import OMAStatements.S_mo_337275
import Mathlib

open OMA.S_mo_337275

namespace CATHelpers

variable {X Y : SqMetricSpace}

lemma diag (X : SqMetricSpace) (x : X.carrier) : X.q x x = 0 :=
  (X.eq_zero_iff x x).mpr rfl

lemma uniqueMid {x y m n : X.carrier} (h : IsMidpoint X x y n)
    (c : CNIneq X x y m n) : n = m := by
  apply (X.eq_zero_iff _ _).mp
  unfold CNIneq at c
  rw [X.symm n x] at c
  linarith only [c, h.1, h.2, X.nonneg n m]

lemma localOfGlobal (h : IsCAT0 X) : IsLocallyCAT0 X := by
  intro p
  refine ⟨1, fun _ => True, by norm_num, fun _ _ => trivial, ?_⟩
  intro x y _ _
  obtain ⟨m, hm, hc⟩ := h x y
  exact ⟨m, trivial, hm, fun z _ => hc z⟩

lemma balls (h : IsLocallyCAT0 X) (p : X.carrier) :
    ∃ r : Rat, 0 < r ∧ ∀ x y, X.q p x < r → X.q p y < r →
      ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
        (∀ z, X.q p z < r → CNIneq X x y m z) ∧
        (∀ n, X.q p n < r → IsMidpoint X x y n → n = m) := by
  obtain ⟨r, U, hr, hu, hc⟩ := h p
  refine ⟨r, hr, ?_⟩
  intro x y hx hy
  obtain ⟨m, _, hm, cm⟩ := hc x y (hu x hx) (hu y hy)
  refine ⟨m, ?_, hm, fun z hz => cm z (hu z hz),
    fun n hn mn => uniqueMid mn (cm n (hu n hn))⟩
  have cp := cm p (hu p (by rw [diag]; exact hr))
  unfold CNIneq at cp
  linarith only [cp, hx, hy, X.nonneg x y]

lemma pairMid {x y m : X.carrier} {u v w : Y.carrier}
    (h : IsMidpoint X x y m) (k : IsMidpoint Y u v w) :
    IsMidpoint (prodSqMetric X Y) (x,u) (y,v) (m,w) := by
  simp only [IsMidpoint, prodSqMetric, mul_add, h.1, h.2, k.1, k.2, and_self]

lemma pairCN {x y m z : X.carrier} {u v w t : Y.carrier}
    (h : CNIneq X x y m z) (k : CNIneq Y u v w t) :
    CNIneq (prodSqMetric X Y) (x,u) (y,v) (m,w) (z,t) := by
  simp only [CNIneq, prodSqMetric] at *
  linarith only [h, k]

lemma sliceMid {x y m : X.carrier} {b t : Y.carrier}
    (h : IsMidpoint (prodSqMetric X Y) (x,b) (y,b) (m,t)) :
    IsMidpoint X x y m ∧ t = b := by
  simp only [IsMidpoint, prodSqMetric, diag, add_zero] at h
  have e : t = b := by
    apply (Y.eq_zero_iff _ _).mp
    rw [Y.symm b t] at h
    linarith only [h.1, h.2, X.quad_tri x m y, Y.nonneg t b]
  subst t
  exact ⟨by simpa only [IsMidpoint, diag, add_zero] using h, rfl⟩

lemma splitGlobal (a : X.carrier) (b : Y.carrier) :
    IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y := by
  constructor
  · intro h
    constructor
    · intro x y
      obtain ⟨⟨m,t⟩, hm, hc⟩ := h (x,b) (y,b)
      obtain ⟨hm', rfl⟩ := sliceMid hm
      refine ⟨m, hm', fun z => ?_⟩
      simpa only [CNIneq, prodSqMetric, diag, add_zero] using hc (z,t)
    · intro x y
      obtain ⟨⟨t,m⟩, hm, hc⟩ := h (a,x) (a,y)
      have hs : IsMidpoint (prodSqMetric Y X) (x,a) (y,a) (m,t) := by
        simpa only [IsMidpoint, prodSqMetric, add_comm] using hm
      obtain ⟨hm', rfl⟩ := sliceMid hs
      refine ⟨m, hm', fun z => ?_⟩
      simpa only [CNIneq, prodSqMetric, diag, zero_add] using hc (t,z)
  · rintro ⟨h,k⟩ ⟨x,u⟩ ⟨y,v⟩
    obtain ⟨m, hm, cm⟩ := h x y
    obtain ⟨w, hw, cw⟩ := k u v
    exact ⟨(m,w), pairMid hm hw, fun z => pairCN (cm z.1) (cw z.2)⟩

lemma sliceLocal (b : Y.carrier) (h : IsLocallyCAT0 (prodSqMetric X Y)) :
    IsLocallyCAT0 X := by
  intro p
  obtain ⟨r, U, hr, hu, hc⟩ := h (p,b)
  refine ⟨r, fun x => U (x,b), hr, ?_, ?_⟩
  · intro x hx
    apply hu
    simpa only [prodSqMetric, diag, add_zero] using hx
  · intro x y hx hy
    obtain ⟨⟨m,t⟩, hu', hm, cm⟩ := hc (x,b) (y,b) hx hy
    obtain ⟨hm', rfl⟩ := sliceMid hm
    refine ⟨m, hu', hm', fun z hz => ?_⟩
    simpa only [CNIneq, prodSqMetric, diag, add_zero] using cm (z,t) hz

lemma pairLocal (h : IsLocallyCAT0 X) (k : IsLocallyCAT0 Y) :
    IsLocallyCAT0 (prodSqMetric X Y) := by
  rintro ⟨p,q⟩
  obtain ⟨r, U, hr, hu, hc⟩ := h p
  obtain ⟨s, V, hs, hv, hd⟩ := k q
  refine ⟨min r s, fun z => U z.1 ∧ V z.2, lt_min hr hs, ?_, ?_⟩
  · rintro ⟨x,u⟩ hx
    change X.q p x + Y.q q u < min r s at hx
    exact ⟨hu x (by linarith [min_le_left r s, Y.nonneg q u]),
      hv u (by linarith [min_le_right r s, X.nonneg p x])⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ ⟨hx,hu'⟩ ⟨hy,hv'⟩
    obtain ⟨m, hm, mm, cm⟩ := hc x y hx hy
    obtain ⟨w, hw, mw, cw⟩ := hd u v hu' hv'
    exact ⟨(m,w), ⟨hm,hw⟩, pairMid mm mw,
      fun z hz => pairCN (cm z.1 hz.1) (cw z.2 hz.2)⟩

lemma fixedLocal (σ : X.carrier → X.carrier) (h : IsLocallyCAT0 X)
    (hi : IsIsometry X σ) : IsLocallyCAT0 (subSqMetric X (fun w => σ w = w)) := by
  rintro ⟨p,hp⟩
  obtain ⟨r, hr, hc⟩ := balls h p
  refine ⟨r, fun z => X.q p z.val < r, hr, fun _ hz => hz, ?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ bx by'
  obtain ⟨m, bm, hm, cm, um⟩ := hc x y bx by'
  have fix : σ m = m := by
    apply um
    · simpa only [hp] using (hi p m).trans_lt bm
    · constructor
      · simpa only [hx] using (congrArg (4 * ·) (hi x m)).trans hm.1
      · simpa only [hy] using (congrArg (4 * ·) (hi m y)).trans hm.2
  exact ⟨⟨m,fix⟩, bm, hm, fun z hz => cm z.val hz⟩

def discrete (α : Type) [DecidableEq α] : SqMetricSpace where
  carrier := α
  q x y := if x = y then 0 else 1
  nonneg x y := by split <;> norm_num
  eq_zero_iff x y := by by_cases h : x = y <;> simp [h]
  symm x y := by simp [eq_comm]
  quad_tri x y z := by split_ifs <;> first | norm_num1; done | grind

lemma selfMid (X : SqMetricSpace) (x : X.carrier) :
    IsMidpoint X x x x ∧ ∀ z, CNIneq X x x x z := by
  simp only [IsMidpoint, CNIneq, diag, mul_zero, and_self, true_and]
  intro z
  linarith

lemma discreteLocal (α : Type) [DecidableEq α] : IsLocallyCAT0 (discrete α) := by
  intro p
  refine ⟨1, fun x => x = p, by norm_num, ?_, ?_⟩
  · intro x hx
    by_contra hn
    change α at p x
    change x ≠ p at hn
    change (if p = x then (0 : Rat) else 1) < 1 at hx
    simp [Ne.symm hn] at hx
  · intro x y hx hy
    change x = p at hx
    change y = p at hy
    subst x
    subst y
    exact ⟨p, rfl, (selfMid _ p).1, fun z _ => (selfMid _ p).2 z⟩

end CATHelpers

open CATHelpers

theorem OMA.solution : type_of% @OMA.S_mo_337275.main := by
  refine ⟨?_, fun _ => localOfGlobal, fun _ => balls, ?_, ?_,
    fun _ _ => pairLocal, fun _ => fixedLocal, ?_⟩
  · intro X x y m n h hm hn
    obtain ⟨w, _, c⟩ := h x y
    exact (uniqueMid hm (c m)).trans (uniqueMid hn (c n)).symm
  · rintro X Y ⟨a,_⟩ ⟨b,_⟩
    exact splitGlobal a b
  · rintro X Y ⟨b,_⟩
    exact sliceLocal b
  · have he : IsCAT0 (discrete Unit) := by
      rintro ⟨⟩ ⟨⟩
      exact ⟨(), selfMid (discrete Unit) ()⟩
    have hn : ¬ IsCAT0 (discrete Bool) := by
      intro h
      obtain ⟨m, hm, _⟩ := h false true
      have e := hm.1
      change Bool at m
      change 4 * (if false = m then (0 : Rat) else 1) = 1 at e
      cases m <;> norm_num at e
    exact ⟨discrete Unit, discrete Bool, ⟨(), trivial⟩, ⟨false, trivial⟩,
      he, discreteLocal Bool, hn, pairLocal (localOfGlobal he) (discreteLocal Bool),
      fun h => hn ((splitGlobal (X := discrete Unit) (Y := discrete Bool) () false).mp h).2⟩
