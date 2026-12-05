import OMAStatements.S_mo_187151
open OMA.S_mo_187151

namespace Mo187151

open Filter

def z : ℤ → ℕ := fun _ => 0
def X : Set (ℤ → ℕ) := {z}
def F (i : ℕ) : List ℕ := [i + 1]
def T (_ : ℕ) : List ℕ × ℕ := ([0], 0)
def p (_ : ℤ → ℕ) : ℝ := 0

lemma word_one (x : ℤ → ℕ) (j : ℤ) : wordAt x j 1 = [x j] := by
  simp [wordAt]

lemma upper_criterion (n : ℕ) (x : ℤ → ℕ)
    (h : ∀ j : ℤ, x j = 0 ∨ n < x j) : x ∈ upperShift F n := by
  intro i hi ho
  obtain ⟨j, hj⟩ := ho
  change wordAt x j 1 = [i + 1] at hj
  rw [word_one] at hj
  have he : x j = i + 1 := by simpa using hj
  specialize h j
  omega

lemma word_z (l : ℕ) : wordAt z 0 l = List.replicate l 0 := by
  simp [wordAt, z, List.map_const']

lemma admissible_z (w : List ℕ) (h : IsAdmissibleWord X w) :
    w = List.replicate w.length 0 := by
  obtain ⟨x, hx, hw⟩ := h
  have hx' : x = z := hx
  subst x
  rw [word_z] at hw
  exact hw.symm

lemma history (u w v : List ℕ) (hu : u ≠ []) 
    (hz : ∀ a ∈ u ++ w ++ v, a = 0) : IsHistoryFreeAllowed T u w v := by
  intro r hr hr'
  have hu' : 0 < u.length := List.length_pos_iff.mpr hu
  have hp : r - 1 < (u ++ w ++ v).length := by omega
  have ha := hz _ (List.getElem_mem (l := u ++ w ++ v) (n := r) hr')
  have hb := hz _ (List.getElem_mem (l := u ++ w ++ v) (n := r - 1) hp)
  refine ⟨0, by simp [T], by simpa [T] using (show 1 ≤ r by omega), ?_, ?_⟩
  · change ((u ++ w ++ v).drop (r - 1)).take 1 = [0]
    apply List.ext_getElem?
    intro k
    cases k with
    | zero =>
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem hp, hb]
      rfl
    | succ k =>
      rw [List.getElem?_take, if_neg (by omega)]
      cases k <;> rfl
  · change (u ++ w ++ v)[r]? = some 0
    rw [List.getElem?_eq_getElem hr', ha]

lemma conditions : IsLocallyMarkovSubshift X F T := by
  refine ⟨⟨z, rfl⟩, isClosed_singleton, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    change x = z ↔ shift x = z
    constructor
    · rintro rfl
      rfl
    · intro h
      funext i
      simpa [shift, z] using congrFun h (i - 1)
  · intro i
    simp [F]
  · intro x
    constructor
    · intro hx i
      exact upper_criterion (i + 1) x (fun j => Or.inl (congrFun (show x = z from hx) j)) i (by omega)
    · intro h
      change x = z
      funext j
      change x j = 0
      by_contra hn
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact h i ⟨j, by simp [F, word_one, hi, Nat.succ_eq_add_one]⟩
  · intro m
    simp [T]
  · intro x
    constructor
    · intro hx j
      change x = z at hx
      subst x
      exact ⟨0, by simp [MatchesTransAt, T, word_one, z]⟩
    · intro h
      change x = z
      funext j
      obtain ⟨m, hm⟩ := h j
      exact hm.2.2
  · intro a
    exact ⟨0, by simp [T]⟩
  · intro u v hu hv hau hav
    refine ⟨[], history u [] v hu ?_⟩
    intro a ha
    rw [admissible_z u hau, admissible_z v hav] at ha
    simp at ha
    exact ha.2

lemma lower_eq (n : ℕ) : lowerShift T (n + 1) = X := by
  ext x
  constructor
  · intro h
    change x = z
    funext j
    obtain ⟨m, _, hm⟩ := h j
    exact hm.2.2
  · intro h
    change x = z at h
    subst x
    intro j
    exact ⟨0, by omega, by simp [MatchesTransAt, T, word_one, z]⟩

lemma exp_sum (l : ℕ) (x : ℤ → ℕ) :
    ENNReal.ofReal (Real.exp (birkhoffSum p l x)) = 1 := by
  simp [OMA.S_mo_187151.birkhoffSum, p]

lemma part_one (l : ℕ) : partSum p X l = 1 := by
  classical
  have hw : (wordAt z 0 l).length = l := by simp [wordAt]
  let w : {w : List ℕ // w.length = l ∧ IsAdmissibleWord X w} :=
    ⟨wordAt z 0 l, hw, ⟨z, rfl, by rw [hw]⟩⟩
  unfold partSum
  rw [tsum_eq_single w]
  · have x : {x : ℤ → ℕ // x ∈ X ∧ wordAt x 0 l = w.1} := ⟨z, rfl, rfl⟩
    haveI : Nonempty {x : ℤ → ℕ // x ∈ X ∧ wordAt x 0 l = w.1} := ⟨x⟩
    simp [exp_sum]
  · intro v hv
    exfalso
    apply hv
    apply Subtype.ext
    have h := admissible_z v.1 v.2.2
    simpa [w, v.2.1, word_z] using h

lemma low_pressure (n : ℕ) : topPressure p (lowerShift T (n + 1)) = 0 := by
  rw [lower_eq]
  simp [topPressure, part_one, erealLog]

lemma shift_iter (l : ℕ) (x : ℤ → ℕ) (j : ℤ) :
    (shift^[l]) x j = x (j + l) := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[l]) x (j + 1) = x (j + (l + 1 : ℕ))
    rw [ih]
    congr 1
    push_cast
    omega

def periodic (l a : ℕ) (j : ℤ) : ℕ :=
  if j % (l : ℤ) = 1 then a else 0

lemma periodic_zero (l a : ℕ) : periodic l a 0 = 0 := by
  simp [periodic]

lemma periodic_period (l a : ℕ) : (shift^[l]) (periodic l a) = periodic l a := by
  funext j
  rw [shift_iter]
  simp [periodic]

lemma periodic_one (l a : ℕ) (hl : 2 ≤ l) : periodic l a 1 = a := by
  have hm : (1 : ℤ) % (l : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  simp [periodic, hm]

lemma loop_top (n l : ℕ) (hl : 2 ≤ l) :
    loopPartSum p (upperShift F n) 0 l = ⊤ := by
  let f : ℕ → {x : ℤ → ℕ // x ∈ upperShift F n ∧ (shift^[l]) x = x ∧ x 0 = 0} :=
    fun k => ⟨periodic l (n + 1 + k),
      upper_criterion n _ (fun j => by unfold periodic; split <;> omega),
      periodic_period l _, periodic_zero l _⟩
  have hf : Function.Injective f := by
    intro i j h
    have e := congrArg (fun x : {x : ℤ → ℕ // x ∈ upperShift F n ∧ (shift^[l]) x = x ∧ x 0 = 0} => x.1 1) h
    change periodic l (n + 1 + i) 1 = periodic l (n + 1 + j) 1 at e
    rw [periodic_one _ _ hl, periodic_one _ _ hl] at e
    omega
  unfold loopPartSum
  simp only [exp_sum]
  haveI : Infinite {x : ℤ → ℕ // x ∈ upperShift F n ∧ (shift^[l]) x = x ∧ x 0 = 0} :=
    Infinite.of_injective f hf
  simp

lemma high_pressure (n : ℕ) : gurevichPressure p (upperShift F n) = ⊤ := by
  let a : {a : ℕ // ∃ x ∈ upperShift F n, x 0 = a} :=
    ⟨0, z, upper_criterion n z (fun _ => Or.inl rfl), rfl⟩
  apply top_unique
  unfold gurevichPressure
  refine le_trans ?_ (le_iSup _ a)
  have he : (fun L : ℕ => erealLog (loopPartSum p (upperShift F n) a.1 (L + 1)) /
      (((L + 1 : ℕ) : ℝ) : EReal)) =ᶠ[atTop] fun _ => (⊤ : EReal) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    change erealLog (loopPartSum p (upperShift F n) 0 (L + 1)) / _ = ⊤
    rw [loop_top n (L + 1) (by omega)]
    rw [show erealLog ⊤ = ⊤ by simp [erealLog]]
    have hp : (0 : EReal) < (((L + 1 : ℕ) : ℝ) : EReal) := by
      exact_mod_cast (show 0 < L + 1 by omega)
    change (⊤ : EReal) * ((((L + 1 : ℕ) : ℝ) : EReal)⁻¹) = ⊤
    apply EReal.top_mul_of_pos
    have hr : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < L + 1 by omega)
    first
    | rw [← EReal.coe_inv]
      exact_mod_cast inv_pos.mpr hr
    | rw [← EReal.coe_inv (ne_of_gt hr)]
      exact_mod_cast inv_pos.mpr hr
    | change (0 : EReal) < (((((L + 1 : ℕ) : ℝ))⁻¹ : ℝ) : EReal)
      exact_mod_cast inv_pos.mpr hr
    | simp [EReal.inv, hr, ne_of_gt hr, inv_pos.mpr hr]
    | apply?
  have hc : Filter.limsup
      (fun L : ℕ => erealLog (loopPartSum p (upperShift F n) a.1 (L + 1)) /
        (((L + 1 : ℕ) : ℝ) : EReal)) atTop =
      Filter.limsup (fun _ : ℕ => (⊤ : EReal)) atTop := by
    exact Filter.limsup_congr he
  rw [hc]
  simp

end Mo187151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187151.main) := by
  intro h
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := ⟨rfl⟩
  obtain ⟨L, hl, hu⟩ := h ℕ Mo187151.X Mo187151.F Mo187151.T Mo187151.p
    Mo187151.conditions (by
      refine ⟨0, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      intro k x y hk hxy
      simp [Mo187151.p])
  simp only [Mo187151.low_pressure, Mo187151.high_pressure] at hl hu
  have e₁ : (0 : EReal) = L := tendsto_nhds_unique tendsto_const_nhds hl
  have e₂ : (⊤ : EReal) = L := tendsto_nhds_unique tendsto_const_nhds hu
  exact EReal.coe_ne_top 0 (e₁.trans e₂.symm)
