import OMAStatements.S_mo_300663

open OMA.S_mo_300663

namespace Small
noncomputable section

abbrev I := Set.Icc (0 : ℝ) 1

structure X where
  val : I

lemma X.ext {x y : X} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  exact congrArg X.mk h

def tag (x : X) : Bool := by
  classical
  exact decide (x.val = ⊥)

instance : TopologicalSpace X := TopologicalSpace.induced tag inferInstance

lemma ct : Continuous tag := continuous_induced_dom

def scale (d : LittleCube 1) (t : I) : I :=
  ⟨d.1.length 0 * t.val, mul_nonneg (d.1.2 0).le t.2.1, by
    have h := mul_le_mul_of_nonneg_left t.2.2 (show 0 ≤ d.1.length 0 from (d.1.2 0).le)
    linarith [(d.2 0).1, (d.2 0).2]⟩

lemma sz (d : LittleCube 1) (t : I) : scale d t = ⊥ ↔ t = ⊥ := by
  rw [Subtype.ext_iff, Subtype.ext_iff (a1 := t)]
  change d.1.length 0 * t.val = 0 ↔ t.val = 0
  exact mul_eq_zero.trans (or_iff_right (ne_of_gt (d.1.2 0)))

lemma dist {ι : Type} [Finite ι] (d : LittleCube 1) (u : ι → I) :
    scale d (⨆ i, u i) = ⨆ i, scale d (u i) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [sz]
  | inr h =>
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := u)
    have hm : Monotone (scale d) := fun a b hab =>
      mul_le_mul_of_nonneg_left (show a.val ≤ b.val from hab) (d.1.2 0).le
    apply le_antisymm
    · rw [← hi]
      exact le_iSup (fun j => scale d (u j)) i
    · exact iSup_le fun j => hm (le_iSup u j)

def act {ι : Type} (f : Operation 1 ι) (x : ι → X) : X :=
  ⟨⨆ i, scale (f.1 i) (x i).val⟩

lemma ca {ι : Type} [Finite ι] :
    Continuous (fun p : Operation 1 ι × (ι → X) => act p.1 p.2) := by
  classical
  apply continuous_induced_rng.mpr
  let b : (ι → Bool) → Bool := fun u => decide (∀ i, u i = true)
  have hb : Continuous b := continuous_of_discreteTopology
  convert hb.comp (continuous_pi fun i => ct.comp ((continuous_apply i).comp
    (continuous_snd : Continuous (Prod.snd : Operation 1 ι × (ι → X) → _)))) using 1
  funext p
  simp [Function.comp_def, b, tag, act, iSup_eq_bot, sz]

def A : Algebra 1 X where
  act := act
  continuous_act := ca
  unit x := by
    apply X.ext
    change (⨆ _ : Unit, scale (LittleCube.ident 1) x.val) = x.val
    rw [iSup_const]
    apply Subtype.ext
    change 1 * x.val.val = x.val.val
    exact one_mul _
  reindex f e x := by
    apply X.ext
    exact e.iSup_comp (g := fun i => scale (f.1 i) (x i).val)
  comp f g h x hh := by
    apply X.ext
    simp only [act, iSup_sigma, hh, dist]
    congr 1
    funext i
    congr 1
    funext j
    apply Subtype.ext
    exact mul_assoc _ _ _

lemma vanish (g : Compatible A) (c : Cube 1) : (g.1 c).val = ⊥ := by
  let t := (g.1 c).val
  by_contra hn
  have hp : 0 < t.val := lt_of_le_of_ne t.2.1 (fun e => hn (Subtype.ext e.symm))
  let d : LittleCube 1 :=
    ⟨⟨(fun _ => 0, fun _ => t.val / 2), fun _ => half_pos hp⟩, fun _ => by
      change 0 ≤ (0 : ℝ) ∧ 0 + t.val / 2 ≤ 1
      constructor <;> linarith [t.2.2]⟩
  have h := congrArg X.val (g.2 c d)
  let u := (g.1 (c.comp d.1)).val
  change (⨆ _ : Unit, scale d u) = t at h
  rw [iSup_const] at h
  have he : t.val / 2 * u.val = t.val := congrArg Subtype.val h
  nlinarith [u.2.2]

lemma uniq (g h : Compatible A) : g = h := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro c
  exact X.ext ((vanish g c).trans (vanish h c).symm)

lemma impossible (e : ContinuousMap.HomotopyEquiv (Compatible A) X) : False := by
  obtain ⟨H⟩ := e.right_inv
  have fix (x : X) : tag (e.toFun (e.invFun x)) = tag x := by
    have hc := ct.comp (H.continuous.comp (continuous_id.prodMk (continuous_const (y := x))))
    have he : tag (H (0, x)) = tag (H (1, x)) := PreconnectedSpace.constant inferInstance hc
    simpa using he
  have h := (fix ⟨⊥⟩).symm.trans ((congrArg (fun y => tag (e.toFun y))
    (uniq (e.invFun ⟨⊥⟩) (e.invFun ⟨⊤⟩))).trans (fix ⟨⊤⟩))
  simp [tag] at h

end
end Small

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300663.main) := by
  intro h
  obtain ⟨e⟩ := h 1 Small.X Small.A
  exact Small.impossible e
