import OMAStatements.S_mo_453995

open OMA.S_mo_453995

namespace Mo453995Proof

noncomputable def coordinate : Rn 1 ≃ₜ ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.trans
    (Homeomorph.piUnique _)

def transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X ≃ₜ X) : Y ≃ₜ Y :=
  (e.symm.trans f).trans e

lemma transport_mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f g : X ≃ₜ X) :
    transport e (f * g) = transport e f * transport e g := by
  ext x
  change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
  rw [e.symm_apply_apply]

lemma transport_fixes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f : X ≃ₜ X} (hf : FixesOpen f) : FixesOpen (transport e f) := by
  obtain ⟨U, hU, ⟨x, hx⟩, hfix⟩ := hf
  refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, ⟨e x, ?_⟩, ?_⟩
  · simpa using hx
  · intro y hy
    change e (f (e.symm y)) = y
    rw [hfix hy]
    exact e.apply_symm_apply y

lemma no_peak {f : ℝ → ℝ} (hf : Continuous f) (hi : Function.Injective f)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h₁ : f a < f b) (h₂ : f c < f b) : False := by
  by_cases hac : f a ≤ f c
  · obtain ⟨x, hx, he⟩ :=
      intermediate_value_Icc hab.le hf.continuousOn (show f c ∈ Set.Icc (f a) (f b) from
        ⟨hac, h₂.le⟩)
    have hxc : x = c := hi he
    exact (not_le_of_gt hbc) (hxc ▸ hx.2)
  · have hm : Continuous (fun x => -f x) := hf.neg
    have hmem : -f a ∈ Set.Icc ((fun x => -f x) b) ((fun x => -f x) c) := by
      exact ⟨by linarith, by linarith [lt_of_not_ge hac]⟩
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hbc.le hm.continuousOn hmem
    have hxa : x = a := hi (by simpa only [neg_inj] using he)
    exact (not_le_of_gt hab) (hxa ▸ hx.1)

lemma triple (f : ℝ ≃ₜ ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a) := by
  have hn₁ : f a ≠ f b := fun he => hab.ne (f.injective he)
  have hn₂ : f b ≠ f c := fun he => hbc.ne (f.injective he)
  rcases lt_or_gt_of_ne hn₁ with ha | ha <;> rcases lt_or_gt_of_ne hn₂ with hc | hc
  · exact Or.inl ⟨ha, hc⟩
  · exact (no_peak f.continuous f.injective hab hbc ha hc).elim
  · exact (no_peak f.continuous.neg (fun _ _ h => f.injective (neg_inj.mp h))
      hab hbc (neg_lt_neg ha) (neg_lt_neg hc)).elim
  · exact Or.inr ⟨hc, ha⟩

lemma fixes_mono (f : ℝ ≃ₜ ℝ) (hf : FixesOpen f) : StrictMono f := by
  obtain ⟨U, hU, ⟨u, hu⟩, hfix⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u hu
  let v := u + ε / 2
  have hv : v ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show v - u = ε / 2 by dsimp [v]; ring,
      abs_of_pos (by linarith : 0 < ε / 2)]
    linarith
  have huv : u < v := by dsimp [v]; linarith
  have hfuv : f u < f v := by simpa only [hfix hu, hfix hv, id_eq] using huv
  intro x y hxy
  let a := min x u - 1
  let b := max y v + 1
  have hax : a < x := by dsimp [a]; linarith [min_le_left x u]
  have hau : a < u := by dsimp [a]; linarith [min_le_right x u]
  have hyb : y < b := by dsimp [b]; linarith [le_max_left y v]
  have hvb : v < b := by dsimp [b]; linarith [le_max_right y v]
  have hafv : f a < f v := by
    rcases triple f hau huv with h | h
    · exact h.1.trans h.2
    · exact (h.1.asymm hfuv).elim
  have hafb : f a < f b := by
    rcases triple f (hau.trans huv) hvb with h | h
    · exact h.1.trans h.2
    · exact (h.2.asymm hafv).elim
  have hxfb : f x < f b := by
    rcases triple f hax (hxy.trans hyb) with h | h
    · exact h.2
    · exact ((h.1.trans h.2).asymm hafb).elim
  rcases triple f hxy hyb with h | h
  · exact h.1
  · exact ((h.1.trans h.2).asymm hxfb).elim

lemma prod_mono {X : Type*} [TopologicalSpace X] (e : X ≃ₜ ℝ)
    (l : List (X ≃ₜ X)) (hl : ∀ g ∈ l, FixesOpen g) :
    StrictMono (transport e l.prod) := by
  induction l with
  | nil =>
    intro x y hxy
    change e (e.symm x) < e (e.symm y)
    simpa using hxy
  | cons g l ih =>
    rw [List.prod_cons, transport_mul]
    exact (fixes_mono _ (transport_fixes e (hl g (by simp)))).comp
      (ih fun a ha => hl a (by simp [ha]))

lemma strict_min {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => min (f x) (g x)) := by
  intro x y h
  exact lt_min ((min_le_left _ _).trans_lt (hf h)) ((min_le_right _ _).trans_lt (hg h))

lemma strict_max {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => max (f x) (g x)) := by
  intro x y h
  exact max_lt ((hf h).trans_le (le_max_left _ _)) ((hg h).trans_le (le_max_right _ _))

lemma two_factors (f : ℝ ≃ₜ ℝ) (hf : StrictMono f) :
    ∃ h g : ℝ ≃ₜ ℝ, FixesOpen h ∧ FixesOpen g ∧ h * g = f := by
  let b := 2 * |f 0| + 1
  let lo : ℝ → ℝ := fun x => min x ((3 * x - b) / 2)
  let hi : ℝ → ℝ := fun x => max x ((x + b) / 2)
  let p : ℝ → ℝ := fun x => max (min (f x) (hi x)) (lo x)
  have hlo : Continuous lo := by dsimp [lo]; fun_prop
  have hhi : Continuous hi := by dsimp [hi]; fun_prop
  have hp : Continuous p := (f.continuous.min hhi).max hlo
  have hpl : StrictMono lo := strict_min strictMono_id (by
    intro x y hxy
    change (3 * x - b) / 2 < (3 * y - b) / 2
    linarith)
  have hpr : StrictMono hi := strict_max strictMono_id (by
    intro x y hxy
    change (x + b) / 2 < (y + b) / 2
    linarith)
  have hpm : StrictMono p := strict_max (strict_min hf hpr) hpl
  have hp_right (x : ℝ) (hx : b ≤ x) : p x = x := by
    have h₁ : x ≤ (3 * x - b) / 2 := by linarith
    have h₂ : (x + b) / 2 ≤ x := by linarith
    dsimp [p, lo, hi]
    rw [min_eq_left h₁, max_eq_left h₂, max_eq_right (min_le_right _ _)]
  have hs : Function.Surjective p := by
    intro y
    let a := min y (2 * y - b)
    let c := max y b
    have hay : a ≤ y := min_le_left _ _
    have hac : a ≤ c := hay.trans (le_max_left _ _)
    have hhi' : hi a ≤ y := by
      have ha' : a ≤ 2 * y - b := min_le_right _ _
      exact max_le hay (by linarith)
    have hpa : p a ≤ y :=
      max_le ((min_le_right _ _).trans hhi') ((min_le_left _ _).trans hay)
    have hpc : y ≤ p c := by rw [hp_right c (le_max_right _ _)]; exact le_max_left _ _
    obtain ⟨x, _, he⟩ := intermediate_value_Icc hac hp.continuousOn (show
      y ∈ Set.Icc (p a) (p c) from ⟨hpa, hpc⟩)
    exact ⟨x, he⟩
  let g := (hpm.orderIsoOfSurjective p hs).toHomeomorph
  have hg (x : ℝ) : g x = p x := rfl
  have hgf : FixesOpen g := by
    refine ⟨Set.Ioi b, isOpen_Ioi, ⟨b + 1, by change b < b + 1; linarith⟩, ?_⟩
    intro x hx
    exact (hg x).trans (hp_right x (le_of_lt hx))
  let U := {x : ℝ | lo x < f x ∧ f x < hi x}
  have hU : IsOpen U := (isOpen_lt hlo f.continuous).inter (isOpen_lt f.continuous hhi)
  have h0 : (0 : ℝ) ∈ U := by
    change lo 0 < f 0 ∧ f 0 < hi 0
    constructor
    · apply (min_le_right _ _).trans_lt
      dsimp [b]
      linarith [neg_abs_le (f 0)]
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      dsimp [b]
      linarith [le_abs_self (f 0)]
  have hgfU (x : ℝ) (hx : x ∈ U) : g x = f x := by
    change lo x < f x ∧ f x < hi x at hx
    rw [hg]
    change max (min (f x) (hi x)) (lo x) = f x
    rw [min_eq_left hx.2.le, max_eq_left hx.1.le]
  let h := f * g.symm
  have hh : FixesOpen h := by
    refine ⟨g.symm ⁻¹' U, hU.preimage g.symm.continuous, ⟨g 0, ?_⟩, ?_⟩
    · change g.symm (g 0) ∈ U
      simpa using h0
    · intro x hx
      change f (g.symm x) = x
      rw [← hgfU _ hx, g.apply_symm_apply]
  refine ⟨h, g, hh, hgf, ?_⟩
  ext x
  change f (g.symm (g x)) = f x
  rw [g.symm_apply_apply]

end Mo453995Proof

open Mo453995Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453995.main) := by
  intro h
  obtain ⟨f, k, _, hk, hb⟩ := h 1 Nat.one_pos 2
  have hd : HasDecomposition f k := hk.1
  obtain ⟨_, l, _, rfl, hl⟩ := hd
  obtain ⟨g, j, hg, hj, he⟩ := two_factors _ (prod_mono coordinate l hl)
  have h₂ : HasDecomposition l.prod 2 := by
    refine ⟨by decide, [transport coordinate.symm g, transport coordinate.symm j], rfl, ?_, ?_⟩
    · rw [List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← transport_mul, he]
      apply Homeomorph.ext
      intro x
      change coordinate.symm (coordinate (l.prod (coordinate.symm (coordinate x)))) = l.prod x
      simp
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact transport_fixes coordinate.symm hg
      · exact transport_fixes coordinate.symm hj
  exact (not_lt_of_ge (hk.2 h₂)) hb
