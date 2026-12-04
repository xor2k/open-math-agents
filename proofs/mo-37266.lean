import OMAStatements.S_mo_37266

open OMA.S_mo_37266

namespace OMA.Mo37266

lemma val_mix (p : Plane) (x y : Pt) (t : ℝ) :
    val p (mix x y t) = (1 - t) * val p x + t * val p y := by
  simp only [val, mix]
  ring

lemma segment_boundary (s : Finset Plane) (hs : s.Nonempty) (x y : Pt)
    (hy : skeleton s y) (p : Plane) (hp : p ∈ s)
    (hmax : ∀ q ∈ s, val q x ≤ val p x) :
    ∃ t : ℝ, 0 ≤ t ∧ skeleton s (mix x y t) ∧
      ∀ q ∈ s, val q (mix x y t) ≤ val p (mix x y t) := by
  classical
  let cut (q : Plane) : ℝ :=
    if val q y ≤ val p y then 1
    else (val p x - val q x) / ((val p x - val q x) + (val q y - val p y))
  have hden (q : Plane) (hq : q ∈ s) (h : ¬ val q y ≤ val p y) :
      0 < (val p x - val q x) + (val q y - val p y) :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hmax q hq))
      (sub_pos.mpr (lt_of_not_ge h))
  have hdiff (q : Plane) (t : ℝ) :
      val p (mix x y t) - val q (mix x y t) =
        (val p x - val q x) - t * ((val p x - val q x) + (val q y - val p y)) := by
    rw [val_mix, val_mix]
    ring
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image s cut hs
  have ht0 : 0 ≤ cut q := by
    dsimp [cut]
    split
    · norm_num
    · rename_i h
      exact div_nonneg (sub_nonneg.mpr (hmax q hq)) (hden q hq h).le
  have ht1 : cut q ≤ 1 := by
    dsimp [cut]
    split
    · exact le_rfl
    · rename_i h
      apply (div_le_iff₀ (hden q hq h)).mpr
      linarith [lt_of_not_ge h]
  refine ⟨cut q, ht0, ?_, ?_⟩
  · by_cases h : val q y ≤ val p y
    · have he : mix x y (cut q) = y := by
        have hc : cut q = 1 := if_pos h
        rw [hc]
        apply Prod.ext <;> simp [mix]
      rwa [he]
    · have hne : p ≠ q := by
        intro he
        subst q
        exact h le_rfl
      refine Or.inr (Or.inr ⟨p, hp, q, hq, hne, sub_eq_zero.mp ?_⟩)
      have hc : cut q = (val p x - val q x) /
          ((val p x - val q x) + (val q y - val p y)) := if_neg h
      rw [hdiff, hc, div_mul_cancel₀ _ (ne_of_gt (hden q hq h)), sub_self]
  · intro r hr
    by_cases h : val r y ≤ val p y
    · rw [val_mix, val_mix]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmax r hr) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h ht0)
    · have hc : cut r = (val p x - val r x) /
          ((val p x - val r x) + (val r y - val p y)) := if_neg h
      have ht := hmin r hr
      rw [hc] at ht
      apply sub_nonneg.mp
      rw [hdiff]
      exact sub_nonneg.mpr ((le_div_iff₀ (hden r hr h)).mp ht)

lemma touch_steps (f : Pt → ℝ) (x : Pt) (h k : ℝ)
    (hx : flatX f x h) (hy : flatY f (sx x h) k) (p : Plane)
    (hp : touches f p (sy (sx x h) k)) :
    touches f p x ∧ touches f p (sx x h) := by
  have hY : 2 * val p (sy (sx x h) k) =
      val p (sx x h) + val p (sy (sx x h) (2 * k)) := by
    simp only [val, sx, sy]
    ring
  change 2 * f (sy (sx x h) k) = f (sx x h) + f (sy (sx x h) (2 * k)) at hy
  rw [← hp.1] at hy
  have hz : val p (sx x h) = f (sx x h) := by
    linarith [hp.2 (sx x h), hp.2 (sy (sx x h) (2 * k))]
  have hX : 2 * val p (sx x h) = val p x + val p (sx x (2 * h)) := by
    simp only [val, sx]
    ring
  change 2 * f (sx x h) = f x + f (sx x (2 * h)) at hx
  rw [← hz] at hx
  have hw : val p x = f x := by
    linarith [hp.2 x, hp.2 (sx x (2 * h))]
  exact ⟨⟨hw, hp.2⟩, ⟨hz, hp.2⟩⟩

end OMA.Mo37266

open OMA.Mo37266

theorem OMA.solution : type_of% @OMA.S_mo_37266.main := by
  constructor
  · intro f s hs hf hl hsk x
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun p => val p x) hs
    obtain ⟨r, hr, hrl⟩ := hf x
    refine ⟨p, hp, le_antisymm ?_ (hl p hp x)⟩
    let y : Pt := (0, 2 * x.2)
    let z : Pt := (2 * x.1, 0)
    have hm : mix y z (1 / 2) = x := by
      apply Prod.ext <;> (simp only [mix, y, z]; ring)
    have hside : ∃ w, skeleton s w ∧
        val r x - val p x ≤ val r w - val p w := by
      by_cases h : val r x - val p x ≤ val r y - val p y
      · exact ⟨y, Or.inl rfl, h⟩
      · refine ⟨z, Or.inr (Or.inl rfl), ?_⟩
        have hrm := val_mix r y z (1 / 2)
        have hpm := val_mix p y z (1 / 2)
        rw [hm] at hrm hpm
        linarith
    obtain ⟨w, hw, hwgap⟩ := hside
    obtain ⟨t, ht, htw, hdom⟩ := segment_boundary s hs x w hw p hp hmax
    obtain ⟨q, hq, hqeq⟩ := hsk _ htw
    have hgap : val r x - val p x ≤ val r (mix x w t) - val p (mix x w t) := by
      rw [val_mix, val_mix]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hwgap)]
    linarith [hrl (mix x w t), hdom q hq]
  · intro f x h k hh hk hx hy p hp
    obtain ⟨hp0, hp1⟩ := touch_steps f x h k hx hy p hp
    refine ⟨hp0, ?_⟩
    intro q hq
    obtain ⟨hq0, hq1⟩ := touch_steps f x h k hx hy q hq
    have e0 := hp0.1.trans hq0.1.symm
    have e1 := hp1.1.trans hq1.1.symm
    have e2 := hp.1.trans hq.1.symm
    have ea : (p.a - q.a) * h = 0 := by
      calc
        _ = (val p (sx x h) - val q (sx x h)) - (val p x - val q x) := by
          simp only [val, sx]
          ring
        _ = 0 := by rw [e0, e1]; ring
    have eb : (p.b - q.b) * k = 0 := by
      calc
        _ = (val p (sy (sx x h) k) - val q (sy (sx x h) k)) -
            (val p (sx x h) - val q (sx x h)) := by
          simp only [val, sx, sy]
          ring
        _ = 0 := by rw [e1, e2]; ring
    have ha : p.a = q.a := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_right (ne_of_gt hh))
    have hb : p.b = q.b := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_right (ne_of_gt hk))
    have hc : p.c = q.c := by
      simp only [val, ha, hb] at e0
      linarith
    cases p
    cases q
    simp_all
