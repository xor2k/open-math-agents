import OMAStatements.S_mo_473013
open OMA.S_mo_473013

def moEdge (i : Dir) : ZPt := vtx (i+1) - vtx i

def moDet (w : ZPt) (q : Pt) : ℝ := (w.1 : ℝ)*q.2-(w.2 : ℝ)*q.1

def moWall (j : Dir) (q : ZPt) : ℤ :=
  (moEdge j).1*(q.2-(vtx j).2) - (moEdge j).2*(q.1-(vtx j).1)

lemma moTurn (c : ZPt) (i : Dir) (d : Pt) :
    turns (toPt (start ⟨c,i⟩)) (toPt (finish ⟨c,i⟩)) d = moDet (moEdge i) d := by
  simp [turns, toPt, start, finish, corner, moDet, moEdge]

lemma moPair (i j : Dir) :
    moEdge j = -moEdge i ∨
    (0 ≤ moWall j (vtx i - 3 • step i) ∧
     0 ≤ moWall j (vtx (i+1) - 3 • step i) ∧
     0 < moWall j (vtx i - 3 • step i) + moWall j (vtx (i+1) - 3 • step i)) := by
  fin_cases i <;> fin_cases j <;> decide

lemma moDetNeg (w : ZPt) (d : Pt) : moDet (-w) d = -moDet w d := by
  simp [moDet]
  ring

lemma moAtWall (c : ZPt) (i j : Dir) (s : ℝ) :
    moDet (moEdge j)
      (mix (toPt (start ⟨c,i⟩)) (toPt (finish ⟨c,i⟩)) s -
        toPt (start ⟨c + step i,j⟩)) =
    (1-s) * (moWall j (vtx i - 3 • step i) : ℝ) +
      s * (moWall j (vtx (i+1) - 3 • step i) : ℝ) := by
  simp [moDet, moWall, toPt, mix, start, finish, corner, nsmul_eq_mul]
  ring

lemma moSameWall (c : ZPt) (j : Dir) (s : ℝ) :
    moDet (moEdge j)
      (mix (toPt (start ⟨c,j⟩)) (toPt (finish ⟨c,j⟩)) s -
        toPt (start ⟨c,j⟩)) = 0 := by
  simp [moDet, moEdge, mix, toPt, start, finish, corner]
  ring

lemma moAdj (p d : Pt) (c : ZPt) (i j : Dir) (u v : ℝ)
    (hu : visits p d u ⟨c,i⟩) (hv : visits p d v ⟨c+step i,j⟩) : u < v := by
  obtain ⟨hi,s,hs,hs',he⟩ := hu
  obtain ⟨hj,t,ht,ht',hf⟩ := hv
  rw [moTurn] at hi hj
  rcases moPair i j with h | ⟨h₁,h₂,h₃⟩
  · rw [h, moDetNeg] at hj
    linarith
  · have H := moAtWall c i j s
    rw [← he] at H
    have H' := moSameWall (c+step i) j t
    rw [← hf] at H'
    have h₁' : (0 : ℝ) ≤ (moWall j (vtx i - 3 • step i) : ℝ) := by exact_mod_cast h₁
    have h₂' : (0 : ℝ) ≤ (moWall j (vtx (i+1) - 3 • step i) : ℝ) := by exact_mod_cast h₂
    have h₃' : (0 : ℝ) < (moWall j (vtx i - 3 • step i) : ℝ) +
          (moWall j (vtx (i+1) - 3 • step i) : ℝ) := by exact_mod_cast h₃
    have hp : 0 < moDet (moEdge j) (pos p d u - toPt (start ⟨c+step i,j⟩)) := by
      rw [H]
      rcases lt_or_eq_of_le h₁' with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs') h) (mul_nonneg hs.le h₂')
      · rw [← h] at h₃' ⊢
        simpa using mul_pos hs (by simpa using h₃')
    have hdiff : moDet (moEdge j) (pos p d u - toPt (start ⟨c+step i,j⟩)) -
        moDet (moEdge j) (pos p d v - toPt (start ⟨c+step i,j⟩)) =
        (u-v) * moDet (moEdge j) d := by
      simp [moDet, pos]
      ring
    rw [H', sub_zero] at hdiff
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_gt hn)) hj.le
    linarith

def moEval (f : ℝ × ℝ × ℝ) (q : Pt) : ℝ := f.1*q.1 + f.2.1*q.2 + f.2.2

def moGood (f : ℝ × ℝ × ℝ) (e : Gate) : Prop :=
  moEval f (toPt (start e)) < 0 ∧ 0 < moEval f (toPt (finish e))

def moCast (f : ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ := (f.1,f.2.1,f.2.2)

lemma moCastGood (f : ℚ × ℚ × ℚ) (e : Gate) :
    moGood (moCast f) e ↔ separates f e := by
  simp only [moGood, moCast, moEval, separates, score, toPt]
  exact_mod_cast Iff.rfl

lemma moOpen (es : List Gate) : IsOpen {f | ∀ e ∈ es, moGood f e} := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h₁ : Continuous (fun f => moEval f (toPt (start e))) := by
      unfold moEval
      fun_prop
    have h₂ : Continuous (fun f => moEval f (toPt (finish e))) := by
      unfold moEval
      fun_prop
    have H := ((isOpen_lt h₁ (continuous_const (y := (0 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) h₂)).inter ih
    simpa only [List.mem_cons, forall_eq_or_imp, moGood, Set.ofPred_and, Set.inter_assoc] using H

lemma moRational (es : List Gate) (f : ℝ × ℝ × ℝ)
    (h : ∀ e ∈ es, moGood f e) : ∃ g, ∀ e ∈ es, separates g e := by
  have hd : DenseRange moCast := by
    exact Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  obtain ⟨g,hg⟩ := hd.exists_mem_open (moOpen es) ⟨f,h⟩
  exact ⟨g, fun e he => (moCastGood g e).mp (hg e he)⟩

lemma moEvalMix (f : ℝ × ℝ × ℝ) (a b : Pt) (s : ℝ) :
    moEval f (mix a b s) = moEval f a + s * (moEval f b - moEval f a) := by
  simp [moEval, mix]
  ring

lemma moVisitGood (p d : Pt) (t : ℝ) (e : Gate) (h : visits p d t e) :
    moGood (-d.2,d.1,d.2*p.1-d.1*p.2) e := by
  obtain ⟨hd,s,hs,hs',he⟩ := h
  let f : ℝ × ℝ × ℝ := (-d.2,d.1,d.2*p.1-d.1*p.2)
  have hz : moEval f (pos p d t) = 0 := by
    simp [moEval, f, pos]
    ring
  rw [he, moEvalMix] at hz
  have hh : moEval f (toPt (finish e)) - moEval f (toPt (start e)) =
      -turns (toPt (start e)) (toPt (finish e)) d := by
    simp [moEval, f, turns]
    ring
  have hp : 0 < moEval f (toPt (finish e)) - moEval f (toPt (start e)) := by
    rw [hh]
    linarith
  have ha := mul_pos hs hp
  have hb := mul_pos (sub_pos.mpr hs') hp
  constructor <;> nlinarith only [hz, ha, hb]

lemma moOrderedMem (p d : Pt) (es : List Gate) (t : ℝ) (h : ordered p d es t)
    (e : Gate) (he : e ∈ es) : ∃ u, visits p d u e := by
  induction es generalizing t with
  | nil => simp at he
  | cons g es ih =>
    obtain ⟨u,_,hu,hs⟩ := h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨u,hu⟩
    · exact ih u hs he

lemma moLineParam (a b k : ℝ) (p q : Pt) (hn : a ≠ 0 ∨ b ≠ 0)
    (hp : moEval (a,b,k) p = 0) (hq : moEval (a,b,k) q = 0) :
    ∃ t, pos p (b,-a) t = q := by
  simp only [moEval] at hp hq
  by_cases ha : a = 0
  · have hb := hn.resolve_left (fun h => h ha)
    refine ⟨(q.1-p.1)/b, Prod.ext ?_ ?_⟩
    · change p.1 + (q.1-p.1)/b*b = q.1
      field_simp
      ring
    · have h : b*p.2 = b*q.2 := by simp only [ha, zero_mul, zero_add] at hp hq; linarith
      simpa [pos, ha] using mul_left_cancel₀ hb h
  · refine ⟨(p.2-q.2)/a, Prod.ext ?_ ?_⟩
    · change p.1 + (p.2-q.2)/a*b = q.1
      field_simp
      linear_combination hp - hq
    · change p.2 + (p.2-q.2)/a*(-a) = q.2
      field_simp
      ring

lemma moBasePoint (a b k : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ p, moEval (a,b,k) p = 0 := by
  rcases hn with ha | hb
  · refine ⟨(-k/a,0), ?_⟩
    simp only [moEval, mul_zero, add_zero]
    field_simp
    ring
  · refine ⟨(0,-k/b), ?_⟩
    simp only [moEval, mul_zero, zero_add]
    field_simp
    ring

lemma moGoodCross (a b k : ℝ) (p : Pt) (e : Gate) (hn : a ≠ 0 ∨ b ≠ 0)
    (hp : moEval (a,b,k) p = 0) (h : moGood (a,b,k) e) :
    ∃ t, visits p (b,-a) t e := by
  let A := toPt (start e)
  let B := toPt (finish e)
  let x := moEval (a,b,k) A
  let y := moEval (a,b,k) B
  have hx : x < 0 := h.1
  have hy : 0 < y := h.2
  have hd : 0 < y-x := sub_pos.mpr (hx.trans hy)
  let s := -x/(y-x)
  have hs : 0 < s := div_pos (neg_pos.mpr hx) hd
  have hs' : s < 1 := by
    apply (div_lt_iff₀ hd).mpr
    linarith
  have hz : moEval (a,b,k) (mix A B s) = 0 := by
    rw [moEvalMix]
    change x + s*(y-x) = 0
    dsimp only [s]
    field_simp
    ring
  obtain ⟨t,ht⟩ := moLineParam a b k p (mix A B s) hn hp hz
  have he : turns A B (b,-a) = -(y-x) := by
    simp only [turns, x, y, moEval]
    ring
  exact ⟨t, he.trans_lt (neg_neg_of_pos hd), s, hs, hs', ht⟩

lemma moBuild (p d : Pt) (c : ZPt) (i : Dir) (ds : List Dir)
    (h : ∀ e ∈ gates c (i::ds), ∃ t, visits p d t e) :
    ∃ t, visits p d t ⟨c,i⟩ ∧ ordered p d (gates (c+step i) ds) t := by
  induction ds generalizing c i with
  | nil =>
    obtain ⟨t,ht⟩ := h ⟨c,i⟩ (List.mem_cons_self ..)
    exact ⟨t,ht,trivial⟩
  | cons j ds ih =>
    obtain ⟨t,ht⟩ := h ⟨c,i⟩ (List.mem_cons_self ..)
    obtain ⟨u,hu,ho⟩ := ih (c+step i) j
      (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨t,ht,u,moAdj p d c i j t u ht hu,hu,ho⟩

lemma moGoodOrdered (a b k : ℝ) (c : ZPt) (ds : List Dir)
    (h : ∀ e ∈ gates c ds, moGood (a,b,k) e) :
    ∃ (p d : Pt) (t : ℝ), ordered p d (gates c ds) t := by
  cases ds with
  | nil => exact ⟨0,0,0,trivial⟩
  | cons i ds =>
    have hh := h ⟨c,i⟩ (List.mem_cons_self ..)
    have hn : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨hx,hy⟩ := hh
      simp only [moEval, hn.1, hn.2, zero_mul, zero_add] at hx hy
      exact (lt_asymm hx hy)
    obtain ⟨p,hp⟩ := moBasePoint a b k hn
    obtain ⟨t,ht,ht'⟩ := moBuild p (b,-a) c i ds
      (fun e he => moGoodCross a b k p e hn hp (h e he))
    exact ⟨p,(b,-a),t-1,t,by linarith,ht,ht'⟩

def moProj (w c : ZPt) : ℤ := w.1*c.1 + w.2*c.2

lemma moProjAdd (w c z : ZPt) : moProj w (c+z) = moProj w c + moProj w z := by
  simp [moProj]
  ring

lemma moChoose (d : Pt) :
    ∃ w : ZPt, |w.1| ≤ 2 ∧ |w.2| ≤ 2 ∧
      ∀ i : Dir, moDet (moEdge i) d < 0 → 1 ≤ moProj w (step i) := by
  refine ⟨(if 0 < d.1+2*d.2 then
    if 0 < -d.1+d.2 then
      if 0 < -2*d.1-d.2 then (-1,1) else (1,2)
    else (2,1)
  else if 0 < -d.1+d.2 then (-2,-1)
  else if 0 < -2*d.1-d.2 then (-1,-2) else (1,-1)), ?_⟩
  split_ifs <;> refine ⟨by decide, by decide, ?_⟩
  all_goals
    intro i hi
    fin_cases i
    · first | decide | (change moDet (-2,1) d < 0 at hi; norm_num [moDet] at hi; linarith)
    · first | decide | (change moDet (-1,-1) d < 0 at hi; norm_num [moDet] at hi; linarith)
    · first | decide | (change moDet (1,-2) d < 0 at hi; norm_num [moDet] at hi; linarith)
    · first | decide | (change moDet (2,-1) d < 0 at hi; norm_num [moDet] at hi; linarith)
    · first | decide | (change moDet (1,1) d < 0 at hi; norm_num [moDet] at hi; linarith)
    · first | decide | (change moDet (-1,2) d < 0 at hi; norm_num [moDet] at hi; linarith)

lemma moCount (p d : Pt) (w : ZPt)
    (hw : ∀ i : Dir, moDet (moEdge i) d < 0 → 1 ≤ moProj w (step i))
    (c : ZPt) (ds : List Dir) (t : ℝ) (ho : ordered p d (gates c ds) t) :
    (ds.length : ℤ) ≤ moProj w (dest c ds) - moProj w c := by
  induction ds generalizing c t with
  | nil => simp [dest]
  | cons i ds ih =>
    obtain ⟨u,_,hv,hr⟩ := ho
    have hs := hv.1
    rw [moTurn] at hs
    have H := ih (c+step i) u hr
    rw [moProjAdd] at H
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, dest]
    linarith [hw i hs]

lemma moProjBound (w c : ZPt) (h₁ : |w.1| ≤ 2) (h₂ : |w.2| ≤ 2) :
    moProj w c ≤ 2 * ((c.1.natAbs : ℤ) + (c.2.natAbs : ℤ)) := by
  calc
    moProj w c ≤ |moProj w c| := le_abs_self _
    _ ≤ |w.1*c.1| + |w.2*c.2| := abs_add_le _ _
    _ = |w.1| * |c.1| + |w.2| * |c.2| := by simp only [abs_mul]
    _ ≤ 2*|c.1| + 2*|c.2| :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    _ = _ := by rw [Int.natCast_natAbs, Int.natCast_natAbs]; ring

lemma moBound (p d : Pt) (ds : List Dir) (t : ℝ) (ho : ordered p d (gates 0 ds) t) :
    ds.length ≤ limit (dest 0 ds) := by
  obtain ⟨w,h₁,h₂,hw⟩ := moChoose d
  have H := moCount p d w hw 0 ds t ho
  have HB := moProjBound w (dest 0 ds) h₁ h₂
  have hz : moProj w 0 = 0 := by simp [moProj]
  rw [hz, sub_zero] at H
  have ht := H.trans HB
  unfold limit
  omega

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := by
  intro c a
  constructor
  · rintro ⟨ds, hm, p, d, t, ho⟩
    refine ⟨ds, ?_, hm, moRational (gates 0 ds) (-d.2,d.1,d.2*p.1-d.1*p.2) ?_⟩
    · rw [← hm.1]
      exact moBound p d ds t ho
    · intro e he
      obtain ⟨u, hu⟩ := moOrderedMem p d (gates 0 ds) t ho e he
      exact moVisitGood p d u e hu
  · rintro ⟨ds, _, hm, f, hf⟩
    refine ⟨ds, hm, ?_⟩
    exact moGoodOrdered (moCast f).1 (moCast f).2.1 (moCast f).2.2 0 ds
      (fun e he => (moCastGood f e).mpr (hf e he))
