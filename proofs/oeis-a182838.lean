import OMAStatements.S_oeis_a182838

open OMA.S_oeis_a182838

namespace A182838Proof

def valid (e : Edge) : Prop :=
  e.2.2 = e.1.2 + 1 ∧
  (e.1.2 % 2 = 0 ∧ e.2.1 = e.1.1 ∨
   e.1.2 % 2 = 1 ∧ (e.2.1 = e.1.1 - 1 ∨ e.2.1 = e.1.1 + 1))

def atPoint (p : Point) (e : Edge) : Prop := e.1 = p ∨ e.2 = p

set_option maxHeartbeats 0 in
lemma mem_inc (p : Point) (e : Edge) :
    e ∈ incidentEdges p ↔ valid e ∧ atPoint p e := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  by_cases h : y % 2 = 0
  · have h₁ : y < y + 1 := by omega
    have h₂ : ¬ y < y - 1 := by omega
    simp [incidentEdges, orderedEdge, h, h₁, h₂, valid, atPoint, Prod.mk.injEq]
    omega
  · have h₁ : ¬ y < y + -1 := by omega
    simp [incidentEdges, orderedEdge, h, h₁, valid, atPoint, Prod.mk.injEq]
    omega

lemma grow_mem (allow : Edge → Bool) (s : Finset Edge) (e : Edge) :
    e ∈ grow allow s ↔ e ∈ s ∨ allow e = true ∧
      ∃ p, e ∈ incidentEdges p ∧ (incidentEdges p ∩ s).card = 1 := by
  classical
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro (he | ⟨p, ⟨_, hp⟩, hi, ha⟩)
    · exact Or.inl he
    · exact Or.inr ⟨ha, p, hi, hp⟩
  · rintro (he | ⟨ha,p,hi,hp⟩)
    · exact Or.inl he
    · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ s).card)
      obtain ⟨hfi,hfs⟩ := Finset.mem_inter.mp hf
      have hh := (mem_inc p f).mp hfi
      exact Or.inr ⟨p, ⟨⟨f,hfs, by rcases hh.2 with he | he <;> simp [← he]⟩,hp⟩,hi,ha⟩

abbrev full (n : ℕ) := toothpicks (fun _ => true) ((0,0),(0,1)) (n+1)
abbrev quad (n : ℕ) := toothpicks inQuadrant ((0,1),(1,2)) n

def rx (e : Edge) : Edge := ((-e.1.1,e.1.2),(-e.2.1,e.2.2))
def ry (e : Edge) : Edge := ((e.2.1,1-e.2.2),(e.1.1,1-e.1.2))
def px (p : Point) : Point := (-p.1,p.2)
def py (p : Point) : Point := (p.1,1-p.2)

@[simp] lemma rx_rx (e : Edge) : rx (rx e) = e := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [rx]

@[simp] lemma ry_ry (e : Edge) : ry (ry e) = e := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [ry]

lemma inc_rx (p : Point) (e : Edge) :
    rx e ∈ incidentEdges (px p) ↔ e ∈ incidentEdges p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp [mem_inc, rx, px, valid, atPoint, Prod.mk.injEq]
  omega

lemma inc_ry (p : Point) (e : Edge) :
    ry e ∈ incidentEdges (py p) ↔ e ∈ incidentEdges p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp [mem_inc, ry, py, valid, atPoint, Prod.mk.injEq]
  omega

lemma card_reflect (r : Edge → Edge) (q : Point → Point)
    (inv : ∀ e, r (r e) = e)
    (inc : ∀ p e, r e ∈ incidentEdges (q p) ↔ e ∈ incidentEdges p)
    (s : Finset Edge) (hs : ∀ e, r e ∈ s ↔ e ∈ s) (p : Point) :
    (incidentEdges (q p) ∩ s).card = (incidentEdges p ∩ s).card := by
  have hr : Function.Injective r := fun a b h => by rw [← inv a, ← inv b, h]
  rw [← Finset.card_map ⟨r, hr⟩]
  congr 1
  ext e
  have hm (a : Edge) : r a ∈ (incidentEdges (q p) ∩ s).map ⟨r,hr⟩ ↔
      a ∈ incidentEdges (q p) ∩ s := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hr.eq_iff,
      exists_eq_right]
  simpa only [inv, Finset.mem_inter, inc, hs] using hm (r e)

lemma grow_reflect (r : Edge → Edge) (q : Point → Point)
    (inv : ∀ e, r (r e) = e)
    (inc : ∀ p e, r e ∈ incidentEdges (q p) ↔ e ∈ incidentEdges p)
    (s : Finset Edge) (hs : ∀ e, r e ∈ s ↔ e ∈ s) (e : Edge) :
    r e ∈ grow (fun _ => true) s ↔ e ∈ grow (fun _ => true) s := by
  have step (e : Edge) : e ∈ grow (fun _ => true) s → r e ∈ grow (fun _ => true) s := by
    simp only [grow_mem, true_and]
    rintro (he | ⟨p,hi,hp⟩)
    · exact Or.inl ((hs e).mpr he)
    · exact Or.inr ⟨q p,(inc p e).mpr hi,(card_reflect r q inv inc s hs p).trans hp⟩
  exact ⟨fun h => inv e ▸ step (r e) h, step e⟩

lemma full_rx (n : ℕ) (e : Edge) : rx e ∈ full n ↔ e ∈ full n := by
  induction n generalizing e with
  | zero =>
    simp only [full, toothpicks, Finset.mem_singleton]
    exact ⟨fun h => by rw [← rx_rx e, h]; rfl, fun h => by subst e; rfl⟩
  | succ n ih =>
    exact grow_reflect rx px rx_rx inc_rx _ ih e

lemma full_ry (n : ℕ) (e : Edge) : ry e ∈ full n ↔ e ∈ full n := by
  induction n generalizing e with
  | zero =>
    simp only [full, toothpicks, Finset.mem_singleton]
    exact ⟨fun h => by rw [← ry_ry e, h]; rfl, fun h => by subst e; rfl⟩
  | succ n ih =>
    exact grow_reflect ry py ry_ry inc_ry _ ih e

lemma full_valid {n : ℕ} {e : Edge} (he : e ∈ full n) : valid e := by
  induction n with
  | zero =>
    simp [full, toothpicks] at he
    subst e
    norm_num [valid]
  | succ n ih =>
    change e ∈ grow (fun _ => true) (full n) at he
    rcases (grow_mem ..).mp he with he | ⟨_,p,hp,_⟩
    · exact ih he
    · exact ((mem_inc p e).mp hp).1

lemma rule_form (l c r : Bool) :
    rule133 l c r = ((!l && !r) || (l && c && r)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma cell_out (n : ℕ) (i : ℤ) (h : i < -(n : ℤ) ∨ (n : ℤ) < i) :
    cell133 n i = decide (n ≠ 0) := by
  induction n generalizing i with
  | zero =>
    have : i ≠ 0 := by omega
    simp [cell133, this]
  | succ n ih =>
    rw [cell133, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    cases n with
    | zero => rfl
    | succ n => simp [rule_form]

def pattern (n : ℕ) (i : ℤ) : Prop :=
  i < -(n : ℤ) ∨ (n : ℤ) < i ∨
    (i % 2 = 0 ∧ -(n : ℤ) + 2 ≤ i ∧ i ≤ (n : ℤ) - 2)

instance (n : ℕ) (i : ℤ) : Decidable (pattern n i) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _ ∧ _)))

set_option maxHeartbeats 0 in
lemma cell_pattern (n : ℕ) (i : ℤ) : cell133 (n+2) i = decide (pattern (n+2) i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < -2 ∨ 2 < i
    · rw [cell_out _ _ (by omega)]
      have hp : pattern (0+2) i := by unfold pattern; omega
      simp [hp]
    · have lo : -2 ≤ i := by omega
      have hi : i ≤ 2 := by omega
      interval_cases i <;> decide
  | succ n ih =>
    change rule133 (cell133 (n+2) (i-1)) (cell133 (n+2) i)
      (cell133 (n+2) (i+1)) = _
    rw [ih, ih, ih, rule_form]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    unfold pattern
    omega

def seed : Edge := ((0,0),(0,1))

lemma full_mono (n : ℕ) : full n ⊆ full (n+1) :=
  fun _ h => (grow_mem ..).mpr (Or.inl h)

lemma seed_mem (n : ℕ) : seed ∈ full n := by
  induction n with
  | zero => simp [seed, full, toothpicks]
  | succ n ih => exact full_mono n ih

lemma allowed_iff (e : Edge) : inQuadrant e = true ↔
    0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 ∧
    (e.1.1 ≠ 0 ∨ e.2.1 ≠ 0) := by
  simp [inQuadrant]

lemma full_axis {n : ℕ} {e : Edge} (he : e ∈ full n)
    (hx : e.1.1 = 0) (hy : e.2.1 = 0) : e = seed := by
  induction n with
  | zero => simpa [full, toothpicks, seed] using he
  | succ n ih =>
    change e ∈ grow (fun _ => true) (full n) at he
    rcases (grow_mem ..).mp he with he | ⟨_,p,hp,hc⟩
    · exact ih he
    by_cases hm : e ∈ full n
    · exact ih hm
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ full n).card)
    have hfx : rx f = f := by
      have hpx : px p = p := by
        rcases ((mem_inc p e).mp hp).2 with h | h
        · rw [← h]
          rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
          simp_all [px]
        · rw [← h]
          rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
          simp_all [px]
      have hrf : rx f ∈ incidentEdges p ∩ full n := by
        rw [← hpx]
        simpa only [Finset.mem_inter, inc_rx, full_rx] using hf
      exact (Finset.card_le_one.mp (by omega : (incidentEdges p ∩ full n).card ≤ 1)) _ hrf _ hf
    have ha : f.1.1 = 0 := by
      have h := congrArg (fun z : Edge => z.1.1) hfx
      change -f.1.1 = f.1.1 at h
      omega
    have hb : f.2.1 = 0 := by
      have h := congrArg (fun z : Edge => z.2.1) hfx
      change -f.2.1 = f.2.1 at h
      omega
    have hv := ((mem_inc p e).mp hp)
    have hw := ((mem_inc p f).mp (Finset.mem_inter.mp hf).1)
    have : e = f := by
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
      obtain ⟨⟨j,k⟩,⟨l,m⟩⟩ := f
      obtain ⟨x,y⟩ := p
      simp only [valid, atPoint, Prod.mk.injEq] at hv hw
      simp only at hx hy ha hb
      simp only [Prod.mk.injEq]
      omega
    exact (hm (this ▸ (Finset.mem_inter.mp hf).2)).elim

lemma allowed_at_pos {p : Point} {e : Edge} (hp : e ∈ incidentEdges p)
    (hx : 0 < p.1) (hy : 0 < p.2) : inQuadrant e = true := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  rw [mem_inc] at hp
  rw [allowed_iff]
  simp only [valid, atPoint, Prod.mk.injEq] at hp
  dsimp at hx hy ⊢
  omega

lemma allowed_boundary_unique {p : Point} {e f : Edge}
    (he : e ∈ incidentEdges p) (hf : f ∈ incidentEdges p)
    (ha : inQuadrant e = true) (hb : inQuadrant f = true)
    (hp : p.1 = 0 ∨ p.2 = 0) : e = f := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  obtain ⟨⟨j,k⟩,⟨l,m⟩⟩ := f
  simp only [mem_inc, valid, atPoint, Prod.mk.injEq] at he hf
  simp only [allowed_iff] at ha hb
  dsimp at ha hb hp
  simp only [Prod.mk.injEq]
  omega

lemma inc_at_nonneg {p : Point} {e : Edge} (he : e ∈ incidentEdges p)
    (ha : inQuadrant e = true) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases ((mem_inc p e).mp he).2 with h | h <;> rw [← h] <;>
    exact ⟨by have := (allowed_iff e).mp ha; tauto, by have := (allowed_iff e).mp ha; tauto⟩

lemma axis_block {n : ℕ} (hn : 1 ≤ n) {p : Point} {e : Edge}
    (he : e ∈ incidentEdges p) (ha : inQuadrant e = true) (hx : p.1 = 0)
    (hc : (incidentEdges p ∩ full n).card = 1) : e ∈ full n := by
  have hpx : px p = p := by rcases p with ⟨x,y⟩; simp_all [px]
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ full n).card)
  have hrf : rx f ∈ incidentEdges p ∩ full n := by
    rw [← hpx]
    simpa only [Finset.mem_inter, inc_rx, full_rx] using hf
  have hfix := (Finset.card_le_one.mp (by omega : (incidentEdges p ∩ full n).card ≤ 1)) _ hrf _ hf
  have h₁ := congrArg (fun z : Edge => z.1.1) hfix
  have h₂ := congrArg (fun z : Edge => z.2.1) hfix
  change -f.1.1 = f.1.1 at h₁
  change -f.2.1 = f.2.1 at h₂
  have hseed := full_axis (Finset.mem_inter.mp hf).2 (by omega : f.1.1 = 0) (by omega : f.2.1 = 0)
  have hp := ((mem_inc p f).mp (Finset.mem_inter.mp hf).1).2
  rw [hseed] at hp
  rcases hp with hp | hp
  · have hh := inc_at_nonneg he ha
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
    rw [← hp] at he
    simp only [mem_inc, valid, atPoint, seed, Prod.mk.injEq] at he
    have ha := (allowed_iff _).mp ha
    dsimp at ha
    omega
  · have hg : ((0,1),(1,2)) ∈ full 1 := by decide
    have hle : full 1 ⊆ full n := (monotone_nat_of_le_succ full_mono) hn
    have hi : ((0,1),(1,2)) ∈ incidentEdges p := by rw [← hp]; decide
    have heq := allowed_boundary_unique he hi ha (by decide) (Or.inl hx)
    exact heq ▸ hle hg

lemma bottom_mirror {p : Point} {e : Edge}
    (he : e ∈ incidentEdges p) (ha : inQuadrant e = true) (hy : p.2 = 0) :
    ry e = e := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp only [mem_inc, valid, atPoint, Prod.mk.injEq] at he
  simp only [allowed_iff] at ha
  dsimp at ha hy
  simp only [ry, Prod.mk.injEq]
  omega

set_option maxHeartbeats 0 in
lemma quad_full (n : ℕ) (e : Edge) :
    e ∈ quad n ↔ e ∈ full n ∧ inQuadrant e = true := by
  induction n generalizing e with
  | zero =>
    simp [quad, full, toothpicks]
    intro h
    subst e
    decide
  | succ n ih =>
    cases n with
    | zero =>
      have hh : (full 1).filter (fun f => inQuadrant f = true) = quad 1 := by decide
      rw [← hh, Finset.mem_filter]
    | succ n =>
      change e ∈ grow inQuadrant (quad (n+1)) ↔
        e ∈ grow (fun _ => true) (full (n+1)) ∧ inQuadrant e = true
      have counts (p : Point) (hx : 0 < p.1) (hy : 0 < p.2) :
          incidentEdges p ∩ quad (n+1) = incidentEdges p ∩ full (n+1) := by
        ext f
        simp only [Finset.mem_inter, ih]
        exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,allowed_at_pos h.1 hx hy⟩⟩
      rw [grow_mem, grow_mem]
      constructor
      · rintro (he | ⟨ha,p,he,hc⟩)
        · exact ⟨Or.inl ((ih e).mp he).1, ((ih e).mp he).2⟩
        · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ quad (n+1)).card)
          obtain ⟨hfi,hfq⟩ := Finset.mem_inter.mp hf
          obtain ⟨hx,hy⟩ := inc_at_nonneg he ha
          by_cases h : 0 < p.1 ∧ 0 < p.2
          · rw [counts p h.1 h.2] at hc
            exact ⟨Or.inr ⟨rfl,p,he,hc⟩,ha⟩
          · have hp : p.1 = 0 ∨ p.2 = 0 := by omega
            have hh := allowed_boundary_unique he hfi ha ((ih f).mp hfq).2 hp
            exact ⟨Or.inl (hh ▸ ((ih f).mp hfq).1),ha⟩
      · rintro ⟨he,ha⟩
        rcases he with he | ⟨_,p,he,hc⟩
        · exact Or.inl ((ih e).mpr ⟨he,ha⟩)
        obtain ⟨hx,hy⟩ := inc_at_nonneg he ha
        by_cases hxp : p.1 = 0
        · exact Or.inl ((ih e).mpr ⟨axis_block (by omega) he ha hxp hc,ha⟩)
        by_cases hyp : p.2 = 0
        · have hi := (inc_ry p e).mpr he
          rw [bottom_mirror he ha hyp] at hi
          have hh := card_reflect ry py ry_ry inc_ry (full (n+1)) (full_ry _) p
          rw [← counts (py p) (by simpa [py] using (show 0 < p.1 by omega))
            (by simp [py, hyp])] at hh
          exact Or.inr ⟨ha,py p,hi,hh.trans hc⟩
        · exact Or.inr ⟨ha,p,he,(congrArg Finset.card (counts p (by omega) (by omega))).trans hc⟩

lemma x_bounds {n : ℕ} {e : Edge} (he : e ∈ full n) :
    -(n : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ n ∧ -(n : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ n := by
  induction n generalizing e with
  | zero =>
    simp [full, toothpicks] at he
    subst e
    norm_num
  | succ n ih =>
    change e ∈ grow (fun _ => true) (full n) at he
    rcases (grow_mem ..).mp he with he | ⟨_,p,hp,hc⟩
    · have h := ih he
      omega
    · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ full n).card)
      have h := ih (Finset.mem_inter.mp hf).2
      have ha := ((mem_inc p f).mp (Finset.mem_inter.mp hf).1).2
      have hb := (mem_inc p e).mp hp
      dsimp [valid] at hb
      rcases ha with ha | ha <;> rcases hb.2 with hb' | hb' <;>
        have hh := congrArg Prod.fst (ha.trans hb'.symm) <;> omega

lemma vertical_bound {n : ℕ} {e : Edge} (he : e ∈ full (n+1)) (h : e.1.1 = e.2.1) :
    -(n : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ n := by
  change e ∈ grow (fun _ => true) (full n) at he
  rcases (grow_mem ..).mp he with he | ⟨_,p,hp,hc⟩
  · exact ⟨(x_bounds he).1,(x_bounds he).2.1⟩
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ full n).card)
  have hb := x_bounds (Finset.mem_inter.mp hf).2
  have ha := ((mem_inc p f).mp (Finset.mem_inter.mp hf).1).2
  have hp := ((mem_inc p e).mp hp).2
  rcases ha with ha | ha <;> rcases hp with hp | hp <;>
    have hh := congrArg Prod.fst (ha.trans hp.symm) <;> omega

def parity (p : Point) : Prop := p.1 % 2 = (p.2 / 2) % 2

lemma parity_valid {e : Edge} (he : valid e) : parity e.1 ↔ parity e.2 := by
  unfold valid at he
  unfold parity
  omega

lemma full_parity {n : ℕ} {e : Edge} (he : e ∈ full n) : parity e.1 ∧ parity e.2 := by
  induction n generalizing e with
  | zero =>
    simp [full, toothpicks] at he
    subst e
    norm_num [parity]
  | succ n ih =>
    change e ∈ grow (fun _ => true) (full n) at he
    rcases (grow_mem ..).mp he with he | ⟨_,p,hp,hc⟩
    · exact ih he
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ full n).card)
    have hpf := ((mem_inc p f).mp (Finset.mem_inter.mp hf).1).2
    have hff := ih (Finset.mem_inter.mp hf).2
    have hpar : parity p := by rcases hpf with h | h <;> rw [← h] <;> tauto
    obtain ⟨hv, hpe⟩ := (mem_inc p e).mp hp
    have hh := parity_valid hv
    rcases hpe with h | h
    · have hp' := h ▸ hpar
      exact ⟨hp',hh.mp hp'⟩
    · have hp' := h ▸ hpar
      exact ⟨hh.mpr hp',hp'⟩

def zigP (k : ℕ) : Point := (k, 1 + (k : ℤ) % 2)
def zigE (k : ℕ) : Edge := orderedEdge (zigP k) (zigP (k+1))
def midE (x : ℤ) : Edge := ((x,0),(x,1))

lemma zig_inc (k : ℕ) :
    zigE k ∈ incidentEdges (zigP k) ∧ zigE k ∈ incidentEdges (zigP (k+1)) := by
  have hshift : ((k : ℤ)+1)%2 = 1-(k : ℤ)%2 := by omega
  by_cases hk : (k : ℤ)%2 = 0
  · simp [mem_inc, zigE, orderedEdge, zigP, hshift, hk, valid, atPoint]
  · have hk' : (k : ℤ)%2 = 1 := by omega
    simp [mem_inc, zigE, orderedEdge, zigP, hshift, hk', valid, atPoint]

lemma extremal_unique {k : ℕ} (p : Point) (hp : p.1 = (k+1 : ℕ))
    {e f : Edge} (he : e ∈ incidentEdges p ∩ full (k+1))
    (hf : f ∈ incidentEdges p ∩ full (k+1)) : e = f := by
  obtain ⟨hei,hem⟩ := Finset.mem_inter.mp he
  obtain ⟨hfi,hfm⟩ := Finset.mem_inter.mp hf
  have heB := x_bounds hem
  have hfB := x_bounds hfm
  have heV := vertical_bound hem
  have hfV := vertical_bound hfm
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  obtain ⟨⟨j,l⟩,⟨m,r⟩⟩ := f
  simp only [mem_inc, valid, atPoint, Prod.mk.injEq] at hei hfi
  dsimp at hp heB hfB heV hfV
  simp only [Prod.mk.injEq]
  omega

lemma extremal_free {k : ℕ} (p : Point) (hp : p.1 = (k+1 : ℕ))
    {e : Edge} (he : e ∈ incidentEdges p ∩ full (k+1)) :
    (incidentEdges p ∩ full (k+1)).card = 1 := by
  have h₁ := Finset.card_pos.mpr ⟨e,he⟩
  have h₂ := Finset.card_le_one.mpr (fun _ ha _ hb => extremal_unique p hp ha hb)
  omega

lemma zig_mem (k : ℕ) : zigE k ∈ full (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply (grow_mem ..).mpr
    exact Or.inr ⟨rfl,zigP (k+1),(zig_inc (k+1)).1,
      extremal_free _ rfl (Finset.mem_inter.mpr ⟨(zig_inc k).2,ih⟩)⟩

lemma mid_pos_mem (k : ℕ) (hk : (k : ℤ) % 2 = 0) : midE k ∈ full (k+1) := by
  cases k with
  | zero => exact seed_mem 1
  | succ k =>
    have hi : midE (k+1 : ℕ) ∈ incidentEdges (zigP (k+1)) := by
      rw [mem_inc]
      have h : ((k : ℤ)+1)%2 = 0 := by exact_mod_cast hk
      simp [midE, zigP, h, valid, atPoint]
    apply (grow_mem ..).mpr
    exact Or.inr ⟨rfl,zigP (k+1),hi,
      extremal_free _ rfl (Finset.mem_inter.mpr ⟨(zig_inc k).2,zig_mem k⟩)⟩

lemma mid_iff (n : ℕ) (x : ℤ) :
    midE x ∈ full n ↔ x = 0 ∨ (x % 2 = 0 ∧ -(n : ℤ) < x ∧ x < n) := by
  constructor
  · intro hm
    cases n with
    | zero =>
      left
      simpa [midE, full, toothpicks] using hm
    | succ n =>
      have h := vertical_bound hm rfl
      have h' := (full_parity hm).1
      change x % 2 = 0 at h'
      right
      change -(n : ℤ) ≤ x ∧ x ≤ n at h
      omega
  · rintro (rfl | ⟨he,h₁,h₂⟩)
    · exact seed_mem n
    · have pos (k : ℕ) (hk : (k : ℤ) % 2 = 0) (hn : (k : ℤ) < n) :
          midE k ∈ full n :=
        (monotone_nat_of_le_succ full_mono) (show k+1 ≤ n by omega) (mid_pos_mem k hk)
      by_cases hx : 0 ≤ x
      · have hk : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
        simpa [hk] using pos x.toNat (by omega) (by omega)
      · have hk : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have h := pos (-x).toNat (by omega) (by omega)
        rw [hk] at h
        exact (full_rx n (midE x)).mp h

def up (n : ℕ) := (full n).filter (fun e => 0 < e.1.2)
def down (n : ℕ) := (full n).filter (fun e => e.1.2 < 0)
def middle (n : ℕ) := (full n).filter (fun e => e.1.2 = 0)
def upPos (n : ℕ) := (up n).filter (fun e => 0 < e.1.1 + e.2.1)
def upNeg (n : ℕ) := (up n).filter (fun e => e.1.1 + e.2.1 < 0)
def midPos (n : ℕ) := (middle n).filter (fun e => 0 < e.1.1)
def midNeg (n : ℕ) := (middle n).filter (fun e => e.1.1 < 0)

lemma card_split (s t u : Finset Edge)
    (h : ∀ e, e ∈ s ↔ e ∈ t ∨ e ∈ u) (hd : ∀ e ∈ t, e ∉ u) :
    s.card = t.card + u.card := by
  have he : s = t ∪ u := by ext e; simpa only [Finset.mem_union] using h e
  rw [he, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd)]

lemma card_sym (r : Edge → Edge) (inv : ∀ e, r (r e) = e)
    (s t : Finset Edge) (h : ∀ e, r e ∈ s ↔ e ∈ t) : s.card = t.card := by
  have hr : Function.Injective r := fun a b hab => by rw [← inv a, ← inv b, hab]
  rw [← Finset.card_map ⟨r, hr⟩]
  congr 1
  ext e
  have hm (a : Edge) : r a ∈ s.map ⟨r,hr⟩ ↔ a ∈ s := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hr.eq_iff, exists_eq_right]
  simpa only [inv, h] using hm (r e)

lemma up_down_card (n : ℕ) : (down n).card = (up n).card := by
  apply card_sym ry ry_ry
  intro e
  simp only [up, down, Finset.mem_filter, full_ry]
  change (e ∈ full n ∧ 1-e.2.2 < 0) ↔ _
  constructor
  · rintro ⟨he,h⟩
    have hv := (full_valid he).1
    exact ⟨he,by omega⟩
  · rintro ⟨he,h⟩
    have hv := (full_valid he).1
    exact ⟨he,by omega⟩

lemma up_card (n : ℕ) : (up n).card = 2 * (upPos n).card := by
  have hs : (upNeg n).card = (upPos n).card := by
    apply card_sym rx rx_rx
    intro e
    simp only [upNeg, upPos, up, Finset.mem_filter, full_rx]
    change (_ ∧ -e.1.1 + -e.2.1 < 0) ↔ (_ ∧ 0 < e.1.1 + e.2.1)
    rw [show -e.1.1 + -e.2.1 < 0 ↔ 0 < e.1.1 + e.2.1 by omega]
    rfl
  have h := card_split (up n) (upPos n) (upNeg n)
  rw [h, hs]
  · omega
  · intro e
    simp only [up, upPos, upNeg, Finset.mem_filter]
    constructor
    · rintro ⟨hm,ht⟩
      have hv := full_valid hm
      by_cases hz : e.1.1 = 0 ∧ e.2.1 = 0
      · have hh := full_axis hm hz.1 hz.2
        simp [hh, seed] at ht
      · have hh : e.1.1 + e.2.1 ≠ 0 := by unfold valid at hv; omega
        rcases lt_or_gt_of_ne hh with h | h
        · exact Or.inr ⟨⟨hm,ht⟩,h⟩
        · exact Or.inl ⟨⟨hm,ht⟩,h⟩
    · tauto
  · intro e
    simp only [up, upPos, upNeg, Finset.mem_filter]
    omega

lemma middle_card (n : ℕ) : (middle n).card = 2 * (midPos n).card + 1 := by
  have hs : (midNeg n).card = (midPos n).card := by
    apply card_sym rx rx_rx
    intro e
    simp only [midNeg, midPos, middle, Finset.mem_filter, full_rx]
    change (_ ∧ -e.1.1 < 0) ↔ (_ ∧ 0 < e.1.1)
    rw [neg_lt_zero]
    rfl
  have h₁ : ((midPos n) ∪ (midNeg n)).card = (midPos n).card + (midNeg n).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro e
    simp only [midNeg, midPos, Finset.mem_filter]
    omega
  have h₂ : (middle n).card = ((midPos n) ∪ (midNeg n)).card + ({seed} : Finset Edge).card := by
    apply card_split
    · intro e
      simp only [midPos, midNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro he
        have h := (Finset.mem_filter.mp he)
        have hv := full_valid h.1
        by_cases hx : e.1.1 = 0
        · right
          unfold valid at hv
          exact full_axis h.1 hx (by omega)
        · rcases lt_or_gt_of_ne hx with hh | hh
          · exact Or.inl (Or.inr ⟨he,hh⟩)
          · exact Or.inl (Or.inl ⟨he,hh⟩)
      · rintro ((⟨he,_⟩ | ⟨he,_⟩) | rfl)
        · exact he
        · exact he
        · exact Finset.mem_filter.mpr ⟨seed_mem n,rfl⟩
    · intro e
      simp only [midPos, midNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      rintro (⟨_,h⟩ | ⟨_,h⟩) he <;> simp [he, seed] at h
  rw [h₂, h₁, hs, Finset.card_singleton]
  omega

lemma full_card (n : ℕ) : (full n).card = 2 * (up n).card + (middle n).card := by
  have hu : (up n ∪ down n).card = (up n).card + (down n).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro e
    simp only [up, down, Finset.mem_filter]
    omega
  have h := card_split (full n) (up n ∪ down n) (middle n)
  rw [h, hu, up_down_card]
  · omega
  · intro e
    simp only [up, down, middle, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases lt_trichotomy e.1.2 0 with hh | hh | hh
      · exact Or.inl (Or.inr ⟨he,hh⟩)
      · exact Or.inr ⟨he,hh⟩
      · exact Or.inl (Or.inl ⟨he,hh⟩)
    · tauto
  · intro e
    simp only [up, down, middle, Finset.mem_union, Finset.mem_filter]
    omega

lemma quad_card (n : ℕ) : (quad n).card = (upPos n).card + (midPos n).card := by
  apply card_split
  · intro e
    simp only [quad_full, upPos, midPos, up, middle, Finset.mem_filter, allowed_iff]
    by_cases h : e ∈ full n
    · have hv := full_valid h
      unfold valid at hv
      simp only [h, true_and]
      omega
    · simp [h]
  · intro e
    simp only [upPos, midPos, up, middle, Finset.mem_filter]
    omega

lemma cell_mid (n : ℕ) (i : ℤ) (lo : -(n+1 : ℤ) ≤ i) (hi : i ≤ n+1) :
    cell133 (n+1) i = true ↔ midE i ∈ full n := by
  rw [mid_iff]
  cases n with
  | zero =>
    have h₁ : -1 ≤ i := by omega
    have h₂ : i ≤ 1 := by omega
    interval_cases i <;> decide
  | succ n =>
    rw [cell_pattern]
    have hdec : decide (pattern (n+2) i) = true ↔ pattern (n+2) i :=
      ⟨of_decide_eq_true, decide_eq_true⟩
    rw [hdec]
    unfold pattern
    omega

lemma middle_mem (n : ℕ) (i : ℤ) : midE i ∈ middle n ↔ midE i ∈ full n := by
  simp [middle, midE]

lemma middle_ca (n : ℕ) : a267458 (n+1) = (middle n).card := by
  classical
  unfold a267458
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun j _ => midE ((j : ℤ) - (n+1 : ℕ))) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [middle_mem, ← cell_mid n _ (by omega) (by omega)]
    exact hj.2
  · intro j hj k hk he
    have h := congrArg (fun e : Edge => e.1.1) he
    dsimp [midE] at h
    omega
  · intro e he
    have ⟨hm,hz⟩ := Finset.mem_filter.mp he
    have hv := full_valid hm
    change e.1.2 = 0 at hz
    have heq : midE e.1.1 = e := by
      have hy : e.2.2 = 1 := by
        have h := hv.1
        omega
      have hx : e.2.1 = e.1.1 := by
        unfold valid at hv
        omega
      exact Prod.ext (Prod.ext rfl hz.symm) (Prod.ext hx.symm hy.symm)
    have hb := x_bounds hm
    let j := (e.1.1 + (n+1 : ℕ)).toNat
    have hj : (j : ℤ) = e.1.1 + (n+1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hcoord : (j : ℤ) - (n+1 : ℕ) = e.1.1 := by omega
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [hcoord, cell_mid n _ (by omega) (by omega), heq]
      exact hm
    · exact (congrArg midE hcoord).trans heq

end A182838Proof

open A182838Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182838.main := by
  intro n
  have h₁ := full_card n
  have h₂ := up_card n
  have h₃ := middle_card n
  have h₄ := quad_card n
  have h₅ := middle_ca n
  have h : 4 * a182838 n + 2 = a182840 (n+1) + a267458 (n+1) := by
    change 4 * (quad n).card + 2 = (full n).card + a267458 (n+1)
    omega
  have hq : (4 : ℚ) * (a182838 n : ℚ) + 2 =
      (a182840 (n+1) : ℚ) + (a267458 (n+1) : ℚ) := by exact_mod_cast h
  linarith
