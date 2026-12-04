import OMAStatements.S_mo_257413
open OMA.S_mo_257413

namespace GridWithLeaves

abbrev Site := ℤ × ℤ
abbrev Vertex := Site ⊕ ℕ

def root : Vertex := Sum.inl (0, 0)

def forward : Vertex → Vertex → Prop
  | .inl a, .inl b =>
      b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)
  | .inl a, .inr _ => a = (0, 0)
  | .inr _, _ => False

def graph : SimpleGraph Vertex where
  Adj u v := forward u v ∨ forward v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    constructor
    intro u
    cases u with
    | inr n => simp [forward]
    | inl a => simp [forward, Prod.ext_iff]

def project : Vertex → Site
  | .inl a => a
  | .inr _ => (0, 0)

lemma lattice_symm (a b : Site) : latticeDistance a b = latticeDistance b a := by
  unfold latticeDistance
  rw [← Int.natAbs_neg (a.1 - b.1), ← Int.natAbs_neg (a.2 - b.2)]
  simp

lemma lattice_triangle (a b c : Site) :
    latticeDistance a c ≤ latticeDistance a b + latticeDistance b c := by
  have h₁ := Int.natAbs_add_le (a.1 - b.1) (b.1 - c.1)
  have h₂ := Int.natAbs_add_le (a.2 - b.2) (b.2 - c.2)
  rw [show a.1 - b.1 + (b.1 - c.1) = a.1 - c.1 by ring] at h₁
  rw [show a.2 - b.2 + (b.2 - c.2) = a.2 - c.2 by ring] at h₂
  unfold latticeDistance
  omega

lemma forward_bound {u v : Vertex} (h : forward u v) :
    latticeDistance (project u) (project v) ≤ 1 := by
  cases u with
  | inr n => contradiction
  | inl a =>
    cases v with
    | inr n =>
      change a = (0, 0) at h
      subst a
      simp [project, latticeDistance]
    | inl b =>
      change b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1) at h
      rcases h with rfl | rfl <;> simp [project, latticeDistance, show ∀ k : ℤ, k - (k + 1) = -1 by intro; omega]

lemma walk_bound {u v : Vertex} (w : graph.Walk u v) :
    latticeDistance (project u) (project v) ≤ w.length := by
  induction w with
  | nil => simp [latticeDistance]
  | @cons a b c h w ih =>
    have hh : latticeDistance (project a) (project b) ≤ 1 := by
      change forward a b ∨ forward b a at h
      rcases h with h | h
      · exact forward_bound h
      · rw [lattice_symm]
        exact forward_bound h
    have := lattice_triangle (project a) (project b) (project c)
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma step_walk (f : ℤ → Vertex)
    (hf : ∀ k : ℤ, graph.Adj (f k) (f (k + 1))) (k : ℤ) (n : ℕ) :
    ∃ w : graph.Walk (f k) (f (k + n)), w.length = n := by
  induction n with
  | zero =>
    simpa using (show ∃ w : graph.Walk (f k) (f k), w.length = 0 from
      ⟨.nil, rfl⟩)
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have h : graph.Adj (f (k + n)) (f (k + (n + 1 : ℕ))) := by
      have he : k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℤ)) + 1 := by
        push_cast
        ring
      rw [he]
      exact hf (k + n)
    exact ⟨w.append (SimpleGraph.Walk.cons h .nil), by simp [hw]⟩

lemma line_walk (f : ℤ → Vertex)
    (hf : ∀ k : ℤ, graph.Adj (f k) (f (k + 1))) (a b : ℤ) :
    ∃ w : graph.Walk (f a) (f b), w.length = (a - b).natAbs := by
  rcases le_total a b with h | h
  · have he : a + (↑(b - a).natAbs : ℤ) = b := by omega
    have hab : (b - a).natAbs = (a - b).natAbs := by
      rw [← Int.natAbs_neg (a - b)]
      congr 1
      omega
    rw [← hab]
    have hw := step_walk f hf a (b - a).natAbs
    rw [he] at hw
    exact hw
  · have he : b + (↑(a - b).natAbs : ℤ) = a := by omega
    obtain ⟨w, hw⟩ : ∃ w : graph.Walk (f b) (f a), w.length = (a - b).natAbs := by
      have hw := step_walk f hf b (a - b).natAbs
      rw [he] at hw
      exact hw
    exact ⟨w.reverse, by simpa using hw⟩

lemma grid_walk (a b : Site) :
    ∃ w : graph.Walk (.inl a) (.inl b), w.length = latticeDistance a b := by
  obtain ⟨w, hw⟩ := line_walk (fun k => .inl (k, a.2))
    (fun k => by
      change forward (.inl (k, a.2)) (.inl (k + 1, a.2)) ∨ _
      exact Or.inl (Or.inl rfl)) a.1 b.1
  obtain ⟨v, hv⟩ := line_walk (fun k => .inl (b.1, k))
    (fun k => by
      change forward (.inl (b.1, k)) (.inl (b.1, k + 1)) ∨ _
      exact Or.inl (Or.inr rfl)) a.2 b.2
  exact ⟨w.append v, by simp [latticeDistance, hw, hv]⟩

lemma projection_walk (u : Vertex) :
    ∃ w : graph.Walk u (.inl (project u)), w.length ≤ 1 := by
  cases u with
  | inl a =>
    change ∃ w : graph.Walk (.inl a) (.inl a), w.length ≤ 1
    exact ⟨.nil, Nat.zero_le _⟩
  | inr n =>
    change ∃ w : graph.Walk (.inr n) root, w.length ≤ 1
    have h : graph.Adj (.inr n) root := by
      change False ∨ (0, 0) = ((0, 0) : Site)
      exact Or.inr rfl
    exact ⟨.cons h .nil, le_rfl⟩

lemma short_walk (u v : Vertex) :
    ∃ w : graph.Walk u v, w.length ≤ latticeDistance (project u) (project v) + 2 := by
  obtain ⟨a, ha⟩ := projection_walk u
  obtain ⟨b, hb⟩ := projection_walk v
  obtain ⟨c, hc⟩ := grid_walk (project u) (project v)
  refine ⟨a.append (c.append b.reverse), ?_⟩
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

lemma connected : graph.Connected := by
  constructor
  intro u v
  obtain ⟨w, _⟩ := short_walk u v
  exact ⟨w⟩

lemma quasi : QuasiIsometricToGrid graph := by
  refine ⟨connected, project, 1, 2, 0, by decide, ?_, ?_⟩
  · intro u v
    obtain ⟨w, hw⟩ := short_walk u v
    have hr : graph.Reachable u v := ⟨w⟩
    obtain ⟨s, hs⟩ := hr.exists_walk_length_eq_dist
    have h₁ := walk_bound s
    have h₂ : graph.dist u v ≤ w.length := SimpleGraph.dist_le w
    simp only [one_mul]
    omega
  · intro z
    exact ⟨.inl z, by simp [project, latticeDistance]⟩

lemma infinite_ball : ¬ (Ball graph root 1).Finite := by
  intro h
  have hdist (n : ℕ) : graph.dist root (.inr n) ≤ 1 := by
    have hadj : graph.Adj root (.inr n) := by
      change ((0, 0) : Site) = (0, 0) ∨ False
      exact Or.inl rfl
    exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
  let f : ℕ → Ball graph root 1 := fun n => ⟨.inr n, hdist n⟩
  let : Finite (Ball graph root 1) := h.to_subtype
  have hf : Function.Injective f := by
    intro a b hab
    exact Sum.inr.inj (congrArg Subtype.val hab)
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

def height [Div ℝ] (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

def pos [Div ℝ] : Vertex → ℝ × ℝ
  | .inl a => (a.1, a.2)
  | .inr n => (1 / 2, height n)

lemma height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

lemma height_lt (n : ℕ) : height n < 1 := by
  unfold height
  have hn : (0 : ℝ) ≤ n := by positivity
  exact (div_lt_iff₀ (by linarith)).2 (by linarith)

lemma height_inj : Function.Injective height := by
  intro n m h
  unfold height at h
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn, hm] at h
  have hc : (n : ℝ) = (m : ℝ) := by linarith
  exact_mod_cast hc

lemma int_between {a b : ℤ} (h₁ : (a : ℝ) < (b : ℝ))
    (h₂ : (b : ℝ) < (a : ℝ) + 1) : False := by
  have h₃ : a < b := by exact_mod_cast h₁
  have h₄ : b < a + 1 := by exact_mod_cast h₂
  omega

lemma int_between_zero {b : ℤ} (h₁ : 0 < (b : ℝ)) (h₂ : (b : ℝ) < 1) :
    False := by
  exact int_between (a := 0) (by simpa using h₁) (by simpa using h₂)

lemma unit_unique {a b : ℤ} {x : ℝ}
    (ha : (a : ℝ) < x ∧ x < (a : ℝ) + 1)
    (hb : (b : ℝ) < x ∧ x < (b : ℝ) + 1) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hc : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
    exact (int_between hc (by linarith [hb.1, ha.2])).elim
  · exact h
  · have hc : (b : ℝ) < (a : ℝ) := by exact_mod_cast h
    exact (int_between hc (by linarith [ha.1, hb.2])).elim

lemma pos_inj : Function.Injective pos := by
  intro u v h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      apply congrArg Sum.inl
      apply Prod.ext
      · change (a.1 : ℝ) = (b.1 : ℝ) at hx
        exact_mod_cast hx
      · change (a.2 : ℝ) = (b.2 : ℝ) at hy
        exact_mod_cast hy
    | inr n =>
      change (a.1 : ℝ) = 1 / 2 at hx
      exact (int_between_zero (b := a.1) (by linarith) (by linarith)).elim
  | inr n =>
    cases v with
    | inl a =>
      change (1 / 2 : ℝ) = (a.1 : ℝ) at hx
      exact (int_between_zero (b := a.1) (by linarith) (by linarith)).elim
    | inr m =>
      exact congrArg Sum.inr (height_inj hy)

def horizontal (a : Site) (r : ℝ × ℝ) : Prop :=
  ((a.1 : ℝ) < r.1 ∧ r.1 < (a.1 : ℝ) + 1) ∧ r.2 = (a.2 : ℝ)

def vertical (a : Site) (r : ℝ × ℝ) : Prop :=
  r.1 = (a.1 : ℝ) ∧ ((a.2 : ℝ) < r.2 ∧ r.2 < (a.2 : ℝ) + 1)

def fan (n : ℕ) (r : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r.1 = t / 2 ∧ r.2 = t * height n

lemma fan_box {n : ℕ} {r : ℝ × ℝ} (h : fan n r) :
    (0 < r.1 ∧ r.1 < 1 / 2) ∧ (0 < r.2 ∧ r.2 < 1) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [hy]
  exact ⟨mul_pos ht (height_pos n),
    (mul_le_mul_of_nonneg_left (height_lt n).le ht.le).trans_lt (by simpa using ht')⟩

lemma trace {u v : Vertex} {r : ℝ × ℝ}
    (h : forward u v) (hr : r ∈ openSeg (pos u) (pos v)) :
    (∃ a : Site, u = .inl a ∧ v = .inl (a.1 + 1, a.2) ∧ horizontal a r) ∨
    (∃ a : Site, u = .inl a ∧ v = .inl (a.1, a.2 + 1) ∧ vertical a r) ∨
    (∃ n : ℕ, u = root ∧ v = .inr n ∧ fan n r) := by
  obtain ⟨t, ht, ht', he⟩ := hr
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  cases u with
  | inr n => contradiction
  | inl a =>
    cases v with
    | inr n =>
      change a = (0, 0) at h
      subst a
      right
      right
      refine ⟨n, rfl, rfl, t, ht, ht', ?_, ?_⟩
      · change r.1 = (1 - t) * (↑(0 : ℤ) : ℝ) + t * (1 / 2) at hx
        push_cast at hx
        linarith
      · simpa [pos] using hy
    | inl b =>
      change b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1) at h
      rcases h with rfl | rfl
      · left
        refine ⟨a, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
        all_goals simp only [pos, Int.cast_add, Int.cast_one] at hx hy
        all_goals linarith
      · right
        left
        refine ⟨a, rfl, rfl, ?_, ⟨?_, ?_⟩⟩
        all_goals simp only [pos, Int.cast_add, Int.cast_one] at hx hy
        all_goals linarith

lemma no_vertex_forward {u v : Vertex} (h : forward u v) (w : Vertex) :
    pos w ∉ openSeg (pos u) (pos v) := by
  intro hw
  rcases trace h hw with ⟨a, _, _, ha⟩ | ⟨a, _, _, ha⟩ | ⟨n, _, _, hn⟩
  · cases w with
    | inl b => exact int_between ha.1.1 ha.1.2
    | inr m =>
      have he : height m = (a.2 : ℝ) := ha.2
      exact int_between_zero (b := a.2) (he ▸ height_pos m) (he ▸ height_lt m)
  · cases w with
    | inl b => exact int_between ha.2.1 ha.2.2
    | inr m =>
      have he : (1 / 2 : ℝ) = (a.1 : ℝ) := ha.1
      exact int_between_zero (b := a.1) (by linarith) (by linarith)
  · have hh := fan_box hn
    cases w with
    | inl b =>
      have hh' : (0 : ℝ) < (b.1 : ℝ) ∧ (b.1 : ℝ) < 1 / 2 := hh.1
      exact int_between_zero (b := b.1) hh'.1 (by linarith [hh'.2])
    | inr m =>
      have hf : ¬ (pos (.inr m)).1 < (1 / 2 : ℝ) := by simp [pos]
      exact hf hh.1.2

lemma horizontal_unique {a b : Site} {r : ℝ × ℝ}
    (ha : horizontal a r) (hb : horizontal b r) : a = b := by
  apply Prod.ext
  · exact unit_unique ha.1 hb.1
  · have he : (a.2 : ℝ) = (b.2 : ℝ) := ha.2.symm.trans hb.2
    exact_mod_cast he

lemma vertical_unique {a b : Site} {r : ℝ × ℝ}
    (ha : vertical a r) (hb : vertical b r) : a = b := by
  apply Prod.ext
  · have he : (a.1 : ℝ) = (b.1 : ℝ) := ha.1.symm.trans hb.1
    exact_mod_cast he
  · exact unit_unique ha.2 hb.2

lemma horizontal_vertical {a b : Site} {r : ℝ × ℝ}
    (ha : horizontal a r) (hb : vertical b r) : False := by
  obtain ⟨⟨h₁, h₂⟩, _⟩ := ha
  rw [hb.1] at h₁ h₂
  exact int_between h₁ h₂

lemma horizontal_fan {a : Site} {n : ℕ} {r : ℝ × ℝ}
    (ha : horizontal a r) (hn : fan n r) : False := by
  have hh := (fan_box hn).2
  rw [ha.2] at hh
  exact int_between_zero hh.1 hh.2

lemma vertical_fan {a : Site} {n : ℕ} {r : ℝ × ℝ}
    (ha : vertical a r) (hn : fan n r) : False := by
  have hh := (fan_box hn).1
  rw [ha.1] at hh
  exact int_between_zero (b := a.1) hh.1 (by linarith [hh.2])

lemma fan_unique {n m : ℕ} {r : ℝ × ℝ} (hn : fan n r) (hm : fan m r) :
    n = m := by
  obtain ⟨t, ht, _, hx, hy⟩ := hn
  obtain ⟨s, _, _, hx', hy'⟩ := hm
  have he : t = s := by linarith
  subst s
  exact height_inj (mul_left_cancel₀ ht.ne' (hy.symm.trans hy'))

lemma forward_inter {u v a b : Vertex} {r : ℝ × ℝ}
    (h : forward u v) (h' : forward a b)
    (hr : r ∈ openSeg (pos u) (pos v)) (hr' : r ∈ openSeg (pos a) (pos b)) :
    u = a ∧ v = b := by
  rcases trace h hr with ⟨i, rfl, rfl, hi⟩ | ⟨i, rfl, rfl, hi⟩ | ⟨i, rfl, rfl, hi⟩
  all_goals
    rcases trace h' hr' with ⟨j, rfl, rfl, hj⟩ | ⟨j, rfl, rfl, hj⟩ | ⟨j, rfl, rfl, hj⟩
  · obtain rfl := horizontal_unique hi hj
    exact ⟨rfl, rfl⟩
  · exact (horizontal_vertical hi hj).elim
  · exact (horizontal_fan hi hj).elim
  · exact (horizontal_vertical hj hi).elim
  · obtain rfl := vertical_unique hi hj
    exact ⟨rfl, rfl⟩
  · exact (vertical_fan hi hj).elim
  · exact (horizontal_fan hj hi).elim
  · exact (vertical_fan hj hi).elim
  · obtain rfl := fan_unique hi hj
    exact ⟨rfl, rfl⟩

lemma reverse_seg {p q r : ℝ × ℝ} (h : r ∈ openSeg p q) :
    r ∈ openSeg q p := by
  obtain ⟨t, ht, ht', he⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  rw [he]
  apply Prod.ext <;> dsimp <;> ring

lemma planar : HasPlanarDrawing graph := by
  refine ⟨pos, pos_inj, ?_, ?_⟩
  · intro u v w h hw
    change forward u v ∨ forward v u at h
    rcases h with h | h
    · exact no_vertex_forward h w hw
    · exact no_vertex_forward h w (reverse_seg hw)
  · intro u v a b h k hn hm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    change forward u v ∨ forward v u at h
    change forward a b ∨ forward b a at k
    rcases h with h | h <;> rcases k with k | k
    · obtain ⟨e, f⟩ := forward_inter h k hr.1 hr.2
      exact hn.elim (fun h => h e) (fun h => h f)
    · obtain ⟨e, f⟩ := forward_inter h k hr.1 (reverse_seg hr.2)
      exact hm.elim (fun h => h e) (fun h => h f)
    · obtain ⟨e, f⟩ := forward_inter h k (reverse_seg hr.1) hr.2
      exact hm.elim (fun h => h f) (fun h => h e)
    · obtain ⟨e, f⟩ := forward_inter h k (reverse_seg hr.1) (reverse_seg hr.2)
      exact hn.elim (fun h => h f) (fun h => h e)

end GridWithLeaves

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257413.main) := by
  intro h
  have hg := h GridWithLeaves.Vertex GridWithLeaves.graph
    GridWithLeaves.planar GridWithLeaves.quasi
  obtain ⟨c, C, hc, hC, hr⟩ := hg GridWithLeaves.root
  exact GridWithLeaves.infinite_ball (hr 1 le_rfl).1
