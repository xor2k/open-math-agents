import OMAStatements.S_mo_245644

namespace OMA.S_mo_245644

private abbrev SetObj {U : Type} (mem : U → U → Prop) := {x : U // IsSet mem x}

variable {U : Type} {mem : U → U → Prop}

private theorem upair_unique (h : MendelsonFinite mem) {a b x y : U}
    (ha : IsUPair mem a x y) (hb : IsUPair mem b x y) : a = b :=
  h.ext a b fun w => (ha w).trans (hb w).symm

private theorem opair_unique (h : MendelsonFinite mem) {p q x y : U}
    (hp : IsOPair mem p x y) (hq : IsOPair mem q x y) : p = q := by
  obtain ⟨a, b, ha, hb, hp⟩ := hp
  obtain ⟨c, d, hc, hd, hq⟩ := hq
  cases upair_unique h ha hc
  cases upair_unique h hb hd
  exact upair_unique h hp hq

private theorem opair_exists (h : MendelsonFinite mem) (x y : SetObj mem) :
    ∃ p : SetObj mem, IsOPair mem p.val x.val y.val := by
  obtain ⟨a, as, ha⟩ := h.pairing x.val x.val x.property x.property
  obtain ⟨b, bs, hb⟩ := h.pairing x.val y.val x.property y.property
  obtain ⟨p, ps, hp⟩ := h.pairing a b as bs
  exact ⟨⟨p, ps⟩, a, b, ha, hb, hp⟩

private noncomputable def opair (h : MendelsonFinite mem) (x y : SetObj mem) : SetObj mem :=
  (opair_exists h x y).choose

private theorem opair_spec (h : MendelsonFinite mem) (x y : SetObj mem) :
    IsOPair mem (opair h x y).val x.val y.val :=
  (opair_exists h x y).choose_spec

private theorem pairIn_iff (h : MendelsonFinite mem) (x y : SetObj mem) (A : U) :
    PairIn mem x.val y.val A ↔ mem (opair h x y).val A := by
  constructor
  · rintro ⟨p, hp, hpA⟩
    rwa [opair_unique h hp (opair_spec h x y)] at hpA
  · exact fun hpA => ⟨_, opair_spec h x y, hpA⟩

private theorem tripIn_iff (h : MendelsonFinite mem) (x y z : SetObj mem) (A : U) :
    TripIn mem x.val y.val z.val A ↔ mem (opair h (opair h x y) z).val A := by
  constructor
  · rintro ⟨p, hp, hpA⟩
    rw [opair_unique h hp (opair_spec h x y)] at hpA
    exact (pairIn_iff h (opair h x y) z A).mp hpA
  · intro hpA
    exact ⟨_, opair_spec h x y, (pairIn_iff h (opair h x y) z A).mpr hpA⟩

/-- A predicate on encoded arguments is represented by a class of their codes. -/
private def Represented {W : Type} (code : W → SetObj mem) (P : W → Prop) : Prop :=
  ∃ A : U, ∀ w, mem (code w).val A ↔ P w

private theorem represented_congr {W : Type} {code : W → SetObj mem} {P Q : W → Prop}
    (hp : Represented code P) (e : ∀ w, P w ↔ Q w) : Represented code Q := by
  obtain ⟨A, hA⟩ := hp
  exact ⟨A, fun w => (hA w).trans (e w)⟩

private theorem represented_and (h : MendelsonFinite mem) {W : Type} {code : W → SetObj mem}
    {P Q : W → Prop} (hp : Represented code P) (hq : Represented code Q) :
    Represented code (fun w => P w ∧ Q w) := by
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := hq
  obtain ⟨C, hC⟩ := h.B2 A B
  exact ⟨C, fun w => (hC _ (code w).property).trans (and_congr (hA w) (hB w))⟩

private theorem represented_not (h : MendelsonFinite mem) {W : Type} {code : W → SetObj mem}
    {P : W → Prop} (hp : Represented code P) : Represented code (fun w => ¬ P w) := by
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := h.B3 A
  exact ⟨B, fun w => (hB _ (code w).property).trans (not_congr (hA w))⟩

private theorem represented_or (h : MendelsonFinite mem) {W : Type} {code : W → SetObj mem}
    {P Q : W → Prop} (hp : Represented code P) (hq : Represented code Q) :
    Represented code (fun w => P w ∨ Q w) := by
  classical
  apply represented_congr (represented_not h (represented_and h
    (represented_not h hp) (represented_not h hq)))
  intro w
  tauto

private theorem represented_const (h : MendelsonFinite mem) {W : Type}
    (code : W → SetObj mem) (p : Prop) : Represented code (fun _ => p) := by
  obtain ⟨A, _⟩ := h.B1
  have ha : Represented code (fun w => mem (code w).val A) := ⟨A, fun _ => Iff.rfl⟩
  have hempty := represented_and h ha (represented_not h ha)
  by_cases hp : p
  · exact represented_congr (represented_not h hempty) (fun _ => by simp [hp])
  · exact represented_congr hempty (fun _ => by simp [hp])

private theorem represented_ex (h : MendelsonFinite mem) {W : Type} {code : W → SetObj mem}
    {P : W → SetObj mem → Prop}
    (hp : Represented (fun w : W × SetObj mem => opair h (code w.1) w.2)
      (fun w => P w.1 w.2)) :
    Represented code (fun w => ∃ y, P w y) := by
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := h.B4 A
  refine ⟨B, fun w => (hB _ (code w).property).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hp⟩
    exact ⟨⟨y, hy⟩, (hA (w, ⟨y, hy⟩)).mp ((pairIn_iff h (code w) ⟨y, hy⟩ A).mp hp)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.property, (pairIn_iff h (code w) y A).mpr ((hA (w, y)).mpr hy)⟩

private abbrev Binary (h : MendelsonFinite mem) (R : SetObj mem → SetObj mem → Prop) :=
  Represented (fun w : SetObj mem × SetObj mem => opair h w.1 w.2) (fun w => R w.1 w.2)

private abbrev Ternary (h : MendelsonFinite mem)
    (R : SetObj mem → SetObj mem → SetObj mem → Prop) :=
  Represented (fun w : SetObj mem × SetObj mem × SetObj mem => opair h (opair h w.1 w.2.1) w.2.2)
    (fun w => R w.1 w.2.1 w.2.2)

private theorem binary_mem (h : MendelsonFinite mem) : Binary h (fun x y => mem x.val y.val) := by
  obtain ⟨A, hA⟩ := h.B1
  refine ⟨A, fun ⟨x, y⟩ => ?_⟩
  exact (pairIn_iff h x y A).symm.trans (hA _ _ x.property y.property)

private theorem binary_cylinder (h : MendelsonFinite mem) {P : SetObj mem → Prop}
    (hp : Represented id P) : Binary h (fun x _ => P x) := by
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := h.B5 A
  refine ⟨B, fun ⟨x, y⟩ => ?_⟩
  exact (pairIn_iff h x y B).symm.trans ((hB _ _ x.property y.property).trans (hA x))

private theorem ternary_cylinder (h : MendelsonFinite mem) {R : SetObj mem → SetObj mem → Prop}
    (hr : Binary h R) : Ternary h (fun x y _ => R x y) := by
  obtain ⟨A, hA⟩ := hr
  obtain ⟨B, hB⟩ := h.B5 A
  refine ⟨B, fun ⟨x, y, z⟩ => ?_⟩
  exact (pairIn_iff h (opair h x y) z B).symm.trans
    ((hB _ _ (opair h x y).property z.property).trans (hA (x, y)))

private theorem ternary_rotate (h : MendelsonFinite mem)
    {R : SetObj mem → SetObj mem → SetObj mem → Prop}
    (hr : Ternary h R) : Ternary h (fun x y z => R y z x) := by
  obtain ⟨A, hA⟩ := hr
  obtain ⟨B, hB⟩ := h.B6 A
  refine ⟨B, fun ⟨x, y, z⟩ => ?_⟩
  exact (tripIn_iff h x y z B).symm.trans ((hB _ _ _ x.property y.property z.property).trans
    ((tripIn_iff h y z x A).trans (hA (y, z, x))))

private theorem ternary_swap (h : MendelsonFinite mem)
    {R : SetObj mem → SetObj mem → SetObj mem → Prop}
    (hr : Ternary h R) : Ternary h (fun x y z => R x z y) := by
  obtain ⟨A, hA⟩ := hr
  obtain ⟨B, hB⟩ := h.B7 A
  refine ⟨B, fun ⟨x, y, z⟩ => ?_⟩
  exact (tripIn_iff h x y z B).symm.trans ((hB _ _ _ x.property y.property z.property).trans
    ((tripIn_iff h x z y A).trans (hA (x, z, y))))

private theorem ternary_ex (h : MendelsonFinite mem)
    {R : SetObj mem → SetObj mem → SetObj mem → Prop}
    (hr : Ternary h R) : Binary h (fun x y => ∃ z, R x y z) := by
  obtain ⟨A, hA⟩ := hr
  exact represented_ex h ⟨A, fun w => hA (w.1.1, w.1.2, w.2)⟩

/-- A dummy third coordinate permits reversal of a binary relation. -/
private theorem binary_converse (h : MendelsonFinite mem) (d : SetObj mem)
    {R : SetObj mem → SetObj mem → Prop} (hr : Binary h R) : Binary h (fun x y => R y x) := by
  have hex := ternary_ex h (ternary_rotate h (ternary_swap h (ternary_cylinder h hr)))
  exact represented_congr hex (fun _ => ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨d, hp⟩⟩)

/-- Relational composition is intersection followed by projection of the middle coordinate. -/
private theorem binary_comp (h : MendelsonFinite mem) {R S : SetObj mem → SetObj mem → Prop}
    (hr : Binary h R) (hs : Binary h S) : Binary h (fun x z => ∃ y, R x y ∧ S y z) := by
  have htr : Ternary h (fun x y z => R x y ∧ S y z) :=
    represented_and h (ternary_cylinder h hr) (ternary_rotate h (ternary_cylinder h hs))
  exact ternary_ex h (ternary_swap h htr)

/-- Extensionality represents equality by excluding witnesses to differing membership. -/
private theorem binary_eq (h : MendelsonFinite mem) (d : SetObj mem) :
    Binary h (fun x y => x = y) := by
  have hmem := binary_mem h
  have hnonmem : Binary h (fun x y => ¬ mem x.val y.val) := represented_not h hmem
  have hdiff := binary_comp h (binary_converse h d hmem) hnonmem
  apply represented_congr (represented_not h (represented_or h hdiff (binary_converse h d hdiff)))
  rintro ⟨x, y⟩
  constructor
  · intro hn
    apply Subtype.ext
    apply h.ext
    intro z
    constructor
    · intro hx
      by_contra hy
      exact hn (Or.inl ⟨⟨z, x.val, hx⟩, hx, hy⟩)
    · intro hy
      by_contra hx
      exact hn (Or.inr ⟨⟨z, y.val, hy⟩, hy, hx⟩)
  · intro he
    have he' : x = y := he
    subst y
    rintro (⟨z, hz, hnz⟩ | ⟨z, hz, hnz⟩) <;> exact hnz hz

private theorem binary_diagonal (h : MendelsonFinite mem) (d : SetObj mem)
    {R : SetObj mem → SetObj mem → Prop} (hr : Binary h R) :
    Represented id (fun x => R x x) := by
  have hdiag : Represented id (fun x => ∃ y, R x y ∧ x = y) :=
    represented_ex h (represented_and h hr (binary_eq h d))
  exact represented_congr hdiag (fun x => by simp)

/-- On the given codes, a represented binary relation can select a coordinate. -/
private def GraphOn (h : MendelsonFinite mem) {W : Type} (code : W → SetObj mem)
    (f : W → SetObj mem) : Prop :=
  ∃ R, Binary h R ∧ ∀ w y, R (code w) y ↔ y = f w

private theorem graph_identity (h : MendelsonFinite mem) (d : SetObj mem) {W : Type}
    (code : W → SetObj mem) : GraphOn h code code :=
  ⟨_, binary_eq h d, fun _ _ => eq_comm⟩

private theorem graph_const (h : MendelsonFinite mem) (d k : SetObj mem)
    {W : Type} (code : W → SetObj mem) : GraphOn h code (fun _ => k) := by
  obtain ⟨A, _, hA⟩ := h.pairing k.val k.val k.property k.property
  have hs : Represented id (fun y : SetObj mem => y = k) := by
    refine ⟨A, fun y => (hA y.val).trans ?_⟩
    simp only [or_self, Subtype.ext_iff]
  exact ⟨_, binary_converse h d (binary_cylinder h hs), fun _ _ => Iff.rfl⟩

private theorem graph_pair_left (h : MendelsonFinite mem) (d : SetObj mem)
    {W : Type} (code : W → SetObj mem) :
    GraphOn h (fun w : W × SetObj mem => opair h (code w.1) w.2) (fun w => code w.1) := by
  obtain ⟨A, hA⟩ := ternary_swap h (ternary_cylinder h (binary_eq h d))
  refine ⟨fun p z => mem (opair h p z).val A, ⟨A, fun _ => Iff.rfl⟩, fun w y => ?_⟩
  exact (hA (code w.1, w.2, y)).trans eq_comm

private theorem graph_pair_right (h : MendelsonFinite mem) (d : SetObj mem)
    {W : Type} (code : W → SetObj mem) :
    GraphOn h (fun w : W × SetObj mem => opair h (code w.1) w.2) (fun w => w.2) := by
  obtain ⟨A, hA⟩ := ternary_rotate h (ternary_cylinder h (binary_eq h d))
  refine ⟨fun p z => mem (opair h p z).val A, ⟨A, fun _ => Iff.rfl⟩, fun w y => ?_⟩
  exact (hA (code w.1, w.2, y)).trans eq_comm

private theorem graph_comp (h : MendelsonFinite mem) {W : Type} {code f g : W → SetObj mem}
    {R : SetObj mem → SetObj mem → Prop} (hf : GraphOn h code f) (hr : Binary h R)
    (e : ∀ w y, R (f w) y ↔ y = g w) : GraphOn h code g := by
  obtain ⟨F, hF, hf⟩ := hf
  refine ⟨_, binary_comp h hF hr, fun w y => ?_⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [(hf w x).mp hx] at hxy
    exact (e w y).mp hxy
  · intro hy
    exact ⟨f w, (hf w _).mpr rfl, (e w y).mpr hy⟩

private theorem represented_unary (h : MendelsonFinite mem) (d : SetObj mem)
    {W : Type} {code f : W → SetObj mem} {P : SetObj mem → Prop}
    (hf : GraphOn h code f) (hp : Represented id P) :
    Represented code (fun w => P (f w)) := by
  obtain ⟨F, hF, hf⟩ := hf
  have htest : Binary h (fun x y => F x y ∧ P y) :=
    represented_and h hF (binary_converse h d (binary_cylinder h hp))
  have hdom : Represented id (fun x => ∃ y, F x y ∧ P y) := represented_ex h htest
  obtain ⟨A, hA⟩ := hdom
  refine ⟨A, fun w => (hA (code w)).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hpy⟩
    rwa [(hf w y).mp hy] at hpy
  · intro hpw
    exact ⟨f w, (hf w _).mpr rfl, hpw⟩

private theorem represented_binary (h : MendelsonFinite mem) (d : SetObj mem)
    {W : Type} {code f g : W → SetObj mem} {R : SetObj mem → SetObj mem → Prop}
    (hf : GraphOn h code f) (hg : GraphOn h code g) (hr : Binary h R) :
    Represented code (fun w => R (f w) (g w)) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  have hpath := binary_comp h (binary_comp h hF hr) (binary_converse h d hG)
  obtain ⟨A, hA⟩ := binary_diagonal h d hpath
  refine ⟨A, fun w => (hA (code w)).trans ?_⟩
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩
    rwa [(hf w x).mp hx, (hg w y).mp hy] at hxy
  · intro hfg
    exact ⟨g w, ⟨f w, (hf w _).mpr rfl, hfg⟩, (hg w _).mpr rfl⟩

private theorem term_cases (h : MendelsonFinite mem) (d : SetObj mem) {W : Type}
    (code : W → SetObj mem) (ρ : W → ℕ → SetObj mem)
    (hρ : ∀ i, GraphOn h code (fun w => ρ w i)) (c : ℕ → U) (t : Tm) :
    (∃ f, GraphOn h code f ∧ ∀ w, t.val (fun i => (ρ w i).val) c = (f w).val) ∨
    (∃ a, ¬ IsSet mem a ∧ ∀ w, t.val (fun i => (ρ w i).val) c = a) := by
  cases t with
  | var i => exact Or.inl ⟨_, hρ i, fun _ => rfl⟩
  | cls i =>
    by_cases hi : IsSet mem (c i)
    · exact Or.inl ⟨_, graph_const h d ⟨c i, hi⟩ code, fun _ => rfl⟩
    · exact Or.inr ⟨c i, hi, fun _ => rfl⟩

private theorem represented_mem (h : MendelsonFinite mem) (d : SetObj mem) {W : Type}
    (code : W → SetObj mem) (ρ : W → ℕ → SetObj mem)
    (hρ : ∀ i, GraphOn h code (fun w => ρ w i)) (c : ℕ → U) (s t : Tm) :
    Represented code (fun w => mem (s.val (fun i => (ρ w i).val) c)
      (t.val (fun i => (ρ w i).val) c)) := by
  rcases term_cases h d code ρ hρ c s with ⟨f, hf, ef⟩ | ⟨a, ha, ea⟩
  · rcases term_cases h d code ρ hρ c t with ⟨g, hg, eg⟩ | ⟨b, _, eb⟩
    · apply represented_congr (represented_binary h d hf hg (binary_mem h))
      intro w
      rw [ef w, eg w]
    · have hb : Represented id (fun y : SetObj mem => mem y.val b) := ⟨b, fun _ => Iff.rfl⟩
      apply represented_congr (represented_unary h d hf hb)
      intro w
      rw [ef w, eb w]
  · apply represented_congr (represented_const h code False)
    intro w
    rw [ea w]
    exact ⟨False.elim, fun hm => ha ⟨_, hm⟩⟩

private theorem represented_eq (h : MendelsonFinite mem) (d : SetObj mem) {W : Type}
    (code : W → SetObj mem) (ρ : W → ℕ → SetObj mem)
    (hρ : ∀ i, GraphOn h code (fun w => ρ w i)) (c : ℕ → U) (s t : Tm) :
    Represented code (fun w => s.val (fun i => (ρ w i).val) c =
      t.val (fun i => (ρ w i).val) c) := by
  rcases term_cases h d code ρ hρ c s with ⟨f, hf, ef⟩ | ⟨a, ha, ea⟩
  · rcases term_cases h d code ρ hρ c t with ⟨g, hg, eg⟩ | ⟨b, hb, eb⟩
    · apply represented_congr (represented_binary h d hf hg (binary_eq h d))
      intro w
      rw [ef w, eg w]
      exact Subtype.ext_iff
    · apply represented_congr (represented_const h code False)
      intro w
      rw [ef w, eb w]
      exact ⟨False.elim, fun e => hb (e ▸ (f w).property)⟩
  · rcases term_cases h d code ρ hρ c t with ⟨g, _, eg⟩ | ⟨b, _, eb⟩
    · apply represented_congr (represented_const h code False)
      intro w
      rw [ea w, eg w]
      exact ⟨False.elim, fun e => ha (e.symm ▸ (g w).property)⟩
    · apply represented_congr (represented_const h code (a = b))
      intro w
      rw [ea w, eb w]

private theorem graph_scons (h : MendelsonFinite mem) (d : SetObj mem) {W : Type}
    (code : W → SetObj mem) (ρ : W → ℕ → SetObj mem)
    (hρ : ∀ i, GraphOn h code (fun w => ρ w i)) :
    ∀ i, GraphOn h (fun w : W × SetObj mem => opair h (code w.1) w.2)
      (fun w => scons w.2 (ρ w.1) i) := by
  intro i
  cases i with
  | zero => exact graph_pair_right h d code
  | succ i =>
    obtain ⟨R, hR, e⟩ := hρ i
    exact graph_comp h (graph_pair_left h d code) hR (fun w y => e w.1 y)

private theorem val_scons (y : SetObj mem) (r : ℕ → SetObj mem) :
    (fun i => (scons y r i).val) = scons y.val (fun i => (r i).val) := by
  funext i
  cases i <;> rfl

/-- Each evaluation has a representing class whenever the variables can be read from the codes. -/
private theorem represented_eval (h : MendelsonFinite mem) (d : SetObj mem)
    (c : ℕ → U) (φ : Fml) : ∀ {W : Type} (code : W → SetObj mem)
    (ρ : W → ℕ → SetObj mem), (∀ i, GraphOn h code (fun w => ρ w i)) →
    Represented code (fun w => φ.eval mem c (fun i => (ρ w i).val)) := by
  induction φ with
  | mem s t =>
    intro W code ρ hρ
    exact represented_mem h d code ρ hρ c s t
  | eq s t =>
    intro W code ρ hρ
    exact represented_eq h d code ρ hρ c s t
  | neg φ ih =>
    intro W code ρ hρ
    exact represented_not h (ih code ρ hρ)
  | and φ ψ ihφ ihψ =>
    intro W code ρ hρ
    exact represented_and h (ihφ code ρ hρ) (ihψ code ρ hρ)
  | or φ ψ ihφ ihψ =>
    intro W code ρ hρ
    exact represented_or h (ihφ code ρ hρ) (ihψ code ρ hρ)
  | imp φ ψ ihφ ihψ =>
    intro W code ρ hρ
    classical
    apply represented_congr (represented_or h (represented_not h (ihφ code ρ hρ))
      (ihψ code ρ hρ))
    intro w
    rw [Fml.eval]
    tauto
  | ex φ ih =>
    intro W code ρ hρ
    have hi := ih (fun w : W × SetObj mem => opair h (code w.1) w.2)
      (fun w => scons w.2 (ρ w.1)) (graph_scons h d code ρ hρ)
    have he : Represented code (fun w => ∃ y : SetObj mem,
        φ.eval mem c (fun i => (scons y (ρ w) i).val)) := represented_ex h hi
    apply represented_congr he
    intro w
    simp only [Fml.eval, val_scons, Subtype.exists, exists_prop]
  | all φ ih =>
    intro W code ρ hρ
    classical
    have hi := ih (fun w : W × SetObj mem => opair h (code w.1) w.2)
      (fun w => scons w.2 (ρ w.1)) (graph_scons h d code ρ hρ)
    have he : Represented code (fun w => ∃ y : SetObj mem,
        ¬ φ.eval mem c (fun i => (scons y (ρ w) i).val)) :=
      represented_ex h (represented_not h hi)
    apply represented_congr (represented_not h he)
    intro w
    simp only [Fml.eval, val_scons, not_exists, not_not, Subtype.forall]

private theorem comprehension (h : MendelsonFinite mem) (φ : Fml) (c ρ : ℕ → U)
    (hρ : ∀ i, IsSet mem (ρ i)) :
    ∃ A, ∀ x, IsSet mem x → (mem x A ↔ φ.eval mem c (scons x ρ)) := by
  let r : ℕ → SetObj mem := fun i => ⟨ρ i, hρ i⟩
  let d := r 0
  have he : ∀ i, GraphOn h id (fun x => scons x r i) := by
    intro i
    cases i with
    | zero => exact graph_identity h d id
    | succ i => exact graph_const h d (r i) id
  obtain ⟨A, hA⟩ := represented_eval h d c φ id (fun x => scons x r) he
  refine ⟨A, fun x hx => (hA ⟨x, hx⟩).trans ?_⟩
  change φ.eval mem c (fun i => (scons (⟨x, hx⟩ : SetObj mem) r i).val) ↔ _
  rw [val_scons]

end OMA.S_mo_245644

theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  intro U mem h φ c ρ hρ
  exact OMA.S_mo_245644.comprehension h φ c ρ hρ
