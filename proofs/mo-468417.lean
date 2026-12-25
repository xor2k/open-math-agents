import OMAStatements.S_mo_468417
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_468417 ZFSet

abbrev V := ZFSet.{0}

lemma cons_mem {M : Set V} {x : V} {v : ℕ → V} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) :
    ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

/-- definable predicates of assignments -/
def Df (M : Set V) (P : (ℕ → V) → Prop) : Prop :=
  ∃ p : Fm, ∀ v, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

variable {M : Set V} {P Q : (ℕ → V) → Prop}

lemma Df.congr (h : Df M P) (e : ∀ v, (∀ n, v n ∈ M) → (P v ↔ Q v)) : Df M Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (e v hv)⟩
lemma Df.mem (i j : ℕ) : Df M fun v => v i ∈ v j := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma Df.eq (i j : ℕ) : Df M fun v => v i = v j := ⟨.eq i j, fun _ _ => Iff.rfl⟩
lemma Df.not (h : Df M P) : Df M fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩
lemma Df.and (h : Df M P) (h' : Df M Q) : Df M fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩
lemma Df.all (h : Df M P) : Df M fun v => ∀ x ∈ M, P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩
lemma Df.or (h : Df M P) (h' : Df M Q) : Df M fun v => P v ∨ Q v :=
  (h.not.and h'.not).not.congr fun v _ => by tauto
lemma Df.imp (h : Df M P) (h' : Df M Q) : Df M fun v => P v → Q v :=
  (h.and h'.not).not.congr fun v _ => by tauto
lemma Df.ex (h : Df M P) : Df M fun v => ∃ x ∈ M, P (cons x v) :=
  h.not.all.not.congr fun v _ => by push Not; rfl

lemma up_mem (h : InnerZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : V) ∈ M :=
  h.pair x hx y hy
lemma sing_mem (h : InnerZF M) {x : V} (hx : x ∈ M) : ({x} : V) ∈ M := by
  have := h.pair x hx x hx
  rwa [ZFSet.pair_eq_singleton] at this
lemma pr_mem (h : InnerZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) : pair x y ∈ M :=
  up_mem h (sing_mem h hx) (up_mem h hx hy)
lemma pr_UU {x y f : V} (hf : pair x y ∈ f) :
    x ∈ (⋃₀ (⋃₀ f : V) : V) ∧ y ∈ (⋃₀ (⋃₀ f : V) : V) := by
  have h1 : ({x, y} : V) ∈ (⋃₀ f : V) := mem_sUnion.2 ⟨_, hf, by simp [ZFSet.pair]⟩
  exact ⟨mem_sUnion.2 ⟨_, h1, by simp⟩, mem_sUnion.2 ⟨_, h1, by simp⟩⟩
lemma UU_mem (h : InnerZF M) {f : V} (hf : f ∈ M) : (⋃₀ (⋃₀ f : V) : V) ∈ M :=
  h.union _ (h.union _ hf)
lemma of_pr (h : InnerZF M) {x y f : V} (hf : f ∈ M) (hp : pair x y ∈ f) : x ∈ M ∧ y ∈ M :=
  ⟨h.trans _ (UU_mem h hf) _ (pr_UU hp).1, h.trans _ (UU_mem h hf) _ (pr_UU hp).2⟩
lemma un_mem (h : InnerZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := by
  have := h.union _ (up_mem h hx hy)
  rwa [ZFSet.sUnion_pair] at this

lemma Df.up (h : InnerZF M) (i j k : ℕ) : Df M fun v => v i = {v j, v k} := by
  have : Df M fun v => ∀ w ∈ M, ((w ∈ v i → (w = v j ∨ w = v k)) ∧ ((w = v j ∨ w = v k) → w ∈ v i)) :=
    Df.all (((Df.mem 0 (i+1)).imp ((Df.eq 0 (j+1)).or (Df.eq 0 (k+1)))).and
      (((Df.eq 0 (j+1)).or (Df.eq 0 (k+1))).imp (Df.mem 0 (i+1))))
  refine this.congr fun v hv => ⟨fun H => ?_, fun H w _ => by rw [H, mem_pair]; tauto⟩
  ext w
  rw [mem_pair]
  constructor
  · intro hw
    exact (H w (h.trans _ (hv i) _ hw)).1 hw
  · intro hw
    refine (H w ?_).2 hw
    rcases hw with rfl | rfl <;> apply hv

lemma Df.pr (h : InnerZF M) (i j k : ℕ) : Df M fun v => v i = pair (v j) (v k) := by
  have : Df M fun v => ∃ a ∈ M, ∃ b ∈ M, a = {v j, v j} ∧ b = {v j, v k} ∧ v i = {a, b} :=
    Df.ex (Df.ex ((Df.up h 1 (j+2) (j+2)).and ((Df.up h 0 (j+2) (k+2)).and (Df.up h (i+2) 1 0))))
  refine this.congr fun v hv => ⟨?_, fun H => ?_⟩
  · rintro ⟨a, -, b, -, rfl, rfl, H⟩
    rw [H, ZFSet.pair_eq_singleton]; rfl
  · exact ⟨_, up_mem h (hv j) (hv j), _, up_mem h (hv j) (hv k), rfl, rfl, by
      rw [H, ZFSet.pair_eq_singleton]; rfl⟩

lemma Df.pm (h : InnerZF M) (i j k : ℕ) : Df M fun v => pair (v i) (v j) ∈ v k := by
  have : Df M fun v => ∃ p ∈ M, p = pair (v i) (v j) ∧ p ∈ v k :=
    Df.ex ((Df.pr h 0 (i+1) (j+1)).and (Df.mem 0 (k+1)))
  refine this.congr fun v hv => ⟨?_, fun H => ⟨_, pr_mem h (hv i) (hv j), rfl, H⟩⟩
  rintro ⟨p, -, rfl, H⟩
  exact H

def par (a b c d : V) : ℕ → V := cons a (cons b (cons c fun _ => d))

lemma par_mem {a b c d : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    ∀ n, par a b c d n ∈ M := cons_mem ha (cons_mem hb (cons_mem hc fun _ => hd))

lemma sepD (h : InnerZF M) (hP : Df M P) {a b c d s : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hd : d ∈ M) (hs : s ∈ M) : ∃ r ∈ M, ∀ x, x ∈ r ↔ x ∈ s ∧ P (cons x (par a b c d)) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨r, hr, H⟩ := h.sep p _ (par_mem ha hb hc hd) s hs
  exact ⟨r, hr, fun x => (H x).trans (and_congr_right fun hx =>
    hp _ (cons_mem (h.trans _ hs _ hx) (par_mem ha hb hc hd)))⟩

lemma collD (h : InnerZF M) (hP : Df M P) {a b c d s : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hd : d ∈ M) (hs : s ∈ M) (H : ∀ x ∈ s, ∃ y ∈ M, P (cons y (cons x (par a b c d)))) :
    ∃ r ∈ M, ∀ x ∈ s, ∃ y ∈ r, P (cons y (cons x (par a b c d))) := by
  obtain ⟨p, hp⟩ := hP
  have e : ∀ x ∈ s, ∀ y ∈ M, (Sat M p (cons y (cons x (par a b c d))) ↔ _) := fun x hx y hy =>
    hp _ (cons_mem hy (cons_mem (h.trans _ hs _ hx) (par_mem ha hb hc hd)))
  obtain ⟨r, hr, H'⟩ := h.coll p _ (par_mem ha hb hc hd) s hs fun x hx => by
    obtain ⟨y, hy, H⟩ := H x hx
    exact ⟨y, hy, (e x hx y hy).2 H⟩
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, H⟩ := H' x hx
  exact ⟨y, hy, (e x hx y (h.trans _ hr _ hy)).1 H⟩

/-- transitive closure -/
lemma tc (h : InnerZF M) (x : V) : x ∈ M → ∃ t ∈ M, x ∈ t ∧ ∀ y ∈ t, ∀ z ∈ y, z ∈ t := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
  intro hx
  have d1 : Df M fun v => ∀ y ∈ M, y ∈ v 0 → ∀ z ∈ M, z ∈ y → z ∈ v 0 :=
    Df.all ((Df.mem 0 1).imp (Df.all ((Df.mem 0 1).imp (Df.mem 0 2))))
  have d2 : Df M fun v => v 1 ∈ v 0 ∧ ∀ y ∈ M, y ∈ v 0 → ∀ z ∈ M, z ∈ y → z ∈ v 0 :=
    (Df.mem 1 0).and d1
  obtain ⟨B, hB, H⟩ := collD h d2 hx hx hx hx hx fun y hy => by
    obtain ⟨t, ht, h1, h2⟩ := ih y hy (h.trans _ hx _ hy)
    exact ⟨t, ht, h1, fun y _ hy z _ hz => h2 y hy z hz⟩
  obtain ⟨C, hC, HC⟩ := sepD h d1 hx hx hx hx hB
  refine ⟨(⋃₀ C : V) ∪ {x}, un_mem h (h.union _ hC) (sing_mem h hx), by simp, ?_⟩
  intro y hy z hz
  rw [mem_union] at hy ⊢
  left
  rw [mem_sUnion] at hy ⊢
  rcases hy with ⟨t, ht, hyt⟩ | hy
  · have ht' := (HC t).1 ht
    have hyM := h.trans _ (h.trans _ hC _ ht) _ hyt
    exact ⟨t, ht, ht'.2 y hyM hyt z (h.trans _ hyM _ hz) hz⟩
  · rw [mem_singleton] at hy
    subst hy
    obtain ⟨t, ht, h1, h2⟩ := H z hz
    exact ⟨t, (HC t).2 ⟨ht, h2⟩, h1⟩

def Bis (K : Set V) (D R f : V) : Prop :=
  ∀ d ∈ K, ∀ y ∈ K, pair d y ∈ f → d ∈ D ∧
    (∀ e ∈ K, pair e d ∈ R → ∃ z ∈ K, z ∈ y ∧ pair e z ∈ f) ∧
    (∀ z ∈ K, z ∈ y → ∃ e ∈ K, pair e d ∈ R ∧ pair e z ∈ f)

lemma Df.bis (h : InnerZF M) (i j k : ℕ) : Df M fun v => Bis M (v j) (v k) (v i) :=
  Df.all (Df.all ((Df.pm h 1 0 (i+2)).imp ((Df.mem 1 (j+2)).and
    ((Df.all ((Df.pm h 0 2 (k+3)).imp (Df.ex ((Df.mem 0 2).and (Df.pm h 1 0 (i+4)))))).and
     (Df.all ((Df.mem 0 1).imp (Df.ex ((Df.pm h 0 3 (k+4)).and (Df.pm h 0 1 (i+4))))))))))

section
variable {K : Set V} {D R : V} {π : V → V}

lemma bis_uniq (h : InnerZF K) (hD : D ∈ K) (hR : ∀ e d, pair e d ∈ R → e ∈ D)
    (hπ : ∀ d ∈ D, ∀ z, z ∈ π d ↔ ∃ e, pair e d ∈ R ∧ z = π e)
    {f : V} (hf : f ∈ K) (hb : Bis K D R f) (y : V) : ∀ d, pair d y ∈ f → y = π d := by
  induction y using ZFSet.inductionOn with
  | _ y ih =>
  intro d hd
  obtain ⟨hdK, hyK⟩ := of_pr h hf hd
  obtain ⟨h1, h2, h3⟩ := hb d hdK y hyK hd
  ext z
  rw [hπ d h1]
  constructor
  · intro hz
    obtain ⟨e, _, he, hez⟩ := h3 z (h.trans _ hyK _ hz) hz
    exact ⟨e, he, ih z hz e hez⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨z, _, hz, hez⟩ := h2 e (h.trans _ hD _ (hR _ _ he)) he
    rwa [← ih z hz e hez]

lemma glue (h : InnerZF K) (hD : D ∈ K) (hRK : R ∈ K) (hR : ∀ e d, pair e d ∈ R → e ∈ D)
    (hπ : ∀ d ∈ D, ∀ z, z ∈ π d ↔ ∃ e, pair e d ∈ R ∧ z = π e) {a : V} (ha : a ∈ K)
    (H : ∀ e ∈ a, ∃ f ∈ K, Bis K D R f ∧ ∃ y ∈ K, pair e y ∈ f) :
    ∃ F ∈ K, Bis K D R F ∧ ∀ e ∈ a, pair e (π e) ∈ F := by
  have d1 : Df K fun v => Bis K (v 1) (v 2) (v 0) := Df.bis h 0 1 2
  have d2 : Df K fun v => Bis K (v 2) (v 3) (v 0) ∧ ∃ y ∈ K, pair (v 1) y ∈ v 0 :=
    (Df.bis h 0 2 3).and (Df.ex (Df.pm h 2 0 1))
  obtain ⟨B, hB, H⟩ := collD h d2 hD hRK hD hD ha H
  obtain ⟨C, hC, HC⟩ := sepD h d1 hD hRK hD hD hB
  refine ⟨⋃₀ C, h.union _ hC, ?_, ?_⟩
  · intro d hd y hy hdy
    obtain ⟨f, hf, hdf⟩ := mem_sUnion.1 hdy
    obtain ⟨h1, h2, h3⟩ := ((HC f).1 hf).2 d hd y hy hdf
    refine ⟨h1, fun e he hed => ?_, fun z hz hzy => ?_⟩
    · obtain ⟨z, hz, hzy, hh⟩ := h2 e he hed
      exact ⟨z, hz, hzy, mem_sUnion.2 ⟨f, hf, hh⟩⟩
    · obtain ⟨e, he, hed, hh⟩ := h3 z hz hzy
      exact ⟨e, he, hed, mem_sUnion.2 ⟨f, hf, hh⟩⟩
  · intro e he
    obtain ⟨f, hf, hb, y, hy, hey⟩ := H e he
    have hb' : Bis K D R f := hb
    have hey' : pair e y ∈ f := hey
    rw [← bis_uniq h hD hR hπ (h.trans _ hB _ hf) hb' y e hey']
    exact mem_sUnion.2 ⟨f, (HC f).2 ⟨hf, hb'⟩, hey'⟩

lemma collapse (h : InnerZF K) (hD : D ∈ K) (hRK : R ∈ K) (hR : ∀ e d, pair e d ∈ R → e ∈ D)
    (hπ : ∀ d ∈ D, ∀ z, z ∈ π d ↔ ∃ e, pair e d ∈ R ∧ z = π e) :
    ∃ F ∈ K, ∀ d y, pair d y ∈ F ↔ d ∈ D ∧ y = π d := by
  have key : ∀ x : V, ∀ d ∈ D, π d = x → ∃ f ∈ K, Bis K D R f ∧ ∃ y ∈ K, pair d y ∈ f := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
    rintro d hd rfl
    have hdK := h.trans _ hD _ hd
    obtain ⟨a, ha, Ha⟩ := sepD h (P := fun v => pair (v 0) (v 1) ∈ v 2) (Df.pm h 0 1 2)
      hdK hRK hD hD hD
    have Ha' : ∀ e, e ∈ a ↔ pair e d ∈ R := fun e =>
      (Ha e).trans ⟨fun H => H.2, fun H => ⟨hR _ _ H, H⟩⟩
    obtain ⟨F, hF, hb, HF⟩ := glue h hD hRK hR hπ ha fun e he =>
      ih (π e) ((hπ d hd _).2 ⟨e, (Ha' e).1 he, rfl⟩) e ((Ha e).1 he).1 rfl
    obtain ⟨y, hy, Hy⟩ := sepD h (P := fun v => ∃ e ∈ K, e ∈ v 1 ∧ pair e (v 0) ∈ v 2)
      (Df.ex ((Df.mem 0 2).and (Df.pm h 0 1 3))) ha hF hD hD (UU_mem h hF)
    have Hy' : ∀ z, z ∈ y ↔ ∃ e ∈ K, pair e d ∈ R ∧ pair e z ∈ F := by
      intro z
      refine (Hy z).trans ⟨?_, ?_⟩
      · rintro ⟨_, e, he, hea, h2⟩
        exact ⟨e, he, (Ha' e).1 hea, h2⟩
      · rintro ⟨e, he, hea, h2⟩
        exact ⟨(pr_UU h2).2, e, he, (Ha' e).2 hea, h2⟩
    refine ⟨F ∪ {pair d y}, un_mem h hF (sing_mem h (pr_mem h hdK hy)), ?_, y, hy, by simp⟩
    intro d' hd' y' hy' hp
    rw [mem_union, mem_singleton] at hp
    rcases hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := hb d' hd' y' hy' hp
      refine ⟨h1, fun e he hed => ?_, fun z hz hzy => ?_⟩
      · obtain ⟨z, hz, hzy, hh⟩ := h2 e he hed
        exact ⟨z, hz, hzy, mem_union.2 (Or.inl hh)⟩
      · obtain ⟨e, he, hed, hh⟩ := h3 z hz hzy
        exact ⟨e, he, hed, mem_union.2 (Or.inl hh)⟩
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hp
      refine ⟨hd, fun e he hed => ?_, fun z hz hzy => ?_⟩
      · have h1 := HF e ((Ha' e).2 hed)
        exact ⟨π e, (of_pr h hF h1).2, (Hy' _).2 ⟨e, he, hed, h1⟩, mem_union.2 (Or.inl h1)⟩
      · obtain ⟨e, he, hed, hh⟩ := (Hy' z).1 hzy
        exact ⟨e, he, hed, mem_union.2 (Or.inl hh)⟩
  obtain ⟨F, hF, hb, HF⟩ := glue h hD hRK hR hπ hD fun d hd => key _ d hd rfl
  refine ⟨F, hF, fun d y => ⟨fun H => ?_, ?_⟩⟩
  · obtain ⟨hd, hy⟩ := of_pr h hF H
    exact ⟨(hb d hd y hy H).1, bis_uniq h hD hR hπ hF hb y d H⟩
  · rintro ⟨hd, rfl⟩
    exact HF d hd

lemma prod_mem (h : InnerZF K) {a b : V} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ r ∈ K, ∀ z, z ∈ r ↔ ∃ x ∈ a, ∃ y ∈ b, z = pair x y := by
  obtain ⟨P, hP, H1⟩ := h.power _ (un_mem h ha hb)
  obtain ⟨Q, hQ, H2⟩ := h.power _ hP
  obtain ⟨r, hr, H⟩ := sepD h
    (P := fun v => ∃ x ∈ K, ∃ y ∈ K, x ∈ v 1 ∧ y ∈ v 2 ∧ v 0 = pair x y)
    (Df.ex (Df.ex ((Df.mem 1 3).and ((Df.mem 0 4).and (Df.pr h 2 1 0))))) ha hb ha ha hQ
  refine ⟨r, hr, fun z => (H z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, x, _, y, _, hx, hy, hz⟩
    exact ⟨x, hx, y, hy, hz⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hxK := h.trans _ ha _ hx
    have hyK := h.trans _ hb _ hy
    refine ⟨H2 _ (pr_mem h hxK hyK) ?_, x, hxK, y, hyK, hx, hy, rfl⟩
    intro w hw
    have hw' : w = {x} ∨ w = {x, y} := by simpa [ZFSet.pair] using hw
    rcases hw' with rfl | rfl
    · refine H1 _ (sing_mem h hxK) fun u hu => ?_
      rw [mem_singleton] at hu
      subst hu
      exact mem_union.2 (Or.inl hx)
    · refine H1 _ (up_mem h hxK hyK) fun u hu => ?_
      rw [mem_pair] at hu
      rcases hu with rfl | rfl
      · exact mem_union.2 (Or.inl hx)
      · exact mem_union.2 (Or.inr hy)

end

/-- a code of the pairing function on an ordinal -/
lemma godel {K : Set V} (h : InnerZF K) (κ : Ordinal.{0}) (hk : κ.toZFSet ∈ K) :
    ∃ G ∈ K, ∀ p y, pair p y ∈ G ↔ ∃ a < κ, ∃ b < κ, p = pair a.toZFSet b.toZFSet ∧
      y = (κ * a + b).toZFSet := by
  obtain ⟨D, hD, HD⟩ := prod_mem h hk hk
  obtain ⟨D2, hD2, HD2⟩ := prod_mem h hD hD
  have HD' : ∀ z, z ∈ D ↔ ∃ a < κ, ∃ b < κ, z = pair a.toZFSet b.toZFSet := by
    intro z
    rw [HD]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 ha, _, Ordinal.toZFSet_mem_toZFSet_iff.2 hb, rfl⟩
  obtain ⟨R, hR, HR⟩ := sepD h
    (P := fun v => ∃ p ∈ K, ∃ q ∈ K, ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ∃ d ∈ K,
      v 0 = pair p q ∧ p = pair a b ∧ q = pair c d ∧ (a ∈ c ∨ (a = c ∧ b ∈ d)))
    (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex ((Df.pr h 6 5 4).and ((Df.pr h 5 3 2).and
      ((Df.pr h 4 1 0).and ((Df.mem 3 1).or ((Df.eq 3 1).and (Df.mem 2 0)))))))))))) hD hD hD hD hD2
  have HR' : ∀ a b c d : Ordinal.{0}, pair (pair a.toZFSet b.toZFSet) (pair c.toZFSet d.toZFSet) ∈ R ↔
      (a < κ ∧ b < κ ∧ c < κ ∧ d < κ) ∧ (a < c ∨ (a = c ∧ b < d)) := by
    intro a b c d
    refine (HR _).trans ⟨?_, ?_⟩
    · rintro ⟨h1, p, _, q, _, a', _, b', _, c', _, d', _, e1, rfl, rfl, e2⟩
      obtain ⟨p, hp, q, hq, e⟩ := (HD2 _).1 h1
      have e1' : pair (pair a.toZFSet b.toZFSet) (pair c.toZFSet d.toZFSet)
        = pair (pair a' b') (pair c' d') := e1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
      obtain ⟨e3, e4⟩ := ZFSet.pair_inj.1 e1'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e3
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e4
      obtain ⟨x, hx, y, hy, e⟩ := (HD _).1 hp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
      obtain ⟨x, hx', y, hy', e⟩ := (HD _).1 hq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
      simp only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] at *
      exact ⟨⟨hx, hy, hx', hy'⟩, e2⟩
    · rintro ⟨⟨ha, hb, hc, hd⟩, H⟩
      have hp := (HD' _).2 ⟨a, ha, b, hb, rfl⟩
      have hq := (HD' _).2 ⟨c, hc, d, hd, rfl⟩
      have t : ∀ {x : Ordinal.{0}}, x < κ → x.toZFSet ∈ K := fun hx =>
        h.trans _ hk _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hx)
      refine ⟨(HD2 _).2 ⟨_, hp, _, hq, rfl⟩, _, h.trans _ hD _ hp, _, h.trans _ hD _ hq,
        _, t ha, _, t hb, _, t hc, _, t hd, rfl, rfl, rfl, ?_⟩
      simpa only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] using H
  have ex : ∀ p : V, ∃ o : V, ∀ a b : Ordinal.{0}, p = pair a.toZFSet b.toZFSet →
      o = (κ * a + b).toZFSet := by
    intro p
    by_cases hp : ∃ a b : Ordinal.{0}, p = pair a.toZFSet b.toZFSet
    · obtain ⟨a, b, rfl⟩ := hp
      refine ⟨(κ * a + b).toZFSet, fun a' b' e => ?_⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
      rw [Ordinal.toZFSet_injective e1, Ordinal.toZFSet_injective e2]
    · exact ⟨∅, fun a b e => (hp ⟨a, b, e⟩).elim⟩
  choose π hπ using ex
  have hRD : ∀ e d, pair e d ∈ R → e ∈ D ∧ d ∈ D := by
    intro e d hed
    obtain ⟨p, hp, q, hq, e⟩ := (HD2 _).1 ((HR _).1 hed).1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ⟨hp, hq⟩
  obtain ⟨G, hG, HG⟩ := collapse h hD hR (π := π) (fun e d hed => (hRD e d hed).1) (by
    intro d hd z
    obtain ⟨c, hc, d, hd', rfl⟩ := (HD' _).1 hd
    rw [hπ _ c d rfl, Ordinal.mem_toZFSet_iff]
    have k0 : κ ≠ 0 := (pos_of_gt hc).ne'
    constructor
    · rintro ⟨β, hβ, rfl⟩
      have hm := Ordinal.mod_lt β k0
      have hdm := Ordinal.div_add_mod β κ
      have hle : β / κ < c + 1 := by
        rw [Ordinal.div_lt k0, mul_add, mul_one]
        exact hβ.trans (by gcongr)
      have hle' : β / κ ≤ c := Order.lt_add_one_iff.1 hle
      refine ⟨pair (β / κ).toZFSet (β % κ).toZFSet, (HR' _ _ _ _).2
        ⟨⟨hle'.trans_lt hc, hm, hc, hd'⟩, ?_⟩, ?_⟩
      · rcases hle'.lt_or_eq with h1 | h1
        · exact Or.inl h1
        · refine Or.inr ⟨h1, ?_⟩
          rw [← hdm, h1] at hβ
          exact lt_of_add_lt_add_left hβ
      · rw [hπ _ _ _ rfl, hdm]
    · rintro ⟨e, he, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := (HD' _).1 (hRD _ _ he).1
      refine ⟨κ * a + b, ?_, (hπ _ a b rfl).symm⟩
      rcases ((HR' _ _ _ _).1 he).2 with h1 | ⟨rfl, h1⟩
      · calc κ * a + b < κ * a + κ := by gcongr
          _ = κ * (a + 1) := by rw [mul_add, mul_one]
          _ ≤ κ * c := by gcongr; exact Order.add_one_le_of_lt h1
          _ ≤ κ * c + d := le_self_add
      · gcongr)
  refine ⟨G, hG, fun p y => (HG p y).trans ?_⟩
  rw [HD']
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl, hπ _ a b rfl⟩
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, (hπ _ a b rfl).symm⟩

lemma pairing_inj {κ a b c d : Ordinal.{0}} (hb : b < κ) (hd : d < κ)
    (e : κ * a + b = κ * c + d) : a = c ∧ b = d := by
  have k0 : κ ≠ 0 := (pos_of_gt hb).ne'
  have h1 : a = c := by
    have := congrArg (· / κ) e
    simpa [Ordinal.mul_add_div _ k0, Ordinal.div_eq_zero_of_lt hb, Ordinal.div_eq_zero_of_lt hd]
      using this
  subst h1
  exact ⟨rfl, add_left_cancel e⟩

lemma eq_of_choice {M K : Set V} (hM : InnerZF M) (hK : InnerZF K) (hKM : K ⊆ M)
    (hO : ∀ x ∈ M, (∀ y ∈ x, IsOrd y) → x ∈ K) (hC : Choice M) : K = M := by
  refine Set.Subset.antisymm hKM fun x hx => ?_
  obtain ⟨t, ht, hxt, tt⟩ := tc hM x hx
  obtain ⟨k, hk, ⟨κ, rfl⟩, f, hf, f1, f2, f3⟩ := hC t ht
  have hkK : κ.toZFSet ∈ K := hO _ hk fun y hy => by
    obtain ⟨a, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact ⟨a, rfl⟩
  obtain ⟨G, hG, HG⟩ := godel hK κ hkK
  choose! π hπ using f2
  have hπu : ∀ ξ ∈ κ.toZFSet, ∀ y, pair y ξ ∈ f → y = π ξ := fun ξ hξ y hy =>
    (f3 _ _ _ _ hy (hπ ξ hξ).2).2 rfl
  obtain ⟨S, hS, HS⟩ := sepD hM
    (P := fun v => ∃ p ∈ M, ∃ a ∈ M, ∃ b ∈ M, ∃ y ∈ M, ∃ z ∈ M,
      pair p (v 0) ∈ v 1 ∧ p = pair a b ∧ pair y a ∈ v 2 ∧ pair z b ∈ v 2 ∧ y ∈ z)
    (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex ((Df.pm hM 4 5 6).and ((Df.pr hM 4 3 2).and
      ((Df.pm hM 1 3 7).and ((Df.pm hM 0 2 7).and (Df.mem 1 0))))))))))
    (hKM hG) hf hf hf (UU_mem hM (hKM hG))
  have HS1 : ∀ s ∈ S, ∃ a < κ, ∃ b < κ, s = (κ * a + b).toZFSet ∧
      π a.toZFSet ∈ π b.toZFSet := by
    intro s hs
    obtain ⟨_, p, _, a', _, b', _, y, _, z, _, h1, rfl, h2, h3, h4⟩ := (HS s).1 hs
    obtain ⟨a, ha, b, hb, e, e'⟩ := (HG _ _).1 h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    refine ⟨a, ha, b, hb, e', ?_⟩
    rw [← hπu _ (Ordinal.toZFSet_mem_toZFSet_iff.2 ha) _ h2,
      ← hπu _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hb) _ h3]
    exact h4
  have HS2 : ∀ a < κ, ∀ b < κ, π a.toZFSet ∈ π b.toZFSet → (κ * a + b).toZFSet ∈ S := by
    intro a ha b hb hab
    have h1 := (HG _ _).2 ⟨a, ha, b, hb, rfl, rfl⟩
    have h2 := (hπ _ (Ordinal.toZFSet_mem_toZFSet_iff.2 ha)).2
    have h3 := (hπ _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hb)).2
    exact (HS _).2 ⟨(pr_UU h1).2, _, (of_pr hM (hKM hG) h1).1, _, (of_pr hM hf h2).2,
      _, (of_pr hM hf h3).2, _, (of_pr hM hf h2).1, _, (of_pr hM hf h3).1, h1, rfl, h2, h3, hab⟩
  have hSK : S ∈ K := hO S hS fun s hs => by
    obtain ⟨a, _, b, _, e, _⟩ := HS1 s hs
    exact ⟨_, e⟩
  obtain ⟨E, hE, HE⟩ := sepD hK (P := fun v => ∃ s ∈ K, s ∈ v 1 ∧ pair (v 0) s ∈ v 2)
    (Df.ex ((Df.mem 0 2).and (Df.pm hK 1 0 3))) hSK hG hG hG (UU_mem hK hG)
  have HE' : ∀ ξ η, pair ξ η ∈ E ↔ ξ ∈ κ.toZFSet ∧ η ∈ κ.toZFSet ∧ π ξ ∈ π η := by
    intro ξ η
    constructor
    · intro H
      obtain ⟨_, s, _, hs, h1⟩ := (HE _).1 H
      obtain ⟨a, ha, b, hb, e, rfl⟩ := (HG _ _).1 h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
      obtain ⟨c, hc, d, hd, e, h2⟩ := HS1 _ hs
      obtain ⟨rfl, rfl⟩ := pairing_inj hb hd (Ordinal.toZFSet_injective e)
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 ha, Ordinal.toZFSet_mem_toZFSet_iff.2 hb, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h1
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h2
      have h4 := (HG _ _).2 ⟨a, ha, b, hb, rfl, rfl⟩
      exact (HE _).2 ⟨(pr_UU h4).1, _, (of_pr hK hG h4).2, HS2 a ha b hb h3, h4⟩
  have sur : ∀ z ∈ t, ∃ ξ ∈ κ.toZFSet, z = π ξ := fun z hz => by
    obtain ⟨ξ, hξ, h1⟩ := f1 z hz
    exact ⟨ξ, hξ, hπu ξ hξ z h1⟩
  obtain ⟨F, hF, HF⟩ := collapse hK hkK hE (π := π) (fun e d H => ((HE' e d).1 H).1) (by
    intro d hd z
    constructor
    · intro hz
      obtain ⟨ξ, hξ, rfl⟩ := sur z (tt _ (hπ d hd).1 _ hz)
      exact ⟨ξ, (HE' _ _).2 ⟨hξ, hd, hz⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ((HE' _ _).1 he).2.2)
  obtain ⟨ξ, hξ, rfl⟩ := sur x hxt
  exact (of_pr hK hF ((HF ξ _).2 ⟨hξ, rfl⟩)).2

def lift (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

def ren : (ℕ → ℕ) → Fm → Fm
  | ρ, .mem i j => .mem (ρ i) (ρ j)
  | ρ, .eq i j => .eq (ρ i) (ρ j)
  | ρ, .neg p => .neg (ren ρ p)
  | ρ, .and p q => .and (ren ρ p) (ren ρ q)
  | ρ, .all p => .all (ren (lift ρ) p)

lemma sat_ren (M : Set V) (p : Fm) : ∀ (ρ : ℕ → ℕ) (v : ℕ → V),
    Sat M (ren ρ p) v ↔ Sat M p (fun n => v (ρ n)) := by
  induction p with
  | mem i j => intro ρ v; rfl
  | eq i j => intro ρ v; rfl
  | neg p ih => intro ρ v; exact not_congr (ih ρ v)
  | and p q ih ih' => intro ρ v; exact and_congr (ih ρ v) (ih' ρ v)
  | all p ih =>
    intro ρ v
    refine forall₂_congr fun x _ => (ih _ _).trans ?_
    have : (fun n => cons x v (lift ρ n)) = cons x (fun n => v (ρ n)) := by
      funext n
      cases n <;> rfl
    rw [this]

def rr : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ + 2 => 0

lemma tarski {M : Set V} (hM : InnerZF M) : ¬ SatDef M M := by
  rintro ⟨c, hc, q, a, ha, H⟩
  have d0 : Df M fun v => Sat M q (cons (v 1) (cons (v 2) fun _ => v 0)) := by
    refine ⟨ren rr q, fun v _ => (sat_ren M q rr v).trans ?_⟩
    have : (fun n => v (rr n)) = cons (v 1) (cons (v 2) fun _ => v 0) := by
      funext n
      rcases n with _ | _ | n <;> rfl
    rw [this]
  have d : Df M fun v => ∃ e ∈ M, ∃ a ∈ M, v 0 = pair e a ∧
      ¬ Sat M q (cons e (cons (v 0) fun _ => a)) :=
    Df.ex (Df.ex ((Df.pr hM 2 1 0).and d0.not))
  obtain ⟨p, hp⟩ := d
  have hx := pr_mem hM (hc p) ha
  have h1 := H p _ hx
  have h2 := hp (fun _ => pair (c p) a) fun _ => hx
  have h3 : (∃ e ∈ M, ∃ a' ∈ M, pair (c p) a = pair e a' ∧
      ¬ Sat M q (cons e (cons (pair (c p) a) fun _ => a'))) ↔
      ¬ Sat M q (cons (c p) (cons (pair (c p) a) fun _ => a)) := by
    constructor
    · rintro ⟨e, _, a', _, e1, h⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
      exact h
    · intro h
      exact ⟨_, hc p, _, ha, rfl, h⟩
  have h4 := h2.trans h3
  tauto

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_468417.main := by
  intro M K hM hK hKM
  have h1 : OMA.S_mo_468417.SatDef M K → K ≠ M := by
    rintro h rfl
    exact tarski hM h
  exact ⟨h1, fun hO => ⟨eq_of_choice hM hK hKM hO, fun h hC =>
    h1 h (eq_of_choice hM hK hKM hO hC)⟩⟩
