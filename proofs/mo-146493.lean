import OMAStatements.S_mo_146493

open OMA.S_mo_146493
open CategoryTheory

universe u v

namespace MO146493

section Calculus

variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)]
variable {d : ∀ X Y : C, (X ⟶ Y) → (Y ⟶ X)}
def IsMap {X Y : C} (d : ∀ X Y : C, (X ⟶ Y) → (Y ⟶ X)) (f : X ⟶ Y) : Prop :=
  𝟙 X ≤ f ≫ d X Y f ∧ d X Y f ≫ f ≤ 𝟙 Y

def Edge {W X Y : C} (d : ∀ X Y : C, (X ⟶ Y) → (Y ⟶ X))
    (p : W ⟶ X) (q : W ⟶ Y) (r : X ⟶ Y) : Prop :=
  d W X p ≫ q ≤ r

lemma edge_inf {W X Y : C} {p : W ⟶ X} {q : W ⟶ Y} {r s : X ⟶ Y}
    (h₁ : Edge d p q r) (h₂ : Edge d p q s) : Edge d p q (r ⊓ s) :=
  le_inf h₁ h₂

lemma inv_id (hd : IsAllegory C d) (X : C) : d X X (𝟙 X) = 𝟙 X := hd.1 X

lemma inv_inv (hd : IsAllegory C d) {X Y : C} (f : X ⟶ Y) : d Y X (d X Y f) = f := hd.2.1 X Y f

lemma inv_comp (hd : IsAllegory C d) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    d X Z (f ≫ g) = d Y Z g ≫ d X Y f := hd.2.2.2.1 X Y Z f g

lemma inv_mono (hd : IsAllegory C d) {X Y : C} {f g : X ⟶ Y} (h : f ≤ g) : d X Y f ≤ d X Y g :=
  hd.2.2.1 X Y h

lemma post_mono (hd : IsAllegory C d) {X Y Z : C} (g : Y ⟶ Z) {f f' : X ⟶ Y} (h : f ≤ f') :
    f ≫ g ≤ f' ≫ g := hd.2.2.2.2.2.1 X Y Z g h

lemma pre_mono (hd : IsAllegory C d) {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : g ≤ g') :
    f ≫ g ≤ f ≫ g' := hd.2.2.2.2.1 X Y Z f h

lemma inv_inf (hd : IsAllegory C d) {X Y : C} (f g : X ⟶ Y) :
    d X Y (f ⊓ g) = d X Y f ⊓ d X Y g := by
  apply le_antisymm
  · exact le_inf (inv_mono hd inf_le_left) (inv_mono hd inf_le_right)
  · have h : d Y X (d X Y f ⊓ d X Y g) ≤ f ⊓ g := by
      apply le_inf
      · simpa only [inv_inv hd] using
          (inv_mono hd (inf_le_left : d X Y f ⊓ d X Y g ≤ d X Y f))
      · simpa only [inv_inv hd] using
          (inv_mono hd (inf_le_right : d X Y f ⊓ d X Y g ≤ d X Y g))
    simpa only [inv_inv hd] using inv_mono hd h

lemma modular (hd : IsAllegory C d) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
    (f ≫ g) ⊓ h ≤ (f ⊓ (h ≫ d Y Z g)) ≫ g :=
  hd.2.2.2.2.2.2 X Y Z f g h

lemma modular_left (hd : IsAllegory C d) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
    (f ≫ g) ⊓ h ≤ f ≫ (g ⊓ (d X Y f ≫ h)) := by
  have hh := inv_mono hd (modular hd (d Y Z g) (d X Y f) (d X Z h))
  simpa only [inv_inf hd, inv_comp hd, inv_inv hd] using hh

lemma map_comp (hd : IsAllegory C d) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsMap d f) (hg : IsMap d g) : IsMap d (f ≫ g) := by
  constructor
  · calc
      𝟙 X ≤ f ≫ d X Y f := hf.1
      _ ≤ f ≫ (g ≫ d Y Z g) ≫ d X Y f := by
        simpa only [Category.id_comp] using pre_mono hd f (post_mono hd (d X Y f) hg.1)
      _ = (f ≫ g) ≫ d X Z (f ≫ g) := by simp only [inv_comp hd, Category.assoc]
  · calc
      d X Z (f ≫ g) ≫ (f ≫ g) = d Y Z g ≫ (d X Y f ≫ f) ≫ g := by
        simp only [inv_comp hd, Category.assoc]
      _ ≤ d Y Z g ≫ 𝟙 Y ≫ g := pre_mono hd _ (post_mono hd _ hf.2)
      _ ≤ 𝟙 Z := by simpa only [Category.id_comp] using hg.2

lemma edge_flip (hd : IsAllegory C d) {W X Y : C} {p : W ⟶ X} {q : W ⟶ Y} {r : X ⟶ Y}
    (h : Edge d p q r) : Edge d q p (d X Y r) := by
  unfold Edge at *
  simpa only [inv_comp hd, inv_inv hd] using inv_mono hd h

lemma edge_comp (hd : IsAllegory C d) {W X Y Z : C} {p : W ⟶ X} {q : W ⟶ Y} {s : W ⟶ Z}
    {r : X ⟶ Y} {t : Y ⟶ Z} (hq : IsMap d q) (h₁ : Edge d p q r)
    (h₂ : Edge d q s t) : Edge d p s (r ≫ t) := by
  unfold Edge at *
  calc
    d W X p ≫ s ≤ d W X p ≫ (q ≫ d W Y q) ≫ s := by
      simpa only [Category.id_comp] using pre_mono hd (d W X p) (post_mono hd s hq.1)
    _ = (d W X p ≫ q) ≫ (d W Y q ≫ s) := by simp only [Category.assoc]
    _ ≤ r ≫ t := (post_mono hd _ h₁).trans (pre_mono hd _ h₂)

lemma edge_restrict (hd : IsAllegory C d) {V W X Y : C} {k : V ⟶ W} (hk : IsMap d k)
    {p : W ⟶ X} {q : W ⟶ Y} {r : X ⟶ Y} (h : Edge d p q r) :
    Edge d (k ≫ p) (k ≫ q) r := by
  unfold Edge at *
  rw [inv_comp hd]
  calc
    (d W X p ≫ d V W k) ≫ (k ≫ q) = d W X p ≫ (d V W k ≫ k) ≫ q := by
      simp only [Category.assoc]
    _ ≤ d W X p ≫ 𝟙 W ≫ q := pre_mono hd _ (post_mono hd _ hk.2)
    _ ≤ r := by simpa only [Category.id_comp] using h

lemma edge_descend (hd : IsAllegory C d) {V W X Y : C} {k : V ⟶ W} (hk : d V W k ≫ k = 𝟙 W)
    {p : W ⟶ X} {q : W ⟶ Y} {r : X ⟶ Y} (h : Edge d (k ≫ p) (k ≫ q) r) :
    Edge d p q r := by
  unfold Edge at *
  rw [inv_comp hd, Category.assoc, ← Category.assoc (d V W k), hk, Category.id_comp] at h
  exact h

lemma edge_lift (hd : IsAllegory C d) (ht : IsTabular C d) {W X Y Z : C} {p : W ⟶ X} {q : W ⟶ Z}
    {r : X ⟶ Y} {s : Y ⟶ Z} (hp : IsMap d p) (hq : IsMap d q)
    (he : Edge d p q (r ≫ s)) :
    ∃ (V : C) (k : V ⟶ W) (m : V ⟶ Y),
      IsMap d k ∧ IsMap d m ∧ d V W k ≫ k = 𝟙 W ∧
        Edge d (k ≫ p) m r ∧ Edge d m (k ≫ q) s := by
  let L := p ≫ r
  let R := s ≫ d W Z q
  have hq' : q ≤ L ≫ s := by
    calc
      q = 𝟙 W ≫ q := (Category.id_comp _).symm
      _ ≤ (p ≫ d W X p) ≫ q := post_mono hd _ hp.1
      _ ≤ L ≫ s := by
        simpa only [L, Category.assoc] using pre_mono hd p he
  have hi : 𝟙 W ≤ L ≫ R := by
    exact hq.1.trans (by simpa only [R, Category.assoc] using post_mono hd (d W Z q) hq')
  let H := L ⊓ d Y W R
  have hi' : 𝟙 W ≤ H ≫ R := by
    exact (le_inf hi le_rfl).trans (by
      simpa only [H, Category.id_comp] using modular hd L R (𝟙 W))
  obtain ⟨V, k, m, kt, kf, mt, mf, hh, _⟩ := ht W Y H
  have hi'' : 𝟙 W ≤ d V W k ≫ (m ≫ R) := by
    simpa only [hh, Category.assoc] using hi'
  have hc : d V W k ≫ k = 𝟙 W := by
    apply le_antisymm kf
    apply (le_inf hi'' le_rfl).trans
    have := modular_left hd (d V W k) (m ≫ R) (𝟙 W)
    rw [inv_inv hd, Category.comp_id] at this
    exact this.trans (pre_mono hd _ inf_le_right)
  have hl : d V W k ≫ m ≤ p ≫ r := by
    rw [← hh]
    exact inf_le_left
  have hr : d V W k ≫ m ≤ q ≫ d Y Z s := by
    rw [← hh, ← inv_inv hd q, ← inv_comp hd]
    exact inf_le_right
  have aux {P Q : C} {f : W ⟶ P} {b : P ⟶ Q} {n : V ⟶ Q}
      (hf : IsMap d f) (hn : d V W k ≫ n ≤ f ≫ b) :
      Edge d (k ≫ f) n b := by
    unfold Edge
    rw [inv_comp hd, Category.assoc]
    calc
      d W P f ≫ (d V W k ≫ n) ≤ d W P f ≫ (f ≫ b) := pre_mono hd _ hn
      _ ≤ b := by
        simpa only [Category.assoc, Category.id_comp] using post_mono hd b hf.2
  refine ⟨V, k, m, ⟨kt, kf⟩, ⟨mt, mf⟩, hc, aux hp hl, ?_⟩
  simpa only [inv_inv hd] using edge_flip hd (aux hq hr)

lemma tabular_inequality (hd : IsAllegory C d) (ht : IsTabular C d) {X : C} (t u v w x y z : X ⟶ X) :
    t ⊓ ((u ⊓ (v ≫ w)) ≫ (x ⊓ (y ≫ z))) ≤
      v ≫ ((((d X X v ≫ t) ⊓ (w ≫ x)) ≫ d X X z) ⊓
        (w ≫ y) ⊓ (d X X v ≫ ((u ≫ y) ⊓ (t ≫ d X X z)))) ≫ z := by
  obtain ⟨W, p, q, pt, pf, qt, qf, he, _⟩ :=
    ht X X (t ⊓ ((u ⊓ (v ≫ w)) ≫ (x ⊓ (y ≫ z))))
  have hp : IsMap d p := ⟨pt, pf⟩
  have hq : IsMap d q := ⟨qt, qf⟩
  have ht' : Edge d p q t := by unfold Edge; rw [← he]; exact inf_le_left
  have h0 : Edge d p q ((u ⊓ (v ≫ w)) ≫ (x ⊓ (y ≫ z))) := by
    unfold Edge
    rw [← he]
    exact inf_le_right
  obtain ⟨V, k, m, hk, hm, ck, h1, h2⟩ := edge_lift hd ht hp hq h0
  have hp' := map_comp hd hk hp
  have hq' := map_comp hd hk hq
  obtain ⟨U, l, n, hl, hn, cl, hv, hw⟩ :=
    edge_lift hd ht hp' hm (h1.trans inf_le_right)
  have hm' := map_comp hd hl hm
  have hq'' := map_comp hd hl hq'
  have h2' := edge_restrict hd hl h2
  obtain ⟨S, j, o, hj, ho, cj, hy, hz⟩ :=
    edge_lift hd ht hm' hq'' (h2'.trans inf_le_right)
  have hA := map_comp hd hj (map_comp hd hl hp')
  have hB := map_comp hd hj hq''
  have hM := map_comp hd hj hm'
  have hN := map_comp hd hj hn
  have et := edge_restrict hd hj (edge_restrict hd hl (edge_restrict hd hk ht'))
  have eu := edge_restrict hd hj (edge_restrict hd hl (h1.trans inf_le_left : Edge d (k ≫ p) m u))
  have ex := edge_restrict hd hj (h2'.trans inf_le_left : Edge d (l ≫ m) (l ≫ k ≫ q) x)
  have ev := edge_restrict hd hj hv
  have ew := edge_restrict hd hj hw
  have ev' := edge_flip hd ev
  have ez' := edge_flip hd hz
  have i₁ := edge_comp hd hB
    (edge_inf (edge_comp hd hA ev' et) (edge_comp hd hM ew ex)) ez'
  have i₂ := edge_comp hd hM ew hy
  have i₃ := edge_comp hd hA ev'
    (edge_inf (edge_comp hd hM eu hy) (edge_comp hd hB et ez'))
  have final := edge_comp hd hN ev (edge_comp hd ho (edge_inf (edge_inf i₁ i₂) i₃) hz)
  rw [he]
  exact edge_descend hd ck (edge_descend hd cl (edge_descend hd cj final))

end Calculus

abbrev Atom := Fin 4

def reverseAtom (i : Atom) : Atom :=
  if i = 2 then 3 else if i = 3 then 2 else i

def products (i j : Atom) : Finset Atom :=
  match i.val, j.val with
  | 0, _ => {j}
  | _, 0 => {i}
  | 1, 1 => {0, 2, 3}
  | 1, 2 | 2, 1 => {1, 2}
  | 1, 3 | 3, 1 => {1, 3}
  | 2, 2 => {2}
  | 3, 3 => {3}
  | _, _ => Finset.univ

abbrev Rel := Finset Atom

def multiply (a b : Rel) : Rel :=
  a.biUnion fun i => b.biUnion fun j => products i j

def flip (a : Rel) : Rel :=
  a.image reverseAtom

lemma mem_multiply {a b : Rel} {k : Atom} :
    k ∈ multiply a b ↔ ∃ i ∈ a, ∃ j ∈ b, k ∈ products i j := by
  simp only [multiply, Finset.mem_biUnion]

lemma reverse_invol : ∀ i : Atom, reverseAtom (reverseAtom i) = i := by decide

lemma prod_reverse : ∀ i j k : Atom,
    reverseAtom k ∈ products i j ↔ k ∈ products (reverseAtom j) (reverseAtom i) := by
  decide

lemma prod_rotate : ∀ i j k : Atom, k ∈ products i j → i ∈ products k (reverseAtom j) := by
  decide

lemma prod_assoc : ∀ i j k l : Atom,
    (∃ t : Atom, t ∈ products i j ∧ l ∈ products t k) ↔
      (∃ t : Atom, t ∈ products j k ∧ l ∈ products i t) := by decide

lemma multiply_assoc (a b c : Rel) :
    multiply (multiply a b) c = multiply a (multiply b c) := by
  ext l
  simp only [mem_multiply]
  constructor
  · rintro ⟨t, ⟨i, hi, j, hj, ht⟩, k, hk, hl⟩
    obtain ⟨s, hs, hl'⟩ := (prod_assoc i j k l).mp ⟨t, ht, hl⟩
    exact ⟨i, hi, s, ⟨j, hj, k, hk, hs⟩, hl'⟩
  · rintro ⟨i, hi, t, ⟨j, hj, k, hk, ht⟩, hl⟩
    obtain ⟨s, hs, hl'⟩ := (prod_assoc i j k l).mpr ⟨t, ht, hl⟩
    exact ⟨s, ⟨i, hi, j, hj, hs⟩, k, hk, hl'⟩

lemma products_zero_left : ∀ j : Atom, products 0 j = {j} := by decide

lemma products_zero_right : ∀ i : Atom, products i 0 = {i} := by decide

lemma multiply_id_left (a : Rel) : multiply {0} a = a := by
  ext i
  simp only [mem_multiply, Finset.mem_singleton, exists_eq_left, products_zero_left]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · exact fun h => ⟨i, h, rfl⟩

lemma multiply_id_right (a : Rel) : multiply a {0} = a := by
  ext i
  simp only [mem_multiply, Finset.mem_singleton, exists_eq_left, products_zero_right]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · exact fun h => ⟨i, h, rfl⟩

lemma mem_flip {a : Rel} {i : Atom} : i ∈ flip a ↔ reverseAtom i ∈ a := by
  simp only [flip, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [reverse_invol] using hj
  · exact fun h => ⟨_, h, reverse_invol _⟩

lemma flip_multiply (a b : Rel) :
    flip (multiply a b) = multiply (flip b) (flip a) := by
  ext k
  simp only [mem_flip, mem_multiply, prod_reverse]
  constructor
  · rintro ⟨i, hi, j, hj, hk⟩
    exact ⟨reverseAtom j, by simpa only [reverse_invol], reverseAtom i,
      by simpa only [reverse_invol], hk⟩
  · rintro ⟨j, hj, i, hi, hk⟩
    exact ⟨reverseAtom i, hi, reverseAtom j, hj, by simpa only [reverse_invol]⟩

def Obj := ULift.{u} Unit

instance : Category.{u} Obj.{u} where
  Hom _ _ := ULift.{u} Rel
  id _ := ⟨{0}⟩
  comp f g := ⟨multiply f.down g.down⟩
  id_comp f := ULift.ext _ _ (multiply_id_left f.down)
  comp_id f := ULift.ext _ _ (multiply_id_right f.down)
  assoc f g h := ULift.ext _ _ (multiply_assoc f.down g.down h.down)

instance (X Y : Obj.{u}) : SemilatticeInf (X ⟶ Y) :=
  inferInstanceAs (SemilatticeInf (ULift.{u} Rel))

def conv (X Y : Obj.{u}) (f : X ⟶ Y) : Y ⟶ X :=
  ULift.up (flip f.down)

lemma source_allegory : IsAllegory Obj.{u} conv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    apply ULift.ext
    change flip {0} = {0}
    decide
  · intro X Y f
    apply ULift.ext
    change flip (flip f.down) = f.down
    ext i
    simp only [mem_flip, reverse_invol]
  · intro X Y f g h
    change flip f.down ⊆ flip g.down
    intro k hk
    exact mem_flip.mpr (h (mem_flip.mp hk))
  · intro X Y Z f g
    apply ULift.ext
    exact flip_multiply f.down g.down
  · intro X Y Z f g h hgh
    change multiply f.down g.down ⊆ multiply f.down h.down
    intro k hk
    obtain ⟨i, hi, j, hj, ht⟩ := mem_multiply.mp hk
    exact mem_multiply.mpr ⟨i, hi, j, hgh hj, ht⟩
  · intro X Y Z g f h hfh
    change multiply f.down g.down ⊆ multiply h.down g.down
    intro k hk
    obtain ⟨i, hi, j, hj, ht⟩ := mem_multiply.mp hk
    exact mem_multiply.mpr ⟨i, hfh hi, j, hj, ht⟩
  · intro X Y Z f g h
    change multiply f.down g.down ∩ h.down ⊆
      multiply (f.down ∩ multiply h.down (flip g.down)) g.down
    intro k hk
    obtain ⟨hkg, hkh⟩ := Finset.mem_inter.mp hk
    obtain ⟨i, hi, j, hj, ht⟩ := mem_multiply.mp hkg
    refine mem_multiply.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, ?_⟩, j, hj, ht⟩
    exact mem_multiply.mpr ⟨k, hkh, reverseAtom j,
      mem_flip.mpr (by simpa only [reverse_invol] using hj), prod_rotate i j k ht⟩

end MO146493

open MO146493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146493.main) := by
  intro H
  obtain ⟨B, catB, orderB, d, F, hB, hT, _, hFaith, hInf, hConv, _⟩ :=
    H Obj conv source_allegory
  letI := catB
  letI := orderB
  letI := hFaith
  let X : Obj := ⟨()⟩
  let a : X ⟶ X := ULift.up {1}
  let r : X ⟶ X := ULift.up {2}
  let s : X ⟶ X := ULift.up {3}
  have hi := tabular_inequality hB hT
    (F.map a) (F.map r) (F.map a) (F.map a) (F.map s) (F.map a) (F.map a)
  simp only [← hConv, ← F.map_comp, ← hInf] at hi
  have he := inf_eq_left.mpr hi
  rw [← hInf] at he
  have hh := inf_eq_left.mp (F.map_injective he)
  revert hh
  change ¬ ({1} ∩ multiply ({2} ∩ multiply {1} {1}) ({3} ∩ multiply {1} {1}) ⊆
    multiply {1} (multiply
      (multiply (multiply (flip {1}) {1} ∩ multiply {1} {3}) (flip {1}) ∩
        multiply {1} {1} ∩
        multiply (flip {1}) (multiply {2} {1} ∩ multiply {1} (flip {1}))) {1}))
  decide
