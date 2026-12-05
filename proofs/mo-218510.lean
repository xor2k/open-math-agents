import OMAStatements.S_mo_218510
open OMA.S_mo_218510
open Set MeasureTheory

namespace Mo218510

abbrev C := ℕ → Fin 2
abbrev N := ℕ → ℕ

def supp (x : C) : Set ℕ := {i | x i = 1}

noncomputable def bits (A : Set ℕ) : C := by
  classical
  exact fun i => if i ∈ A then 1 else 0

@[simp] lemma supp_bits (A : Set ℕ) : supp (bits A) = A := by
  classical
  ext i
  simp [supp, bits]

@[simp] lemma bits_supp (x : C) : bits (supp x) = x := by
  classical
  funext i
  have h : x i = 0 ∨ x i = 1 := by omega
  rcases h with h | h <;> simp [bits, supp, h]

def fam (I : Order.Ideal (Set ℕ)) : Set C := {x | supp x ∈ I}

def tail (A : Set ℕ) (n : ℕ) := A ∩ Ici n

lemma continuous_bits_op (P : ℕ → Fin 2 → Fin 2 → Prop) :
    Continuous (fun x : C × C => bits {i | P i (x.1 i) (x.2 i)}) := by
  classical
  apply continuous_pi
  intro i
  let g : Fin 2 × Fin 2 → Fin 2 := fun q => if P i q.1 q.2 then 1 else 0
  have h₁ : Continuous (fun x : C × C => x.1 i) := (continuous_apply i).comp continuous_fst
  have h₂ : Continuous (fun x : C × C => x.2 i) := (continuous_apply i).comp continuous_snd
  exact (continuous_of_discreteTopology : Continuous g).comp (h₁.prodMk h₂)

lemma continuous_bits_one (P : ℕ → Fin 2 → Prop) :
    Continuous (fun x : C => bits {i | P i (x i)}) := by
  have h := continuous_bits_op (fun i a _ => P i a)
  exact h.comp (continuous_id.prodMk continuous_id)

lemma continuous_tail (n : ℕ) : Continuous (fun x : C => bits (tail (supp x) n)) :=
  continuous_bits_one (fun i a => a = 1 ∧ n ≤ i)

lemma continuous_union :
    Continuous (fun x : C × C => bits (supp x.1 ∪ supp x.2)) :=
  continuous_bits_op (fun _ a b => a = 1 ∨ b = 1)

lemma cyl_mem {α : Type*} (x y : ℕ → α) (n : ℕ) :
    y ∈ PiNat.cylinder x n ↔ ∀ i < n, y i = x i := by
  rw [PiNat.cylinder_eq_res]
  exact PiNat.res_eq_res

lemma open_prefix {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {U : Set (ℕ → α)} (ho : IsOpen U) {x} (hx : x ∈ U) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y,n,rfl⟩, hxy, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => α)).exists_subset_of_mem_open hx ho
  refine ⟨n, fun z hz => hsub ?_⟩
  exact (cyl_mem y z n).2 fun i hi => (cyl_mem x z n).1 hz i hi |>.trans
    ((cyl_mem y x n).1 hxy i hi)

lemma closed_fin_bound (F : Set ℕ) :
    IsClosed {x : C | F ⊆ supp x} := by
  have h : {x : C | F ⊆ supp x} = ⋂ i : F, {x : C | x i = 1} := by ext; simp [supp, Set.subset_def]
  rw [h]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val)

lemma finite_bound {A : Set ℕ} (h : A.Finite) : ∃ n, tail A n = ∅ := by
  obtain ⟨b,hb⟩ := h.bddAbove
  exact ⟨b+1, Set.eq_empty_iff_forall_notMem.2 fun i hi => by
    have := hb hi.1
    have : b+1 ≤ i := hi.2
    omega⟩

lemma tail_le {A : Set ℕ} {n m : ℕ} (h : n ≤ m) : tail A m ⊆ tail A n :=
  fun _ hi => ⟨hi.1, h.trans hi.2⟩

lemma mem_of_tail {I : Order.Ideal (Set ℕ)} (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    {A : Set ℕ} {n : ℕ} (h : tail A n ∈ I) : A ∈ I := by
  apply I.lower _ (I.sup_mem h (hf (Iio n) (finite_Iio n)))
  intro i hi
  by_cases hn : n ≤ i
  · exact Or.inl ⟨hi, hn⟩
  · exact Or.inr (by simpa using Nat.lt_of_not_ge hn)

def Small (I : Order.Ideal (Set ℕ)) (X : Set C) : Prop :=
  ∃ A ∈ I, ∃ d : ℕ → Set ℕ,
    (∀ n, (d n).Finite ∧ d n ⊆ tail A n) ∧
    ∀ x ∈ X, ∃ n, ∀ j ≥ n, ¬ d j ⊆ supp x

lemma small_mono {I} {X Y : Set C} (h : X ⊆ Y) (hs : Small I Y) : Small I X := by
  obtain ⟨A,hA,d,hd,hs⟩ := hs
  exact ⟨A,hA,d,hd,fun x hx => hs x (h hx)⟩

lemma small_union {I} (hp : ∀ A : ℕ → Set ℕ, (∀ n, A n ∈ I) →
    ∃ B ∈ I, ∀ n, (A n \ B).Finite) (X : ℕ → Set C)
    (h : ∀ n, Small I (X n)) : Small I (⋃ n, X n) := by
  classical
  choose A hA d hd hx using h
  obtain ⟨B,hB,hAB⟩ := hp A hA
  choose b hb using fun i => finite_bound (hAB i)
  let e (i j : ℕ) := d i (max (b i) j)
  have he (i j : ℕ) : e i j ⊆ tail B j := by
    intro k hk
    have h := (hd i (max (b i) j)).2 hk
    refine ⟨?_, show j ≤ k from (le_max_right _ _).trans h.2⟩
    by_contra hn
    have hh : k ∈ tail (A i \ B) (b i) :=
      ⟨⟨h.1,hn⟩, show b i ≤ k from (le_max_left _ _).trans h.2⟩
    rw [hb i] at hh
    exact hh
  refine ⟨B,hB,fun j => ⋃ i : Fin (j+1), e i j, ?_, ?_⟩
  · intro j
    exact ⟨finite_iUnion fun i => (hd i (max (b i) j)).1,
      iUnion_subset fun i => he i j⟩
  · intro x hmem
    obtain ⟨i,hi⟩ := mem_iUnion.1 hmem
    obtain ⟨n,hn⟩ := hx i x hi
    refine ⟨max i n, fun j hj hs => hn (max (b i) j) ?_ ?_⟩
    · exact ((le_max_right i n).trans hj).trans (le_max_right _ _)
    · exact (subset_iUnion (fun k : Fin (j+1) => e k j)
        ⟨i, Nat.lt_succ_of_le ((le_max_left i n).trans hj)⟩).trans hs

lemma not_small_fam (I : Order.Ideal (Set ℕ)) : ¬ Small I (fam I) := by
  rintro ⟨A,hA,d,hd,h⟩
  have hm : bits A ∈ fam I := by simpa [fam] using hA
  obtain ⟨n,hn⟩ := h _ hm
  exact hn n le_rfl (by rw [supp_bits]; intro i hi; exact ((hd n).2 hi).1)

def Hered (K : Set C) : Prop := ∀ ⦃x y : C⦄, x ∈ K → supp y ⊆ supp x → y ∈ K

def Large (I : Order.Ideal (Set ℕ)) (K : Set C) : Prop :=
  ∀ A ∈ I, ∃ n, bits (tail A n) ∈ K

lemma large_of_not_small {I} {K : Set C} (hc : IsClosed K) (hh : Hered K)
    (hs : ¬ Small I K) : Large I K := by
  classical
  intro A hA
  by_contra! h
  have ex (n : ℕ) : ∃ d : Set ℕ, d.Finite ∧ d ⊆ tail A n ∧
      ∀ x ∈ K, ¬ d ⊆ supp x := by
    obtain ⟨m,hm⟩ := open_prefix hc.isOpen_compl (h n)
    let d := tail A n ∩ Iio m
    refine ⟨d,(finite_Iio m).subset inter_subset_right,inter_subset_left,?_⟩
    intro x hx hsub
    have hbits : bits d ∈ K := hh hx (by rwa [supp_bits])
    have he : bits d ∈ PiNat.cylinder (bits (tail A n)) m := by
      apply (cyl_mem _ _ _).2
      intro i hi
      simp [bits,d,hi]
    exact hm he hbits
  choose d hd hs' hx using ex
  exact hs ⟨A,hA,d,fun n => ⟨hd n,hs' n⟩,fun x hx' => ⟨0,fun j _ => hx j x hx'⟩⟩

lemma hered_closure {K : Set C} (h : Hered K) : Hered (closure K) := by
  intro x y hx hy
  let g (z : C) := bits (supp z ∩ supp y)
  have hg : Continuous g := continuous_bits_one (fun i a => a = 1 ∧ i ∈ supp y)
  have hmap : MapsTo g K K := fun z hz => h hz (by simp [g, inter_subset_left])
  have he : g x = y := by simpa [g, inter_eq_right.mpr hy]
  exact he ▸ hmap.closure hg hx

end Mo218510

namespace Mo218510

def pcyl (s : List ℕ) : Set N := {x | PiNat.res x s.length = s}

lemma pcyl_eq (x : N) (n : ℕ) : pcyl (PiNat.res x n) = PiNat.cylinder x n := by
  simp [pcyl, PiNat.cylinder_eq_res]

lemma pcyl_open (s : List ℕ) : IsOpen (pcyl s) := by
  by_cases h : (pcyl s).Nonempty
  · obtain ⟨x,hx⟩ := h
    change PiNat.res x s.length = s at hx
    rw [← hx, pcyl_eq]
    exact PiNat.isOpen_cylinder _ _ _
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isOpen_empty

def Hull (X : Set C) (n : ℕ) : Set C :=
  {y | ∃ x ∈ X, supp y ⊆ tail (supp x) n}

lemma hull_hered (X : Set C) (n : ℕ) : Hered (Hull X n) := by
  rintro x y ⟨z,hz,hxz⟩ hyx
  exact ⟨z,hz,hyx.trans hxz⟩

lemma hull_large {I} {X : Set C} (h : ¬ Small I X) (n : ℕ) :
    Large I (closure (Hull X n)) := by
  apply large_of_not_small isClosed_closure (hered_closure (hull_hered _ _))
  rintro ⟨A,hA,d,hd,hs⟩
  apply h
  refine ⟨A,hA,fun j => d (max n j), ?_, ?_⟩
  · intro j
    exact ⟨(hd _).1, (hd _).2.trans (tail_le (le_max_right _ _))⟩
  · intro x hx
    have hm : bits (tail (supp x) n) ∈ closure (Hull X n) :=
      subset_closure ⟨x,hx,by simp⟩
    obtain ⟨k,hk⟩ := hs _ hm
    refine ⟨k,fun j hj hsub => hk (max n j) (hj.trans (le_max_right _ _)) ?_⟩
    rw [supp_bits]
    intro i hi
    exact ⟨hsub hi, (le_max_left n j).trans ((hd _).2 hi).2⟩

lemma large_inter {I} {K L : Set C} (hk : Large I K) (hl : Large I L)
    (hK : Hered K) (hL : Hered L) : Large I (K ∩ L) := by
  intro A hA
  obtain ⟨n,hn⟩ := hk A hA
  obtain ⟨m,hm⟩ := hl A hA
  exact ⟨max n m, hK hn (by simpa using tail_le (A:=A) (le_max_left n m)),
    hL hm (by simpa using tail_le (A:=A) (le_max_right n m))⟩

lemma hull_add {X Y K : Set C} {n : ℕ} (hc : IsClosed K) (hh : Hered K)
    (h : ∀ x ∈ X, ∀ y ∈ Y, bits (tail (supp x ∪ supp y) n) ∈ K) :
    ∀ x ∈ closure (Hull X n), ∀ y ∈ closure (Hull Y n),
      bits (supp x ∪ supp y) ∈ K := by
  have h₀ : ∀ x ∈ Hull X n, ∀ y ∈ Hull Y n, bits (supp x ∪ supp y) ∈ K := by
    rintro x ⟨a,ha,hxa⟩ y ⟨b,hb,hyb⟩
    apply hh (h a ha b hb)
    simp only [supp_bits]
    rintro i (hi | hi)
    · exact ⟨Or.inl (hxa hi).1,(hxa hi).2⟩
    · exact ⟨Or.inr (hyb hi).1,(hyb hi).2⟩
  intro x hx y hy
  have hc' (z : C) : IsClosed {w : C | bits (supp z ∪ supp w) ∈ K} :=
    hc.preimage (continuous_union.comp (continuous_const.prodMk continuous_id))
  have hg (z : C) : IsClosed {w : C | bits (supp w ∪ supp z) ∈ K} :=
    hc.preimage (continuous_union.comp (continuous_id.prodMk continuous_const))
  apply closure_minimal _ (hg y) hx
  intro w hw
  exact closure_minimal (h₀ w hw) (hc' w) hy

lemma family {I} (hp : ∀ A : ℕ → Set ℕ, (∀ n, A n ∈ I) →
    ∃ B ∈ I, ∀ n, (A n \ B).Finite)
    {f : N → C} (hf : Continuous f) (hr : range f = fam I) :
    ∃ L : ℕ → Set C, (∀ n, IsClosed (L n) ∧ Hered (L n) ∧ Large I (L n)) ∧
      ∀ K : Set C, IsClosed K → Hered K → Large I K →
        ∃ n, ∀ x ∈ L n, ∀ y ∈ L n, bits (supp x ∪ supp y) ∈ K := by
  classical
  let P : Set N := (⋃ s : List ℕ, if Small I (f '' pcyl s) then pcyl s else ∅)ᶜ
  have hpcl : IsClosed P := isOpen_iUnion (fun s => by split_ifs; exacts [pcyl_open s, isOpen_empty]) |>.isClosed_compl
  obtain ⟨enum,henum⟩ := exists_surjective_nat (List ℕ)
  have hbad : Small I (f '' Pᶜ) := by
    apply small_mono (Y := ⋃ k, if Small I (f '' pcyl (enum k)) then f '' pcyl (enum k) else ∅)
    · rintro _ ⟨x,hx,rfl⟩
      simp only [P,compl_compl,mem_iUnion] at hx
      obtain ⟨s,hs⟩ := hx
      obtain ⟨j,rfl⟩ := henum s
      refine mem_iUnion.2 ⟨j,?_⟩
      split_ifs at hs ⊢ with h
      · exact mem_image_of_mem f hs
      · exact False.elim hs
    · apply small_union hp
      intro j
      split_ifs with h
      · exact h
      · exact ⟨∅, I.bot_mem, fun _ => ∅, fun _ => ⟨finite_empty, empty_subset _⟩,
          fun _ hx => False.elim hx⟩
  have hnP : P.Nonempty := by
    by_contra! h
    apply not_small_fam I
    rw [h, compl_empty, image_univ, hr] at hbad
    exact hbad
  have hgood (s : List ℕ) (h : (P ∩ pcyl s).Nonempty) :
      ¬ Small I (f '' (P ∩ pcyl s)) := by
    intro hs
    have hs' : Small I (f '' pcyl s) := by
      let X : ℕ → Set C := fun n => if n = 0 then f '' (P ∩ pcyl s) else f '' Pᶜ
      apply small_mono (Y := ⋃ n, X n) _ (small_union hp X (fun n => by
        by_cases hn : n = 0 <;> simp [X,hn,hs,hbad]))
      rintro _ ⟨x,hx,rfl⟩
      by_cases hxp : x ∈ P
      · exact mem_iUnion.2 ⟨0, by simpa [X] using mem_image_of_mem f (show x ∈ P ∩ pcyl s from ⟨hxp,hx⟩)⟩
      · exact mem_iUnion.2 ⟨1, by simpa [X] using mem_image_of_mem f (show x ∈ Pᶜ from hxp)⟩
    obtain ⟨x,hxp,hxs⟩ := h
    exact hxp (mem_iUnion.2 ⟨s, by simpa [hs'] using hxs⟩)
  let seed (s : List ℕ) (n : ℕ) : Set C :=
    if (P ∩ pcyl s).Nonempty then closure (Hull (f '' (P ∩ pcyl s)) n) else univ
  have hseed s n : IsClosed (seed s n) ∧ Hered (seed s n) ∧ Large I (seed s n) := by
    by_cases h : (P ∩ pcyl s).Nonempty
    · simpa [seed,h] using And.intro (isClosed_closure (s := Hull (f '' (P ∩ pcyl s)) n))
        (And.intro (hered_closure (hull_hered (f '' (P ∩ pcyl s)) n))
        (hull_large (hgood s h) n))
    · simp only [seed,h,if_false]
      exact ⟨isClosed_univ,fun {_ _} _ _ => mem_univ _, fun _ _ => ⟨0,mem_univ _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ × List ℕ × ℕ)
  refine ⟨fun i => seed (e i).1 (e i).2.2 ∩ seed (e i).2.1 (e i).2.2, ?_, ?_⟩
  · intro i
    obtain ⟨ha,hb,hc⟩ := hseed (e i).1 (e i).2.2
    obtain ⟨hd,hg,hh⟩ := hseed (e i).2.1 (e i).2.2
    exact ⟨ha.inter hd, fun {_ _} hx hxy => ⟨hb hx.1 hxy,hg hx.2 hxy⟩,large_inter hc hh hb hg⟩
  · intro K hc hh hl
    letI : Nonempty P := ⟨⟨hnP.choose, hnP.choose_spec⟩⟩
    letI : IsClosed P := hpcl
    let g (p : P × P) := bits (supp (f p.1) ∪ supp (f p.2))
    have hg : Continuous g := continuous_union.comp
      (((hf.comp continuous_subtype_val).comp continuous_fst).prodMk
       ((hf.comp continuous_subtype_val).comp continuous_snd))
    let Q (n : ℕ) := {p : P × P | bits (tail (supp (g p)) n) ∈ K}
    have hQ (n : ℕ) : IsClosed (Q n) := hc.preimage ((continuous_tail n).comp hg)
    have hcover : ⋃ n, Q n = univ := by
      apply eq_univ_of_forall
      intro p
      have hm (x : N) : supp (f x) ∈ I := by
        have hx : f x ∈ range f := mem_range_self x
        rw [hr] at hx
        exact hx
      obtain ⟨n,hn⟩ := hl _ (I.sup_mem (hm p.1) (hm p.2))
      exact mem_iUnion.2 ⟨n,by simpa [Q,g] using hn⟩
    obtain ⟨n,p,hp'⟩ := nonempty_interior_of_iUnion_of_closed hQ hcover
    obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩ := isOpen_prod_iff.1 isOpen_interior p.1 p.2 hp'
    obtain ⟨U',hU',rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨V',hV',rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨a,ha⟩ := open_prefix hU' hpU
    obtain ⟨b,hb⟩ := open_prefix hV' hpV
    let s := PiNat.res (p.1 : N) a
    let t := PiNat.res (p.2 : N) b
    have hs : (P ∩ pcyl s).Nonempty :=
      ⟨p.1, p.1.property, by rw [show pcyl s = _ from pcyl_eq _ _]; exact (cyl_mem _ _ _).2 (fun _ _ => rfl)⟩
    have ht : (P ∩ pcyl t).Nonempty :=
      ⟨p.2, p.2.property, by rw [show pcyl t = _ from pcyl_eq _ _]; exact (cyl_mem _ _ _).2 (fun _ _ => rfl)⟩
    obtain ⟨i,hi⟩ := he (s,t,n)
    refine ⟨i,?_⟩
    simp only [hi, seed,hs,ht,if_true]
    intro x hx y hy
    refine hull_add hc hh ?_ x hx.1 y hy.2
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have hmem := interior_subset (hUV (show ((⟨u,hu.1⟩ : P),(⟨v,hv.1⟩ : P)) ∈
        (Subtype.val ⁻¹' U') ×ˢ (Subtype.val ⁻¹' V') from
      ⟨ha (by simpa [s,pcyl_eq] using hu.2), hb (by simpa [t,pcyl_eq] using hv.2)⟩))
    simpa [Q,g] using hmem

end Mo218510

namespace Mo218510
open Topology

noncomputable def flip (D : Set ℕ) : C ≃ₜ C := by
  classical
  let g (x : C) := bits {i | x i = 1 ↔ i ∉ D}
  have hg : Continuous g := continuous_bits_one (fun i a => (a = 1 ↔ i ∉ D))
  have hi (x : C) : g (g x) = x := by
    have h : supp (g x) = {i | x i = 1 ↔ i ∉ D} := supp_bits _
    have h' : supp (g (g x)) = supp x := by
      rw [show supp (g (g x)) = _ from supp_bits _]
      ext i
      change ((i ∈ supp (g x) ↔ i ∉ D) ↔ x i = 1)
      rw [h]
      change (((x i = 1 ↔ i ∉ D) ↔ i ∉ D) ↔ x i = 1)
      tauto
    exact (bits_supp _).symm.trans ((congrArg bits h').trans (bits_supp _))
  exact ⟨⟨g,g,hi,hi⟩,hg,hg⟩

lemma mem_flip (D : Set ℕ) (x : C) (i : ℕ) :
    i ∈ supp (flip D x) ↔ (i ∈ supp x ↔ i ∉ D) := by
  change i ∈ supp (bits _) ↔ _
  rw [supp_bits]
  rfl

lemma flip_twice (D : Set ℕ) (x : C) : flip D (flip D x) = x :=
  (flip D).left_inv x

lemma flip_agree {D : Set ℕ} {x y : C} {i : ℕ}
    (h : i ∈ D ↔ x i ≠ y i) : flip D x i = y i := by
  have he := mem_flip D x i
  change (flip D x i = 1 ↔ (x i = 1 ↔ i ∉ D)) at he
  have ha : x i = 0 ∨ x i = 1 := by omega
  have hb : y i = 0 ∨ y i = 1 := by omega
  have hc : flip D x i = 0 ∨ flip D x i = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> simp_all

lemma flip_mem_ideal {I : Order.Ideal (Set ℕ)} {A D : Set ℕ}
    (hD : D ∈ I) (hA : A ∈ I) {x : C} (hx : supp x ⊆ A) :
    supp (flip D x) ∈ I := by
  apply I.lower _ (I.sup_mem hA hD)
  intro i hi
  by_cases hd : i ∈ D
  · exact Or.inr hd
  · exact Or.inl (hx ((mem_flip D x i).1 hi |>.2 hd))

lemma restricted_meagre {I} (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (ha : AnalyticSet (fam I)) {Z : Set ℕ} (hZ : Z ∉ I) :
    IsMeagre {x : C | supp x ∩ Z ∈ I} := by
  classical
  letI m : MetricSpace C := PiNat.metricSpace
  letI : UniformSpace C := m.toUniformSpace
  letI : CompleteSpace C := PiNat.completeSpace
  letI : PolishSpace C := inferInstance
  let J : Set C := {x | supp x ∩ Z ∈ I}
  let T : Set C := flip univ ⁻¹' J
  have hj : AnalyticSet J := by
    have hc : Continuous (fun x : C => bits (supp x ∩ Z)) :=
      continuous_bits_one (fun i a => a = 1 ∧ i ∈ Z)
    have he : J = (fun x : C => bits (supp x ∩ Z)) ⁻¹' fam I := by
      ext x
      simp [J,fam]
    rw [he]
    exact ha.preimage hc
  have hdis : Disjoint J T := by
    refine disjoint_left.2 fun x hx ht => hZ (I.lower ?_ (I.sup_mem hx ht))
    intro i hi
    by_cases hh : i ∈ supp x
    · exact Or.inl ⟨hh,hi⟩
    · exact Or.inr ⟨(mem_flip univ x i).2 (by simp [hh]), hi⟩
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  obtain ⟨S,hJS,hST,hS⟩ := hj.measurablySeparable (hj.preimage (flip univ).continuous) hdis
  obtain ⟨U,hU,he⟩ := hS.baireMeasurableSet.residualEq_isOpen
  have hdiff : IsMeagre {x : C | ¬ (x ∈ S ↔ x ∈ U)} := by
    have hmem : {x : C | (x ∈ S ↔ x ∈ U)} ∈ residual C :=
      Filter.mem_of_superset he (fun x hx => Iff.of_eq hx)
    change {x : C | ¬ (x ∈ S ↔ x ∈ U)}ᶜ ∈ residual C
    simpa only [compl_setOf, not_not] using hmem
  by_cases hn : U.Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨n,hn⟩ := open_prefix hU hu
    have ht : IsMeagre T := by
      have hcover : IsMeagre (⋃ D : Finset ℕ, flip (↑D) ⁻¹' {x : C | ¬ (x ∈ S ↔ x ∈ U)}) :=
        isMeagre_iUnion fun (D : Finset ℕ) => hdiff.preimage_of_isOpenMap (flip (↑D)).continuous (flip (↑D)).isOpenMap
      refine hcover.mono ?_
      intro x hx
      let D := (Finset.range n).filter (fun i => x i ≠ u i)
      have hu' : flip (↑D) x ∈ U := hn ((cyl_mem _ _ _).2 fun i hi =>
        flip_agree (by simp [D,hi]))
      have hx' : flip (↑D) x ∈ T := by
        change supp (flip univ (flip (↑D) x)) ∩ Z ∈ I
        apply I.lower _ (I.sup_mem hx (hf (↑D) D.finite_toSet))
        intro i hi
        by_cases hd : i ∈ (↑D : Set ℕ)
        · exact Or.inr hd
        · exact Or.inl ⟨(mem_flip univ x i).2 (by
            have hh := (mem_flip univ (flip (↑D) x) i).1 hi.1
            simp only [mem_univ, not_true_eq_false, iff_false] at hh ⊢
            simpa [mem_flip,hd] using hh),hi.2⟩
      refine mem_iUnion.2 ⟨D,?_⟩
      change ¬ (flip (↑D) x ∈ S ↔ flip (↑D) x ∈ U)
      intro hh
      exact (disjoint_left.1 hST) hx' (hh.2 hu')
    have hpre := ht.preimage_of_isOpenMap (flip univ).continuous (flip univ).isOpenMap
    simpa [T,preimage_preimage,Function.comp_def,flip_twice] using hpre
  · apply hdiff.mono
    intro x hx hh
    exact hn ⟨x,hh.1 (hJS hx)⟩

lemma common_block {U : Set C} (ho : IsOpen U) (hd : Dense U) (n : ℕ) :
    ∃ m > n, ∃ x : C, ∀ y : C, (∀ i ∈ Ico n m, y i = x i) → y ∈ U := by
  classical
  let Ds := (Finset.range n).powerset
  let W := ⋂ D : Ds, flip (↑D.val) ⁻¹' U
  have hoW : IsOpen W := isOpen_iInter_of_finite fun D => ho.preimage (flip (↑D.val)).continuous
  have hdW : Dense W := by
    apply dense_iInter_of_isOpen
    · exact fun D => ho.preimage (flip (↑D.val)).continuous
    · intro D
      apply dense_iff_inter_open.2
      intro V hV hne
      obtain ⟨z,hz,hz'⟩ := hd.exists_mem_open ((flip (↑D.val)).isOpenMap _ hV) (hne.image _)
      obtain ⟨w,hw,rfl⟩ := hz'
      exact ⟨w,hw,hz⟩
  obtain ⟨x, hx, _⟩ := hdW.exists_mem_open isOpen_univ (Set.univ_nonempty : (univ : Set C).Nonempty)
  obtain ⟨m,hm⟩ := open_prefix hoW hx
  refine ⟨max m (n+1),by omega,x,fun y hy => ?_⟩
  let D := (Finset.range n).filter fun i => y i ≠ x i
  have hD : D ∈ Ds := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have he : flip (↑D) y ∈ PiNat.cylinder x m := by
    apply (cyl_mem _ _ _).2
    intro i hi
    apply flip_agree
    by_cases hn : i < n
    · simp [D,hn]
    · have hyy := hy i ⟨by omega,by omega⟩
      simp [D,hn,hyy]
  have hw := mem_iInter.1 (hm he) (⟨D,hD⟩ : Ds)
  simpa [flip_twice] using hw

lemma blocks_of_meagre {J : Set C} (hj : IsMeagre J) (hh : Hered J) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ x ∈ J, ∃ n, ∀ j ≥ n, ¬ Ico (a j) (a (j+1)) ⊆ supp x := by
  classical
  obtain ⟨F,hF,hFc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hj
  let G := insert (∅ : Set C) F
  have hGc : G.Countable := hFc.insert _
  haveI : Countable G := hGc.to_subtype
  have hGn : G.Nonempty := ⟨∅,mem_insert _ _⟩
  obtain ⟨g,hg⟩ := Set.Countable.exists_surjective hGn hGc
  let U (n : ℕ) : Set C := ⋂ i : Fin (n+1), (closure ((g i).val))ᶜ
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl
  have hd (n : ℕ) : Dense (U n) := by
    apply dense_iInter_of_isOpen
    · exact fun _ => isClosed_closure.isOpen_compl
    · intro i
      have hh := (g i).property
      rcases mem_insert_iff.1 hh with h | h
      · simp [h]
      · exact dense_iff_closure_eq.2 (by rw [closure_compl, show interior (closure ((g i).val)) = ∅ from hF _ h, compl_empty])
  choose m hm z hz using fun j n => common_block (ho j) (hd j) n
  let a : ℕ → ℕ := Nat.rec 0 (fun j n => m j n)
  have ha : ∀ j, a j < a (j+1) := fun j => hm j (a j)
  have ham := strictMono_nat_of_lt_succ ha
  refine ⟨a,ham,fun x hx => ?_⟩
  by_contra! h
  let y := bits {i | i ∈ supp x ∧ ∃ j, Ico (a j) (a (j+1)) ⊆ supp x ∧
      i ∈ Ico (a j) (a (j+1)) ∧ z j (a j) i = 1}
  have hys : supp y ⊆ supp x := by rw [show y = _ from rfl, supp_bits]; exact fun _ h => h.1
  obtain ⟨F₀,hF₀,hy⟩ := mem_sUnion.1 (hsub (hh hx hys))
  obtain ⟨k,hk⟩ := hg ⟨F₀,mem_insert_of_mem _ hF₀⟩
  obtain ⟨j,hkj,hj⟩ := h k
  have hyU : y ∈ U j := by
    apply hz j (a j) y
    intro i hi
    have hz' : y i = 1 ↔ z j (a j) i = 1 := by
      change i ∈ supp y ↔ _
      rw [show y = _ from rfl, supp_bits]
      refine ⟨?_,fun h => ⟨hj hi,j,hj,hi,h⟩⟩
      rintro ⟨_,l,_,hl,hz₀⟩
      have he : j = l := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (not_le_of_gt hi.2) ((ham.monotone (Nat.succ_le_of_lt hlt)).trans hl.1)
        · exact (not_le_of_gt hl.2) ((ham.monotone (Nat.succ_le_of_lt hlt)).trans hi.1)
      simpa [← he] using hz₀
    have h₁ : y i = 0 ∨ y i = 1 := by omega
    have h₂ : z j (a j) i = 0 ∨ z j (a j) i = 1 := by omega
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp_all
  have hh' := mem_iInter.1 hyU (⟨k,Nat.lt_succ_of_le hkj⟩ : Fin (j+1))
  have hval : (g k).val = F₀ := congrArg Subtype.val hk
  exact hh' (hval ▸ subset_closure hy)

lemma large_separator {I} (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (ha : AnalyticSet (fam I)) {Z : Set ℕ} (hZ : Z ∉ I) :
    ∃ K : Set C, IsClosed K ∧ Hered K ∧ Large I K ∧
      ∀ n, bits (tail Z n) ∉ K := by
  classical
  obtain ⟨a,hm,ha'⟩ := blocks_of_meagre (restricted_meagre hf ha hZ)
    (show Hered {x : C | supp x ∩ Z ∈ I} from
      fun {_ _} hx hy => I.lower (inter_subset_inter_left _ hy) hx)
  have hj₀ : bits Zᶜ ∈ {x : C | supp x ∩ Z ∈ I} := by
    change supp (bits Zᶜ) ∩ Z ∈ I
    simpa using I.bot_mem
  obtain ⟨n₀,hn₀⟩ := ha' _ hj₀
  let d (j : ℕ) := Ico (a (j+n₀)) (a (j+n₀+1)) ∩ Z
  let K := ⋂ j, {x : C | ¬ d j ⊆ supp x}
  have hc (j : ℕ) : IsClosed {x : C | ¬ d j ⊆ supp x} := by
    apply IsOpen.isClosed_compl
    have he : {x : C | d j ⊆ supp x} = ⋂ i : d j, {x : C | x i = 1} := by
      ext x
      simp [supp,Set.subset_def]
    change IsOpen {x : C | d j ⊆ supp x}
    rw [he]
    haveI : Finite (d j) := ((finite_Ico _ _).subset inter_subset_left).to_subtype
    apply isOpen_iInter_of_finite
    intro i
    have hc : Continuous (fun x : C => x i.val) := continuous_apply i.val
    exact (isOpen_discrete ({1} : Set (Fin 2))).preimage hc
  refine ⟨K,isClosed_iInter hc,?_,?_,?_⟩
  · intro x y hx hxy
    exact mem_iInter.2 fun j h => mem_iInter.1 hx j (h.trans hxy)
  · intro A hA
    have hj : bits (A ∪ Zᶜ) ∈ {x : C | supp x ∩ Z ∈ I} := by
      change supp (bits (A ∪ Zᶜ)) ∩ Z ∈ I
      rw [supp_bits]
      exact I.lower (by intro i hi; rcases hi.1 with h | h; exacts [h, False.elim (h hi.2)]) hA
    obtain ⟨n,hn⟩ := ha' _ hj
    have hne (j : ℕ) : (d j).Nonempty := by
      by_contra hh
      apply hn₀ (j+n₀) (by omega)
      rw [supp_bits]
      exact fun i hi hiz => hh ⟨i,hi,hiz⟩
    refine ⟨a (n+n₀),mem_iInter.2 fun j hsub => ?_⟩
    rw [supp_bits] at hsub
    by_cases hnj : n ≤ j
    · apply hn (j+n₀) (by omega)
      rw [supp_bits]
      intro i hi
      by_cases hz : i ∈ Z
      · exact Or.inl (hsub ⟨hi,hz⟩).1
      · exact Or.inr hz
    · obtain ⟨i,hi⟩ := hne j
      exact (not_le_of_gt hi.1.2) ((hm.monotone (by omega : j+n₀+1 ≤ n+n₀)).trans (hsub hi).2)
  · intro n hn
    have hs : n ≤ a (n+n₀) := (by omega : n ≤ n+n₀).trans (hm.id_le _)
    apply mem_iInter.1 hn n
    rw [supp_bits]
    intro i hi
    exact ⟨hi.2, hs.trans hi.1.1⟩

end Mo218510

namespace Mo218510

structure Scale (I : Order.Ideal (Set ℕ)) where
  K : ℕ → Set C
  closed : ∀ i, IsClosed (K i)
  hered : ∀ i, Hered (K i)
  large : ∀ i, Large I (K i)
  add : ∀ i, ∀ x ∈ K (i+1), ∀ y ∈ K (i+1), bits (supp x ∪ supp y) ∈ K i
  sep : ∀ Z : Set ℕ, Z ∉ I → ∃ i, ∀ n, bits (tail Z n) ∉ K i

lemma scale {I} (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hp : ∀ A : ℕ → Set ℕ, (∀ n, A n ∈ I) → ∃ B ∈ I, ∀ n, (A n \ B).Finite)
    {f : N → C} (hc : Continuous f) (hr : range f = fam I) : Nonempty (Scale I) := by
  classical
  have ha : AnalyticSet (fam I) :=
    analyticSet_iff_exists_polishSpace_range.2 ⟨N,_,inferInstance,f,hc,hr⟩
  obtain ⟨L,hL,hco⟩ := family hp hc hr
  have next (i j : ℕ) : ∃ k, ∀ x ∈ L k, ∀ y ∈ L k,
      bits (supp x ∪ supp y) ∈ L i ∩ L j :=
    hco _ ((hL i).1.inter (hL j).1)
      (fun {_ _} hx hy => ⟨(hL i).2.1 hx.1 hy,(hL j).2.1 hx.2 hy⟩)
      (large_inter (hL i).2.2 (hL j).2.2 (hL i).2.1 (hL j).2.1)
  choose e he using next
  let a : ℕ → ℕ := Nat.rec 0 (fun j i => e i j)
  refine ⟨⟨fun i => L (a i),fun i => (hL _).1,fun i => (hL _).2.1,
     fun i => (hL _).2.2, fun i x hx y hy => (he (a i) i x hx y hy).1, ?_⟩⟩
  intro Z hZ
  obtain ⟨K,hK,hh,hl,hsep⟩ := large_separator hf ha hZ
  obtain ⟨j,hj⟩ := hco K hK hh hl
  refine ⟨j+1,fun n hn => hsep n ?_⟩
  have hself (x : C) : bits (supp x ∪ supp x) = x := by simp
  have hmem : bits (tail Z n) ∈ L j := by
    simpa [hself] using (he (a j) j _ hn _ hn).2
  simpa [hself] using hj _ hmem _ hmem

lemma Scale.anti {I} (s : Scale I) : Antitone s.K := by
  apply antitone_nat_of_succ_le
  intro i x hx
  simpa using s.add i x hx x hx

lemma scale_mem {I} (s : Scale I) (x : C) :
    x ∈ fam I ↔ ∀ i, ∃ n, bits (tail (supp x) n) ∈ s.K i := by
  refine ⟨fun h i => s.large i _ h, fun h => ?_⟩
  by_contra hn
  obtain ⟨i,hi⟩ := s.sep (supp x) hn
  obtain ⟨n,hn⟩ := h i
  exact hi n hn

lemma pi_scale {I} (s : Scale I) : IsPi03 (fam I) := by
  let F (i : ℕ) := ⋃ n, (fun x : C => bits (tail (supp x) n)) ⁻¹' s.K i
  refine ⟨F,fun i => ?_,?_⟩
  · rw [compl_iUnion]
    exact IsGδ.iInter (fun n => ((s.closed i).preimage (continuous_tail n)).isOpen_compl.isGδ)
  · ext x
    simp [F,scale_mem s,mem_iUnion]

lemma positive_in_scale {I} (s : Scale I) (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (h : ¬ IsGδ (fam I)ᶜ) (i : ℕ) :
    ∃ Z : Set ℕ, Z ∉ I ∧ bits Z ∈ s.K i := by
  by_contra! h'
  apply h
  have he : fam I = ⋃ n, (fun x : C => bits (tail (supp x) n)) ⁻¹' s.K i := by
    ext x
    simp only [mem_iUnion,mem_preimage]
    exact ⟨fun hx => s.large i _ hx,fun ⟨n,hn⟩ => by
      exact mem_of_tail hf (by by_contra ht; exact h' _ ht hn)⟩
  rw [he,compl_iUnion]
  exact IsGδ.iInter (fun n => ((s.closed i).preimage (continuous_tail n)).isOpen_compl.isGδ)

lemma Scale.union_tail {I} (s : Scale I) (X : ℕ → Set ℕ) (hX : ∀ i, bits (X i) ∈ s.K i) (n : ℕ) :
    bits (⋃ i ≥ n+1, X i) ∈ s.K n := by
  classical
  have he (m : ℕ) : ∀ n, bits (⋃ i ∈ Ico (n+1) (n+m+1), X i) ∈ s.K n := by
    induction m with
    | zero =>
      intro n
      apply s.hered n (s.anti (Nat.le_succ n) (hX (n+1)))
      simp
    | succ m ih =>
      intro n
      have hh : (⋃ i ∈ Ico (n+1) (n+(m+1)+1), X i) =
          X (n+1) ∪ ⋃ i ∈ Ico (n+2) ((n+1)+m+1), X i := by
        ext t
        simp only [mem_iUnion, mem_Ico, mem_union]
        constructor
        · rintro ⟨i,⟨hi,hi'⟩,ht⟩
          by_cases h : i = n+1
          · exact Or.inl (h ▸ ht)
          · exact Or.inr ⟨i,⟨by omega,by omega⟩,ht⟩
        · rintro (ht | ⟨i,⟨hi,hi'⟩,ht⟩)
          · exact ⟨n+1,⟨le_rfl,by omega⟩,ht⟩
          · exact ⟨i,⟨by omega,by omega⟩,ht⟩
      rw [hh]
      simpa only [supp_bits] using s.add n _ (hX (n+1)) _ (ih (n+1))
  by_contra hn
  obtain ⟨k,hk⟩ := open_prefix (s.closed n).isOpen_compl hn
  let Y : Set ℕ := ⋃ i ≥ n+1, X i
  have hfind (t : Fin k) : ∃ m, (t.val ∈ Y → ∃ i ∈ Ico (n+1) (n+m+1), t.val ∈ X i) := by
    by_cases ht : t.val ∈ Y
    · obtain ⟨i,hi,hti⟩ := by simpa [Y] using ht
      exact ⟨i+1,fun _ => ⟨i,⟨hi,by omega⟩,hti⟩⟩
    · exact ⟨0,fun h => False.elim (ht h)⟩
  choose m hm using hfind
  let M := Finset.univ.sup m
  have hmatch : bits (⋃ i ∈ Ico (n+1) (n+M+1), X i) ∈ PiNat.cylinder (bits Y) k := by
    apply (cyl_mem _ _ _).2
    intro t ht
    apply congrArg (fun p : Prop => if p then (1 : Fin 2) else 0)
    apply propext
    simp only [Y,mem_iUnion,mem_Ico]
    exact ⟨fun ⟨i,hi,hx⟩ => ⟨i,hi.1,hx⟩, fun h => by
      obtain ⟨i,hi,hx⟩ := hm ⟨t,ht⟩ (by simpa only [Y,mem_iUnion] using h)
      have hle : m ⟨t,ht⟩ ≤ M := Finset.le_sup (Finset.mem_univ _)
      exact ⟨i,⟨hi.1,by have := hi.2; omega⟩,hx⟩⟩
  exact hk hmatch (he M n)

end Mo218510

namespace Mo218510

noncomputable def counter (D : ℕ → Set N) (x : N) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, k = j ∨ (k < j ∧ (PiNat.cylinder x j ∩ D k).Nonempty) from ⟨j,Or.inl rfl⟩)

lemma counter_spec (D : ℕ → Set N) (x : N) (j : ℕ) :
    counter D x j = j ∨ (counter D x j < j ∧ (PiNat.cylinder x j ∩ D (counter D x j)).Nonempty) := by
  classical
  exact Nat.find_spec (show ∃ k, k = j ∨ (k < j ∧ (PiNat.cylinder x j ∩ D k).Nonempty) from ⟨j,Or.inl rfl⟩)

lemma counter_le (D : ℕ → Set N) (x : N) (j k : ℕ)
    (h : k = j ∨ (k < j ∧ (PiNat.cylinder x j ∩ D k).Nonempty)) :
    counter D x j ≤ k := by
  classical
  exact Nat.find_min' (show ∃ l, l = j ∨ (l < j ∧ (PiNat.cylinder x j ∩ D l).Nonempty) from ⟨j,Or.inl rfl⟩) h

lemma cylinder_anti {α : Type*} (x : ℕ → α) {j k : ℕ} (h : j ≤ k) :
    PiNat.cylinder x k ⊆ PiNat.cylinder x j :=
  fun y hy => (cyl_mem _ _ _).2 fun i hi => (cyl_mem _ _ _).1 hy i (hi.trans_le h)

lemma counter_mono (D : ℕ → Set N) (x : N) : Monotone (counter D x) := by
  apply monotone_nat_of_le_succ
  intro j
  by_contra! h
  have hh : counter D x j ≤ j := counter_le _ _ _ _ (Or.inl rfl)
  rcases counter_spec D x (j+1) with he | ⟨_,y,hy,hD⟩
  · omega
  · exact (not_le_of_gt h) (counter_le _ _ _ _ (Or.inr
      ⟨by omega, y, cylinder_anti x (Nat.le_succ j) hy,hD⟩))

lemma counter_eq (D : ℕ → Set N) {x y : N} {j : ℕ}
    (h : y ∈ PiNat.cylinder x j) : counter D y j = counter D x j := by
  have he : PiNat.cylinder y j = PiNat.cylinder x j := by
    rw [PiNat.cylinder_eq_res,PiNat.cylinder_eq_res]
    exact congrArg (fun r => {z : N | PiNat.res z j = r})
      (PiNat.res_eq_res.2 (cyl_mem _ _ _ |>.1 h))
  apply le_antisymm
  · apply counter_le
    rw [he]
    exact counter_spec _ _ _
  · apply counter_le
    rw [← he]
    exact counter_spec _ _ _

lemma counter_test {D : ℕ → Set N} (hc : ∀ i, IsClosed (D i)) (x : N) :
    x ∈ ⋃ i, D i ↔ ∃ n, ∀ j ≥ n, counter D x j = counter D x (j+1) := by
  classical
  constructor
  · rintro hx
    obtain ⟨k,hk⟩ := mem_iUnion.1 hx
    have hb (j : ℕ) : counter D x j ≤ k := by
      by_cases hj : j ≤ k
      · exact (counter_le _ _ _ _ (Or.inl rfl)).trans hj
      · exact counter_le _ _ _ _ (Or.inr ⟨by omega,x,(cyl_mem _ _ _).2 (fun _ _ => rfl),hk⟩)
    have hbound : ∃ k, ∀ j, counter D x j ≤ k := ⟨k,hb⟩
    have hatt : ∃ n, counter D x n = Nat.find hbound := by
      by_contra! h
      by_cases h0 : Nat.find hbound = 0
      · exact h 0 (Nat.eq_zero_of_le_zero (h0 ▸ Nat.find_spec hbound 0) |>.trans h0.symm)
      · have hb' : ∀ j, counter D x j ≤ Nat.find hbound - 1 := fun j => by
          have := Nat.find_spec hbound j
          have := h j
          omega
        exact (Nat.find_min hbound (by omega : Nat.find hbound - 1 < Nat.find hbound)) hb'
    obtain ⟨n,hn⟩ := hatt
    exact ⟨n, fun j hj => le_antisymm (counter_mono D x (Nat.le_succ j))
      ((Nat.find_spec hbound (j+1)).trans (hn ▸ counter_mono D x hj))⟩
  · rintro ⟨n,hn⟩
    let k := counter D x n
    have hs (j : ℕ) (hj : n ≤ j) : counter D x j = k := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [← hn j hj, ih]
    apply mem_iUnion.2
    refine ⟨k,?_⟩
    by_contra h
    obtain ⟨m,hm⟩ := open_prefix (hc k).isOpen_compl h
    let j := max m (max n (k+1))
    have hj : counter D x j = k := hs j (by dsimp [j]; omega)
    have hkj : k < j := by dsimp [j]; omega
    rcases counter_spec D x j with hh | ⟨_,y,hy,hy'⟩
    · omega
    · exact hm (cylinder_anti x (le_max_left _ _) hy) (hj ▸ hy')

lemma continuous_prefix (g : N → C)
    (h : ∀ x y i, y ∈ PiNat.cylinder x (i+1) → g y i = g x i) :
    Continuous g := by
  apply continuous_pi
  intro i
  apply continuous_def.2
  intro U _
  apply isOpen_iff_mem_nhds.2
  intro x hx
  refine Filter.mem_of_superset ((PiNat.isOpen_cylinder _ x (i+1)).mem_nhds
    ((cyl_mem x x (i+1)).2 fun _ _ => rfl)) ?_
  intro y hy
  change g y i ∈ U
  rw [h x y i hy]
  exact hx

lemma scale_reduce {I} (s : Scale I) (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (h : ¬ IsGδ (fam I)ᶜ) {A : Set N} (hA : IsPi03 A) :
    ∃ f : N → C, Continuous f ∧ f ⁻¹' fam I = A := by
  classical
  obtain ⟨F,hF,rfl⟩ := hA
  choose U hU hFU using fun i => isGδ_iff_eq_iInter_nat.1 (hF i)
  let D (i j : ℕ) := (U i j)ᶜ
  have hD (i j : ℕ) : IsClosed (D i j) := (hU i j).isClosed_compl
  have hFD (i : ℕ) : F i = ⋃ j, D i j := by
    rw [← compl_iInter, ← hFU i, compl_compl]
  choose Z hZ hZK using positive_in_scale s hf h
  choose r hr using fun i => s.sep (Z i) (hZ i)
  have ex (i j : ℕ) : ∃ d : Set ℕ, d.Finite ∧ d ⊆ tail (Z i) (Nat.pair i j) ∧ bits d ∉ s.K (r i) := by
    obtain ⟨m,hm⟩ := open_prefix (s.closed (r i)).isOpen_compl (hr i (Nat.pair i j))
    refine ⟨tail (Z i) (Nat.pair i j) ∩ Iio m,(finite_Iio m).subset inter_subset_right,
      inter_subset_left,hm ((cyl_mem _ _ _).2 ?_)⟩
    intro k hk
    simp [bits,hk]
  choose d hd hdZ hdK using ex
  let E (x : N) (i j : ℕ) := counter (D i) x j ≠ counter (D i) x (j+1)
  let W (x : N) : Set ℕ := ⋃ i, ⋃ j, if E x i j then d i j else ∅
  refine ⟨fun x => bits (W x), ?_, ?_⟩
  · apply continuous_prefix
    intro x y k hy
    apply congrArg (fun p : Prop => if p then (1 : Fin 2) else 0)
    apply propext
    have hm (w : N) : k ∈ W w ↔ ∃ i j, E w i j ∧ k ∈ d i j := by
      simp only [W,mem_iUnion]
      constructor
      · rintro ⟨i,j,h⟩
        split_ifs at h with he
        · exact ⟨i,j,he,h⟩
        · exact False.elim h
      · rintro ⟨i,j,he,h⟩
        exact ⟨i,j,by simpa [he] using h⟩
    rw [hm,hm]
    have he (i j : ℕ) (h : k ∈ d i j) : E y i j ↔ E x i j := by
      have hh : j ≤ k := (Nat.right_le_pair i j).trans ((hdZ i j h).2)
      simp [E,counter_eq (D i) (cylinder_anti x (by omega : j ≤ k+1) hy),
        counter_eq (D i) (cylinder_anti x (by omega : j+1 ≤ k+1) hy)]
    exact ⟨fun ⟨i,j,h,h'⟩ => ⟨i,j,(he i j h').1 h,h'⟩,
      fun ⟨i,j,h,h'⟩ => ⟨i,j,(he i j h').2 h,h'⟩⟩
  · ext x
    change bits (W x) ∈ fam I ↔ x ∈ ⋂ i, F i
    rw [scale_mem]
    simp only [supp_bits,mem_iInter,hFD,counter_test (hD _) x]
    constructor
    · intro hw i
      obtain ⟨n,hn⟩ := hw (r i)
      refine ⟨n,fun j hj => ?_⟩
      by_contra he
      apply hdK i j
      apply s.hered (r i) hn
      simp only [supp_bits]
      intro k hk
      refine ⟨mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,?_⟩⟩,?_⟩
      · simpa [E,he] using hk
      · exact show n ≤ k from hj.trans ((Nat.right_le_pair i j).trans (hdZ i j hk).2)
    · intro hx n
      let X (i : ℕ) : Set ℕ := ⋃ j, if E x i j then d i j else ∅
      have hX (i : ℕ) : X i ⊆ Z i := by
        intro k hk
        obtain ⟨j,hj⟩ := mem_iUnion.1 hk
        split_ifs at hj with h
        · exact (hdZ i j hj).1
        · exact False.elim hj
      have hfin (i : ℕ) : (X i).Finite := by
        obtain ⟨m,hm⟩ := hx i
        apply (finite_iUnion (fun j : Fin m => hd i j.val)).subset
        intro k hk
        obtain ⟨j,hj⟩ := mem_iUnion.1 hk
        split_ifs at hj with h
        · have hj' : j < m := by by_contra! hh; exact h (hm j hh)
          exact mem_iUnion.2 ⟨⟨j,hj'⟩,hj⟩
        · exact False.elim hj
      have hb : (⋃ i : Fin (n+1), X i.val).Finite := finite_iUnion fun i => hfin i.val
      obtain ⟨b,hb⟩ := finite_bound hb
      refine ⟨b,s.hered n (s.union_tail X (fun i => s.hered i (hZK i) (by simpa using hX i)) n) ?_⟩
      simp only [supp_bits]
      intro k hk
      obtain ⟨i,hi⟩ := mem_iUnion.1 hk.1
      by_cases hni : n+1 ≤ i
      · exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hni,hi⟩⟩
      · have hv : k ∈ tail (⋃ i : Fin (n+1), X i.val) b :=
          ⟨mem_iUnion.2 ⟨⟨i,by omega⟩,hi⟩,hk.2⟩
        rw [hb] at hv
        exact False.elim hv

def Claim (t : TopologicalSpace ℕ) (u : TopologicalSpace (Fin 2)) : Prop :=
  letI : TopologicalSpace ℕ := t
  letI : TopologicalSpace (Fin 2) := u
  ∃ I : Order.Ideal (Set ℕ),
      (Set.univ : Set ℕ) ∉ I ∧
        (∀ A : Set ℕ, A.Finite → A ∈ I) ∧
        (∀ A : ℕ → Set ℕ, (∀ n, A n ∈ I) →
          ∃ B : Set ℕ, B ∈ I ∧ ∀ n, (A n \ B).Finite) ∧
        (∃ f : N → C, Continuous f ∧ Set.range f = fam I) ∧
        ¬ IsGδ (fam I)ᶜ ∧
        ¬ (IsPi03 (fam I) ∧ ∀ A : Set N, IsPi03 A →
          ∃ f : N → C, Continuous f ∧ f ⁻¹' fam I = A)

lemma impossible : ¬ Claim inferInstance inferInstance := by
  rintro ⟨I,_,hf,hp,⟨f,hc,hr⟩,hn,hbad⟩
  obtain ⟨s⟩ := scale hf hp hc hr
  exact hbad ⟨pi_scale s, fun A hA => scale_reduce s hf hn hA⟩

end Mo218510

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218510.main) := by
  have hn : (inferInstance : TopologicalSpace ℕ) = ⊥ := DiscreteTopology.eq_bot
  have hc : (inferInstance : TopologicalSpace (Fin 2)) = ⊥ := DiscreteTopology.eq_bot
  change ¬ Mo218510.Claim ⊥ ⊥
  simpa only [hn,hc] using Mo218510.impossible
