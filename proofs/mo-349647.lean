import OMAStatements.S_mo_349647
import Mathlib

open OMA.S_mo_349647 Finset
open scoped RealInnerProductSpace

namespace OMA_Helpers

variable {n k : ℕ} {P Q : Pattern n}

def edge (i j : Fin n) := (min i j, max i j)

lemma edge_eq (i j u v : Fin n) :
    edge i j = edge u v ↔ i = u ∧ j = v ∨ i = v ∧ j = u := by
  simp only [edge, Prod.mk.injEq, min_def, max_def]
  split_ifs <;> omega

noncomputable def vec (P : Pattern n) (i : Fin n) : E (Fin n × Fin n) :=
  ∑ j : Fin n, EuclideanSpace.single (edge i j) (if i ≤ j then 1 else sign (P i j))

lemma realize (hp : Valid P) : Gram (vec P) P 1 n := by
  intro i j
  simp only [vec, sum_inner, inner_sum, EuclideanSpace.inner_single_left,
    PiLp.single_apply, edge_eq, RCLike.conj_to_real]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have aux (u v : Fin n) : (v = u ∨ i = u ∧ v = i) ↔ v = u := by grind
    have sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
    simp +contextual [aux, mul_ite, sq]
  · rw [if_neg h]
    simp [h, ite_and, mul_ite, ite_mul]
    rw [hp.2 j i]
    split_ifs <;> first | omega | ring

abbrev Edges (n : ℕ) := ↥(powersetCard 2 (univ : Finset (Fin n)))

def pat (f : Edges n → Bool) : Pattern n := fun i j =>
  if h : i = j then false else f ⟨{i,j}, by simp [h]⟩

lemma valid_pat (f : Edges n → Bool) : Valid (pat f) := by
  refine ⟨by simp [pat], fun i j => ?_⟩
  by_cases h : i = j
  · rw [h]
  simp only [pat, dif_neg h, dif_neg (Ne.symm h)]
  congr 1
  exact Subtype.ext (pair_comm _ _)

lemma inj_pat : Function.Injective (pat (n := n)) := by
  intro f g h
  funext e
  obtain ⟨s, hs⟩ := e
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
  simpa [pat, hij] using congrFun (congrFun h i) j

lemma sizeS (n : ℕ) : Fintype.card (Signed n) = n.factorial * 2^n := by
  simp [Signed, Fintype.card_perm]

lemma lower (L : Finset (Pattern n))
    (h : ∀ P : Pattern n, Valid P →
        (∃ x : Fin n → E (Fin n × Fin n), Gram x P 1 n) →
        ∃ Q ∈ L, ∃ g : Signed n, Move P Q g) :
    2 ^ (n.choose 2) ≤ L.card * (n.factorial * 2^n) := by
  classical
  have aux (f : Edges n → Bool) : ∃ t : ↥L × Signed n, Move (pat f) t.1.val t.2 := by
    obtain ⟨q,hq,g,hg⟩ := h _ (valid_pat f) ⟨_, realize (valid_pat f)⟩
    exact ⟨(⟨q,hq⟩,g),hg⟩
  choose t ht using aux
  have inj : Function.Injective t := by
    intro f g he
    apply inj_pat
    funext i j
    have e := ht f i j
    rw [he, ht g i j] at e
    simpa using e.symm
  simpa [Edges, Fintype.card_fun, Fintype.card_perm] using Fintype.card_le_of_injective t inj

def comp (g f : Signed n) : Signed n :=
  (g.1.trans f.1, fun i => g.2 i ^^ f.2 (g.1 i))

lemma compose {g f : Signed n} (hg : Move P P g) (hf : Move P P f) :
    Move P P (comp g f) := by
  intro i j
  simp only [comp, Equiv.trans_apply]
  rw [hf, hg]
  simp [Bool.xor_left_comm]

lemma rev {g : Signed n} (hg : Move P P g) :
    Move P P (g.1.symm, fun i => g.2 (g.1.symm i)) := by
  intro i j
  have e := hg (g.1.symm i) (g.1.symm j)
  simp only [Equiv.apply_symm_apply] at e
  simp [e, Bool.xor_left_comm, Bool.xor_comm]

def TransitiveP (P : Pattern n) : Prop :=
  ∀ i j, ∃ g : Signed n, Move P P g ∧ g.1 i = j

lemma grow (z : Fin n) (ht : TransitiveP P) (s : Finset (Fin n)) :
    ∃ g : Signed n, Move P P g ∧
      s.card * (n - s.card) ≤ ((s ∪ s.image g.1).card - s.card) * n := by
  classical
  let A := univ.filter (Move P P)
  let F (i : Fin n) (g : Signed n) : ℕ := if g.1 i ∉ s then 1 else 0
  have same (i j : Fin n) : ∑ g ∈ A, F i g = ∑ g ∈ A, F j g := by
    obtain ⟨f,hf,ef⟩ := ht j i
    refine sum_bij (fun g _ => comp f g) ?_ ?_ ?_ ?_
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _, compose hf (mem_filter.mp hg).2⟩
    · intro g _ l _ e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      apply Prod.ext
      · apply Equiv.ext
        intro u
        simpa [comp] using DFunLike.congr_fun e1 (f.1.symm u)
      · funext u
        simpa [comp] using congrFun e2 (f.1.symm u)
    · intro g hg
      refine ⟨comp (f.1.symm, fun i => f.2 (f.1.symm i)) g,
        mem_filter.mpr ⟨mem_univ _, compose (rev hf) (mem_filter.mp hg).2⟩, ?_⟩
      ext u <;> simp [comp]
    · intro g _
      simp [F,comp,ef]
  have tot : n * ∑ g ∈ A, F z g = A.card * (n - s.card) := by
    have H (g : Signed n) : ∑ i, F i g = n - s.card := by
      unfold F
      rw [Equiv.sum_comp g.1 (fun i => if i ∉ s then (1 : ℕ) else 0)]
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [show univ.filter (fun a => a ∉ s) = sᶜ by ext; simp]
      rw [card_compl, Fintype.card_fin]
    have e : ∑ i, ∑ g ∈ A, F i g = A.card * (n - s.card) := by
      rw [sum_comm]
      simp [H]
    simpa [fun i => same i z] using e
  have ha : A.Nonempty := by
    obtain ⟨g,hg,_⟩ := ht z z
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  have avg : ∑ _g ∈ A, s.card * (n - s.card) ≤ ∑ g ∈ A, (∑ i ∈ s, F i g) * n := by
    rw [← sum_mul _ _ n, sum_comm (s := A)]
    simp only [fun i => same i z, sum_const, smul_eq_mul]
    exact le_of_eq (by rw [mul_assoc, mul_comm _ n, tot]; ring)
  obtain ⟨g,hg,h⟩ := exists_le_of_sum_le ha avg
  refine ⟨g, (mem_filter.mp hg).2, ?_⟩
  have eq : ∑ i ∈ s, F i g = (s ∪ s.image g.1).card - s.card := by
    rw [← card_sdiff_of_subset (subset_union_left : s ⊆ s ∪ s.image g.1)]
    unfold F
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [← card_image_of_injective _ g.1.injective]
    congr 1
    ext i
    simp [and_assoc]
    grind
  rwa [← eq]

def Good (P : Pattern n) (l : List (Signed n)) := ∀ g ∈ l, Move P P g

lemma step (z : Fin n) (ht : TransitiveP P) (l : List (Signed n)) (hl : Good P l) :
    ∃ m : List (Signed n), Good P m ∧ m.length = l.length + 1 ∧
      (hit z l).card ≤ (hit z m).card ∧
      (2 * (hit z l).card ≤ n → 3 * (hit z l).card ≤ 2 * (hit z m).card) ∧
      (n ≤ 2 * (hit z l).card → 2 * (n - (hit z m).card) ≤ n - (hit z l).card) := by
  obtain ⟨g,hg,h⟩ := grow z ht (hit z l)
  refine ⟨g :: l, ?_, rfl, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hg
    exact hl f hf
  let s := hit z l
  let t := s ∪ s.image g.1
  have a : s.card ≤ t.card := card_le_card subset_union_left
  have b : t.card ≤ n := by simpa using card_le_univ t
  have p := z.isLt
  change s.card * (n - s.card) ≤ (t.card - s.card) * n at h
  refine ⟨a, ?_, ?_⟩
  · change 2 * s.card ≤ n → 3 * s.card ≤ 2 * t.card
    intro e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    nlinarith [Nat.sub_add_cancel a, Nat.sub_add_cancel (a.trans b)]
  · change n ≤ 2 * s.card → 2 * (n - t.card) ≤ n - s.card
    intro e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    nlinarith [Nat.sub_add_cancel a, Nat.sub_add_cancel (a.trans b), Nat.sub_add_cancel b]

lemma cover (z : Fin n) (ht : TransitiveP P) (hk : n ≤ 2^k) :
    ∃ l : List (Signed n), Good P l ∧ l.length = 3*k ∧ hit z l = univ := by
  have first (i : ℕ) : ∃ l : List (Signed n), Good P l ∧ l.length = 2*i ∧
      (2^i ≤ (hit z l).card ∨ n ≤ 2 * (hit z l).card) := by
    induction i with
    | zero => exact ⟨[], by simp [Good], rfl, Or.inl (by simp [hit])⟩
    | succ i ih =>
      obtain ⟨l,hl,e,h⟩ := ih
      obtain ⟨m,hm,f,a,b,_⟩ := step z ht l hl
      obtain ⟨r,hr,d,c,u,_⟩ := step z ht m hm
      refine ⟨r,hr,by omega,?_⟩
      rw [pow_succ]
      omega
  obtain ⟨l,hl,e,h⟩ := first k
  have second (i : ℕ) : ∃ m : List (Signed n), Good P m ∧ m.length = 2*k+i ∧
      n ≤ 2 * (hit z m).card ∧ 2^i * (n - (hit z m).card) < n := by
    induction i with
    | zero =>
      have := z.isLt
      exact ⟨l,hl,e,by omega,by rw [pow_zero, one_mul]; omega⟩
    | succ i ih =>
      obtain ⟨m,hm,f,a,b⟩ := ih
      obtain ⟨r,hr,d,c,_,u⟩ := step z ht m hm
      refine ⟨r,hr,by omega,by omega,?_⟩
      rw [pow_succ, mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (u a)) b
  obtain ⟨m,hm,f,_,b⟩ := second k
  refine ⟨m,hm,by omega,eq_univ_of_card _ ?_⟩
  have : n - (hit z m).card = 0 := by
    by_contra! h
    exact b.not_ge (hk.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have a := card_le_univ (hit z m)
  simp at a ⊢
  omega

lemma reachable (P : Pattern n) (z : Fin n) (l : List (Signed n)) (hl : Good P l)
    (i : Fin n) (hi : i ∈ hit z l) : ∃ g : Signed n, Move P P g ∧ g.1 z = i := by
  induction l generalizing i with
  | nil =>
    simp [hit] at hi
    exact ⟨(Equiv.refl _,fun _ => false), by simp [Move], hi.symm⟩
  | cons f l ih =>
    have h := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    rcases mem_union.mp hi with a | a
    · exact h i a
    obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨g,hg,rfl⟩ := h u hu
    exact ⟨_,compose hg (hl f (by simp)),rfl⟩

lemma correct (P : Pattern n) (z : Fin n) (l : List (Signed n)) (hl : Good P l)
    (i : Fin n) (hi : i ∈ hit z l) (j : Fin n) :
    decode z (P z) l i j = P i j := by
  induction l generalizing i j with
  | nil => simp [hit] at hi; simp [decode, hi]
  | cons f l ih =>
    have h := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    simp only [decode]
    split
    · exact h _ ‹_› _
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_union.mp hi).resolve_left ‹_›)
      rw [Equiv.symm_apply_apply, h u hu, ← hl f (by simp), Equiv.apply_symm_apply]

lemma listing (z : Fin n) (hp : Valid P) (hk : n ≤ 2^k) :
    P ∈ listed z k ↔ TransitiveP P := by
  classical
  unfold listed
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨e,_,a⟩ := (mem_filter.mp hc).2
    intro i j
    have H (u : Fin n) := reachable _ z _ a u (by rw [e]; simp)
    obtain ⟨f,hf,ef⟩ := H i
    obtain ⟨g,hg,eg⟩ := H j
    exact ⟨_, compose (rev hf) hg, by simp [comp, ← ef, eg]⟩
  · intro ht
    obtain ⟨l,hl,e,h⟩ := cover z ht hk
    have aux : ∃ f : Fin (3*k) → Signed n, List.ofFn f = l := by
      rw [← e]
      exact ⟨l.get,List.ofFn_get l⟩
    obtain ⟨f,hf⟩ := aux
    let c : Code n k := (P z,f)
    have E : output z c = P := by
      unfold output c
      simp only [hf]
      exact funext fun i => funext (correct P z l hl i (by rw [h]; simp))
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _, by
      unfold Accept
      rw [E, show List.ofFn c.2 = l from hf]
      exact ⟨h,hp,hl⟩⟩,E⟩

noncomputable def lc {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : Fin n → V) : (Fin n → ℝ) →ₗ[ℝ] V :=
  ∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (x i)

variable {ι : Type} [Fintype ι]

lemma lc_apply (x : Fin n → E ι) (c : Fin n → ℝ) : lc x c = ∑ i, c i • x i := by
  simp [lc, LinearMap.sum_apply]

lemma lc_single (x : Fin n → E ι) (i : Fin n) : lc x (Pi.single i 1) = x i := by
  rw [lc_apply]
  simp [Pi.single_apply]

lemma iso_of_inner (x y : Fin n → E ι)
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ e : E ι ≃ₗᵢ[ℝ] E ι, ∀ i, e (x i) = y i := by
  have hn (c : Fin n → ℝ) : ‖lc x c‖ = ‖lc y c‖ := by
    have h2 : ‖lc x c‖ ^ 2 = ‖lc y c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, lc_apply, lc_apply]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
    nlinarith [norm_nonneg (lc x c), norm_nonneg (lc y c)]
  have hker : LinearMap.ker (lc x) ≤ LinearMap.ker (lc y) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← hn, hc, norm_zero]
  let L0 : LinearMap.range (lc x) →ₗ[ℝ] E ι :=
    (LinearMap.ker (lc x)).liftQ (lc y) hker ∘ₗ (lc x).quotKerEquivRange.symm.toLinearMap
  have hL0 : ∀ c, L0 ⟨lc x c, LinearMap.mem_range_self _ c⟩ = lc y c := by
    intro c
    have : (lc x).quotKerEquivRange.symm ⟨lc x c, LinearMap.mem_range_self _ c⟩
        = (LinearMap.ker (lc x)).mkQ c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [L0, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  let L : LinearMap.range (lc x) →ₗᵢ[ℝ] E ι :=
    { toLinearMap := L0
      norm_map' := by
        rintro ⟨w, c, rfl⟩
        rw [hL0, ← hn]
        rfl }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  rw [LinearIsometry.toLinearIsometryEquiv_apply]
  have hx : x i = ((⟨lc x (Pi.single i 1), LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (lc x)) : E ι) := by simp [lc_single]
  rw [hx, LinearIsometry.extend_apply]
  change L0 _ = _
  rw [hL0, lc_single]

lemma signs (a : ℝ) (ha : 0 < a) (p q u v : Bool) :
    q = (p ^^ u ^^ v) ↔ sign p * a = sign v * (sign u * (sign q * a)) := by
  cases p <;> cases q <;> cases u <;> cases v <;> norm_num [sign] <;> linarith

lemma geom {a b : ℝ} (ha : 0 < a) {x y : Fin n → E ι}
    (hp : Valid P) (hq : Valid Q) (hx : Gram x P a b) (hy : Gram y Q a b)
    (g : Signed n) : Move P Q g ↔ Congruent x y g := by
  let w := fun i => sign (g.2 i) • y (g.1 i)
  have e : Move P Q g ↔ ∀ i j, ⟪x i, x j⟫ = ⟪w i, w j⟫ := by
    unfold Move
    refine forall_congr' fun i => forall_congr' fun j => ?_
    simp only [w, real_inner_smul_left, real_inner_smul_right]
    rw [hx, hy]
    simp only [Equiv.apply_eq_iff_eq]
    by_cases h : i = j
    · subst j
      cases he : g.2 i <;> simp [hp.1, hq.1, sign]
    simp only [if_neg h]
    exact signs a ha _ _ _ _
  rw [e]
  refine ⟨iso_of_inner x w, ?_⟩
  rintro ⟨f,hf⟩ i j
  change ⟪x i, x j⟫ = ⟪sign (g.2 i) • y (g.1 i), sign (g.2 j) • y (g.1 j)⟫
  rw [← hf, ← hf, f.inner_map_map]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_349647.main := by
  classical
  intro n k _ hk z
  refine ⟨?_, ?_, lower⟩
  · unfold listed
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp [Code, Signed, Fintype.card_perm]
  intro ι _ a b ha _ x y P Q hp hq hx hy
  refine ⟨?_, geom ha hp hq hx hy⟩
  rw [listing z hp hk]
  unfold TransitiveP SymmetricLines
  simp_rw [geom ha hp hp hx hx, and_comm]
