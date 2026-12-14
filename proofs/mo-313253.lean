import OMAStatements.S_mo_313253
import Mathlib

open OMA.S_mo_313253 Set
namespace Aux313
open scoped unitInterval
noncomputable section

theorem cof {X : Type} [TopologicalSpace X] (d : X → ℝ) (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (A : Set X) (ha : ∀ x, x ∈ A ↔ d x = 0)
    (r : X × I → X) (hr : Continuous r)
    (h0 : ∀ x, r (x, 0) = x) (hf : ∀ x ∈ A, ∀ t, r (x,t) = x)
    (hb : ∀ x t, d x ≤ (t : I).val → r (x,t) ∈ A) :
    IsCofibration (Subtype.val : A → X) := by
  classical
  refine ⟨continuous_subtype_val, ?_⟩
  intro Y _ f H cf cH e
  let u (z : X × I) : I := ⟨max 0 (z.2.val - d z.1), le_max_left _ _,
    max_le zero_le_one (by linarith [hn z.1, z.2.property.2])⟩
  have cu : Continuous u := by unfold u; fun_prop
  let F (z : X × I) := if h : r z ∈ A then H (⟨r z,h⟩, u z) else f (r z)
  refine ⟨F, ?_, ?_, ?_⟩
  · let S : Set (X × I) := {z | r z ∈ A}
    let T : Set (X × I) := {z | z.2.val ≤ d z.1}
    have cs : IsClosed S := by
      simp only [S, ha]
      exact isClosed_eq (hd.comp hr) continuous_const
    have ct : IsClosed T := isClosed_le (by fun_prop) (hd.comp continuous_fst)
    have cov : S ∪ T = univ := eq_univ_of_forall fun z =>
      (le_total (d z.1) z.2.val).imp (hb z.1 z.2) id
    rw [← continuousOn_univ, ← cov]
    apply ContinuousOn.union_of_isClosed _ _ cs ct
    · rw [continuousOn_iff_continuous_domRestrict]
      let v : S → A := fun z => ⟨r z.val,z.property⟩
      have cv : Continuous v := (hr.comp continuous_subtype_val).subtype_mk _
      apply (cH.comp (cv.prodMk (cu.comp continuous_subtype_val))).congr
      intro z
      simp [F, v, show r z.val ∈ A from z.property]
    · apply (cf.comp hr).continuousOn.congr
      intro z hz
      have hu : u z = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr hz))
      simp only [F, hu, Function.comp_apply]
      split
      · exact e _
      · rfl
  · intro x
    have hu : u (x,0) = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr (hn x)))
    simp [F, h0, hu, e]
  · intro x t
    have hu : u (x.val,t) = t := by
      apply Subtype.ext
      change max 0 (t.val - d x.val) = t.val
      rw [(ha _).mp x.property, sub_zero, max_eq_right t.property.1]
    simp [F, hf _ x.property, hu, x.property]

def edge (x : I) := min x (σ x)

theorem edgeZero (x : I) : edge x = ⊥ ↔ x = 0 ∨ x = 1 := by
  simp [edge, show (⊥ : I) = 0 from rfl]

def shift (x : I) (s : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one ((x.val - s) / (1 - 2*s))

theorem shiftZero (x : I) : shift x 0 = x := by simp [shift]

theorem shiftEdge (x : I) (s : ℝ) (hs : s ≤ 1/3) (he : (edge x).val = s) :
    shift x s = 0 ∨ shift x s = 1 := by
  change min x.val (1-x.val) = s at he
  rcases min_choice x.val (1-x.val) with h|h
  · left
    rw [h] at he
    simp [shift, he]
  · right
    rw [h] at he
    have eq : (x.val - s) / (1 - 2*s) = 1 := by
      apply (div_eq_one_iff_eq (by linarith : 1 - 2*s ≠ 0)).2
      linarith
    simp [shift, eq]

theorem scale {X : Type} [TopologicalSpace X] (d : X → I) (hd : Continuous d)
    (A : Set X) (ha : ∀ x, x ∈ A ↔ d x = ⊥)
    (R : X → ℝ → X) (hR : ∀ (s : X × I → ℝ), Continuous s →
      (∀ z, s z ≤ 1/3) → Continuous (fun z => R z.1 (s z)))
    (h0 : ∀ x, R x 0 = x)
    (hb : ∀ x, (d x).val ≤ 1/3 → R x (d x).val ∈ A) :
    IsCofibration (Subtype.val : A → X) := by
  let s (z : X × I) := min (z.2.val / 3) (d z.1).val
  apply cof (fun x => 3 * (d x).val) (by fun_prop)
    (fun x => mul_nonneg (by norm_num) (d x).property.1) A
    (fun x => by
      rw [ha]
      rw [mul_eq_zero, or_iff_right (by norm_num : (3:ℝ) ≠ 0)]
      exact Subtype.ext_iff)
    (fun z => R z.1 (s z)) (hR s (by unfold s; fun_prop)
      fun z => le_trans (min_le_left _ _) (by linarith [z.2.property.2]))
  · intro x
    simp [s, min_eq_left (d x).property.1, h0]
  · intro x hx t
    have ht : 0 ≤ t.val / 3 := div_nonneg t.property.1 (by norm_num)
    simp [s, (ha x).mp hx, show (⊥ : I) = 0 from rfl, min_eq_right ht, h0]
  · intro x t h
    change R x (min (t.val / 3) (d x).val) ∈ A
    rw [min_eq_right (by linarith : (d x).val ≤ t.val / 3)]
    exact hb x (by linarith [t.property.2])

theorem cshift {Z : Type} [TopologicalSpace Z] {x : Z → I} {s : Z → ℝ}
    (cx : Continuous x) (cs : Continuous s) (hs : ∀ z, s z ≤ 1/3) :
    Continuous fun z => shift (x z) (s z) := by
  unfold shift
  have hn : ∀ z, 1 - 2*s z ≠ 0 := fun z => by linarith [hs z]
  fun_prop (disch := exact hn)

theorem cube (n : ℕ) :
    IsClosed (cubeBoundary n) ∧ IsCofibration (Subtype.val : cubeBoundary n → _) := by
  let d (x : Fin n → I) := Finset.univ.inf fun j => edge (x j)
  have cd : Continuous d := by
    apply Continuous.finset_inf_apply (f := fun j (x : Fin n → I) => edge (x j))
    intro j _
    unfold edge
    fun_prop
  have ha : ∀ x, x ∈ cubeBoundary n ↔ d x = ⊥ := by
    simp [cubeBoundary, d, Finset.inf_eq_bot_iff, edgeZero]
  constructor
  · have eq : cubeBoundary n = {x | d x = ⊥} := Set.ext ha
    rw [eq]
    exact isClosed_eq cd continuous_const
  apply scale d cd _ ha (fun x s j => shift (x j) s)
  · intro s cs hs
    exact continuous_pi fun j => cshift (by fun_prop) cs hs
  · intro x
    funext j
    exact shiftZero _
  · intro x h
    by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' hn (fun i => edge (x i))
      refine ⟨j, shiftEdge _ _ h ?_⟩
      simp [d, Finset.inf'_eq_inf] at hj ⊢
      rw [hj]
    · simp [d, Finset.not_nonempty_iff_eq_empty.mp hn, show (⊤ : I) = 1 from rfl] at h
      norm_num at h

variable {E B K : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
  [CompactSpace K] [T2Space K] {p : E → B}

theorem liftStart (hp : HasRLPCompactCofib p) : IsCompactHurewiczFibration p := by
  intro X _ _ _ f g cf cg e
  let A : Set (X × I) := {z | z.2 = 0}
  have : CompactSpace A := isCompact_iff_compactSpace.mp
    (isClosed_eq continuous_snd (continuous_const (y := (0 : I))) |>.isCompact)
  have hc : IsCofibration (Subtype.val : A → X × I) := by
    apply cof (X := X × I) (fun z => z.2.val) (by fun_prop) (fun z => z.2.property.1) A
      (fun z => Subtype.ext_iff)
      (fun z => (z.1.1, Set.projIcc 0 1 zero_le_one (z.1.2.val - z.2.val))) (by fun_prop)
    · intro x
      simp
    · intro x hx t
      change x.2 = 0 at hx
      exact Prod.ext rfl (by rw [hx]; apply Subtype.ext; simp [projIcc, t.property.1])
    · intro x t h
      apply Subtype.ext
      simp [projIcc, sub_nonpos.mpr h]
  obtain ⟨H,cH,a,b⟩ := hp A _ _ hc (fun z => f z.val.1) g (by fun_prop) cg (by
    rintro ⟨⟨x,t⟩,ht⟩
    change t = 0 at ht
    subst t
    exact e x)
  exact ⟨H,cH,fun x => a ⟨(x,0),rfl⟩,b⟩

theorem fiber (cp : Continuous p) (hp : HasRLPCompactCofib p) (f g : K → E)
    (cf : Continuous f) (cg : Continuous g) (e : ∀ k, p (f k) = p (g k)) :
    ∃ H : K × I → E, Continuous H ∧ (∀ k, H (k,0) = f k) ∧ (∀ k, H (k,1) = g k) ∧
      ∀ k t, p (H (k,t)) = p (f k) := by
  let A : Set (K × I) := {z | z.2 = 0 ∨ z.2 = 1}
  have cl : IsClosed A := (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)
  have : CompactSpace A := isCompact_iff_compactSpace.mp cl.isCompact
  have hc : IsCofibration (Subtype.val : A → K × I) := by
    apply scale (X := K × I) (fun z => edge z.2) (by unfold edge; fun_prop) A
      (fun z => (edgeZero z.2).symm) (fun x s => (x.1, shift x.2 s))
    · intro s cs hs
      exact (by fun_prop : Continuous fun z : (K × I) × I => z.1.1).prodMk
        (cshift (by fun_prop) cs hs)
    · simp [shiftZero]
    · exact fun x h => shiftEdge _ _ h rfl
  let F (z : A) := if z.val.2.val ≤ 1/2 then f z.val.1 else g z.val.1
  have cF : Continuous F := by
    apply continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
    intro z h
    rcases z.property with hz|hz <;> rw [hz] at h <;> norm_num at h
  obtain ⟨H,cH,a,b⟩ := hp A _ _ hc F (fun z => p (f z.1)) cF (by fun_prop) (by
    intro z
    unfold F
    split
    · rfl
    · exact (e _).symm)
  refine ⟨H,cH,fun k => ?_,fun k => ?_,fun k t => b (k,t)⟩
  · simpa [F] using a ⟨(k,0), Or.inl rfl⟩
  · have w := a ⟨(k,1), Or.inr rfl⟩
    norm_num [F] at w
    exact w

def P := ℝ
def o : P := (0 : ℝ)

instance : TopologicalSpace P where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t h k := by
    rcases h with rfl|h
    · left; simp
    rcases k with rfl|k
    · left; simp
    right
    rw [compl_inter]
    exact h.union k
  isOpen_sUnion S h := by
    rcases (⋃₀ S).eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact Or.inl e
    obtain ⟨s,hs,hx⟩ := hx
    exact Or.inr (((h s hs).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hx⟩)).mono
      (compl_subset_compl.mpr (subset_sUnion_of_mem hs)))

theorem closedP {s : Set P} (h : s.Countable) : IsClosed s :=
  ⟨Or.inr (by rw [compl_compl]; exact h)⟩

theorem finiteP {s : Set P} (h : IsCompact s) : s.Finite := by
  by_contra hn
  obtain ⟨t,ht,ct,it⟩ := Set.Infinite.exists_subset_countable_infinite hn
  apply it
  apply (h.of_isClosed_subset (closedP ct) ht).finite
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  intro a
  refine isOpen_induced_iff.mpr ⟨(t \ {a.val})ᶜ,
    (closedP (ct.mono sdiff_subset)).isOpen_compl, ?_⟩
  ext b
  simp [Subtype.ext_iff]

def extra : P × I → ℝ := (Prod.fst ⁻¹' ({o} : Set P)).indicator (fun z => z.2.val)

def D := P × I
def down : D → P × I := id
instance : TopologicalSpace D :=
  TopologicalSpace.induced down inferInstance ⊓ TopologicalSpace.induced (extra ∘ down) inferInstance

theorem criterion {X : Type} [TopologicalSpace X] (g : X → D) :
    Continuous g ↔ Continuous (down ∘ g) ∧ Continuous (extra ∘ down ∘ g) := by
  exact continuous_inf_rng.trans (continuous_induced_rng.and continuous_induced_rng)

theorem sep : Continuous down ∧ Function.Bijective down ∧ HasRLPCompactCofib down ∧
    ¬ IsHurewiczFibration down := by
  refine ⟨((criterion id).mp continuous_id).1, Function.bijective_id, ?_, ?_⟩
  · intro A X _ _ _ _ _ _ i _ f g _ cg e
    refine ⟨g, (criterion g).mpr ⟨cg, ?_⟩, fun a => (e a).symm, fun _ => rfl⟩
    let u : X → P := fun x => (g x).1
    have cu : Continuous u := cg.fst
    have fin := finiteP (isCompact_range cu)
    have cl : IsClopen (u ⁻¹' {o}) := by
      refine ⟨(closedP (countable_singleton o)).preimage cu, ?_⟩
      have eq : u ⁻¹' {o} = u ⁻¹' (range u \ {o})ᶜ := by
        ext x
        simp
      rw [eq]
      exact (closedP (fin.countable.mono sdiff_subset)).isOpen_compl.preimage cu
    exact cl.continuous_indicator (show Continuous (fun x => (g x).2.val) by fun_prop)
  · intro h
    have c0 : Continuous (fun x : P => (show D from (x,(0:I)))) := by
      apply (criterion _).mpr
      refine ⟨continuous_id.prodMk continuous_const, ?_⟩
      change Continuous (fun x : P => extra (x,0))
      simp [extra, Set.indicator, continuous_const]
    obtain ⟨g,cg,_,eg⟩ := h P _ id c0 continuous_id (fun _ => rfl)
    have ce := ((criterion g).mp cg).2
    rw [show down ∘ g = id from funext eg] at ce
    have co : IsOpen ({o} : Set P) := by
      have eq : ({o} : Set P) = (fun x : P => extra (x,1)) ⁻¹' Ioi 0 := by
        ext x
        by_cases hx : x = o <;> simp [extra, Set.indicator, hx]
      rw [eq]
      exact isOpen_Ioi.preimage (ce.comp (continuous_id.prodMk continuous_const))
    have hu : Uncountable P := inferInstanceAs (Uncountable ℝ)
    have hc : ({o} : Set P)ᶜ.Countable := co.resolve_left (singleton_ne_empty _)
    exact not_countable_univ (α := P)
      (by simpa only [compl_union_self] using hc.union (countable_singleton o))

theorem lifts (hp : HasRLPCompactCofib p) (g : K → B) (cg : Continuous g) :
    ∃ f : K → E, Continuous f ∧ ∀ k, p (f k) = g k := by
  have hc : IsCofibration (Empty.elim : Empty → K) := by
    refine ⟨continuous_of_discreteTopology, ?_⟩
    intro Y _ f H cf _ _
    exact ⟨f ∘ Prod.fst, cf.comp continuous_fst, fun _ => rfl, fun a => a.elim⟩
  obtain ⟨f,cf,_,e⟩ := hp Empty K _ hc Empty.elim g continuous_of_discreteTopology cg
    (fun a => a.elim)
  exact ⟨f,cf,e⟩

theorem onto (hp : HasRLPCompactCofib p) : Function.Surjective p := by
  intro b
  obtain ⟨f,_,e⟩ := lifts hp (fun _ : Unit => b) continuous_const
  exact ⟨f (),e ()⟩

theorem paths (R : Type) [TopologicalSpace R]
    (hp : HasRLPCompactCofib (fun _ : R => ())) : PathConnectedSpace R := by
  obtain ⟨r,_⟩ := onto hp ()
  refine ⟨⟨r⟩, ?_⟩
  intro x y
  obtain ⟨H,cH,a,b,_⟩ := fiber continuous_const hp (fun _ : Unit => x) (fun _ => y)
    continuous_const continuous_const (fun _ => rfl)
  exact ⟨⟨⟨fun t => H ((),t), by fun_prop⟩, a (), b ()⟩⟩

theorem noBool : ¬ HasRLPCompactCofib (fun _ : Bool => ()) := by
  intro h
  have := paths Bool h
  have hs := isPreconnected_univ (α := Bool)
  exact Bool.false_ne_true (hs.isDiscrete_iff_subsingleton.mp (by
    rw [isDiscrete_iff_discreteTopology]; infer_instance) (mem_univ _) (mem_univ _))

end
end Aux313
open Aux313

theorem OMA.solution : type_of% @OMA.S_mo_313253.main := by
  refine ⟨?_, fun _ h => liftStart h, fun _ h => onto h, ?_, ?_,
    ⟨D, P × unitInterval, inferInstance, inferInstance, down, sep⟩,
    paths, noBool, ?_, ?_, ?_⟩
  · intro E B _ _ p hp n
    have : CompactSpace (cubeBoundary n) :=
      isCompact_iff_compactSpace.mp (cube n).1.isCompact
    exact hp _ _ _ (cube n).2
  · intro E B K _ _ _ _ _ p f g cp hp
    exact fiber cp hp f g
  · intro E B _ _ _ _ p hp
    exact lifts hp id continuous_id
  · intro E F B _ _ _ p q cp hp hq A X _ _ _ _ _ _ i ci f g cf cg e
    obtain ⟨k,ck,a,b⟩ := hq A X i ci (p ∘ f) g (cp.comp cf) cg e
    obtain ⟨l,cl,c,d⟩ := hp A X i ci f k cf ck (fun z => (a z).symm)
    exact ⟨l,cl,c,fun x => (congrArg q (d x)).trans (b x)⟩
  · intro E B C _ _ _ p u cu hp A X _ _ _ _ _ _ i ci f g cf cg e
    obtain ⟨k,ck,a,b⟩ := hp A X i ci (fun z => (f z).val.2) (u ∘ g)
      (by fun_prop) (cu.comp cg) (fun z => (f z).property.symm.trans (congrArg u (e z)))
    exact ⟨fun x => ⟨(g x,k x),(b x).symm⟩, (cg.prodMk ck).subtype_mk _,
      fun z => Subtype.ext (Prod.ext (e z).symm (a z)), fun _ => rfl⟩
  · intro E B F C _ _ _ _ p q s r t v cs cr ct rs vt a b h A X _ _ _ _ _ _ i ci f g cf cg e
    obtain ⟨k,ck,c,d⟩ := h A X i ci (s ∘ f) (t ∘ g) (cs.comp cf) (ct.comp cg)
      (fun z => (a _).trans (congrArg t (e z)))
    exact ⟨r ∘ k, cr.comp ck, fun z => (congrArg r (c z)).trans (rs _),
      fun x => (b _).trans ((congrArg v (d x)).trans (vt _))⟩
