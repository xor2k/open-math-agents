import OMAStatements.S_mo_269471
import Mathlib

/-!
Reed's tree construction over the Alexandroff duplicate of Cantor space.
See https://doi.org/10.4153/CJM-1974-142-3.
-/

namespace Reed269471

open Set TopologicalSpace OMA.S_mo_269471

private abbrev basedTopology {X : Type} (B : ℕ → X → Set X)
    (mono : ∀ {i j} (x : X), i ≤ j → B j x ⊆ B i x) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ n, B n x ⊆ U
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    rintro U V hU hV x ⟨hxU, hxV⟩
    obtain ⟨i, hi⟩ := hU x hxU
    obtain ⟨j, hj⟩ := hV x hxV
    exact ⟨max i j, subset_inter ((mono x (le_max_left _ _)).trans hi)
      ((mono x (le_max_right _ _)).trans hj)⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨n, hn⟩ := hS U hU x hxU
    exact ⟨n, hn.trans (subset_sUnion_of_mem hU)⟩

private abbrev Cantor := ℕ → Bool

private def cylinder (n : ℕ) (x : Cantor) : Set Cantor := {y | ∀ i < n, y i = x i}

private theorem cylinder_open (n : ℕ) (x : Cantor) : IsOpen (cylinder n x) := by
  convert isOpen_biInter_finset (s := Finset.range n)
    (f := fun i : ℕ => (fun y : Cantor => y i) ⁻¹' ({x i} : Set Bool))
    (fun i _ => (isOpen_discrete _).preimage (continuous_apply i)) using 1
  ext y
  simp [cylinder]

private structure Dup where
  label : Cantor
  upper : Bool

private def dBall (n : ℕ) (p : Dup) : Set Dup :=
  if p.upper then {p}
  else {q | q.label ∈ cylinder n p.label ∧ (q.label ≠ p.label ∨ q.upper = false)}

private theorem dBall_self (n : ℕ) (p : Dup) : p ∈ dBall n p := by
  cases p with
  | mk x b => cases b <;> simp [dBall, cylinder]

private theorem dBall_mono {i j : ℕ} (p : Dup) (h : i ≤ j) :
    dBall j p ⊆ dBall i p := by
  intro q hq
  unfold dBall at *
  split at hq <;> rename_i hp
  · simpa [hp] using hq
  · simp only [hp] at *
    exact ⟨fun k hk => hq.1 k (lt_of_lt_of_le hk h), hq.2⟩

private instance dupTopology : TopologicalSpace Dup := basedTopology dBall dBall_mono

private theorem dup_open_iff (S : Set Dup) : IsOpen S ↔ ∀ p ∈ S, ∃ n, dBall n p ⊆ S := Iff.rfl

private theorem dBall_open (n : ℕ) (p : Dup) : IsOpen (dBall n p) := by
  rw [dup_open_iff]
  intro q hq
  cases p with
  | mk x b =>
    cases b
    · cases q with
      | mk y c =>
        cases c
        · simp only [dBall, Bool.false_eq_true, if_false, mem_ofPred_eq, or_true, and_true] at hq
          by_cases h : y = x
          · subst y
            exact ⟨n, Subset.rfl⟩
          · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
              by_contra! h'; exact h (funext h')
            refine ⟨max n (i+1), ?_⟩
            intro z hz
            simp only [dBall, Bool.false_eq_true, if_false, mem_ofPred_eq] at hz ⊢
            refine ⟨fun k hk => (hz.1 k (lt_of_lt_of_le hk (le_max_left _ _))).trans (hq k hk), Or.inl ?_⟩
            intro he
            exact hi ((hz.1 i (by omega)).symm.trans (congrFun he i))
        · exact ⟨n, by simpa [dBall] using singleton_subset_iff.mpr hq⟩
    · have h : q = ⟨x, true⟩ := by simpa [dBall] using hq
      subst q
      exact ⟨n, Subset.rfl⟩

private theorem dBall_closed (n : ℕ) (p : Dup) : IsClosed (dBall n p) := by
  rw [← isOpen_compl_iff, dup_open_iff]
  intro q hq
  cases q with
  | mk y c =>
    cases c
    · cases p with
      | mk x b =>
        cases b
        · have h : y ∉ cylinder n x := by simpa [dBall] using hq
          refine ⟨n, ?_⟩
          intro z hz hz'
          simp only [dBall, Bool.false_eq_true, if_false, mem_ofPred_eq] at hz hz'
          exact h (fun i hi => (hz.1 i hi).symm.trans (hz'.1 i hi))
        · by_cases h : x = y
          · subst x
            refine ⟨0, ?_⟩
            intro z hz hz'
            have he : z = ⟨y, true⟩ := by simpa [dBall] using hz'
            subst z
            simp [dBall] at hz
          · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
              by_contra! h'; exact h (funext h')
            refine ⟨i+1, ?_⟩
            intro z hz hz'
            have he : z = ⟨x, true⟩ := by simpa [dBall] using hz'
            subst z
            exact hi (hz.1 i (Nat.lt_succ_self _))
    · exact ⟨0, by simpa [dBall] using singleton_subset_iff.mpr hq⟩

private theorem dBall_separate {p q : Dup} (h : q ≠ p) :
    ∃ n, q ∉ dBall n p := by
  cases p with
  | mk x b =>
    cases b
    · cases q with
      | mk y c =>
        by_cases he : y = x
        · subst y
          cases c
          · exact (h rfl).elim
          · exact ⟨0, by simp [dBall]⟩
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! h'; exact he (funext h')
          exact ⟨i+1, fun hz => hi (hz.1 i (Nat.lt_succ_self _))⟩
    · exact ⟨0, by simpa [dBall] using h⟩

private theorem dup_compact : IsCompact (univ : Set Dup) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U ho hcover
  have hex (p : Dup) : ∃ i, p ∈ U i := mem_iUnion.mp (hcover (mem_univ p))
  choose idx hidx using hex
  have hbase (x : Cantor) : ∃ n, dBall n ⟨x, false⟩ ⊆ U (idx ⟨x, false⟩) :=
    (dup_open_iff _).1 (ho _) _ (hidx _)
  choose level hlevel using hbase
  have hcy : (univ : Set Cantor) ⊆ ⋃ x, cylinder (level x) x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ (fun x => cylinder_open _ x) hcy
  refine ⟨F.image (fun x => idx ⟨x, false⟩) ∪ F.image (fun x => idx ⟨x, true⟩), ?_⟩
  rintro ⟨y,b⟩ _
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hF (mem_univ y))
  by_cases hb : y = x ∧ b = true
  · obtain ⟨rfl, rfl⟩ := hb
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx), hidx _⟩
  · refine mem_iUnion₂.mpr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx), hlevel x ?_⟩
    refine ⟨hy, ?_⟩
    cases b <;> simp_all


private structure Machine (K : Type) where
  stem : List ℕ
  value : K

section Machine

variable {K : Type}
variable (U : ℕ → K → Set K)

private def cone (n : ℕ) (p : Machine K) : Set (Machine K) :=
  {q | q = p ∨ ∃ (k : ℕ) (r : List ℕ), q.stem = p.stem ++ k :: r ∧
    (∀ a ∈ k :: r, n ≤ a) ∧ q.value ∈ U k p.value}

private theorem cone_self (n : ℕ) (p : Machine K) : p ∈ cone U n p := Or.inl rfl

private theorem cone_mono {i j : ℕ} (p : Machine K) (h : i ≤ j) :
    cone U j p ⊆ cone U i p := by
  rintro q (rfl | ⟨k,r,he,hr,hv⟩)
  · exact cone_self U i q
  · exact Or.inr ⟨k,r,he,fun a ha => h.trans (hr a ha),hv⟩

private abbrev machineTopology (U : ℕ → K → Set K) : TopologicalSpace (Machine K) :=
  basedTopology (cone U) (cone_mono U)

private theorem machine_open_iff (S : Set (Machine K)) :
    @IsOpen _ (machineTopology U) S ↔ ∀ p ∈ S, ∃ n, cone U n p ⊆ S := Iff.rfl

private theorem cone_prefix {n : ℕ} {p q : Machine K} (h : q ∈ cone U n p) :
    p.stem <+: q.stem := by
  rcases h with rfl | ⟨k,r,h,_,_⟩
  · exact List.prefix_rfl
  · exact ⟨k :: r,h.symm⟩

private theorem ext_ne {s : List ℕ} {k : ℕ} {r : List ℕ} :
    s ++ k :: r ≠ s := by
  intro h
  have hh := congrArg List.length h
  simp at hh

private theorem cone_extension {n k : ℕ} {r : List ℕ} {p q : Machine K}
    (h : q.stem = p.stem ++ k :: r) :
    q ∈ cone U n p ↔ (∀ a ∈ k :: r, n ≤ a) ∧ q.value ∈ U k p.value := by
  constructor
  · rintro (he | ⟨k',r',he,hr,hv⟩)
    · exact (ext_ne (h.symm.trans (congrArg Machine.stem he))).elim
    · have hcons : k' :: r' = k :: r := List.append_cancel_left (he.symm.trans h)
      obtain ⟨rfl,rfl⟩ := List.cons.inj hcons
      exact ⟨hr,hv⟩
  · exact fun ⟨ha,hv⟩ => Or.inr ⟨k,r,h,ha,hv⟩

private theorem cone_same_stem {n : ℕ} {p q : Machine K}
    (h : q.stem = p.stem) (hq : q ∈ cone U n p) : q = p := by
  rcases hq with he | ⟨k,r,he,_,_⟩
  · exact he
  · exact (ext_ne (he.symm.trans h)).elim

private theorem cone_projects
    (self : ∀ n x, x ∈ U n x)
    (mono : ∀ {i j} (x : K), i ≤ j → U j x ⊆ U i x)
    {n : ℕ} {p q : Machine K} (h : q ∈ cone U n p) : q.value ∈ U n p.value := by
  rcases h with he | ⟨k,r,_,hr,hv⟩
  · subst q
    exact self n p.value
  · exact mono p.value (hr k (by simp)) hv

private theorem cone_excludes_extension {n k : ℕ} {r : List ℕ} {p q : Machine K}
    (h : p.stem ++ k :: r <+: q.stem) (hk : k < n) : q ∉ cone U n p := by
  obtain ⟨t,ht⟩ := h
  have he : q.stem = p.stem ++ k :: (r ++ t) := by simpa [List.append_assoc] using ht.symm
  intro hq
  exact (not_le_of_gt hk) ((cone_extension U he).1 hq |>.1 k (by simp))

variable [TopologicalSpace K]

private theorem cone_open
  (self : ∀ n x, x ∈ U n x)
  (mono : ∀ {i j} (x : K), i ≤ j → U j x ⊆ U i x)
  (clopen : ∀ n x, IsClopen (U n x))
  (base : ∀ (S : Set K), IsOpen S → ∀ x ∈ S, ∃ n, U n x ⊆ S)
  (n : ℕ) (p : Machine K) :
    @IsOpen _ (machineTopology U) (cone U n p) := by
  rw [machine_open_iff]
  rintro q (rfl | ⟨k,r,he,hr,hv⟩)
  · exact ⟨n, Subset.rfl⟩
  · obtain ⟨l,hl⟩ := base _ (clopen k p.value).2 _ hv
    refine ⟨max l n, ?_⟩
    intro w hw
    have hwv := hl (mono q.value (le_max_left l n) (cone_projects U self mono hw))
    rcases hw with rfl | ⟨a,t,ha,ht,_⟩
    · exact (cone_extension U he).2 ⟨hr,hwv⟩
    · refine Or.inr ⟨k,r ++ a :: t,by simp [ha,he,List.append_assoc],?_,hwv⟩
      intro b hb
      rcases List.mem_append.mp (show b ∈ (k :: r) ++ a :: t from hb) with hb | hb
      · exact hr b hb
      · exact (le_max_right l n).trans (ht b hb)

private theorem cone_closed
  (self : ∀ n x, x ∈ U n x)
  (mono : ∀ {i j} (x : K), i ≤ j → U j x ⊆ U i x)
  (clopen : ∀ n x, IsClopen (U n x))
  (base : ∀ (S : Set K), IsOpen S → ∀ x ∈ S, ∃ n, U n x ⊆ S)
  (sep : ∀ {p q : K}, q ≠ p → ∃ n, q ∉ U n p)
  (n : ℕ) (p : Machine K) :
    @IsClosed _ (machineTopology U) (cone U n p) := by
  have h : @IsOpen _ (machineTopology U) (cone U n p)ᶜ := by
    rw [machine_open_iff]
    intro q hq
    by_cases hsame : q.stem = p.stem
    · have hval : q.value ≠ p.value := by
        intro hv
        apply hq
        exact Or.inl (by cases q; cases p; simp_all)
      obtain ⟨a,ha⟩ := sep hval
      obtain ⟨b,hb⟩ := base _ (clopen a p.value).1.isOpen_compl _ ha
      refine ⟨max a b, ?_⟩
      intro w hw hp
      have hwv := hb (mono q.value (le_max_right a b) (cone_projects U self mono hw))
      rcases hw with rfl | ⟨k,r,he,hr,_⟩
      · exact hq hp
      · rw [hsame] at he
        exact hwv (mono p.value ((le_max_left a b).trans (hr k (by simp)))
          ((cone_extension U he).1 hp).2)
    · by_cases hbelow : p.stem <+: q.stem
      · obtain ⟨u,hu⟩ := hbelow
        cases u with
        | nil => exact (hsame (by simpa using hu.symm)).elim
        | cons k r =>
          have he : q.stem = p.stem ++ k :: r := hu.symm
          by_cases hr : ∀ a ∈ k :: r, n ≤ a
          · have hv : q.value ∉ U k p.value :=
              fun hv => hq ((cone_extension U he).2 ⟨hr,hv⟩)
            obtain ⟨l,hl⟩ := base _ (clopen k p.value).1.isOpen_compl _ hv
            refine ⟨l, ?_⟩
            intro w hw hp
            obtain ⟨t,ht⟩ := cone_prefix U hw
            have he' : w.stem = p.stem ++ k :: (r ++ t) := by
              simpa [he,List.append_assoc] using ht.symm
            exact hl (cone_projects U self mono hw) ((cone_extension U he').1 hp).2
          · refine ⟨0, ?_⟩
            intro w hw hp
            obtain ⟨t,ht⟩ := cone_prefix U hw
            have he' : w.stem = p.stem ++ k :: (r ++ t) := by
              simpa [he,List.append_assoc] using ht.symm
            exact hr fun a ha =>
              ((cone_extension U he').1 hp).1 a (List.mem_append_left _ ha)
      · by_cases habove : q.stem <+: p.stem
        · obtain ⟨u,hu⟩ := habove
          cases u with
          | nil => exact (hsame (by simpa using hu)).elim
          | cons k r =>
            refine ⟨k+1, ?_⟩
            intro w hw hp
            have hh := cone_prefix U hp
            rw [← hu] at hh
            exact cone_excludes_extension U hh (Nat.lt_succ_self k) hw
        · refine ⟨0, ?_⟩
          intro w hw hp
          exact (List.prefix_or_prefix_of_prefix (cone_prefix U hp) (cone_prefix U hw)).elim
            hbelow habove
  exact @IsClosed.mk _ (machineTopology U) _ h

private theorem cone_separate {p q : Machine K} (h : q ≠ p) :
    ∃ n, q ∉ cone U n p := by
  by_cases hp : p.stem <+: q.stem
  · obtain ⟨r, hr⟩ := hp
    cases r with
    | nil =>
      exact ⟨0, fun he => h (cone_same_stem U (by simpa using hr.symm) he)⟩
    | cons k r =>
      exact ⟨k+1, cone_excludes_extension U ⟨[], by simpa using hr⟩ (Nat.lt_succ_self _)⟩
  · exact ⟨0, fun he => hp (cone_prefix U he)⟩

private theorem machine_tychonoff
  (self : ∀ n x, x ∈ U n x)
  (mono : ∀ {i j} (x : K), i ≤ j → U j x ⊆ U i x)
  (clopen : ∀ n x, IsClopen (U n x))
  (base : ∀ (S : Set K), IsOpen S → ∀ x ∈ S, ∃ n, U n x ⊆ S)
  (sep : ∀ {p q : K}, q ≠ p → ∃ n, q ∉ U n p) : @T35Space _ (machineTopology U) := by
  letI : TopologicalSpace (Machine K) := machineTopology U
  have : T1Space (Machine K) := by
    constructor
    intro p
    rw [← isOpen_compl_iff, machine_open_iff]
    intro q hq
    obtain ⟨n,hn⟩ := cone_separate U (p := q) (q := p)
      (by simpa [ne_comm] using hq)
    exact ⟨n, fun w hw he => hn (by simpa using (mem_singleton_iff.mp he) ▸ hw)⟩
  refine { toT0Space := inferInstance, toCompletelyRegularSpace := ?_ }
  apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
  refine isTopologicalBasis_of_isOpen_of_nhds (fun S hS => hS.2) ?_
  intro p S hp ho
  obtain ⟨n,hn⟩ := (machine_open_iff U S).1 ho p hp
  exact ⟨cone U n p, ⟨cone_closed U self mono clopen base sep n p,
      cone_open U self mono clopen base n p⟩, cone_self U n p, hn⟩

private theorem machine_development
  (self : ∀ n x, x ∈ U n x)
  (mono : ∀ {i j} (x : K), i ≤ j → U j x ⊆ U i x)
  (clopen : ∀ n x, IsClopen (U n x))
  (base : ∀ (S : Set K), IsOpen S → ∀ x ∈ S, ∃ n, U n x ⊆ S) : @HasDevelopment _ (machineTopology U) := by
  classical
  letI : TopologicalSpace (Machine K) := machineTopology U
  refine ⟨fun n => range (cone U n), ?_, ?_, ?_⟩
  · rintro n G ⟨p,rfl⟩
    exact cone_open U self mono clopen base n p
  · intro n
    apply eq_univ_of_forall
    intro p
    exact mem_sUnion.mpr ⟨_, mem_range_self p, cone_self U n p⟩
  · intro p S ho hp
    obtain ⟨n,hn⟩ := (machine_open_iff U S).1 ho p hp
    obtain ⟨l,hl⟩ : ∃ l, ∀ k ∈ p.stem, k < l := by
      induction p.stem with
      | nil => exact ⟨0, by simp⟩
      | cons a t ih =>
        obtain ⟨l,hl⟩ := ih
        refine ⟨max (a+1) l, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
        · exact (hl _ hk).trans_le (le_max_right _ _)
    refine ⟨max n l, ?_⟩
    rintro w ⟨G, ⟨⟨q,rfl⟩,hq⟩, hw⟩
    change p ∈ cone U (max n l) q at hq
    rcases hq with rfl | ⟨k,r,he,hr,_⟩
    · exact hn (cone_mono U _ (le_max_left _ _) hw)
    · have hk : k ∈ p.stem := by simp [he]
      exact ((not_le_of_gt (hl k hk)) ((le_max_right n l).trans (hr k (by simp)))).elim

private theorem machine_weak
  (self : ∀ n x, x ∈ U n x)
  (clopen : ∀ n x, IsClopen (U n x))
  (base : ∀ (S : Set K), IsOpen S → ∀ x ∈ S, ∃ n, U n x ⊆ S)
  (compact : IsCompact (univ : Set K)) :
    @WeaklyLindelof _ (machineTopology U) := by
  classical
  letI : TopologicalSpace (Machine K) := machineTopology U
  intro A ho ha
  have hp (p : Machine K) : ∃ V ∈ A, ∃ n, cone U n p ⊆ V := by
    have he : p ∈ ⋃₀ A := by rw [ha]; trivial
    obtain ⟨V,hV,hp⟩ := mem_sUnion.mp he
    exact ⟨V,hV,(machine_open_iff U V).1 (ho V hV) p hp⟩
  choose V hVA j hj using hp
  let C (s : List ℕ) (N : ℕ) (x : K) := U (max N (j ⟨s,x⟩)) x
  have hfinite (s : List ℕ) (N : ℕ) :
      ∃ F : Finset K, (univ : Set K) ⊆ ⋃ x ∈ F, C s N x := by
    refine compact.elim_finite_subcover (C s N) (fun x => (clopen _ _).2) ?_
    intro x _
    exact mem_iUnion.mpr ⟨x, self _ x⟩
  choose F hF using hfinite
  let W (s : List ℕ) (N : ℕ) : Set (Set (Machine K)) :=
    (fun x => V ⟨s,x⟩) '' (F s N : Set K)
  refine ⟨⋃ s, ⋃ N, W s N, ?_, ?_, ?_⟩
  · simp only [iUnion_subset_iff]
    rintro s N _ ⟨x,_,rfl⟩
    exact hVA _
  · exact countable_iUnion fun s => countable_iUnion fun N =>
      (F s N).finite_toSet.countable.image _
  · apply dense_iff_inter_open.mpr
    intro S hS hne
    obtain ⟨p,hpS⟩ := hne
    obtain ⟨n,hn⟩ := (machine_open_iff U S).1 hS p hpS
    let s := p.stem ++ [n]
    obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp (hF s n (mem_univ p.value))
    let k := max n (j ⟨s,x⟩)
    let w : Machine K := ⟨s ++ [k],p.value⟩
    have hwp : w ∈ cone U n p := by
      refine Or.inr ⟨n,[k],by simp [w,s,List.append_assoc],?_,self n p.value⟩
      intro a ha'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact le_rfl
      · exact le_max_left _ _
    have hwV : w ∈ V ⟨s,x⟩ :=
      hj _ (Or.inr ⟨k,[],rfl,by simpa [k] using le_max_right n (j ⟨s,x⟩),hpx⟩)
    exact ⟨w, hn hwp, mem_sUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨s,mem_iUnion.mpr ⟨n,x,hx,rfl⟩⟩,hwV⟩⟩

end Machine

private theorem cantor_uncountable : Uncountable Cantor := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨i,hi⟩ := hf (fun n => !(f n n))
  have he := congrFun hi i
  cases h : f i i <;> simp_all

private theorem machine_nonCCC : @Not (@CCC (Machine Dup) (machineTopology dBall)) := by
  letI : TopologicalSpace (Machine Dup) := machineTopology dBall
  intro hccc
  let A (x : Cantor) : Set (Machine Dup) := {w | w.value = ⟨x, true⟩}
  have hw (x : Cantor) : (⟨[], ⟨x, true⟩⟩ : Machine Dup) ∈ A x := rfl
  have hc : (range A).Countable := by
    apply hccc
    · rintro S ⟨x,rfl⟩
      refine ⟨(machine_open_iff dBall _).2 ?_, ⟨_, hw x⟩⟩
      intro p hp
      refine ⟨0, ?_⟩
      intro q hq
      have hv := cone_projects dBall dBall_self dBall_mono hq
      change p.value = ⟨x,true⟩ at hp
      simpa [A,hp,dBall] using hv
    · rintro S ⟨x,rfl⟩ T ⟨y,rfl⟩ hne
      refine disjoint_left.2 ?_
      intro w hx hy
      change w.value = ⟨x,true⟩ at hx
      change w.value = ⟨y,true⟩ at hy
      exact hne (congrArg A (congrArg Dup.label (hx.symm.trans hy)))
  have hinj : Function.Injective A := by
    intro x y he
    have hh : (⟨[], ⟨x, true⟩⟩ : Machine Dup) ∈ A y := he ▸ hw x
    exact congrArg Dup.label (show Dup.mk x true = Dup.mk y true from hh)
  have := cantor_uncountable
  exact not_countable_univ ((hc.preimage hinj).mono
    (show (univ : Set Cantor) ⊆ A ⁻¹' range A from fun x _ => mem_range_self x))

private theorem solve : type_of% @OMA.S_mo_269471.main := by
  refine ⟨Machine Dup, machineTopology dBall, ?_, ?_, ?_, machine_nonCCC⟩
  · exact machine_tychonoff dBall dBall_self dBall_mono
      (fun n p => ⟨dBall_closed n p,dBall_open n p⟩) (fun S => (dup_open_iff S).1)
      dBall_separate
  · exact machine_development dBall dBall_self dBall_mono
      (fun n p => ⟨dBall_closed n p,dBall_open n p⟩) (fun S => (dup_open_iff S).1)
  · exact machine_weak dBall dBall_self
      (fun n p => ⟨dBall_closed n p,dBall_open n p⟩) (fun S => (dup_open_iff S).1)
      dup_compact

end Reed269471

theorem OMA.solution : type_of% @OMA.S_mo_269471.main := Reed269471.solve
