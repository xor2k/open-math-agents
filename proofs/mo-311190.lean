import OMAStatements.S_mo_311190

/-!
# Separation and reduction in the projective hierarchy, and models with a good wellordering

Source: https://mathoverflow.net/questions/311190
Credit: @Kay0k1
-/

namespace Mo311190

open OMA.S_mo_311190 Set TopologicalSpace

/-! ### Coding -/

def ev (w : N) : N := fun k => w (2 * k)
def od (w : N) : N := fun k => w (2 * k + 1)
def tl (w : N) : N := fun k => w (k + 1)

lemma ev_cont : Continuous ev := continuous_pi fun k => continuous_apply (2 * k)
lemma od_cont : Continuous od := continuous_pi fun k => continuous_apply (2 * k + 1)
lemma tl_cont : Continuous tl := continuous_pi fun k => continuous_apply (k + 1)
lemma row_cont (i : ℕ) : Continuous fun y : N => row y i :=
  continuous_pi fun k => continuous_apply (Nat.pair i k)

lemma pair_surj (a b : N) : ∃ w, ev w = a ∧ od w = b := by
  refine ⟨fun k => if k % 2 = 0 then a (k / 2) else b (k / 2), ?_, ?_⟩
  · funext k
    simp [ev]
  · funext k
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [od, h1, h2]

lemma cons_surj (i : ℕ) (a : N) : ∃ w : N, w 0 = i ∧ tl w = a :=
  ⟨fun k => Nat.casesOn k i a, rfl, rfl⟩

lemma row_surj (f : ℕ → N) : ∃ w, ∀ i, row w i = f i := by
  refine ⟨fun k => f (Nat.unpair k).1 (Nat.unpair k).2, fun i => ?_⟩
  funext k
  simp [row]

/-! ### Closure properties of the projective classes -/

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma preim (n : ℕ) : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {f : Y → X}, Continuous f → Sig n X A → Sig n Y (f ⁻¹' A) := by
  induction n with
  | zero =>
    rintro X Y _ _ A f hf ⟨B, hB, rfl⟩
    exact ⟨(fun p : Y × N => (f p.1, p.2)) ⁻¹' B,
      hB.preimage ((hf.comp continuous_fst).prodMk continuous_snd), rfl⟩
  | succ n ih =>
    rintro X Y _ _ A f hf ⟨B, hB, rfl⟩
    exact ⟨(fun p : Y × N => (f p.1, p.2)) ⁻¹' B,
      ih ((hf.comp continuous_fst).prodMk continuous_snd) hB, rfl⟩

lemma isClopen_eq {f g : X → ℕ} (hf : Continuous f) (hg : Continuous g) :
    IsClopen {x | f x = g x} :=
  (isClopen_discrete {p : ℕ × ℕ | p.1 = p.2}).preimage (hf.prodMk hg)

lemma clopen (n : ℕ) : ∀ {X : Type} [TopologicalSpace X] {A : Set X}, IsClopen A → Sig n X A := by
  induction n with
  | zero =>
    intro X _ A hA
    refine ⟨Prod.fst ⁻¹' A, hA.1.preimage continuous_fst, ?_⟩
    ext x
    exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ n ih =>
    intro X _ A hA
    refine ⟨Prod.fst ⁻¹' A, ih (hA.preimage continuous_fst).compl, ?_⟩
    ext x
    exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩

lemma countable_ops (n : ℕ) : ∀ {X : Type} [TopologicalSpace X] (A : ℕ → Set X),
    (∀ i, Sig n X (A i)) → Sig n X (⋃ i, A i) ∧ Sig n X (⋂ i, A i) := by
  have hU : ∀ {X : Type} (B : ℕ → Set (X × N)),
      (⋃ i, {x | ∃ y, (x, y) ∈ B i}) = {x | ∃ y : N, (x, y) ∈ {p : X × N | (p.1, tl p.2) ∈ B (p.2 0)}} := by
    intro X B
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨i, y, h⟩
      obtain ⟨w, h1, h2⟩ := cons_surj i y
      exact ⟨w, by rw [h1, h2]; exact h⟩
    · rintro ⟨y, h⟩
      exact ⟨_, _, h⟩
  have hI : ∀ {X : Type} (B : ℕ → Set (X × N)),
      (⋂ i, {x | ∃ y, (x, y) ∈ B i}) = {x | ∃ y : N, (x, y) ∈ {p : X × N | ∀ i, (p.1, row p.2 i) ∈ B i}} := by
    intro X B
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      choose f hf using h
      obtain ⟨w, hw⟩ := row_surj f
      exact ⟨w, fun i => by rw [hw]; exact hf i⟩
    · rintro ⟨y, h⟩ i
      exact ⟨_, h i⟩
  have c1 : ∀ {X : Type} [TopologicalSpace X], Continuous fun p : X × N => (p.1, tl p.2) :=
    continuous_fst.prodMk (tl_cont.comp continuous_snd)
  have c2 : ∀ {X : Type} [TopologicalSpace X] (i : ℕ),
      Continuous fun p : X × N => (p.1, row p.2 i) := fun i =>
    continuous_fst.prodMk ((row_cont i).comp continuous_snd)
  have c3 : ∀ {X : Type} [TopologicalSpace X] (i : ℕ), IsClopen {p : X × N | p.2 0 = i} := fun i =>
    isClopen_eq ((continuous_apply 0).comp continuous_snd) continuous_const
  have e1 : ∀ {X : Type} (B : ℕ → Set (X × N)), {p : X × N | (p.1, tl p.2) ∈ B (p.2 0)}ᶜ =
      ⋃ i, ({p : X × N | p.2 0 = i} ∩ (fun p : X × N => (p.1, tl p.2)) ⁻¹' (B i)ᶜ) := by
    intro X B
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, h1, h2⟩ => h1 ▸ h2⟩
  have e2 : ∀ {X : Type} (B : ℕ → Set (X × N)), {p : X × N | ∀ i, (p.1, row p.2 i) ∈ B i}ᶜ =
      ⋃ i, (fun p : X × N => (p.1, row p.2 i)) ⁻¹' (B i)ᶜ := by
    intro X B
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_preimage, not_forall]
  induction n with
  | zero =>
    intro X _ A hA
    choose B hB hAB using hA
    rw [show A = fun i => {x | ∃ y, (x, y) ∈ B i} from funext hAB]
    refine ⟨⟨_, ?_, hU B⟩, ⟨_, ?_, hI B⟩⟩
    · rw [← isOpen_compl_iff, e1]
      exact isOpen_iUnion fun i => (c3 i).2.inter ((hB i).isOpen_compl.preimage c1)
    · rw [← isOpen_compl_iff, e2]
      exact isOpen_iUnion fun i => (hB i).isOpen_compl.preimage (c2 i)
  | succ n ih =>
    intro X _ A hA
    choose B hB hAB using hA
    rw [show A = fun i => {x | ∃ y, (x, y) ∈ B i} from funext hAB]
    refine ⟨⟨_, ?_, hU B⟩, ⟨_, ?_, hI B⟩⟩
    · rw [e1]
      refine (ih _ fun i => ?_).1
      have h := (ih (fun j : ℕ => if j = 0 then {p : X × N | p.2 0 = i} else
        (fun p : X × N => (p.1, tl p.2)) ⁻¹' (B i)ᶜ) fun j => by
          split_ifs
          · exact clopen n (c3 i)
          · exact preim n c1 (hB i)).2
      convert h using 1
      ext p
      simp only [mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩ j
        split_ifs
        exacts [h1, h2]
      · intro h
        exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rw [e2]
      exact (ih _ fun i => preim n (c2 i) (hB i)).1

lemma inter {n : ℕ} {A B : Set X} (hA : Sig n X A) (hB : Sig n X B) : Sig n X (A ∩ B) := by
  have h := (countable_ops n (fun j : ℕ => if j = 0 then A else B) fun j => by
    split_ifs
    exacts [hA, hB]).2
  convert h using 1
  ext p
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩ j
    split_ifs
    exacts [h1, h2]
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩

lemma union {n : ℕ} {A B : Set X} (hA : Sig n X A) (hB : Sig n X B) : Sig n X (A ∪ B) := by
  have h := (countable_ops n (fun j : ℕ => if j = 0 then A else B) fun j => by
    split_ifs
    exacts [hA, hB]).1
  convert h using 1
  ext p
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · rintro ⟨j, h⟩
    split_ifs at h
    exacts [Or.inl h, Or.inr h]

lemma proj {n : ℕ} {A : Set (X × N)} (hA : Sig n (X × N) A) : Sig n X {x | ∃ y, (x, y) ∈ A} := by
  have hc : Continuous fun p : X × N => ((p.1, ev p.2), od p.2) :=
    (continuous_fst.prodMk (ev_cont.comp continuous_snd)).prodMk (od_cont.comp continuous_snd)
  have he : ∀ B : Set ((X × N) × N), {x : X | ∃ y, (x, y) ∈ {p : X × N | ∃ z, (p, z) ∈ B}} =
      {x | ∃ y, (x, y) ∈ (fun p : X × N => ((p.1, ev p.2), od p.2)) ⁻¹' B} := by
    intro B
    ext x
    constructor
    · rintro ⟨y, z, h⟩
      obtain ⟨w, rfl, rfl⟩ := pair_surj y z
      exact ⟨w, h⟩
    · rintro ⟨w, h⟩
      exact ⟨_, _, h⟩
  cases n with
  | zero =>
    obtain ⟨B, hB, rfl⟩ := hA
    exact ⟨_, hB.preimage hc, he B⟩
  | succ n =>
    obtain ⟨B, hB, rfl⟩ := hA
    exact ⟨_, preim n hc hB, he B⟩

lemma pi_succ {n : ℕ} {A : Set X} (hA : Sig n X Aᶜ) : Sig (n + 1) X A := by
  refine ⟨Prod.fst ⁻¹' A, preim n continuous_fst hA, ?_⟩
  ext x
  exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩

lemma closed0 {A : Set X} (hA : IsClosed A) : Sig 0 X A := by
  refine ⟨Prod.fst ⁻¹' A, hA.preimage continuous_fst, ?_⟩
  ext x
  exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩

lemma open0 [MetrizableSpace X] {A : Set X} (hA : IsOpen A) : Sig 0 X A := by
  let _ := metrizableSpaceMetric X
  obtain ⟨F, h1, -, h2, -⟩ := hA.exists_iUnion_isClosed
  rw [← h2]
  exact (countable_ops 0 F fun i => closed0 (h1 i)).1

lemma sig_succ (n : ℕ) : ∀ {X : Type} [TopologicalSpace X] [MetrizableSpace X] {A : Set X},
    Sig n X A → Sig (n + 1) X A := by
  induction n with
  | zero =>
    rintro X _ _ A ⟨B, hB, rfl⟩
    exact ⟨B, open0 hB.isOpen_compl, rfl⟩
  | succ n ih =>
    rintro X _ _ A ⟨B, hB, rfl⟩
    exact ⟨B, ih hB, rfl⟩

lemma sig_mono [MetrizableSpace X] {m n : ℕ} (h : m ≤ n) {A : Set X} (hA : Sig m X A) :
    Sig n X A := by
  induction h with
  | refl => exact hA
  | step _ ih => exact sig_succ _ ih

/-! ### Universal sets -/

lemma universal (n : ℕ) : ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X],
    ∃ V : Set (N × X), Sig n (N × X) V ∧ ∀ A, Sig n X A → ∃ a, ∀ x, (a, x) ∈ V ↔ x ∈ A := by
  have ha : ∀ {X : Type} [TopologicalSpace X],
      Continuous fun p : (N × X) × N => (p.1.1, (p.1.2, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  induction n with
  | zero =>
    intro X _ _
    obtain ⟨b, hb⟩ : ∃ b : ℕ → Set (X × N), IsTopologicalBasis (range b) := by
      obtain ⟨s, hs, -, hb⟩ := exists_countable_basis (X × N)
      obtain ⟨b, hb'⟩ := (hs.insert ∅).exists_eq_range (insert_nonempty _ _)
      have h1 := hb.insert_empty
      rw [hb'] at h1
      exact ⟨b, h1⟩
    let F : Set (N × (X × N)) := {p : N × (X × N) | ∀ k j, p.1 k = j + 1 → p.2 ∉ b j}
    have hF : IsClosed F := by
      have : F = ⋂ k, ⋂ j, ({p : N × (X × N) | p.1 k = j + 1}ᶜ ∪ Prod.snd ⁻¹' (b j)ᶜ) := by
        ext p
        simp only [F, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, mem_preimage]
        exact forall₂_congr fun k j => imp_iff_not_or
      rw [this]
      refine isClosed_iInter fun k => isClosed_iInter fun j => IsClosed.union ?_ ?_
      · exact (isClopen_eq ((continuous_apply k).comp continuous_fst) continuous_const).compl.1
      · exact (hb.isOpen ⟨j, rfl⟩).isClosed_compl.preimage continuous_snd
    refine ⟨{p | ∃ y, (p.1, (p.2, y)) ∈ F}, ⟨_, hF.preimage ha, rfl⟩, ?_⟩
    rintro A ⟨B, hB, rfl⟩
    classical
    refine ⟨fun k => if b k ⊆ Bᶜ then k + 1 else 0, fun x => exists_congr fun y => ?_⟩
    constructor
    · intro h
      by_contra hn
      obtain ⟨_, ⟨k, rfl⟩, h1, h2⟩ := hb.exists_subset_of_mem_open
        (show (x, y) ∈ Bᶜ from hn) hB.isOpen_compl
      exact h k k (if_pos h2) h1
    · intro h k j hk hj
      dsimp only at hk
      split_ifs at hk with h1
      obtain rfl : k = j := Nat.succ_injective hk
      exact h1 hj h
  | succ n ih =>
    intro X _ _
    obtain ⟨V, hV, hV'⟩ := ih (X × N)
    refine ⟨{p | ∃ y, (p.1, (p.2, y)) ∉ V}, ⟨(fun p : (N × X) × N => (p.1.1, (p.1.2, p.2))) ⁻¹' Vᶜ,
      by rw [← preimage_compl, compl_compl]; exact preim n ha hV, rfl⟩, ?_⟩
    rintro A ⟨B, hB, rfl⟩
    obtain ⟨a, ha⟩ := hV' _ hB
    refine ⟨a, fun x => exists_congr fun y => ?_⟩
    rw [ha, mem_compl_iff, not_not]

end

/-! ### Reduction and separation -/

lemma sep_dual {G : Set N → Prop} (h : Reduction G) : Separation fun A => G Aᶜ := by
  intro A B hA hB hAB
  obtain ⟨A', B', h1, h2, h3, h4, h5, h6⟩ := h _ _ hA hB
  have h7 : A' ∪ B' = univ := by
    rw [h5, ← compl_inter, hAB.inter_eq, compl_empty]
  have h8 : A'ᶜ = B' := by
    ext x
    refine ⟨fun h => (h7 ▸ mem_univ x : x ∈ A' ∪ B').resolve_left h, fun h h' => ?_⟩
    exact disjoint_left.1 h6 h' h
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · show G B'ᶜ
    rw [← h8, compl_compl]
    exact h1
  · show G B'ᶜᶜ
    rw [compl_compl]
    exact h2
  · intro x hx
    rw [← h8]
    exact fun h => h3 h hx
  · rw [disjoint_left]
    exact fun x hx hx' => h4 hx hx'

lemma not_sep {G : Set N → Prop} (V : N → Set N) (hV : ∀ A, G A → ∃ a, V a = A)
    (h1 : G {x | x ∈ V (ev x)}) (h2 : G {x | x ∈ V (od x)}) (h : Reduction G) :
    ¬ Separation G := by
  intro hs
  obtain ⟨A', B', g1, g2, g3, g4, g5, g6⟩ := h _ _ h1 h2
  obtain ⟨E, hE, hE', hAE, hEB⟩ := hs A' B' g1 g2 g6
  obtain ⟨a, ha⟩ := hV _ hE'
  obtain ⟨b, hb⟩ := hV _ hE
  obtain ⟨x, hxa, hxb⟩ := pair_surj a b
  by_cases hx : x ∈ E
  · have k1 : x ∈ A' ∪ B' := by
      rw [g5]
      right
      rw [mem_ofPred_eq, hxb, hb]
      exact hx
    rcases k1 with k1 | k1
    · have := g3 k1
      rw [mem_ofPred_eq, hxa, ha] at this
      exact this hx
    · exact disjoint_left.1 hEB hx k1
  · have k1 : x ∈ A' ∪ B' := by
      rw [g5]
      left
      rw [mem_ofPred_eq, hxa, ha]
      exact hx
    rcases k1 with k1 | k1
    · exact hx (hAE k1)
    · have := g4 k1
      rw [mem_ofPred_eq, hxb, hb] at this
      exact hx this

lemma part1 (n : ℕ) (h : Reduction (SigN n)) : Separation (PiN n) ∧ ¬ Separation (SigN n) := by
  refine ⟨sep_dual h, ?_⟩
  obtain ⟨V, hV, hV'⟩ := universal n N
  refine not_sep (fun a => {x | (a, x) ∈ V}) (fun A hA => ?_) ?_ ?_ h
  · obtain ⟨a, ha⟩ := hV' A hA
    exact ⟨a, Set.ext ha⟩
  · exact preim n (ev_cont.prodMk continuous_id) hV
  · exact preim n (od_cont.prodMk continuous_id) hV

lemma part2 (n : ℕ) (h : Reduction (PiN n)) : Separation (SigN n) ∧ ¬ Separation (PiN n) := by
  constructor
  · have := sep_dual h
    simp only [PiN, compl_compl] at this
    exact this
  obtain ⟨V, hV, hV'⟩ := universal n N
  refine not_sep (fun a => {x | (a, x) ∉ V}) (fun A hA => ?_) ?_ ?_ h
  · obtain ⟨a, ha⟩ := hV' _ hA
    refine ⟨a, Set.ext fun x => ?_⟩
    rw [mem_ofPred_eq, ha, mem_compl_iff, not_not]
  · have := preim n (ev_cont.prodMk continuous_id) hV
    unfold PiN
    convert this using 1
    ext x
    simp
  · have := preim n (od_cont.prodMk continuous_id) hV
    unfold PiN
    convert this using 1
    ext x
    simp

/-! ### Good wellorderings -/

lemma good_red {m : ℕ} {r : N → N → Prop} (hr : GoodOrder m r) (k : ℕ) (hm : m ≤ k + 1) :
    Reduction (SigN (k + 1)) := by
  obtain ⟨hwo, hex, hC⟩ := hr
  rintro _ _ ⟨B0, hB0, rfl⟩ ⟨B1, hB1, rfl⟩
  set C : Set (N × N) := {p | ∀ z, (r z p.1 ∨ z = p.1) ↔ ∃ i, row p.2 i = z} with hCdef
  have hC' : Sig (k + 1) (N × N) C := sig_mono hm hC
  -- points are triples `((x, z), y)`
  have cx : Continuous fun p : (N × N) × N => p.1.1 := continuous_fst.comp continuous_fst
  have cz : Continuous fun p : (N × N) × N => p.1.2 := continuous_snd.comp continuous_fst
  have cr : ∀ i, Continuous fun p : (N × N) × N => row p.2 i := fun i =>
    (row_cont i).comp continuous_snd
  have hcode : Sig (k + 1) ((N × N) × N) {p | (p.1.2, p.2) ∈ C} :=
    preim _ (cz.prodMk continuous_snd) hC'
  have hB : ∀ B : Set (N × N), Sig k (N × N) Bᶜ → Sig (k + 1) ((N × N) × N) {p | p.1 ∈ B} :=
    fun B h => preim _ continuous_fst (pi_succ h)
  have hB' : ∀ B : Set (N × N), Sig k (N × N) Bᶜ → ∀ i,
      Sig (k + 1) ((N × N) × N) {p | (p.1.1, row p.2 i) ∉ B} :=
    fun B h i => preim _ (cx.prodMk (cr i)) (sig_succ _ h)
  have heq : ∀ i, Sig (k + 1) ((N × N) × N) {p | row p.2 i = p.1.2} := by
    intro i
    have : {p : (N × N) × N | row p.2 i = p.1.2} = ⋂ l, {p | row p.2 i l = p.1.2 l} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact funext_iff
    rw [this]
    exact (countable_ops _ _ fun l => clopen _ (isClopen_eq ((continuous_apply l).comp (cr i))
      ((continuous_apply l).comp cz))).2
  refine ⟨{x | ∃ z, (x, z) ∈ {q : N × N | ∃ y, (q, y) ∈ ({p | (p.1.2, p.2) ∈ C} ∩
        ({p | p.1 ∈ B0} ∩ ⋂ i, {p | (p.1.1, row p.2 i) ∉ B1}) : Set ((N × N) × N))}},
    {x | ∃ z, (x, z) ∈ {q : N × N | ∃ y, (q, y) ∈ ({p | (p.1.2, p.2) ∈ C} ∩
        ({p | p.1 ∈ B1} ∩ ⋂ i, ({p | row p.2 i = p.1.2} ∪ {p | (p.1.1, row p.2 i) ∉ B0})) :
          Set ((N × N) × N))}}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact proj (proj (inter hcode (inter (hB B0 hB0) (countable_ops _ _ (hB' B1 hB1)).2)))
  · exact proj (proj (inter hcode (inter (hB B1 hB1)
      (countable_ops _ _ fun i => union (heq i) (hB' B0 hB0 i)).2)))
  · rintro x ⟨z, y, -, h, -⟩
    exact ⟨z, h⟩
  · rintro x ⟨z, y, -, h, -⟩
    exact ⟨z, h⟩
  · apply Subset.antisymm
    · rintro x (⟨z, y, -, h, -⟩ | ⟨z, y, -, h, -⟩)
      · exact Or.inl ⟨z, h⟩
      · exact Or.inr ⟨z, h⟩
    · intro x hx
      have hne : {z | (x, z) ∈ B0 ∨ (x, z) ∈ B1}.Nonempty := by
        rcases hx with ⟨z, h⟩ | ⟨z, h⟩
        · exact ⟨z, Or.inl h⟩
        · exact ⟨z, Or.inr h⟩
      obtain ⟨z, hz, hmin⟩ := hwo.wf.has_min _ hne
      obtain ⟨y, hy⟩ := hex z
      by_cases h1 : (x, z) ∈ B1
      · refine Or.inr ⟨z, y, hy, h1, mem_iInter.2 fun i => ?_⟩
        rcases (hy (row y i)).2 ⟨i, rfl⟩ with h | h
        · exact Or.inr fun h' => hmin _ (Or.inl h') h
        · exact Or.inl h
      · refine Or.inl ⟨z, y, hy, hz.resolve_right h1, mem_iInter.2 fun i => ?_⟩
        rcases (hy (row y i)).2 ⟨i, rfl⟩ with h | h
        · exact fun h' => hmin _ (Or.inr h') h
        · show (x, row y i) ∉ B1
          rw [h]
          exact h1
  · rw [disjoint_left]
    rintro x ⟨z0, y0, hy0, g0, h0⟩ ⟨z1, y1, hy1, g1, h1⟩
    have k0 : ∀ z, (r z z0 ∨ z = z0) → (x, z) ∉ B1 := by
      intro z hz
      obtain ⟨i, rfl⟩ := (hy0 z).1 hz
      exact mem_iInter.1 h0 i
    have k1 : ∀ z, (r z z1 ∨ z = z1) → z = z1 ∨ (x, z) ∉ B0 := by
      intro z hz
      obtain ⟨i, rfl⟩ := (hy1 z).1 hz
      exact mem_iInter.1 h1 i
    have htri : r z0 z1 ∨ z0 = z1 ∨ r z1 z0 := by
      by_cases h : r z0 z1
      · exact Or.inl h
      · by_cases h' : r z1 z0
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl ((inferInstance : Std.Trichotomous r).trichotomous _ _ h h'))
    rcases htri with h | h | h
    · rcases k1 z0 (Or.inl h) with h2 | h2
      · exact k0 z1 (Or.inr h2.symm) g1
      · exact h2 g0
    · exact k0 z1 (Or.inr h.symm) g1
    · exact k0 z1 (Or.inl h) g1

end Mo311190

open OMA.S_mo_311190 Mo311190 in
theorem OMA.solution : type_of% @OMA.S_mo_311190.main := by
  refine ⟨part1, part2, fun m r hr n hmn h1 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := good_red hr k hmn
  exact ⟨h, part1 _ h⟩
