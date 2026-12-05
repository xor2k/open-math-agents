import OMAStatements.S_mo_207997
open OMA.S_mo_207997
open Set

namespace Mo207997

def pref {α : Type*} (x : ℕ → α) (n : ℕ) : List α :=
  List.ofFn (fun k : Fin n => x k)

@[simp] lemma pref_length {α : Type*} (x : ℕ → α) (n : ℕ) :
    (pref x n).length = n := by simp [pref]

lemma pref_get {α : Type*} (x : ℕ → α) (n k : ℕ) (h : k < (pref x n).length) :
    (pref x n)[k] = x k := by simp [pref]

lemma pref_take {α : Type*} (x : ℕ → α) {m n : ℕ} (hm : m ≤ n) :
    (pref x n).take m = pref x m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro k hk hk'
    rw [List.getElem_take, pref_get, pref_get]

lemma pref_prefix {α : Type*} (x : ℕ → α) {m n : ℕ} (hm : m ≤ n) :
    List.IsPrefix (pref x m) (pref x n) := by
  rw [List.prefix_iff_eq_take, pref_length, pref_take x hm]

lemma pref_eq_coord {α : Type*} {x y : ℕ → α} {n k : ℕ}
    (h : pref x n = pref y n) (hk : k < n) : x k = y k := by
  have hx : k < (pref x n).length := by simpa
  have hy : k < (pref y n).length := by simpa
  rw [← pref_get x n k hx, ← pref_get y n k hy]
  congr 1

lemma bound_list {α : Type*} (l : List α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ l, ∃ N, ∀ n ≥ N, P a n) :
    ∃ N, ∀ n ≥ N, ∀ a ∈ l, P a n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := h a (by simp)
    obtain ⟨M, hM⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max N M, fun n hn b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hN n ((le_max_left _ _).trans hn)
    · exact hM n ((le_max_right _ _).trans hn) b hb

lemma separate (l : List (ℕ → Bool)) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ l, ∀ y ∈ l, pref x n = pref y n → x = y := by
  classical
  apply bound_list
  intro x hx
  apply bound_list
  intro y hy
  by_cases e : x = y
  · exact ⟨0, fun _ _ _ => e⟩
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hn
      push Not at hn
      exact e (funext hn)
    exact ⟨k+1, fun n hn he => (hk (pref_eq_coord he (by omega))).elim⟩

def index (i j k : ℕ) : ℕ := Nat.pair i (Nat.pair j k)

def good (x : ℕ → Bool) : Prop :=
  ∃ i : ℕ, ∀ j : ℕ, ∃ k : ℕ, x (index i j k) = true

def cover (S : Set (List Bool)) : Prop :=
  ∃ l : List (ℕ → Bool), (∀ x ∈ l, good x) ∧
    ∃ N : ℕ, ∀ w ∈ S, N ≤ w.length → ∃ x ∈ l, pref x w.length = w

def branch (x : ℕ → Bool) : Set (List Bool) :=
  {w | pref x w.length = w}

lemma cover_branch (x : ℕ → Bool) : cover (branch x) ↔ good x := by
  constructor
  · rintro ⟨l, hl, N, hN⟩
    obtain ⟨M, hM⟩ := separate (x :: l)
    let n := max M N
    have hh : pref x n ∈ branch x := by simp [branch]
    obtain ⟨y, hy, he⟩ := hN _ hh (by simpa [n] using le_max_right M N)
    have hxy : x = y := hM n (le_max_left _ _) x (by simp) y (by simp [hy])
      (by simpa using he.symm)
    exact hxy ▸ hl y hy
  · intro hx
    exact ⟨[x], by simp [hx], 0, fun w hw _ => ⟨x, by simp, hw⟩⟩

def ideal : Set (Set ℕ) := {s | cover (Encodable.encode ⁻¹' s)}

lemma ideal_ok : IsIdealOnNat ideal := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hf : (Encodable.encode ⁻¹' s : Set (List Bool)).Finite :=
      hs.preimage Encodable.encode_injective.injOn
    obtain ⟨N, hN⟩ := (hf.image List.length).exists_le
    exact ⟨[], by simp, N+1, fun w hw hn =>
      (Nat.not_succ_le_self N (hn.trans (hN _ ⟨w, hw, rfl⟩))).elim⟩
  · rintro s t hst ⟨l, hl, N, hN⟩
    exact ⟨l, hl, N, fun w hw hn => hN w (hst hw) hn⟩
  · rintro s t ⟨l, hl, N, hN⟩ ⟨m, hm, M, hM⟩
    refine ⟨l ++ m, ?_, max N M, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hm x)
    · intro w hw hn
      change Encodable.encode w ∈ s ∪ t at hw
      rcases hw with hs | ht
      · obtain ⟨x, hx, he⟩ := hN w hs ((le_max_left _ _).trans hn)
        exact ⟨x, List.mem_append.mpr (Or.inl hx), he⟩
      · obtain ⟨x, hx, he⟩ := hM w ht ((le_max_right _ _).trans hn)
        exact ⟨x, List.mem_append.mpr (Or.inr hx), he⟩
  · rintro ⟨l, hl, N, hN⟩
    have hh : cover (branch (fun _ => false)) :=
      ⟨l, hl, N, fun w _ hn => hN w (mem_univ _) hn⟩
    simpa [good] using (cover_branch _).mp hh

end Mo207997

namespace Mo207997

def cone (N : ℕ) (p w : List Bool) : Prop :=
  N ≤ w.length ∧ w.take N = p

def comparable (w v : List Bool) : Prop :=
  List.IsPrefix w v ∨ List.IsPrefix v w

def supported (N : ℕ) (l : List (List Bool × ℕ)) (S : Set (List Bool)) : Prop :=
  ∀ w, w ∈ S → N ≤ w.length → ∃ a ∈ l, cone N a.1 w

def linear (N : ℕ) (l : List (List Bool × ℕ)) (S : Set (List Bool)) : Prop :=
  ∀ w v, w ∈ S → v ∈ S →
    (∃ a ∈ l, cone N a.1 w ∧ cone N a.1 v) → comparable w v

def witness (N : ℕ) (a : List Bool × ℕ) (j : ℕ) (w : List Bool) : Prop :=
  cone N a.1 w ∧ j ≤ w.length ∧
    ∃ k, index a.2 j k < w.length ∧ w.getD (index a.2 j k) false = true

def hit (N : ℕ) (a : List Bool × ℕ) (j : ℕ) (S : Set (List Bool)) : Prop :=
  ∃ w, witness N a j w ∧ w ∈ S

def piece (N : ℕ) (l : List (List Bool × ℕ)) (S : Set (List Bool)) : Prop :=
  supported N l S ∧ linear N l S ∧ ∀ a ∈ l, ∀ j, hit N a j S

lemma word_coord {x : ℕ → Bool} {w : List Bool} (h : pref x w.length = w)
    {k : ℕ} (hk : k < w.length) : w.getD k false = x k := by
  have he : (pref x w.length).getD k false = x k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), pref_get]
  rwa [h] at he

lemma word_cone {x : ℕ → Bool} {w : List Bool} {N : ℕ}
    (h : pref x w.length = w) (hN : N ≤ w.length) :
    cone N (pref x N) w := by
  exact ⟨hN, by nth_rw 1 [← h]; rw [pref_take x hN]⟩

noncomputable def tag (x : ℕ → Bool) : ℕ := by
  classical
  exact if h : good x then Classical.choose h else 0

lemma tag_spec {x : ℕ → Bool} (h : good x) (j : ℕ) :
    ∃ k, x (index (tag x) j k) = true := by
  simpa [tag, h] using Classical.choose_spec h j

lemma cover_piece {S : Set (List Bool)} (hc : cover S) :
    ∃ N l, piece N l S := by
  classical
  obtain ⟨l, hl, N, hN⟩ := hc
  obtain ⟨M, hM⟩ := separate l
  let U := fun x : ℕ → Bool => ∀ j : ℕ, ∃ w ∈ S, j ≤ w.length ∧ pref x w.length = w
  have hb : ∃ R, ∀ n ≥ R, ∀ x ∈ l,
      U x ∨ ∀ w ∈ S, n ≤ w.length → pref x w.length ≠ w := by
    apply bound_list
    intro x _
    by_cases hx : U x
    · exact ⟨0, fun _ _ => Or.inl hx⟩
    · have hnx := hx
      dsimp [U] at hnx
      push Not at hnx
      obtain ⟨j, hj⟩ := hnx
      exact ⟨j, fun n hn => Or.inr fun w hw hlen => hj w hw (hn.trans hlen)⟩
  obtain ⟨R, hR⟩ := hb
  let d := max N (max M R)
  have hdN : N ≤ d := le_max_left _ _
  have hdM : M ≤ d := (le_max_left M R).trans (le_max_right N _)
  have hdR : R ≤ d := (le_max_right M R).trans (le_max_right N _)
  let t := (l.filter (fun x => decide (U x))).map (fun x => (pref x d, tag x))
  have ht (a : List Bool × ℕ) :
      a ∈ t ↔ ∃ x ∈ l, U x ∧ (pref x d, tag x) = a := by
    simp [t, List.mem_map, List.mem_filter, and_assoc]
  refine ⟨d, t, ?_, ?_, ?_⟩
  · intro w hw hdw
    obtain ⟨x, hx, he⟩ := hN w hw (hdN.trans hdw)
    have hu : U x := (hR d hdR x hx).resolve_right (fun hn => hn w hw hdw he)
    exact ⟨(pref x d, tag x), (ht _).mpr ⟨x, hx, hu, rfl⟩, word_cone he hdw⟩
  · rintro w v hw hv ⟨a, _, haw, hav⟩
    obtain ⟨x, hx, hxw⟩ := hN w hw (hdN.trans haw.1)
    obtain ⟨y, hy, hyv⟩ := hN v hv (hdN.trans hav.1)
    have he := ((word_cone hxw haw.1).2.symm.trans haw.2).trans
      (((word_cone hyv hav.1).2.symm.trans hav.2).symm)
    have hxy := hM d hdM x hx y hy he
    subst y
    rw [← hxw, ← hyv]
    rcases le_total w.length v.length with hh | hh
    · exact Or.inl (pref_prefix x hh)
    · exact Or.inr (pref_prefix x hh)
  · intro a ha j
    obtain ⟨x, hx, hu, rfl⟩ := (ht a).mp ha
    obtain ⟨k, hk⟩ := tag_spec (hl x hx) j
    let A := index (tag x) j k
    obtain ⟨w, hw, hlen, he⟩ := hu (max d (max j (A+1)))
    have hdw : d ≤ w.length := (le_max_left _ _).trans hlen
    have hjw : j ≤ w.length := ((le_max_left j (A+1)).trans
      (le_max_right d _)).trans hlen
    have hAw : A < w.length := ((le_max_right j (A+1)).trans
      (le_max_right d _)).trans hlen
    exact ⟨w, ⟨word_cone he hdw, hjw, k, hAw, (word_coord he hAw).trans hk⟩, hw⟩

lemma extract {S : Set (List Bool)} {N : ℕ} {l : List (List Bool × ℕ)}
    (hp : piece N l S) {a : List Bool × ℕ} (ha : a ∈ l) :
    ∃ x : ℕ → Bool, good x ∧ ∀ w ∈ S, cone N a.1 w → pref x w.length = w := by
  classical
  choose v hv hvs using hp.2.2 a ha
  let x := fun k : ℕ => (v (k+1)).getD k false
  have hx (w : List Bool) (hw : w ∈ S) (hc : cone N a.1 w) :
      pref x w.length = w := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    rw [pref_get]
    have hvk : k < (v (k+1)).length := (hv (k+1)).2.1
    change (v (k+1)).getD k false = _
    rw [List.getD_eq_getElem _ _ hvk]
    rcases hp.2.1 (v (k+1)) w (hvs _) hw ⟨a, ha, (hv _).1, hc⟩ with h | h
    · exact h.getElem hvk
    · exact (h.getElem hk').symm
  refine ⟨x, ⟨a.2, ?_⟩, hx⟩
  intro j
  obtain ⟨k, hk, he⟩ := (hv j).2.2
  exact ⟨k, (word_coord (hx _ (hvs j) (hv j).1) hk).symm.trans he⟩

lemma piece_cover {S : Set (List Bool)} {N l} (hp : piece N l S) : cover S := by
  classical
  let f : {a // a ∈ l} → ℕ → Bool := fun a => Classical.choose (extract hp a.property)
  have hf (a : {a // a ∈ l}) := Classical.choose_spec (extract hp a.property)
  refine ⟨l.attach.map f, ?_, N, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact (hf a).1
  · intro w hw hlen
    obtain ⟨a, ha, hwa⟩ := hp.1 w hw hlen
    exact ⟨f ⟨a, ha⟩, List.mem_map.mpr ⟨⟨a, ha⟩, by simp, rfl⟩, (hf ⟨a, ha⟩).2 w hw hwa⟩

end Mo207997

namespace Mo207997

def selected (x : ℕ → Bool) : Set (List Bool) :=
  {w | x (Encodable.encode w) = true}

lemma selected_clopen (w : List Bool) :
    IsClopen {x : ℕ → Bool | w ∈ selected x} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (Encodable.encode w))

lemma piece_gdelta (N : ℕ) (l : List (List Bool × ℕ)) :
    IsGδ {x : ℕ → Bool | piece N l (selected x)} := by
  classical
  have hs : IsClosed {x : ℕ → Bool | supported N l (selected x)} := by
    unfold supported
    rw [ofPred_forall]
    apply isClosed_iInter
    intro w
    by_cases h : N ≤ w.length → ∃ a ∈ l, cone N a.1 w
    · convert (isClosed_univ : IsClosed (univ : Set (ℕ → Bool))) using 1
      ext x
      exact iff_of_true (fun _ => h) (mem_univ x)
    · have he : {x : ℕ → Bool | w ∈ selected x → N ≤ w.length →
          ∃ a ∈ l, cone N a.1 w} = {x | w ∈ selected x}ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_compl_iff, h, imp_false]
      rw [he]
      exact (selected_clopen w).isOpen.isClosed_compl
  have hl : IsClosed {x : ℕ → Bool | linear N l (selected x)} := by
    unfold linear
    rw [ofPred_forall]
    apply isClosed_iInter
    intro w
    rw [ofPred_forall]
    apply isClosed_iInter
    intro v
    by_cases h : (∃ a ∈ l, cone N a.1 w ∧ cone N a.1 v) → comparable w v
    · convert (isClosed_univ : IsClosed (univ : Set (ℕ → Bool))) using 1
      ext x
      exact iff_of_true (fun _ _ => h) (mem_univ x)
    · have he : {x : ℕ → Bool | w ∈ selected x → v ∈ selected x →
            (∃ a ∈ l, cone N a.1 w ∧ cone N a.1 v) → comparable w v} =
          ({x | w ∈ selected x} ∩ {x | v ∈ selected x})ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, h, imp_false]
        tauto
      rw [he]
      exact ((selected_clopen w).isOpen.inter (selected_clopen v).isOpen).isClosed_compl
  have hh (a : List Bool × ℕ) (j : ℕ) :
      IsOpen {x : ℕ → Bool | hit N a j (selected x)} := by
    unfold hit
    rw [ofPred_exists]
    apply isOpen_iUnion
    intro w
    by_cases hw : witness N a j w
    · simpa only [hw, true_and] using (selected_clopen w).isOpen
    · simp [hw]
  have hg : IsGδ {x : ℕ → Bool | ∀ a ∈ l, ∀ j, hit N a j (selected x)} := by
    simp only [ofPred_forall]
    exact IsGδ.iInter fun a => IsGδ.iInter fun _ : a ∈ l =>
      IsGδ.iInter fun j => (hh a j).isGδ
  unfold piece
  rw [ofPred_and, ofPred_and]
  exact hs.isGδ.inter (hl.isGδ.inter hg)

lemma sigma3_union {X ι : Type*} [TopologicalSpace X] [Encodable ι] [Inhabited ι]
    (F : ι → Set X) (hF : ∀ a, IsGδ (F a)) : (⋃ a, F a) ∈ Sigma03 X := by
  classical
  let d : ℕ → ι := fun n => (Encodable.decode n).getD default
  have hd : Function.Surjective d := by
    intro a
    exact ⟨Encodable.encode a, by simp [d, Encodable.encodek]⟩
  let E := fun n => F (d n)
  have he (n : ℕ) := isGδ_iff_eq_iInter_nat.mp (hF (d n))
  choose U hU hE using he
  change ∃ D : ℕ → Set X, (∀ n, D n ∈ sigma0 X 1) ∧ (⋃ a, F a) = ⋃ n, (D n)ᶜ
  refine ⟨fun n => (E n)ᶜ, ?_, ?_⟩
  · intro n
    change ∃ V : ℕ → Set X, (∀ j, IsOpen (V j)) ∧ (E n)ᶜ = ⋃ j, (V j)ᶜ
    exact ⟨U n, hU n, by rw [show E n = ⋂ j, U n j from hE n, compl_iInter]⟩
  · simpa only [compl_compl] using (hd.iUnion_comp F).symm

lemma ideal_sigma : codeSet ideal ∈ Sigma03 (ℕ → Bool) := by
  let F : ℕ × List (List Bool × ℕ) → Set (ℕ → Bool) :=
    fun a => {x | piece a.1 a.2 (selected x)}
  have he : codeSet ideal = ⋃ a, F a := by
    ext x
    change cover (selected x) ↔ x ∈ ⋃ a, F a
    rw [mem_iUnion]
    exact ⟨fun h => by
      obtain ⟨N, l, hp⟩ := cover_piece h
      exact ⟨(N, l), hp⟩,
      fun ⟨_, hp⟩ => piece_cover hp⟩
  rw [he]
  exact sigma3_union F (fun a => piece_gdelta a.1 a.2)

end Mo207997

namespace Mo207997

def cylinder {α : Type*} (w : List α) : Set (ℕ → α) :=
  {x | pref x w.length = w}

lemma cylinder_clopen {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsClopen (cylinder w) := by
  change IsClopen ((fun x : ℕ → α => fun i : Fin w.length => x i) ⁻¹'
    {r | List.ofFn r = w})
  exact (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply (i : ℕ))

lemma continuous_test {X : Type*} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) :
    Continuous (fun x => @decide (x ∈ V) (Classical.propDecidable _)) := by
  apply continuous_discrete_rng.mpr
  intro b
  cases b
  · have he : (fun x => @decide (x ∈ V) (Classical.propDecidable _)) ⁻¹'
        ({false} : Set Bool) = Vᶜ := by
      ext x
      simp
    rw [he]
    exact hV.compl.isOpen
  · have he : (fun x => @decide (x ∈ V) (Classical.propDecidable _)) ⁻¹'
        ({true} : Set Bool) = V := by
      ext x
      simp
    rw [he]
    exact hV.isOpen

lemma open_cylinder {V : Set (ℕ → ℕ)} (hV : IsOpen V) {x : ℕ → ℕ} (hx : x ∈ V) :
    ∃ k, cylinder (pref x k) ⊆ V := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hV x hx
  let n := I.sup id + 1
  refine ⟨n, fun y hy => hsub (mem_pi.mpr fun i hi => ?_)⟩
  have hi' : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have he : pref y n = pref x n := by simpa [cylinder] using hy
  rw [pref_eq_coord he hi']
  exact (hu i hi).2

noncomputable def openCode (U : ℕ → ℕ → Set (ℕ → ℕ)) (x : ℕ → ℕ) (n : ℕ) : Bool :=
  @decide (cylinder (pref x (Nat.unpair (Nat.unpair n).2).2) ⊆
    U (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1) (Classical.propDecidable _)

lemma openCode_continuous (U : ℕ → ℕ → Set (ℕ → ℕ)) : Continuous (openCode U) := by
  apply continuous_pi
  intro n
  let k := (Nat.unpair (Nat.unpair n).2).2
  exact (continuous_of_discreteTopology
    (f := fun h : Fin k → ℕ => @decide
      (cylinder (List.ofFn h) ⊆ U (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
      (Classical.propDecidable _))).comp (continuous_pi fun i => continuous_apply (i : ℕ))

lemma openCode_good (U : ℕ → ℕ → Set (ℕ → ℕ)) (hU : ∀ i j, IsOpen (U i j)) (x : ℕ → ℕ) :
    good (openCode U x) ↔ ∃ i, ∀ j, x ∈ U i j := by
  have he (i j k : ℕ) : openCode U x (index i j k) = true ↔
      cylinder (pref x k) ⊆ U i j := by
    unfold openCode
    refine (iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).trans ?_
    simp [index, Nat.unpair_pair]
  simp only [good, he]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun j => ?_⟩
    obtain ⟨k, hk⟩ := hi j
    exact hk (by simp [cylinder])
  · rintro ⟨i, hi⟩
    exact ⟨i, fun j => open_cylinder (hU i j) (hi j)⟩

noncomputable def branchCode (x : ℕ → Bool) (n : ℕ) : Bool :=
  match Encodable.decode n with
  | none => false
  | some (w : List Bool) => @decide (x ∈ cylinder w) (Classical.propDecidable _)

lemma branchCode_continuous : Continuous branchCode := by
  apply continuous_pi
  intro n
  cases h : (Encodable.decode n : Option (List Bool)) with
  | none => simpa only [branchCode, h] using (continuous_const : Continuous (fun _ : ℕ → Bool => false))
  | some w =>
    simpa only [branchCode, h] using continuous_test (cylinder w) (cylinder_clopen w)

lemma selected_branchCode (x : ℕ → Bool) : selected (branchCode x) = branch x := by
  ext w
  change branchCode x (Encodable.encode w) = true ↔ pref x w.length = w
  unfold branchCode
  rw [Encodable.encodek]
  exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

lemma ideal_complete : IsSigma03Complete (codeSet ideal) := by
  refine ⟨ideal_sigma, ?_⟩
  intro B hB
  change ∃ D : ℕ → Set (ℕ → ℕ), (∀ n, D n ∈ sigma0 (ℕ → ℕ) 1) ∧ B = ⋃ n, (D n)ᶜ at hB
  obtain ⟨D, hD, rfl⟩ := hB
  have hD' (i : ℕ) : ∃ U : ℕ → Set (ℕ → ℕ), (∀ j, IsOpen (U j)) ∧ D i = ⋃ j, (U j)ᶜ :=
    hD i
  choose U hU hEq using hD'
  refine ⟨branchCode ∘ openCode U, branchCode_continuous.comp (openCode_continuous U), ?_⟩
  ext x
  change x ∈ ⋃ i, (D i)ᶜ ↔ cover (selected (branchCode (openCode U x)))
  rw [selected_branchCode, cover_branch, openCode_good U hU]
  simp [hEq]

end Mo207997

theorem OMA.solution : type_of% @OMA.S_mo_207997.main := by
  exact ⟨Mo207997.ideal, Mo207997.ideal_ok, Mo207997.ideal_complete⟩
