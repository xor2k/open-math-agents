import OMAStatements.S_mo_257829
import Mathlib.Data.Nat.Find

open OMA.S_mo_257829

namespace KProof

lemma inv (a b : Nat) : unpair (pair a b) = (a,b) := by
  have ht (n : Nat) : n ≤ tri n := by
    cases n <;> simp [tri]
  have aux (n : Nat) (hn : a+b ≤ n) :
      unpairStep (pair a b) (n+1) = (a,b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [unpairStep]
      by_cases he : a+b = n
      · subst n
        unfold pair
        rw [show tri (a+b+1) = tri (a+b) + (a+b+1) by rfl, if_pos (by omega)]
        congr 1 <;> omega
      · have hm : tri (a+b+1) ≤ tri n := by
          have mono (i j : Nat) (h : i ≤ j) : tri i ≤ tri j := by
            induction h with
            | refl => exact le_rfl
            | step h ih => rw [tri]; omega
          exact mono _ _ (by omega)
        rw [tri] at hm
        rw [if_neg (by unfold pair; omega)]
        cases n with
        | zero => omega
        | succ k => exact ih k (by omega) (by omega)
  exact aux _ (by unfold pair; have := ht (a+b); omega)

lemma dec (u : List Nat) : decodeSeq (codeSeq u) = u := by
  suffices ∀ f, codeSeq u ≤ f → decodeSeqAux f (codeSeq u) = u from this _ le_rfl
  induction u with
  | nil => intro f _; cases f <;> rfl
  | cons a u ih =>
    intro f h
    rw [codeSeq] at h ⊢
    cases f with
    | zero => omega
    | succ f =>
      simp only [decodeSeqAux, inv]
      rw [ih f (by unfold pair at h; omega)]

lemma pref {a b : Baire} {k : Nat} :
    prefixList a k = prefixList b k ↔ EqOnPrefix a b k := by
  induction k with
  | zero => simp [prefixList, EqOnPrefix]
  | succ k ih =>
    simp only [prefixList]
    constructor
    · intro h i hi
      have hh := List.append_inj_left' h (by simp)
      have hl := List.append_inj_right' h (by simp)
      by_cases he : i = k
      · subst i; simpa using hl
      exact ih.mp hh i (by omega)
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)), h k (by omega)]

def Hit (f : Baire) (y : Nat) := ∃ k, f k = y+1 ∧ ∀ j, j < k → f j = 0

lemma unique {f g : Baire} {y z : Nat} (h : Hit f y) (l : Hit g z)
    (eq : ∀ i, f i = g i) : y = z := by
  obtain ⟨k,hk,hj⟩ := h
  obtain ⟨m,hm,hi⟩ := l
  rcases lt_trichotomy k m with h|h|h
  · have := hi k h; rw [← eq, hk] at this; omega
  · subst m; rw [eq, hm] at hk; omega
  · have := hj m h; rw [eq, hm] at this; omega

lemma loc {e a b : Baire} (h : KleeneApplies e a b) (n : Nat) :
    ∃ k, ∀ c d, KleeneApplies e c d → EqOnPrefix a c k → b n = d n := by
  obtain ⟨k,hk,hj⟩ := h n
  refine ⟨k, fun c d hd he => unique (f := fun j => e (codeSeq (n :: prefixList c j)))
    ⟨k, ?_, ?_⟩ (hd n) (fun _ => rfl)⟩
  · dsimp only
    rw [← pref.mpr he]; exact hk
  · intro j hjk
    dsimp only
    rw [← pref.mpr (show EqOnPrefix a c j from fun i hi => he i (by omega))]
    exact hj j hjk

lemma rep (R : Baire → Baire → Prop)
    (h : ∀ a b, R a b → ∀ n, ∃ k, ∀ c d, R c d → EqOnPrefix a c k → b n = d n) :
    ∃ e, ∀ a b, R a b → KleeneApplies e a b := by
  classical
  let T (u : List Nat) (y : Nat) := ∀ a b, R a b → ∀ n k,
    u = n :: prefixList a k → b n = y
  let F (u : List Nat) := if p : ∃ y, T u y then p.choose + 1 else 0
  refine ⟨fun i => F (decodeSeq i), ?_⟩
  intro a b hab n
  simp only [dec]
  let P (k : Nat) := ∃ y, T (n :: prefixList a k) y
  have ex : ∃ k, P k := by
    obtain ⟨k,hk⟩ := h a b hab n
    refine ⟨k,b n,?_⟩
    intro c d hd m j eq
    obtain ⟨rfl,he⟩ := List.cons.inj eq
    have len (x : Baire) (i : Nat) : (prefixList x i).length = i := by
      induction i <;> simp_all only [prefixList, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add]
    have := congrArg List.length he
    rw [len,len] at this
    subst j
    exact (hk c d hd (pref.mp he)).symm
  refine ⟨Nat.find ex, ?_, ?_⟩
  · have hp := Nat.find_spec ex
    unfold F
    rw [dif_pos hp, ← hp.choose_spec a b hab n _ rfl]
  · intro j hj
    exact dif_neg (Nat.find_min ex hj)

lemma readAt (f : Nat → Nat) : ∃ e, ∀ a, KleeneApplies e a (fun i => a (f i)) := by
  obtain ⟨e,he⟩ := rep (fun a b => b = fun i => a (f i)) (by
    intro a b hb n
    refine ⟨f n + 1, ?_⟩
    intro c d hd h
    subst b d
    exact h _ (by omega))
  exact ⟨e, fun a => he a _ rfl⟩

lemma projections (a b : Baire) :
    fstBaire (pairBaire a b) = a ∧ sndBaire (pairBaire a b) = b := by
  constructor <;> funext n <;> simp only [fstBaire, sndBaire, pairBaire] <;>
    split <;> first | omega | congr 1 <;> omega

lemma comp (e f : Baire) : ∃ g, ∀ a b c, KleeneApplies f a b →
    KleeneApplies e b c → KleeneApplies g a c := by
  obtain ⟨g,hg⟩ := rep (fun a c => ∃ b, KleeneApplies f a b ∧ KleeneApplies e b c) (by
    rintro a c ⟨b,hb,hc⟩ n
    obtain ⟨k,hk⟩ := loc hc n
    have aux (i : Nat) : ∃ m, ∀ x y, KleeneApplies f x y →
        EqOnPrefix a x m → EqOnPrefix b y i := by
      induction i with
      | zero => exact ⟨0, fun _ _ _ _ j hj => by omega⟩
      | succ i ih =>
        obtain ⟨m,hm⟩ := ih
        obtain ⟨l,hl⟩ := loc hb i
        refine ⟨m+l, ?_⟩
        intro x y hy h j hj
        by_cases he : j = i
        · subst j; exact hl x y hy (fun t ht => h t (by omega))
        exact hm x y hy (fun t ht => h t (by omega)) j (by omega)
    obtain ⟨m,hm⟩ := aux k
    exact ⟨m, by
      rintro x z ⟨y,hy,hz⟩ h
      exact hk y z hz (hm x y hy h)⟩)
  exact ⟨g, fun a b c hb hc => hg a c ⟨b,hb,hc⟩⟩

def idx (p : Nat) (i : Nat) :=
  codeSeq ((2 * (decodeSeq i).headD 0 + p) :: (decodeSeq i).tail)

lemma project (e a b : Baire) (h : KleeneApplies e a b) (p : Nat) :
    KleeneApplies (fun i => e (idx p i)) a (fun n => b (2*n+p)) := by
  intro n
  simpa [idx, dec] using h (2*n+p)

lemma ac : ∃ u, ∀ R e, RealizesForallExistsBaire R e →
    ∃ out, KleeneApplies u e out ∧ RealizesAC11Concl R out := by
  obtain ⟨u,hu⟩ := readAt (fun i => if i % 2 = 0 then idx 0 (i/2) else idx 1 (i/2))
  refine ⟨u, ?_⟩
  intro R e h
  refine ⟨_, hu e, fun i => e (idx 0 i), fun i => e (idx 1 i), ?_, ?_⟩
  · funext i
    unfold pairBaire
    split <;> rfl
  · intro a
    obtain ⟨b,s,hb,hr⟩ := h a
    have hf := project e _ _ hb 0
    have hs := project e _ _ hb 1
    change KleeneApplies _ _ (fstBaire (pairBaire b s)) at hf
    change KleeneApplies _ _ (sndBaire (pairBaire b s)) at hs
    rw [(projections b s).1] at hf
    rw [(projections b s).2] at hs
    exact ⟨b,s,hf,hs,hr⟩

lemma weak (R : Baire → Baire → Nat → Prop) (e : Baire)
    (h : RealizesForallExistsNat R e) (a : Baire) :
    ∃ n m, ∀ b, EqOnPrefix a b m →
      ∃ s, KleeneApplies e b (pairBaire (fun _ => n) s) ∧ R s b n := by
  obtain ⟨n,s,hs,_⟩ := h a
  obtain ⟨m,hm⟩ := loc hs 0
  refine ⟨n,m,?_⟩
  intro b hb
  obtain ⟨l,t,ht,hr⟩ := h b
  have he : n = l := hm b _ ht hb
  subst l
  exact ⟨t,ht,hr⟩

def D (a : Baire) (b : Nat) :=
  (b = 0 ∧ ∃ n, a n ≠ 0) ∨ (b ≠ 0 ∧ ∀ n, a n = 0)

lemma impossible (h : ∀ a, ∃ n m, ∀ b, EqOnPrefix a b m → D b n) : False := by
  obtain ⟨n,m,hm⟩ := h (fun _ => 0)
  have hn : n ≠ 0 := by
    rcases hm (fun _ => 0) (fun _ _ => rfl) with ⟨_,i,hi⟩|⟨hn,_⟩
    · exact (hi rfl).elim
    exact hn
  rcases hm (fun i => if i = m then 1 else 0)
    (fun i hi => by simp [Nat.ne_of_lt hi]) with ⟨he,_⟩|⟨_,hz⟩
  · exact hn he
  have := hz m
  simp at this

lemma noWC (h : WC_N) (l : LPO) : False := by
  apply impossible
  apply h D
  intro a
  rcases l a with ha|ha
  · exact ⟨0,Or.inl ⟨rfl,ha⟩⟩
  exact ⟨1,Or.inr ⟨by decide,ha⟩⟩

lemma toWC (h : AC_10_cont) : WC_N := by
  intro R hr
  obtain ⟨e,he⟩ := h R hr
  intro a
  obtain ⟨n,⟨k,hk,hj⟩,_⟩ := he a
  refine ⟨n,k,?_⟩
  intro b hb
  obtain ⟨m,hm,hrm⟩ := he b
  have eq : n = m := by
    apply unique (f := fun j => e (codeSeq (prefixList b j)))
      (g := fun j => e (codeSeq (prefixList b j))) _ hm (fun _ => rfl)
    refine ⟨k,?_,?_⟩
    · dsimp only; rw [← pref.mpr hb]; exact hk
    · intro j hjk
      dsimp only
      rw [← pref.mpr (show EqOnPrefix a b j from fun i hi => hb i (by omega))]
      exact hj j hjk
  exact eq.symm ▸ hrm

lemma toAC (h : AC_11_cont) : AC_10_cont := by
  intro R hr
  obtain ⟨e,he⟩ := h (fun a b => R a (b 0)) (by
    intro a
    obtain ⟨n,hn⟩ := hr a
    exact ⟨fun _ => n, hn⟩)
  refine ⟨fun i => e (codeSeq (0 :: decodeSeq i)), ?_⟩
  intro a
  obtain ⟨b,hb,hR⟩ := he a
  refine ⟨b 0,?_,hR⟩
  unfold KleeneVal
  simp only [dec]
  exact hb 0

lemma bi : BI_D := by
  classical
  intro P Q bar base step
  by_contra bad
  have nextBad (u : {u // ¬ Q u}) : ∃ n : Nat, ¬ Q (u.val ++ [n]) := by
    by_contra h
    apply u.property
    apply step
    intro n
    by_contra hn
    exact h ⟨n,hn⟩
  let f : Nat → {u // ¬ Q u} := Nat.rec ⟨[],bad⟩
    (fun _ u => ⟨_, (nextBad u).choose_spec⟩)
  let a : Baire := fun i => (nextBad (f i)).choose
  have he (n : Nat) : prefixList a n = (f n).val := by
    induction n with
    | zero => rfl
    | succ i ih => rw [prefixList,ih]
  obtain ⟨n,hn⟩ := bar a
  rw [he] at hn
  exact (f n).property (base _ hn)

def norm (u : List Nat) := u.map (fun x => x % 2)

lemma fan (h : BI_D) : FT_D := by
  intro P bar
  let Q (u : List Nat) := ∃ N, ∀ a, IsBinSeq a →
    prefixList a u.length = norm u → ∃ k, k ≤ N ∧ P (prefixList a k) = true
  have hb : IsDecBar (fun u => P (norm u)) := by
    intro a
    obtain ⟨n,hn⟩ := bar (fun i => a i % 2) (fun i => by dsimp; omega)
    have he (k : Nat) : norm (prefixList a k) = prefixList (fun i => a i % 2) k := by
      unfold norm
      induction k <;> simp_all only [prefixList, List.map_append, List.map_cons, List.map_nil]
    exact ⟨n, by dsimp only; rw [he]; exact hn⟩
  have root : Q [] := by
    apply h _ Q hb
    · intro u hu
      exact ⟨u.length,fun a _ ha => ⟨_,le_rfl,by rw [ha]; exact hu⟩⟩
    · intro u ih
      obtain ⟨l,hl⟩ := ih 0
      obtain ⟨r,hr⟩ := ih 1
      refine ⟨l+r,?_⟩
      intro a ha he
      have ext (x : Nat) (hx : a u.length = x) (hm : x % 2 = x) :
          prefixList a (u ++ [x]).length = norm (u ++ [x]) := by
        simp [norm] at he ⊢
        rw [prefixList, he, hx, hm]
      rcases ha u.length with hx|hx
      · obtain ⟨k,hk,hp⟩ := hl a ha (ext 0 hx rfl)
        exact ⟨k,by omega,hp⟩
      · obtain ⟨k,hk,hp⟩ := hr a ha (ext 1 hx rfl)
        exact ⟨k,by omega,hp⟩
  obtain ⟨N,hN⟩ := root
  exact ⟨N,fun a ha => hN a ha rfl⟩

lemma both (e f : Baire) : ∃ g, ∀ a b c, KleeneApplies e a b →
    KleeneApplies f a c → KleeneApplies g a (pairBaire b c) := by
  obtain ⟨g,hg⟩ := rep (fun a z => ∃ b c, KleeneApplies e a b ∧
      KleeneApplies f a c ∧ z = pairBaire b c) (by
    rintro a _ ⟨b,c,hb,hc,rfl⟩ n
    by_cases hn : n % 2 = 0
    · obtain ⟨k,hk⟩ := loc hb (n/2)
      refine ⟨k,?_⟩
      rintro x _ ⟨y,z,hy,_,rfl⟩ he
      simpa [pairBaire,hn] using hk x y hy he
    · obtain ⟨k,hk⟩ := loc hc (n/2)
      refine ⟨k,?_⟩
      rintro x _ ⟨y,z,_,hz,rfl⟩ he
      simpa [pairBaire,hn] using hk x z hz he)
  exact ⟨g,fun a b c hb hc => hg a _ ⟨b,c,hb,hc,rfl⟩⟩

end KProof

open KProof

theorem OMA.solution : type_of% @OMA.S_mo_257829.main := by
  refine ⟨⟨dec, projections, ?_, ?_, readAt id, ?_, ?_, both, comp⟩,
    ⟨ac, weak, fun _ h => h⟩,
    ⟨toAC, toWC, noWC, fun h => noWC (toWC (toAC h))⟩,
    ⟨fan, ?_, ?_⟩, ?_⟩
  · intro e a y z hy hz
    exact unique (f := fun i => e (codeSeq (prefixList a i)))
      (g := fun i => e (codeSeq (prefixList a i))) hy hz (fun _ => rfl)
  · intro e a b c hb hc
    funext n
    obtain ⟨k,hk⟩ := loc hb n
    exact hk a c hc (fun _ _ => rfl)
  · intro b
    obtain ⟨e,he⟩ := rep (fun _ c => c = b) (by
      intro a c hc n
      exact ⟨0,fun _ d hd _ => congrFun (hc.trans hd.symm) n⟩)
    exact ⟨e,fun a => he a b rfl⟩
  · obtain ⟨e,he⟩ := readAt (fun n => 2*n)
    obtain ⟨f,hf⟩ := readAt (fun n => 2*n+1)
    refine ⟨e,f,?_,?_⟩
    · intro a b
      have h : KleeneApplies e (pairBaire a b) (fstBaire (pairBaire a b)) := he _
      rwa [(projections a b).1] at h
    · intro a b
      have h : KleeneApplies f (pairBaire a b) (sndBaire (pairBaire a b)) := hf _
      rwa [(projections a b).2] at h
  · rintro P Q ⟨N,h⟩
    apply bi P Q
    intro a
    obtain ⟨k,_,hk⟩ := h a
    exact ⟨k,hk⟩
  · intro h P e Q bar base step
    apply h P (fun u => ∃ r, Q r u) _ base step
    intro a
    obtain ⟨k,_,hk⟩ := bar a
    exact ⟨k,hk⟩
  · intro e h
    apply impossible
    intro a
    obtain ⟨n,m,hm⟩ := weak (fun _ => D) e h a
    exact ⟨n,m,fun b hb => (hm b hb).elim (fun _ hs => hs.2)⟩
