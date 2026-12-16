import OMAStatements.S_mo_219403
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_219403
namespace DirectProof

lemma bound (A B : ℤ) (k : ℕ) (a b : Fin (k+1) → ℤ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      B * evalPolyAux k a m - A * evalPolyAux k b m < (m : ℤ)^(k+1) := by
  induction k with
  | zero =>
    exact ⟨(B * a 0 - A * b 0).toNat + 1, fun m h => by
      simp [evalPolyAux]
      omega⟩
  | succ k ih =>
    obtain ⟨N,h⟩ := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := B * a (Fin.last _) - A * b (Fin.last _)
    refine ⟨N + c.toNat + 1, fun m hm => ?_⟩
    have hc : 1 + c ≤ (m : ℤ) := by omega
    specialize h m (by omega)
    simp only [evalPolyAux, Int.ofNat_eq_natCast, Nat.cast_pow]
    rw [pow_succ _ (k+1)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hc (by exact pow_nonneg (by omega) _))
    dsimp [c, Fin.last] at *
    linear_combination h

lemma strict (A B : ℤ) (k : ℕ) (a b : Fin (k+2) → ℤ)
    (h : B * a (Fin.last _) < A * b (Fin.last _)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      B * evalPolyAux (k+1) a m < A * evalPolyAux (k+1) b m := by
  obtain ⟨N,t⟩ := bound A B k (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  refine ⟨N, fun m hm => ?_⟩
  specialize t m hm
  have u := mul_le_mul_of_nonneg_right (show B * a (Fin.last _) + 1 ≤ A * b (Fin.last _) by omega)
    (show (0 : ℤ) ≤ (m : ℤ)^(k+1) from pow_nonneg (by omega) _)
  simp only [evalPolyAux, Int.ofNat_eq_natCast, Nat.cast_pow]
  dsimp [Fin.last] at *
  linear_combination t + u

lemma compareAux (A B : ℤ) (k : ℕ) (a b : Fin (k+1) → ℤ) :
    ((∃ N : ℕ, ∀ m : ℕ, N ≤ m → B * evalPolyAux k a m ≤ A * evalPolyAux k b m) ↔
      lexLeAux A B k a b) ∧ (lexLeAux A B k a b ∨ lexLeAux B A k b a) := by
  induction k with
  | zero =>
            simp [evalPolyAux, lexLeAux, le_total]
            exact ⟨fun ⟨n,h⟩ => h n le_rfl, fun h => ⟨0,fun _ _ => h⟩⟩
  | succ k ih =>
    obtain ⟨e,t⟩ := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rcases lt_trichotomy (B * a (Fin.last _)) (A * b (Fin.last _)) with h|h|h
    · obtain ⟨N,f⟩ := strict A B k a b h
      have l : lexLeAux A B (k+1) a b := Or.inl h
      exact ⟨⟨fun _ => l, fun _ => ⟨N, fun m hm => (f m hm).le⟩⟩, Or.inl l⟩
    · dsimp [Fin.last] at h
      simp only [lexLeAux, evalPolyAux, mul_add, ← mul_assoc, h, lt_self_iff_false,
        true_and, false_or, add_le_add_iff_right]
      exact ⟨e,t⟩
    · obtain ⟨N,f⟩ := strict B A k b a h
      refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl h)⟩
      · rintro ⟨M,g⟩
        exact False.elim ((f (max N M) (by omega)).not_ge (g _ (by omega)))
      · rintro (l|⟨l,_⟩)
        · exact False.elim (h.asymm l)
        · exact False.elim (h.ne l.symm)

lemma cmp {d} (P Q : HilbPoly d) : giesekerLe P Q ↔ lexLe P Q :=
  (compareAux (P.coeffs (Fin.last _)) (Q.coeffs (Fin.last _)) d P.coeffs Q.coeffs).1

lemma slope {d} (P Q : HilbPoly (d+1)) (h : giesekerLe P Q) : slopeLe P Q := by
  have t := (cmp P Q).mp h
  unfold lexLe at t
  rw [lexLeAux] at t
  rcases t with l|⟨_,l⟩
  · exact False.elim (l.ne (mul_comm _ _))
  · cases d with
    | zero => exact l
    | succ k => exact l.elim (fun h => h.le) (fun h => h.1.le)

lemma transport {d} (C : FiberCategory d) {E F : C.Obj} (h : C.IsIso E F)
    (r : HilbPoly d → HilbPoly d → Prop)
    (s : C.IsPure E ∧ ∀ X, C.IsSub X E → ∀ hx he, r (C.hilb X hx) (C.hilb E he)) :
    C.IsPure F ∧ ∀ X, C.IsSub X F → ∀ hx hf, r (C.hilb X hx) (C.hilb F hf) := by
  refine ⟨C.pure_of_iso h s.1, ?_⟩
  intro X u hx hf
  obtain ⟨Y,v,i⟩ := C.sub_transport (C.iso_symm h) X u
  rw [C.hilb_of_iso i hx (C.nonzero_of_iso i hx),
      C.hilb_of_iso (C.iso_symm h) hf (C.nonzero_of_iso (C.iso_symm h) hf)]
  exact s.2 Y v _ _

lemma bundles (a b : ℤ) :
    (IsGiesekerSemistable p1FiberCat (.rank2 a b : P1Bundle) ↔ a = b) ∧
    (IsSlopeSemistable p1FiberCat (.rank2 a b : P1Bundle) ↔ a = b) := by
  have f : IsGiesekerSemistable p1FiberCat (.rank2 a b : P1Bundle) →
      IsSlopeSemistable p1FiberCat (.rank2 a b : P1Bundle) :=
    fun h => ⟨h.1, fun X u hx he => slope _ _ (h.2 X u hx he)⟩
  have g : IsSlopeSemistable p1FiberCat (.rank2 a b : P1Bundle) → a = b := by
    intro h
    have u := h.2 (P1Bundle.line a) (Or.inl le_rfl) trivial trivial
    have v := h.2 (P1Bundle.line b) (Or.inr le_rfl) trivial trivial
    simp [p1FiberCat, slopeLe, p1Hilb] at u v
    omega
  have t : a = b → IsGiesekerSemistable p1FiberCat (.rank2 a b : P1Bundle) := by
    rintro rfl
    refine ⟨trivial, ?_⟩
    intro X h _ _
    apply (cmp _ _).mpr
    change P1Bundle at X
    cases X <;> simp [p1FiberCat, P1Sub, lexLe, lexLeAux, p1Hilb] at h ⊢ <;> omega
  exact ⟨⟨g ∘ f,t⟩,⟨g,f ∘ t⟩⟩

lemma compat (S : DirectedSystem) {i j} (h : S.le i j) (x : (S.ring i).Carrier) :
    (dirLimIn S j).toFun ((S.trans h).toFun x) = (dirLimIn S i).toFun x :=
  Quot.sound ⟨j,S.le_refl j,h,S.trans_refl _ _⟩

lemma negMap {A B : CRing} (f : OMA.S_mo_219403.RingHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have e : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg, f.map_zero]
  have t := congrArg (B.add (B.neg (f.toFun x))) e
  rw [← B.add_assoc, B.add_comm _ (f.toFun x), B.add_neg, B.zero_add,
    B.add_comm _ B.zero, B.zero_add] at t
  exact t

lemma pairLift (S : DirectedSystem) (a b : (dirLimRing S).Carrier) :
    ∃ i x y, (dirLimIn S i).toFun x = a ∧ (dirLimIn S i).toFun y = b := by
  refine Quot.inductionOn a fun p => Quot.inductionOn b fun q => ?_
  exact ⟨S.ub p.1 q.1, _, _, compat S (S.le_ub_left _ _) p.2,
    compat S (S.le_ub_right _ _) q.2⟩

lemma listLift (S : DirectedSystem) (L : List ((dirLimRing S).Carrier × (dirLimRing S).Carrier)) :
    ∃ (i : S.I) (T : List ((S.ring i).Carrier × (S.ring i).Carrier)),
      T.map (Prod.map (dirLimIn S i).toFun (dirLimIn S i).toFun) = L := by
  induction L with
  | nil => exact ⟨S.i0,[],rfl⟩
  | cons p L ih =>
    obtain ⟨i,T,rfl⟩ := ih
    obtain ⟨j,x,y,h,g⟩ := pairLift S p.1 p.2
    let u := S.trans (S.le_ub_left i j)
    let v := S.trans (S.le_ub_right i j)
    refine ⟨S.ub i j,(v.toFun x,v.toFun y) :: T.map (Prod.map u.toFun u.toFun),?_⟩
    simp [List.map_map, Function.comp_def, Prod.map, u,v, compat,h,g]

lemma stage (S : DirectedSystem) {i j} (x : (S.ring i).Carrier) (y : (S.ring j).Carrier)
    (h : dirLimMk S i x = dirLimMk S j y) :
    ∃ (k : S.I) (hi : S.le i k) (hj : S.le j k), (S.trans hi).toFun x = (S.trans hj).toFun y := by
  let r : Setoid (Sigma fun i => (S.ring i).Carrier) := {
    r := dirLimRel S
    iseqv := {
      refl := fun p => ⟨p.1,S.le_refl _,S.le_refl _,rfl⟩
      symm := by
        rintro _ _ ⟨k,u,v,e⟩
        exact ⟨k,v,u,e.symm⟩
      trans := by
        rintro p q t ⟨m,a,b,e⟩ ⟨n,c,d,f⟩
        have u := S.le_ub_left m n
        have v := S.le_ub_right m n
        refine ⟨S.ub m n,S.le_trans a u,S.le_trans d v,?_⟩
        have l := congrArg (S.trans u).toFun e
        have g := congrArg (S.trans v).toFun f
        rw [S.trans_comp,S.trans_comp] at l g
        exact l.trans g
    }
  }
  exact @Quotient.exact _ r ⟨i,x⟩ ⟨j,y⟩ h

abbrev D := dyadicPolySystem

lemma coeff (i k : ℕ) (h : D.le i k) (j : ℕ) :
    ((D.trans h).toFun zpolyVar).val j = if j = 2^(k-i) then 1 else 0 := by
  let s := 2^(k-i)
  have hs : 0 < s := Nat.pow_pos (by decide)
  change (if j % s == 0 then (if j / s == 1 then (1 : ℤ) else 0) else 0) =
    if j = s then 1 else 0
  by_cases e : j = s
  · simp [e, Nat.div_self hs]
  · have t : j % s = 0 → j / s ≠ 1 := by
      intro a b
      have l := Nat.div_add_mod j s
      rw [a,b,mul_one,add_zero] at l
      exact e l.symm
    by_cases w : j % s = 0
    · simp [w,t w,e]
    · simp [w,e]

lemma square (n : ℕ) :
    (dirLimIn D n).toFun zpolyVar =
    (dirLimRing D).mul ((dirLimIn D (n+1)).toFun zpolyVar) ((dirLimIn D (n+1)).toFun zpolyVar) := by
  have hn : D.le n (n+1) := Nat.le_succ _
  erw [← (dirLimIn D (n+1)).map_mul, ← compat D hn zpolyVar]
  apply congrArg
  apply Subtype.ext
  funext k
  erw [coeff]
  change _ = sumNatInt (fun i => (if i == 1 then (1 : ℤ) else 0) *
    (if k-i == 1 then 1 else 0)) k
  have t (m : ℕ) : sumNatInt (fun i => (if i == 1 then (1 : ℤ) else 0) *
      (if k-i == 1 then 1 else 0)) (m+1) = if k-1 = 1 then 1 else 0 := by
    induction m with
    | zero => simp [sumNatInt]
    | succ m ih => rw [sumNatInt, ih]; simp
  erw [show n+1-n = 1 by omega]
  cases k with
  | zero => simp [sumNatInt]
  | succ k => rw [t]; simp

lemma proper (n : ℕ) (b : (dirLimRing D).Carrier) :
    (dirLimIn D (n+1)).toFun zpolyVar ≠
    (dirLimRing D).mul b ((dirLimIn D n).toFun zpolyVar) := by
  refine Quot.inductionOn b fun p => ?_
  intro e
  have u := D.le_ub_left p.1 n
  have v := D.le_ub_right p.1 n
  obtain ⟨k,h,g,t⟩ := stage D (i := n+1) (j := D.ub p.1 n) zpolyVar
    ((D.ring _).mul ((D.trans u).toFun p.2) ((D.trans v).toFun zpolyVar)) e
  erw [(D.trans g).map_mul,D.trans_comp,D.trans_comp] at t
  change ℕ at k
  let m : ℕ := 2^(k-(n+1))
  have hk : n+1 ≤ k := h
  have hm : m < 2^(k-n) := by
    rw [show (k : ℕ)-n = k-(n+1)+1 by omega,pow_succ]
    have hp : 0 < m := Nat.pow_pos (by decide)
    change m < m * 2
    omega
  let f := (D.trans (D.le_trans u g)).toFun p.2
  let y := (D.trans (D.le_trans v g)).toFun zpolyVar
  have z (i : ℕ) : y.val (m-i) = 0 := by
    unfold y
    erw [coeff,if_neg (ne_of_lt (lt_of_le_of_lt (Nat.sub_le m i) hm))]
  have zero (r : ℕ) : sumNatInt (fun i => f.val i * y.val (m-i)) r = 0 := by
    induction r with
    | zero => rw [sumNatInt,z,mul_zero]
    | succ r ih => rw [sumNatInt,ih,z,mul_zero,add_zero]
  have w := congrArg (fun x : ZPoly => x.val m) t
  change ((D.trans h).toFun zpolyVar).val m = sumNatInt (fun i => f.val i * y.val (m-i)) m at w
  erw [coeff,if_pos rfl,zero] at w
  contradiction

end DirectProof
open DirectProof

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_219403.main := by
  refine ⟨?_,⟨fun _ => cmp,?_,fun _ => slope,?_,?_⟩,⟨?_,?_,?_⟩,
    ⟨square,fun n ⟨b,h⟩ => proper n b h,bundles,?_,fun a b h s => h ((bundles a b).1.mp s)⟩⟩
  · intro S
    refine ⟨fun _ _ => compat S,?_,?_⟩
    · intro C f h
      let F : (dirLimRing S).Carrier → C.Carrier :=
        Quot.lift (fun p => (f p.1).toFun p.2) (by
          rintro p q ⟨k,a,b,e⟩
          exact (h _ _ a _).symm.trans ((congrArg (f k).toFun e).trans (h _ _ b _)))
      refine ⟨⟨F,(f S.i0).map_zero,(f S.i0).map_one,?_,?_⟩,
        fun _ _ => rfl,fun _ g z => Quot.inductionOn z fun p => g p.1 p.2⟩
      · intro x y
        refine Quot.inductionOn x fun p => Quot.inductionOn y fun q => ?_
        exact ((f _).map_add _ _).trans (congrArg₂ C.add
          (h _ _ (S.le_ub_left _ _) p.2) (h _ _ (S.le_ub_right _ _) q.2))
      · intro x y
        refine Quot.inductionOn x fun p => Quot.inductionOn y fun q => ?_
        exact ((f _).map_mul _ _).trans (congrArg₂ C.mul
          (h _ _ (S.le_ub_left _ _) p.2) (h _ _ (S.le_ub_right _ _) q.2))
    · rintro Q ⟨z,o,a,n,m,p⟩
      refine ⟨?_,?_,?_⟩
      · intro i
        unfold IsPrimeIdeal pullbackIdeal
        simp only [OMA.S_mo_219403.RingHom.map_zero,OMA.S_mo_219403.RingHom.map_one,OMA.S_mo_219403.RingHom.map_add,negMap,OMA.S_mo_219403.RingHom.map_mul]
        exact ⟨z,o,fun _ _ => a _ _,fun _ => n _,fun _ _ => m _ _,fun _ _ => p _ _⟩
      · intro x y hy
        obtain ⟨i,u,v,rfl,rfl⟩ := pairLift S x y
        exact ⟨i,u,v,rfl,rfl,hy⟩
      · intro i x s y t
        simp only [pullbackIdeal,OMA.S_mo_219403.RingHom.map_add,negMap,OMA.S_mo_219403.RingHom.map_mul,compat]
        exact ⟨fun h => ⟨i,S.le_refl _,h⟩,fun ⟨_,_,h⟩ => h⟩
  · intro d P Q R
    refine ⟨⟨0,fun _ _ => le_rfl⟩,?_,?_⟩
    · rintro ⟨N,h⟩ ⟨M,g⟩
      refine ⟨max N M,fun m hm => ?_⟩
      apply le_of_mul_le_mul_left _ Q.lead_pos
      have u := mul_le_mul_of_nonneg_left (h m (by omega)) R.lead_pos.le
      have v := mul_le_mul_of_nonneg_left (g m (by omega)) P.lead_pos.le
      linear_combination u + v
    · rw [cmp,cmp]
      exact (compareAux (P.coeffs (Fin.last _)) (Q.coeffs (Fin.last _)) d P.coeffs Q.coeffs).2
  · exact fun _ C _ _ h => transport C h giesekerLe
  · exact fun _ C _ _ h => transport C h slopeLe
  · intro d M S F G h e
    let i := S.i0
    refine ⟨M.flat_of_iso (e i) (M.flat_pullback _ _ (h i).1),?_⟩
    intro K k t
    exact transport (M.geomFiber K) ((M.geomFiber K).iso_trans
      ((M.geomFiber K).iso_symm (M.fiber_pullback _ t (G i))) (M.fiber_iso t (e i)))
      giesekerLe ((h i).2 K k _)
  · intro d M S F G h e
    let i := S.i0
    refine ⟨M.flat_of_iso (e i) (M.flat_pullback _ _ (h i).1),?_⟩
    intro K k t
    exact transport (M.geomFiber K) ((M.geomFiber K).iso_trans
      ((M.geomFiber K).iso_symm (M.fiber_pullback _ t (G i))) (M.fiber_iso t (e i)))
      slopeLe ((h i).2 K k _)
  · intro S Q _ L h
    obtain ⟨i,T,rfl⟩ := listLift S L
    refine ⟨i,T,(List.length_map _).symm,?_,rfl⟩
    intro q hq
    exact h _ (List.mem_map_of_mem hq)
  · intro a
    exact ⟨⟨trivial,fun _ _ _ => (bundles a a).1.mpr rfl⟩,
      ⟨trivial,fun _ _ _ => (bundles a a).2.mpr rfl⟩⟩
