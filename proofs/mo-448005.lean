import OMAStatements.S_mo_448005
import Mathlib.Tactic

open OMA.S_mo_448005
namespace Bridge
variable {G D : List Form} {a b : Form} {W : Type} {M : KripkeModel W} {w v : W}

lemma persist (e : M.le w v) (h : Forces M w a) : Forces M v a := by
  induction a with
  | var p => exact M.val_mono _ _ e p h
  | bot => exact h
  | and a b i j => exact ⟨i h.1, j h.2⟩
  | or a b i j => exact Or.imp i j h
  | imp a b i j => exact fun u f => h u (M.le_trans _ _ _ e f)

lemma extend {P : Form → Prop} (x : P a) (h : ∀ t ∈ G, P t) :
    ∀ t ∈ a :: G, P t := by
  simpa using And.intro x h

lemma sound (d : IPCProv G a) : ∀ (W : Type) (M : KripkeModel W) (w : W),
    (∀ t ∈ G, Forces M w t) → Forces M w a := by
  induction d <;> intro W M w h
  case ax x => exact h _ x
  case botE _ i => exact False.elim (i W M w h)
  case andI _ _ i j => exact ⟨i W M w h, j W M w h⟩
  case andEL _ i => exact (i W M w h).1
  case andER _ i => exact (i W M w h).2
  case orIL _ i => exact Or.inl (i W M w h)
  case orIR _ i => exact Or.inr (i W M w h)
  case orE _ _ _ i j k =>
    rcases i W M w h with x | x
    · exact j W M w (extend x h)
    · exact k W M w (extend x h)
  case impI _ i =>
    exact fun v e x => i W M v (extend x (fun t m => persist e (h t m)))
  case impE _ _ i j => exact i W M w h w (M.le_refl w) (j W M w h)

lemma liftSub (s : G ⊆ D) : a :: G ⊆ a :: D :=
  List.cons_subset_cons _ s

lemma weak (d : IPCProv G a) (s : G ⊆ D) : IPCProv D a := by
  induction d generalizing D with
  | ax h => exact .ax (s h)
  | botE _ i => exact .botE (i s)
  | andI _ _ i j => exact .andI (i s) (j s)
  | andEL _ i => exact .andEL (i s)
  | andER _ i => exact .andER (i s)
  | orIL _ i => exact .orIL (i s)
  | orIR _ i => exact .orIR (i s)
  | orE _ _ _ i j k => exact .orE (i s) (j (liftSub s)) (k (liftSub s))
  | impI _ i => exact .impI (i (liftSub s))
  | impE _ _ i j => exact .impE (i s) (j s)

def Sat (L G : List Form) (b : Form) :=
  ∀ a ∈ L, IPCProv G a ∨ IPCProv (a :: G) b

lemma saturate (L : List Form) (h : ¬ IPCProv G b) :
    ∃ D, G ⊆ D ∧ ¬ IPCProv D b ∧ Sat L D b := by
  induction L generalizing G with
  | nil => exact ⟨G, List.Subset.refl _, h, by simp [Sat]⟩
  | cons a L i =>
    by_cases x : IPCProv (a :: G) b
    · obtain ⟨D,s,y,z⟩ := i h
      exact ⟨D,s,y,extend (.inr (weak x (liftSub s))) z⟩
    · obtain ⟨D,s,y,z⟩ := i x
      exact ⟨D,fun _ m => s (List.mem_cons_of_mem _ m),y,
        extend (.inl (.ax (s (by simp)))) z⟩

def Prime (L G : List Form) :=
  (¬ IPCProv G .bot) ∧ ∀ a ∈ L, ∀ b ∈ L, IPCProv G (.or a b) → IPCProv G a ∨ IPCProv G b

lemma primeExt (L : List Form) (h : ¬ IPCProv G b) :
    ∃ D, G ⊆ D ∧ ¬ IPCProv D b ∧ Prime L D := by
  obtain ⟨D,s,y,z⟩ := saturate L h
  refine ⟨D,s,y,fun p => y (.botE p),fun a m c n d => ?_⟩
  rcases z a m with p | p
  · exact .inl p
  rcases z c n with q | q
  · exact .inr q
  exact False.elim (y (.orE d p q))

def model (L : List Form) : KripkeModel {G // Prime L G} where
  le x y := x.val ⊆ y.val
  le_refl _ := List.Subset.refl _
  le_trans _ _ _ s t := fun _ h => t (s h)
  val x p := IPCProv x.val (.var p)
  val_mono _ _ s _ d := weak d s

def sub : Form → List Form
  | .var p => [.var p]
  | .bot => [.bot]
  | .and a b => .and a b :: (sub a ++ sub b)
  | .or a b => .or a b :: (sub a ++ sub b)
  | .imp a b => .imp a b :: (sub a ++ sub b)

lemma selfSub (a : Form) : a ∈ sub a := by cases a <;> simp [sub]

lemma truth {L : List Form} (x : {G // Prime L G}) (s : sub a ⊆ L) :
    Forces (model L) x a ↔ IPCProv x.val a := by
  induction a generalizing x with
  | var p => rfl
  | bot => exact iff_of_false id x.property.1
  | and a b i j | or a b i j | imp a b i j =>
    have u : sub a ⊆ L := fun _ m => s (by simp [sub,m])
    have v : sub b ⊆ L := fun _ m => s (by simp [sub,m])
    rw [Forces]
    first
    | rw [i x u,j x v]
      exact ⟨fun h => .andI h.1 h.2, fun d => ⟨.andEL d,.andER d⟩⟩
    | rw [i x u,j x v]
      exact ⟨fun h => h.elim IPCProv.orIL IPCProv.orIR,
        x.property.2 a (u (selfSub a)) b (v (selfSub b))⟩
    | constructor
      · intro h
        apply IPCProv.impI
        by_contra n
        obtain ⟨D,t,r,p⟩ := primeExt L n
        let y : {G // Prime L G} := ⟨D,p⟩
        exact r ((j y v).mp (h y (fun _ m => t (List.mem_cons_of_mem _ m))
          ((i y u).mpr (.ax (t (by simp))))))
      · exact fun d y e h => (j y v).mpr (.impE (weak d e) ((i y u).mp h))

lemma complete (h : ∀ (W : Type) (M : KripkeModel W) (w : W),
    (∀ t ∈ G, Forces M w t) → Forces M w a) : IPCProv G a := by
  by_contra n
  let L := sub a ++ G.flatMap sub
  obtain ⟨D,s,r,p⟩ := primeExt L n
  let x : {G // Prime L G} := ⟨D,p⟩
  apply r
  apply (truth x (a := a) (fun _ m => by simp [L,m])).mp
  apply h
  intro t m
  apply (truth x (a := t) ?_).mpr (.ax (s m))
  exact fun _ k => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,m,k⟩)

def evalF (f : Nat → Prop) : Form → Prop
  | .var p => f p
  | .bot => False
  | .and a b => evalF f a ∧ evalF f b
  | .or a b => evalF f a ∨ evalF f b
  | .imp a b => evalF f a → evalF f b

lemma classicalSound (f : Nat → Prop) (d : CPCProv G a) :
    (∀ t ∈ G, evalF f t) → evalF f a := by
  induction d <;> intro h
  case ax x => exact h _ x
  case dne _ i => exact Classical.byContradiction (i h)
  case andI _ _ i j => exact ⟨i h,j h⟩
  case andEL _ i => exact (i h).1
  case andER _ i => exact (i h).2
  case orIL _ i => exact Or.inl (i h)
  case orIR _ i => exact Or.inr (i h)
  case orE _ _ _ i j k =>
    rcases i h with x | x
    · exact j (extend x h)
    · exact k (extend x h)
  case impI _ i => exact fun x => i (extend x h)
  case impE _ _ i j => exact i h (j h)

def Fixed (M : KripkeModel W) (w : W) (a : Form) (P : Prop) :=
  ∀ v, M.le w v → (Forces M v a ↔ P)

lemma fixedImp {P Q : Prop} (x : Fixed M w a P) (y : Fixed M w b Q) :
    Fixed M w (.imp a b) (P → Q) := by
  intro v e
  constructor
  · exact fun h p => (y v e).mp (h v (M.le_refl v) ((x v e).mpr p))
  · intro h u r k
    have t := M.le_trans _ _ _ e r
    exact (y u t).mpr (h ((x u t).mp k))

lemma fixedNeg {P : Prop} (x : Fixed M w a P) : Fixed M w a.neg (¬ P) :=
  fixedImp x (b := .bot) (Q := False) (fun _ _ => Iff.rfl)

lemma fixedAnd {P Q : Prop} (x : Fixed M w a P) (y : Fixed M w b Q) :
    Fixed M w (.and a b) (P ∧ Q) :=
  fun v e => and_congr (x v e) (y v e)

def Ready (M : KripkeModel W) (w : W) (a : Form) :=
  ∀ v, M.le w v → Fixed M v a (evalF (M.val v) a) ∧
    Fixed M v (negTrans a) (evalF (M.val v) a)

lemma settle (M : KripkeModel W) (w : W) (a : Form) :
    ∃ v, M.le w v ∧ Ready M v a := by
  induction a generalizing w with
  | var p =>
    obtain ⟨u,e,k⟩ : ∃ u, M.le w u ∧ ∀ v, M.le u v → ∀ t, M.le v t →
        (M.val t p ↔ M.val v p) := by
      by_cases h : ∃ u, M.le w u ∧ M.val u p
      · obtain ⟨u,e,x⟩ := h
        exact ⟨u,e,fun v r t s => ⟨fun _ => M.val_mono _ _ r p x,M.val_mono _ _ s p⟩⟩
      · exact ⟨w,M.le_refl _,fun v r t s =>
          ⟨fun x => False.elim (h ⟨t,M.le_trans _ _ _ r s,x⟩),M.val_mono _ _ s p⟩⟩
    refine ⟨u,e,fun v r => ?_⟩
    have x : Fixed M v (.var p) (M.val v p) := k v r
    exact ⟨x,fun t s => (fixedNeg (fixedNeg x) t s).trans not_not⟩
  | bot => exact ⟨w,M.le_refl _,fun _ _ => ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  | and a b i j | or a b i j | imp a b i j =>
    obtain ⟨u,e,x⟩ := i w
    obtain ⟨v,r,y⟩ := j u
    refine ⟨v,M.le_trans _ _ _ e r,fun t s => ?_⟩
    obtain ⟨xa,xn⟩ := x t (M.le_trans _ _ _ r s)
    obtain ⟨ya,yn⟩ := y t s
    simp only [negTrans,evalF]
    first
    | exact ⟨fixedAnd xa ya,fixedAnd xn yn⟩
    | exact ⟨fixedImp xa ya,fixedImp xn yn⟩
    | refine ⟨fun z l => or_congr (xa z l) (ya z l),fun z l => ?_⟩
      apply (fixedNeg (fixedAnd (fixedNeg xn) (fixedNeg yn)) z l).trans
      tauto

lemma settleList (M : KripkeModel W) (w : W) (G : List Form) :
    ∃ v, M.le w v ∧ ∀ a ∈ G, Ready M v a := by
  induction G generalizing w with
  | nil => exact ⟨w,M.le_refl _,by simp⟩
  | cons a G i =>
    obtain ⟨u,e,x⟩ := settle M w a
    obtain ⟨v,r,y⟩ := i u
    refine ⟨v,M.le_trans _ _ _ e r,?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨fun t s => x t (M.le_trans _ _ _ r s),y⟩

def Dense (M : KripkeModel W) (w : W) (a : Form) :=
  ∀ v, M.le w v → ∃ t, M.le v t ∧ Forces M t a

lemma stableNeg (h : Dense M w a.neg) : Forces M w a.neg := by
  intro v e x
  obtain ⟨t,r,k⟩ := h v e
  exact k t (M.le_refl t) (persist r x)

lemma stable (a : Form) (h : Dense M w (negTrans a)) : Forces M w (negTrans a) := by
  induction a generalizing w with
  | var p => exact stableNeg (a := (Form.var p).neg) h
  | bot =>
    obtain ⟨_,_,k⟩ := h w (M.le_refl _)
    exact k
  | or a b i j => exact stableNeg (a := .and (negTrans a).neg (negTrans b).neg) h
  | and a b i j =>
    simp only [negTrans] at *
    constructor
    · apply i
      intro v e
      obtain ⟨t,r,k⟩ := h v e
      exact ⟨t,r,k.1⟩
    · apply j
      intro v e
      obtain ⟨t,r,k⟩ := h v e
      exact ⟨t,r,k.2⟩
  | imp a b i j =>
    intro v e x
    apply j
    intro u r
    obtain ⟨t,s,k⟩ := h u (M.le_trans _ _ _ e r)
    exact ⟨t,s,k t (M.le_refl _) (persist (M.le_trans _ _ _ r s) x)⟩

lemma transfer (d : CPCProv G a) (f : Form → Form)
    (hf : ∀ t, f t = t ∨ f t = negTrans t)
    (h : ∀ t ∈ G.map f, Forces M w t) : Dense M w (f a) := by
  intro v e
  obtain ⟨u,r,k⟩ := settleList M v (a :: G)
  have eqv (t) (m : t ∈ a :: G) : Forces M u (f t) ↔ evalF (M.val u) t := by
    obtain ⟨x,y⟩ := k t m u (M.le_refl _)
    rcases hf t with q | q
    · rw [q]
      exact x u (M.le_refl _)
    · rw [q]
      exact y u (M.le_refl _)
  refine ⟨u,r,(eqv a (by simp)).mpr (classicalSound _ d ?_)⟩
  intro t m
  exact (eqv t (List.mem_cons_of_mem _ m)).mp
    (persist (M.le_trans _ _ _ e r) (h _ (List.mem_map_of_mem m)))

lemma embed (d : IPCProv G a) (s : G ⊆ D) : CPCProv D a := by
  induction d generalizing D with
  | ax h => exact .ax (s h)
  | botE _ i => exact .dne (.impI (i (fun _ m => List.mem_cons_of_mem _ (s m))))
  | andI _ _ i j => exact .andI (i s) (j s)
  | andEL _ i => exact .andEL (i s)
  | andER _ i => exact .andER (i s)
  | orIL _ i => exact .orIL (i s)
  | orIR _ i => exact .orIR (i s)
  | orE _ _ _ i j k => exact .orE (i s) (j (liftSub s)) (k (liftSub s))
  | impI _ i => exact .impI (i (liftSub s))
  | impE _ _ i j => exact .impE (i s) (j s)

lemma explode (a : Form) (h : IPCProv G b) : IPCProv G (aTrans b a) := by
  induction a generalizing G with
  | var p => exact .orIR h
  | bot => exact h
  | and a c i j => exact .andI (i h) (j h)
  | or a c i j => exact .orIL (i h)
  | imp a c i j => exact .impI (j (weak h (fun _ m => List.mem_cons_of_mem _ m)))

lemma friedman (b : Form) (d : IPCProv G a) : IPCProv (G.map (aTrans b)) (aTrans b a) := by
  induction d with
  | ax h => exact .ax (List.mem_map_of_mem h)
  | botE _ i => exact explode _ i
  | andI _ _ i j => exact .andI i j
  | andEL _ i => exact .andEL i
  | andER _ i => exact .andER i
  | orIL _ i => exact .orIL i
  | orIR _ i => exact .orIR i
  | orE _ _ _ i j k => exact .orE i j k
  | impI _ i => exact .impI i
  | impE _ _ i j => exact .impE i j

lemma denseId (d : CPCProv G a) (h : ∀ t ∈ G, Forces M w t) : Dense M w a :=
  transfer d id (fun _ => .inl rfl) (by simpa using h)

end Bridge

open Bridge

theorem OMA.solution : type_of% @OMA.S_mo_448005.main := by
  refine ⟨fun _ _ => ⟨sound,complete⟩,?_,?_,?_,fun b _ _ => friedman b⟩
  · intro G a d
    apply complete
    intro W M w h
    exact stable a (transfer d negTrans (fun _ => .inr rfl) h)
  · intro a
    constructor
    · intro d
      apply complete
      intro W M w h v e x
      obtain ⟨t,r,k⟩ := denseId d h v e
      exact x t r k
    · exact fun d => .dne (embed d (List.Subset.refl _))
  · intro G
    constructor
    · intro d
      apply complete
      intro W M w h
      obtain ⟨t,r,k⟩ := denseId d h w (M.le_refl _)
      exact k
    · exact fun d => embed d (List.Subset.refl _)
