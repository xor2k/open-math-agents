import OMAStatements.S_mo_223309
import Mathlib

open OMA.S_mo_223309
namespace Stair
variable {R : Type} [CommRing R] {N : ℕ} (K : DoubleComplex R N)
variable {p t u : ℤ} {q : ℕ}

lemma ca (e : p = t) (x y : K.obj p q) :
    castObj K e rfl (x+y) = castObj K e rfl x + castObj K e rfl y := by subst t; rfl
lemma cs (e : p = t) (x y : K.obj p q) :
    castObj K e rfl (x-y) = castObj K e rfl x - castObj K e rfl y := by subst t; rfl
lemma cm (e : p = t) (a : R) (x : K.obj p q) :
    castObj K e rfl (a • x) = a • castObj K e rfl x := by subst t; rfl
lemma cz (e : p = t) (a : ℤ) (x : K.obj p q) :
    castObj K e rfl (a • x) = a • castObj K e rfl x := by subst t; rfl
lemma c0 (e : p = t) : castObj K e rfl (0 : K.obj p q) = 0 := by subst t; rfl
lemma cc (e : p = t) (f : t = u) (x : K.obj p q) :
    castObj K f rfl (castObj K e rfl x) = castObj K (e.trans f) rfl x := by
  subst t u; rfl
lemma cr (x : K.obj p q) : castObj K rfl rfl x = x := rfl
lemma ch (e : p = t) (x : K.obj p q) :
    K.d_h t q (castObj K e rfl x) =
    castObj K (congrArg (· + 1) e) rfl (K.d_h p q x) := by subst t; rfl
lemma cv (e : p = t) (x : K.obj p q) :
    K.d_v t q (castObj K e rfl x) =
    castObj K e rfl (K.d_v p q x) := by subst t; rfl

abbrev F (r : ℤ) (i : ℕ) := K.obj (r-i) i
def H (r : ℤ) (i : ℕ) (x : F K r i) : F K (r+1) i :=
  (-1 : ℤ)^i • castObj K (by omega : r-i+1=r+1-i) rfl (K.d_h _ _ x)
def V (r : ℤ) (i : ℕ) (x : F K r i) : F K (r+1) (i+1) :=
  castObj K (by omega : r-i=r+1-↑(i+1 : ℕ)) rfl (K.d_v _ _ x)

variable (r : ℤ)
lemma d0 (x : Tot K r) : dTot K r x ⟨0,by omega⟩ = H K r 0 (x ⟨0,by omega⟩) := by
  simp only [H,pow_zero,one_smul]; rfl
lemma ds (x : Tot K r) (i : ℕ) (hi : i < N) :
    dTot K r x ⟨i+1,by omega⟩ =
    H K r (i+1) (x ⟨i+1,by omega⟩) + V K r i (x ⟨i,by omega⟩) := by
  simp [dTot,H,V]
lemma hh (i : ℕ) (x : F K r i) : H K (r+1) i (H K r i x) = 0 := by
  have h : K.d_h _ _ (K.d_h _ _ x) = 0 := K.d_h_sq _ _ x
  simp only [H,map_zsmul,ch,h,c0,smul_zero]
lemma vv (i : ℕ) (x : F K r i) : V K (r+1) (i+1) (V K r i x) = 0 := by
  have h : K.d_v _ _ (K.d_v _ _ x) = 0 := K.d_v_sq _ _ x
  simp only [V,cv,h,c0]
lemma hv (i : ℕ) (x : F K r i) :
    H K (r+1) (i+1) (V K r i x) + V K (r+1) i (H K r i x) = 0 := by
  simp only [H,V,ch,cv,map_zsmul,cz,cc,K.comm,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

lemma sq (x : Tot K r) : dTot K (r+1) (dTot K r x) = 0 := by
  funext j
  rcases j with ⟨_|i,h⟩
  · exact (d0 K _ _).trans (by rw [d0]; exact hh K r 0 _)
  change dTot _ _ _ _ = 0
  rw [ds K _ _ i (by omega),ds K _ _ i (by omega)]
  have ha (a b : F K (r+1) (i+1)) :
      H K (r+1) (i+1) (a+b) = H K (r+1) (i+1) a + H K (r+1) (i+1) b := by
    simp only [H,map_add,ca,smul_add]
  rw [ha,hh,zero_add]
  cases i with
  | zero =>
    change _ + V K _ 0 (dTot K r x ⟨0,by omega⟩) = 0
    rw [d0]; exact hv K r 0 _
  | succ i =>
    have va (a b : F K (r+1) (i+1)) :
        V K (r+1) (i+1) (a+b) = V K (r+1) (i+1) a + V K (r+1) (i+1) b := by
      simp only [V,map_add,ca]
    rw [ds K _ _ i (by omega),va,vv,add_zero,hv]

lemma subD (x y : Tot K r) : dTot K r (x-y) = dTot K r x - dTot K r y := by
  funext j
  rcases j with ⟨_|i,h⟩
  · simp only [d0,H,Pi.sub_apply,map_sub,cs,smul_sub]
  simp only [Pi.sub_apply,ds K r _ i (by omega),H,V,map_sub,cs,smul_sub]
  abel

lemma lin (a b : R) (x y : Tot K r) :
    dTot K r (a • x + b • y) = a • dTot K r x + b • dTot K r y := by
  funext j
  rcases j with ⟨_|i,h⟩
  · simp only [d0,H,Pi.add_apply,Pi.smul_apply,map_add,map_smul,ca,cm,pow_zero,one_smul]
  simp only [Pi.add_apply,Pi.smul_apply,ds K r _ i (by omega),H,V,map_add,map_smul,ca,cm,
    smul_add,smul_comm ((-1 : ℤ)^(i+1)) a,smul_comm ((-1 : ℤ)^(i+1)) b]
  abel

abbrev top (x : Tot K r) := x ⟨N,by omega⟩
def Low (x : Tot K r) := ∀ j : Fin (N+1), 0 < j.val → x j = 0

lemma lower (vc : VerticalConcentrated K) (m : ℕ) (hm : m < N)
    (x : Tot K (r+1)) (dx : Low K _ (dTot K _ x))
    (hx : ∀ j : Fin (N+1), m < j.val → x j = 0) :
    ∃ y : Tot K r, top K r y = 0 ∧ Low K _ (x - dTot K r y) := by
  induction m generalizing x with
  | zero =>
    refine ⟨0,rfl,?_⟩
    have e : dTot K r 0 = 0 := by
      simpa using subD K r 0 0
    rw [e,sub_zero]
    exact hx
  | succ i ih =>
    have h := dx ⟨i+1+1,by omega⟩ (by simp)
    rw [ds K _ _ (i+1) hm,hx _ (by simp)] at h
    have van {a b : ℤ} (e : a = b) {j : ℕ} (v : K.obj a j)
        (eq : castObj K e rfl v = 0) : v = 0 := by subst b; exact eq
    simp only [H,V,map_zero,c0,smul_zero,zero_add] at h
    obtain ⟨u,hu⟩ := vc _ (i+1) (by omega) hm _ (van _ _ h)
    change K.d_v _ i u = x ⟨i+1,by omega⟩ at hu
    let y : Tot K r := Function.update (0 : Tot K r) ⟨i,by omega⟩
      (castObj K (by omega : r+1-↑(i+1 : ℕ)=r-i) rfl u)
    have yz (j : Fin (N+1)) (hj : i < j.val) : y j = 0 :=
      Function.update_of_ne (by intro e; subst j; simp at hj) _ _
    have hy : V K r i (y ⟨i,by omega⟩) = x ⟨i+1,by omega⟩ := by
      simp only [y,Function.update_self,V,cv,cc,cr,hu]
    have dy : dTot K _ (x - dTot K r y) = dTot K _ x := by rw [subD,sq,sub_zero]
    obtain ⟨z,hz,hlo⟩ := ih (by omega) (x - dTot K r y) (dy.symm ▸ dx) (by
      rintro ⟨_|j,hj⟩ he
      · simp at he
      change i < j+1 at he
      rw [Pi.sub_apply,ds K _ _ j (by omega),yz _ he]
      simp only [H,map_zero,c0,smul_zero,zero_add]
      by_cases e : i = j
      · subst j; rw [hy,sub_self]
      rw [hx _ (by change i+1 < j+1; omega),yz _ (by change i < j; omega)]
      simp only [V,map_zero,c0,sub_self])
    refine ⟨y+z,?_,?_⟩
    · unfold top at *
      rw [Pi.add_apply,yz _ (by exact Nat.lt_trans (Nat.lt_succ_self i) hm),hz,zero_add]
    have ad : dTot K r (y+z) = dTot K r y + dTot K r z := by
      simpa using lin K r 1 1 y z
    rw [ad,← sub_sub]
    exact hlo

lemma reduceRows (hn : 1 ≤ N) (vc : VerticalConcentrated K)
    (x : Tot K (r+1)) (dx : Low K _ (dTot K _ x))
    (y : Tot K r) (hy : top K _ (dTot K r y) = top K _ x) :
    ∃ z : Tot K r, top K r z = top K r y ∧ Low K _ (x - dTot K r z) := by
  obtain ⟨z,hz,hl⟩ := lower K r vc (N-1) (by omega) (x-dTot K r y)
    (by rw [subD,sq,sub_zero]; exact dx) (by
      intro j hj
      have e : j = ⟨N,Nat.lt_succ_self N⟩ := Fin.ext (by simp; omega)
      subst j
      unfold top at hy
      rw [Pi.sub_apply,hy,sub_self])
  refine ⟨y+z,by unfold top at *; rw [Pi.add_apply,hz,add_zero],?_⟩
  have ad : dTot K r (y+z) = dTot K r y + dTot K r z := by
    simpa using lin K r 1 1 y z
  rw [ad,← sub_sub]
  exact hl

def bot (x : Tot K r) : K.obj r 0 :=
  castObj K (by omega : r-↑(0:ℕ)=r) rfl (x ⟨0,by omega⟩)
lemma lowEq (x : Tot K r) (h : Low K r x) : x = embedBot K r (bot K r x) := by
  funext j
  rcases j with ⟨_|i,hj⟩
  · simp only [embedBot,dif_pos rfl,bot,cc,cr]
  · rw [h _ (by simp)]
    simp [embedBot]

lemma botD (x : Tot K r) : bot K _ (dTot K r x) = K.d_h r 0 (bot K r x) := by
  simp only [bot,d0,H,pow_zero,one_smul,ch,cc]

lemma botV (hn : 1 ≤ N) (x : Tot K r) (h : Low K r x)
    (hd : Low K _ (dTot K r x)) : K.d_v r 0 (bot K r x) = 0 := by
  have e := hd ⟨0+1,by omega⟩ (by simp)
  rw [ds K _ _ 0 hn,h _ (by simp)] at e
  simp only [H,V,map_zero,c0,smul_zero,zero_add] at e
  have f := congrArg (castObj K (by omega : r+1-↑(0+1:ℕ)=r) rfl) e
  simp only [cc,c0] at f
  simp only [bot,cv]
  exact f

lemma botCycle (hn : 1 ≤ N) (x : Tot K r) (h : Low K r x)
    (hd : dTot K r x = 0) : IsE2BotCocycle K r (bot K r x) := by
  refine ⟨botV K r hn x h (by rw [hd]; intro j _; rfl),?_⟩
  rw [← botD,hd]
  exact c0 K _

lemma embD (b : K.obj r 0) (hb : K.d_v r 0 b = 0) :
    dTot K r (embedBot K r b) = embedBot K _ (K.d_h r 0 b) := by
  funext j
  rcases j with ⟨_|i,h⟩
  · simp only [d0,H,pow_zero,one_smul,embedBot,dif_pos trivial,ch,cc]
  rw [ds K _ _ i (by omega)]
  cases i <;> simp [embedBot,H,V,cv,hb,c0]

lemma pair (n : ℕ) (L : DoubleComplex R (n+1)) (v : F L r (n+1)) (u : F L r n) :
    ∃ y : Tot L r, top L r y = v ∧
      top L _ (dTot L r y) = H L r (n+1) v + V L r n u := by
  let y : Tot L r := Function.update (Function.update (0 : Tot L r)
    ⟨n,by omega⟩ u) ⟨n+1,by omega⟩ v
  refine ⟨y,Function.update_self ..,?_⟩
  unfold top
  rw [ds L _ _ n (by omega)]
  simp [y,Function.update_of_ne]

lemma boundary (hn : 1 ≤ N) (x : Tot K (r+1)) :
    IsE2TopCoboundary K hn (r+1-N) (top K _ x) ↔
      ∃ y : Tot K r, top K _ (dTot K r y) = top K _ x := by
  cases N with
  | zero => omega
  | succ n =>
    let s := (-1 : ℤ)^(n+1)
    have ss : s*s = 1 := by rw [← mul_pow]; simp
    constructor
    · rintro ⟨u,v,e⟩
      obtain ⟨y,_,hy⟩ := pair r n K
        (s • castObj K (by omega : r+1-↑(n+1:ℕ)-1=r-↑(n+1:ℕ)) rfl v)
        (castObj K (by omega : r+1-↑(n+1:ℕ)=r-n) rfl u)
      refine ⟨y,?_⟩
      rw [hy,e,add_comm (G := K.obj (r+1-↑(n+1:ℕ)) (n+1))]
      simp only [H,V,cv,ch,map_zsmul,cz,cc,cr,smul_smul,show (-1:ℤ)^(n+1)*s=1 from ss,one_smul]
      rfl
    · rintro ⟨y,hy⟩
      refine ⟨castObj K (by omega : r-n=r+1-↑(n+1:ℕ)) rfl (y ⟨n,by omega⟩),
        s • castObj K (by omega : r-↑(n+1:ℕ)=r+1-↑(n+1:ℕ)-1) rfl (top K r y),?_⟩
      rw [← hy,add_comm (G := K.obj (r+1-↑(n+1:ℕ)) (n+1))]
      unfold top
      rw [ds K _ _ n (by omega)]
      simp only [H,V,cv,ch,map_zsmul,cz,cc,cr,s]
      rfl

lemma clearTop (hn : 1 ≤ N) (vc : VerticalConcentrated K)
    (x : Tot K r) (dx : Low K _ (dTot K r x))
    (ht : IsE2TopCoboundary K hn (r-N) (top K r x)) :
    ∃ b : Tot K r, Low K r b ∧ dTot K r b = dTot K r x ∧
      ∃ y : Tot K (r-1), x-b = castTot K (by omega : r-1+1=r) (dTot K _ y) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℤ, r = t+1 := ⟨r-1,by omega⟩
  obtain ⟨y,hy⟩ := (boundary K t hn x).mp ht
  obtain ⟨z,_,hz⟩ := reduceRows K t hn vc x dx y hy
  refine ⟨_,hz,by rw [subD,sq,sub_zero],?_⟩
  rw [sub_sub_cancel]
  suffices ∀ a : ℤ, ∀ e : a+1=t+1, ∃ y : Tot K a,
      dTot K t z = castTot K e (dTot K a y) from this _ (by omega : t+1-1+1=t+1)
  intro a e
  have : a = t := by omega
  subst a
  exact ⟨z,rfl⟩

lemma bc (w : K.obj (r+1) 0) : IsE2BotCoboundary K (r+1) w ↔
    ∃ b : K.obj r 0, K.d_v r 0 b = 0 ∧ w = K.d_h r 0 b := by
  unfold IsE2BotCoboundary
  suffices ∀ a : ℤ, ∀ e : a+1=r+1,
      (∃ b : K.obj a 0, K.d_v a 0 b = 0 ∧ w = castObj K e rfl (K.d_h a 0 b)) ↔
      ∃ b : K.obj r 0, K.d_v r 0 b = 0 ∧ w = K.d_h r 0 b from
    this _ (by omega : r+1-1+1=r+1)
  intro a e
  have : a = r := by omega
  subst a
  rfl

lemma tc (hn : 1 ≤ N) (e : p = t) (v : K.obj p N) :
    IsE2TopCoboundary K hn t (castObj K e rfl v) ↔ IsE2TopCoboundary K hn p v := by
  subst t; rfl

lemma indep (hn : 1 ≤ N) (vc : VerticalConcentrated K) (p : ℤ)
    (v v' : K.obj p N) (w w' : K.obj (p+N+1) 0)
    (h : IsStaircase K p v w) (h' : IsStaircase K p v' w')
    (ht : IsE2TopCoboundary K hn p (v-v')) : IsE2BotCoboundary K (p+N+1) (w-w') := by
  obtain ⟨x,rfl,hx,rfl⟩ := h
  obtain ⟨y,rfl,hy,rfl⟩ := h'
  rw [← cs,tc] at ht
  obtain ⟨b,hb,db,_⟩ := clearTop K _ hn vc (x-y) (by
    intro j hj
    rw [subD,Pi.sub_apply,hx j hj,hy j hj,sub_self]) ht
  apply (bc K _ _).mpr
  refine ⟨bot K _ b,botV K _ hn b hb (by
    rw [db,subD]
    intro j hj
    rw [Pi.sub_apply,hx j hj,hy j hj,sub_self]),?_⟩
  rw [← botD,db,subD]
  simp only [bot,Pi.sub_apply,cs]

lemma existsStair (hn : 1 ≤ N) (vc : VerticalConcentrated K) (p : ℤ)
    (v : K.obj p N) (h : IsE2TopCocycle K hn p v) :
    ∃ w, IsE2BotCocycle K (p+N+1) w ∧ IsStaircase K p v w := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨u,hu⟩ := h
    change K.d_v _ n u = K.d_h _ _ v at hu
    let a := p + ↑(n+1 : ℕ)
    obtain ⟨x,hx,dx⟩ := pair a n K
      (castObj K (by unfold a; omega : p=a-↑(n+1:ℕ)) rfl v) 0
    obtain ⟨y,hy,dy⟩ := pair a n K 0
      ((-1:ℤ)^(n+1) • castObj K (by unfold a; omega : p+1=a-n) rfl u)
    obtain ⟨z,hz,hl⟩ := reduceRows K a hn vc (dTot K a x)
      (by rw [sq]; intro j _; rfl) y (by
        rw [dx,dy]
        simp only [H,V,map_zero,c0,smul_zero,zero_add,add_zero,map_zsmul,cz,ch,cv,cc,hu])
    rw [← subD] at hl
    refine ⟨_,botCycle K _ hn _ hl (sq K _ _),x-z,?_,hl,rfl⟩
    change castObj K _ rfl (top K a x - top K a z) = v
    rw [hz,hy,sub_zero,hx,cc,cr]

lemma linearity (p : ℤ) (a b : R) (v v' : K.obj p N) (w w' : K.obj (p+N+1) 0)
    (h : IsStaircase K p v w) (h' : IsStaircase K p v' w') :
    IsStaircase K p (a • v + b • v') (a • w + b • w') := by
  obtain ⟨x,rfl,hx,rfl⟩ := h
  obtain ⟨y,rfl,hy,rfl⟩ := h'
  refine ⟨a • x + b • y,?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,ca,cm]
  · intro j hj
    simp only [lin,Pi.add_apply,Pi.smul_apply,hx j hj,hy j hj,smul_zero,add_zero]
  · simp only [lin,Pi.add_apply,Pi.smul_apply,ca,cm]

lemma liftStair (hn : 1 ≤ N) (vc : VerticalConcentrated K) (p : ℤ)
    (e : p+N=r) (v : K.obj p N) (w : K.obj (p+N+1) 0) (h : IsStaircase K p v w) :
    IsE2BotCoboundary K (p+N+1) w ↔
      ∃ x : Tot K r, dTot K r x = 0 ∧
        castObj K (by omega : r-N=p) rfl (top K r x) = v := by
  subst r
  constructor
  · intro hw
    obtain ⟨b,hb,rfl⟩ := (bc K _ _).mp hw
    obtain ⟨x,hx,hl,he⟩ := h
    refine ⟨x-embedBot K _ b,?_,?_⟩
    · rw [subD,embD K _ _ hb,sub_eq_zero]
      exact (lowEq K _ _ hl).trans (congrArg (embedBot K _) he)
    · unfold top
      rw [Pi.sub_apply]
      simpa only [embedBot,dif_neg (show N ≠ 0 by omega),sub_zero] using hx
  · rintro ⟨x,dx,hx⟩
    have st : IsStaircase K p v 0 := by
      refine ⟨x,hx,by rw [dx]; intro j _; rfl,?_⟩
      rw [dx]
      exact c0 K _
    have ht : IsE2TopCoboundary K hn p (v-v) := by
      refine ⟨0,0,?_⟩
      cases N with
      | zero => omega
      | succ n => simp only [map_zero,sub_self,c0,add_zero]
    simpa using indep K hn vc p v v w 0 h st ht

lemma middle (hn : 1 ≤ N) (vc : VerticalConcentrated K)
    (x : Tot K r) (dx : dTot K r x = 0) :
    IsE2TopCoboundary K hn (r-N) (top K r x) ↔
      ∃ (w : K.obj r 0) (y : Tot K (r-1)), IsE2BotCocycle K r w ∧
        x-embedBot K r w = castTot K (by omega : r-1+1=r) (dTot K _ y) := by
  constructor
  · intro ht
    obtain ⟨b,hb,db,y,hy⟩ := clearTop K r hn vc x (by rw [dx]; intro j _; rfl) ht
    exact ⟨_,y,botCycle K r hn b hb (db.trans dx),by rw [← lowEq K r b hb,hy]⟩
  · rintro ⟨w,y,_,hy⟩
    suffices ∀ t : ℤ, ∀ e : t+1=r, ∀ z : Tot K t,
        x-embedBot K r w = castTot K e (dTot K t z) →
        IsE2TopCoboundary K hn (r-N) (top K r x) from this _ _ y hy
    intro t e z hz
    subst r
    apply (boundary K t hn x).mpr
    change x-embedBot K _ w = dTot K t z at hz
    refine ⟨z,?_⟩
    rw [← hz]
    simp only [top,Pi.sub_apply,embedBot,dif_neg (show N ≠ 0 by omega),sub_zero]

lemma last (p t : ℤ) (e : t+1=r) (f : p+N+1=r) (w : K.obj r 0) :
    (∃ y : Tot K t, embedBot K r w = castTot K e (dTot K t y)) ↔
    ∃ (v : K.obj p N) (u : K.obj (p+N+1) 0),
      IsStaircase K p v u ∧ IsE2BotCoboundary K r (w - castObj K f rfl u) := by
  subst r
  have : t = p+N := by omega
  subst t
  constructor
  · rintro ⟨y,hy⟩
    change embedBot K _ w = dTot K _ y at hy
    refine ⟨_,w,⟨y,rfl,?_,?_⟩,?_⟩
    · intro j hj
      rw [← hy]
      simp [embedBot,ne_of_gt hj]
    · rw [← hy]
      simp only [embedBot,dif_pos trivial,cc,cr]
    · apply (bc K _ _).mpr
      exact ⟨0,map_zero _,by rw [cr,sub_self,map_zero]⟩
  · rintro ⟨v,u,⟨y,_,hl,hu⟩,hb⟩
    obtain ⟨b,hb,he⟩ := (bc K _ _).mp hb
    rw [cr,sub_eq_iff_eq_add] at he
    have dy : dTot K _ y = embedBot K _ u :=
      (lowEq K _ _ hl).trans (congrArg (embedBot K _) hu)
    let z := embedBot K (p+N) b
    have ad : dTot K _ (z+y) = dTot K _ z + dTot K _ y := by
      simpa using lin K _ 1 1 z y
    refine ⟨z+y,?_⟩
    change embedBot K _ w = dTot K _ (z+y)
    rw [ad,dy,he,show dTot K _ z = _ from embD K _ b hb]
    funext j
    rcases j with ⟨_|i,h⟩
    · simp only [Pi.add_apply,embedBot,dif_pos trivial,ca]
    · simp [embedBot]

def D : (R × R) →ₗ[R] (R × R) :=
  { toFun := fun x => (x.2,0)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

def model (k : Type) [CommRing k] : DoubleComplex k 1 where
  obj _ _ := k × k
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  d_h _ _ := D
  d_v _ q := if q = 0 then D else 0
  d_h_sq _ _ _ := rfl
  d_v_sq _ q x := by simp; rfl
  comm _ q x := by split <;> rfl
  d_v_top _ _ := rfl

lemma mc (e : p = t) (x : (model R).obj p q) :
    castObj (model R) e (rfl : q=q) x = (show R × R from x) := by subst t; rfl

lemma md (x : Tot (model R) r) :
    dTot (model R) r x ⟨0,by decide⟩ = ((x 0).2,0) ∧
    dTot (model R) r x ⟨1,by decide⟩ = (-(x 1).2 + (x 0).2,0) := by
  constructor
  · rw [d0]
    simp only [H,pow_zero,one_smul]
    rw [mc]
    rfl
  · rw [ds _ _ _ 0 (by decide)]
    simp only [H,V,show (0+1:ℕ)=1 by rfl,pow_one,neg_smul,one_smul]
    rw [mc,mc]
    change (-((x 1).2,0) + ((x 0).2,0) : R × R) = (-(x 1).2 + (x 0).2,0)
    apply Prod.ext
    · rfl
    · change -(0:R) + 0 = 0
      simp

lemma acyclic (x : Tot (model R) r) (h : dTot (model R) r x = 0) :
    ∃ y : Tot (model R) (r-1), x =
      castTot (model R) (by omega : r-1+1=r) (dTot (model R) _ y) := by
  suffices ∀ t : ℤ, ∀ e : t+1=r, ∃ y : Tot (model R) t,
      x = castTot (model R) e (dTot (model R) _ y) from this _ (by omega : r-1+1=r)
  intro t e
  subst r
  have ⟨a,b⟩ := md _ x
  rw [h] at a b
  have a0 : (x 0).2 = 0 := (congrArg Prod.fst a).symm
  have b0 : (x 1).2 = 0 := by
    have e : 0 = -(x 1).2 + (x 0).2 := congrArg Prod.fst b
    simpa [a0] using e.symm
  let y : Tot (model R) t := fun j => (0,(x 0).1 - if j = 0 then 0 else (x 1).1)
  refine ⟨y,?_⟩
  change x = dTot (model R) _ y
  funext j
  fin_cases j
  · exact (show x 0 = ((y 0).2,0) by apply Prod.ext <;> simp [y,a0]).trans (md _ y).1.symm
  · refine Eq.trans ?_ (md _ y).2.symm
    change x 1 = (-(y 1).2 + (y 0).2,0)
    apply Prod.ext
    · simp [y]
    · exact b0

lemma stairModel (c : R) :
    IsStaircase (model R) 0 (0,-c) (-c,0) := by
  let x : Tot (model R) (0+↑(1:ℕ)) := fun _ => (0,-c)
  refine ⟨x,mc _ _,?_,?_⟩
  · intro j hj
    have e : j = ⟨1,by decide⟩ := Fin.ext (by simp; omega)
    subst j
    rw [(md _ x).2]
    change (-(-c) + -c, (0:R)) = (0,0)
    simp
  · rw [mc,(md _ x).1]

lemma cobModel (c : R) : IsE2BotCoboundary (model R) 2 (c,0) ↔ c = 0 := by
  constructor
  · rintro ⟨b,h,e⟩
    rw [mc] at e
    exact (show c = b.2 from congrArg Prod.fst e).trans (congrArg Prod.fst h)
  · rintro rfl
    exact ⟨0,rfl,by rw [mc]; rfl⟩

lemma splitLaurent (d : ℤ) (f : ℤ →₀ R) (h : ∀ i, d < i → i < 0 → f i = 0) :
    ∃ s : P1U0 R × P1U1 R d, checkDiff R d s = f := by
  refine ⟨(⟨-(f.filter (fun i => 0 ≤ i)),?_⟩,⟨f.filter (fun i => i < 0),?_⟩),?_⟩
  · intro i hi
    by_contra e
    simp [Finsupp.filter_apply,e] at hi
  · intro i hi
    by_contra e
    by_cases hn : i < 0
    · simp [Finsupp.filter_apply,hn,h i (by omega) hn] at hi
    · simp [Finsupp.filter_apply,hn] at hi
  · ext i
    by_cases hn : i < 0
    · simp [checkDiff,Finsupp.filter_apply,hn,not_le.mpr hn]
    · simp [checkDiff,Finsupp.filter_apply,hn,le_of_not_gt hn]

end Stair
open Stair

theorem OMA.solution : type_of% @OMA.S_mo_223309.main := by
  refine ⟨?_,fun _ _ _ K => sq K,?_,?_⟩
  · intro R _ N hn K vc
    exact ⟨existsStair K hn vc,indep K hn vc,linearity K⟩
  · intro R _ N hn K vc r
    refine ⟨?_,middle K r hn vc,fun w _ => Stair.last K r (r-N-1) (r-1) (by omega) (by omega) w⟩
    intro v w h
    exact liftStair K r hn vc (r-N) (by omega) v w h
  · intro k _
    refine ⟨?_,fun d hd f => splitLaurent d f (by intros; omega),?_,?_,?_⟩
    · intro d hd s h
      have e : s.2.val = s.1.val := sub_eq_zero.mp h
      have a : s.1.val = 0 := by
        ext i
        change s.1.val i = 0
        by_contra hi
        have := s.1.property i hi
        have := s.2.property i (by rw [e]; exact hi)
        omega
      exact Prod.ext (Subtype.ext a) (Subtype.ext (e.trans a))
    · intro s
      unfold checkDiff
      rw [sub_eq_zero]
      constructor
      · intro e
        suffices a : s.1.val = Finsupp.single 0 (s.1.val 0) from ⟨_,a,e.trans a⟩
        ext i
        by_cases hi : i = 0
        · simp [hi]
        rw [Finsupp.single_eq_of_ne hi]
        by_contra h
        have := s.1.property i h
        have := s.2.property i (by rw [e]; exact h)
        omega
      · rintro ⟨c,a,b⟩
        exact b.trans a.symm
    · intro f
      constructor
      · rintro ⟨s,rfl⟩
        have a : s.1.val (-1) = 0 := by
          by_contra h
          have := s.1.property _ h
          omega
        have b : s.2.val (-1) = 0 := by
          by_contra h
          have := s.2.property _ h
          omega
        simp [checkDiff,a,b]
      · intro h
        apply splitLaurent
        intro i hi hj
        rwa [show i = -1 by omega]
    · exact ⟨model k,fun c => (0,-c),fun c => (c,0),by
        intro p q h h'
        omega,stairModel,cobModel,acyclic⟩
