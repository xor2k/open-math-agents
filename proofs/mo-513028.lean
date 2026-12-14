import OMAStatements.S_mo_513028
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Pi.Lemmas

open OMA.S_mo_513028

namespace SS513028

variable {C D : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
  {d : ∀ n, C n →+ C (n+1)} {e : ∀ n, D n →+ D (n+1)}
  {F : ℕ → ∀ n, AddSubgroup (C n)} {G : ℕ → ∀ n, AddSubgroup (D n)}
  {f : ∀ n, C n →+ D n} {r p n : ℕ}

lemma down (h : IsFilteredComplex C d F) {i j : ℕ} (a : i ≤ j) :
    F j n ≤ F i n :=
  antitone_nat_of_succ_le (f := fun k => F k n) (fun k => h.2.1 k n) a

lemma trivialB {x : C n} (hx : x ∈ F (p+1) n) : IsSSBound C d F r p n x := by
  cases n with
  | zero => exact hx
  | succ m =>
    simp only [IsSSBound]
    split
    · exact hx
    · exact ⟨0, zero_mem _, by simpa using hx⟩

lemma bound (h : IsFilteredComplex C d F) {x : C (n+1)} :
    IsSSBound C d F r p (n+1) x ↔
      ∃ y, y ∈ F (p+1-r) n ∧ x - d n y ∈ F (p+1) (n+1) := by
  rw [IsSSBound]
  split
  · subst r
    constructor
    · exact fun hx => ⟨0, zero_mem _, by simpa using hx⟩
    · rintro ⟨y,hy,hx⟩
      simpa using (F (p+1) _).add_mem hx (h.2.2 _ _ y hy)
  · rfl

lemma deriv (hd : IsCochainComplex C d) {x : C n} (hx : IsSSBound C d F r p n x)
    (h : IsFilteredComplex C d F) :
    ∃ z, z ∈ F (p+1) n ∧ d n z = d n x := by
  cases n with
  | zero => exact ⟨x,hx,rfl⟩
  | succ m =>
    obtain ⟨y,_,hy⟩ := (bound h).mp hx
    exact ⟨_,hy,by rw [map_sub, hd, sub_zero]⟩

set_option maxHeartbeats 800000 in
lemma step (hd : IsCochainComplex C d) (he : IsCochainComplex D e)
    (h : IsFilteredComplex C d F) (k : IsFilteredComplex D e G)
    (hf : IsCochainMap C d D e f) (kg : IsFilteredMap C F D G f)
    (iso : ∀ i m, IsSSIsoAt C d F D e G f r i m) :
    IsSSIsoAt C d F D e G f (r+1) p n := by
  constructor
  · intro x hx hb
    have old : IsSSCycle C d F r p n x := ⟨hx.1, h.2.1 _ _ hx.2⟩
    cases n with
    | zero => exact (iso p 0).1 x old hb
    | succ m =>
      rw [bound h]
      obtain ⟨y,hy,hr⟩ := (bound k).mp hb
      by_cases a : p < r
      · rw [show p+1-(r+1) = p+1-r by omega] at hy ⊢
        exact (bound h).mp ((iso p _).1 x old ((bound k).mpr ⟨y,hy,hr⟩))
      have cy : IsSSCycle D e G r (p+1-(r+1)) m y := by
        refine ⟨hy, ?_⟩
        rw [show p+1-(r+1)+r = p by omega]
        simpa using (G p _).sub_mem (kg _ _ _ hx.1) (k.2.1 p _ hr)
      obtain ⟨u,hu,bu⟩ := (iso _ _).2 y cy
      obtain ⟨z,hz,dz⟩ := deriv he bu k
      have hh := hu.2
      rw [show p+1-(r+1)+r = p by omega] at hh
      have cx : IsSSCycle C d F r p (m+1) (x - d m u) :=
        ⟨(F p _).sub_mem hx.1 hh, by rw [map_sub, hd, sub_zero]; exact old.2⟩
      have bx : IsSSBound D e G r p (m+1) (f _ (x - d m u)) := by
        apply (bound k).mpr
        refine ⟨z, down k (by omega) hz, ?_⟩
        rw [dz, map_sub, hf, map_sub, sub_sub_sub_cancel_right]
        exact hr
      obtain ⟨v,hv,bv⟩ := (bound h).mp ((iso _ _).1 _ cx bx)
      exact ⟨u+v, (F _ _).add_mem hu.1 (down h (by omega) hv),
        by rw [map_add, ← sub_sub]; exact bv⟩
  · intro y hy
    obtain ⟨x,hx,bx⟩ := (iso p n).2 y ⟨hy.1,k.2.1 _ _ hy.2⟩
    obtain ⟨z,hz,dz⟩ := deriv he bx k
    have bd : IsSSBound D e G r (p+r) (n+1) (f _ (d n x)) := by
      apply (bound k).mpr
      refine ⟨-z, down k (by omega) ((G _ _).neg_mem hz), ?_⟩
      rw [map_neg, dz, map_sub, hf, sub_neg_eq_add, add_sub_cancel]
      exact hy.2
    have cd : IsSSCycle C d F r (p+r) (n+1) (d n x) :=
      ⟨hx.2, by rw [hd]; exact zero_mem _⟩
    obtain ⟨v,hv,bv⟩ := (bound h).mp ((iso _ _).1 _ cd bd)
    rw [show p+r+1-r = p+1 by omega] at hv
    refine ⟨x-v, ⟨(F _ _).sub_mem hx.1 (h.2.1 _ _ hv), by rw [map_sub]; exact bv⟩, ?_⟩
    rw [map_sub, ← sub_add]
    have av := kg _ _ _ hv
    cases n with
    | zero => exact (G _ _).add_mem bx av
    | succ m =>
      obtain ⟨w,hw,bw⟩ := (bound k).mp bx
      apply (bound k).mpr
      exact ⟨w, down k (by omega) hw, by rw [add_sub_right_comm]; exact (G _ _).add_mem bw av⟩

lemma closedB (hd : IsCochainComplex C d) {x : C n} (hx : IsCoboundaryAt C d n x) :
    d n x = 0 := by
  cases n with
  | zero => change x = 0 at hx; rw [hx, map_zero]
  | succ m => obtain ⟨y,rfl⟩ := hx; exact hd _ _

lemma addB {x y : C n} (a : IsCoboundaryAt C d n x) (b : IsCoboundaryAt C d n y) :
    IsCoboundaryAt C d n (x+y) := by
  cases n with
  | zero => simp [IsCoboundaryAt] at *; simp [*]
  | succ m =>
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    exact ⟨u+v,map_add _ _ _⟩

lemma remB (h : IsFilteredComplex C d F) {x : C n} (a : IsSSBound C d F r p n x) :
    ∃ b, IsCoboundaryAt C d n b ∧ x-b ∈ F (p+1) n := by
  cases n with
  | zero => exact ⟨0,rfl,by rw [sub_zero]; exact a⟩
  | succ m =>
    obtain ⟨y,_,b⟩ := (bound h).mp a
    exact ⟨_,⟨y,rfl⟩,b⟩

lemma van (h : IsFilteredComplex C d F) (fin : IsFiniteFiltration C F)
    {x : C n} (a : n < p) (b : x ∈ F p n) : x = 0 := by
  have t : x ∈ F (n+1) n := down h a b
  rwa [fin, AddSubgroup.mem_bot] at t

set_option maxHeartbeats 800000 in
lemma converge (hd : IsCochainComplex C d) (he : IsCochainComplex D e)
    (h : IsFilteredComplex C d F) (k : IsFilteredComplex D e G)
    (hf : IsCochainMap C d D e f)
    (fin : IsFiniteFiltration C F) (gin : IsFiniteFiltration D G)
    (iso : ∀ i m, IsSSIsoAt C d F D e G f (n+2) i m) :
    IsCohomIsoAt C d D e f n := by
  have aux (p : ℕ) (hp : p ≤ n+1) :
      (∀ x : C n, x ∈ F p n → d n x = 0 → IsCoboundaryAt D e n (f n x) →
        IsCoboundaryAt C d n x) ∧
      (∀ y : D n, y ∈ G p n → e n y = 0 →
        ∃ x, d n x = 0 ∧ IsCoboundaryAt D e n (y - f n x)) := by
    induction hp using Nat.decreasingInduction with
    | self =>
      constructor
      · intro x hx _ _
        rw [van h fin (by omega) hx]
        cases n with
        | zero => rfl
        | succ m => exact ⟨0,map_zero _⟩
      · intro y hy _
        refine ⟨0,map_zero _,?_⟩
        rw [van k gin (by omega) hy,map_zero,sub_zero]
        cases n with
        | zero => rfl
        | succ m => exact ⟨0,map_zero _⟩
    | of_succ p hp ih =>
      constructor
      · intro x hx dx bx
        have bb : IsSSBound D e G (n+2) p n (f n x) := by
          cases n with
          | zero =>
            change f 0 x = 0 at bx
            rw [bx]; exact trivialB (zero_mem _)
          | succ m =>
            obtain ⟨u,hu⟩ := bx
            apply (bound k).mpr
            exact ⟨u, by rw [show p+1-(m+1+2) = 0 by omega,k.1]; exact AddSubgroup.mem_top _,
              by rw [hu,sub_self]; exact zero_mem _⟩
        obtain ⟨b,hb,ab⟩ := remB h ((iso p n).1 x ⟨hx,by rw [dx]; exact zero_mem _⟩ bb)
        have fb : IsCoboundaryAt D e n (f n (x-b)) := by
          rw [map_sub]
          cases n with
          | zero =>
            change b = 0 at hb
            rw [hb,map_zero,sub_zero]; exact bx
          | succ m =>
            obtain ⟨u,hu⟩ := bx
            obtain ⟨v,rfl⟩ := hb
            exact ⟨u-f m v,by rw [map_sub,hu,hf]⟩
        simpa using addB (ih.1 _ ab (by rw [map_sub,dx,closedB hd hb,sub_self]) fb) hb
      · intro y hy dy
        obtain ⟨x,hx,bx⟩ := (iso p n).2 y ⟨hy,by rw [dy]; exact zero_mem _⟩
        have dx := van h fin (by omega) hx.2
        obtain ⟨b,hb,ab⟩ := remB k bx
        obtain ⟨v,dv,bv⟩ := ih.2 _ ab (by rw [map_sub,map_sub,← hf,dx,map_zero,dy,
          closedB he hb,sub_self,sub_self])
        refine ⟨x+v,by rw [map_add,dx,dv,add_zero],?_⟩
        rw [map_add, ← sub_sub, ← sub_add_cancel (y - f n x - f n v) b, sub_right_comm]
        exact addB bv hb
  exact ⟨fun x => (aux 0 (by omega)).1 x (by rw [h.1]; exact AddSubgroup.mem_top _),
    fun y => (aux 0 (by omega)).2 y (by rw [k.1]; exact AddSubgroup.mem_top _)⟩

variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]
  (dh : ∀ a b, A a b →+ A (a+1) b) (dv : ∀ a b, A a b →+ A a (b+1))
  {q : ℕ}

lemma lower {x : Tot A n} (hx : x ∈ koszulFilt A p n) {a b : ℕ}
    (h : a+b=n) (l : a < p) : x ⟨(a,b),h⟩ = 0 := hx _ l

lemma higher {x : Tot A n} (hx : x ∈ koszulFilt A p n) (h : p+q=n) :
    x ∈ koszulFilt A (p+1) n ↔ x ⟨(p,q),h⟩ = 0 := by
  refine ⟨fun a => lower a h (by omega), ?_⟩
  rintro a ⟨⟨i,j⟩,ij⟩ l
  change i < p+1 at l
  change i+j=n at ij
  by_cases t : i < p
  · exact lower hx ij t
  obtain rfl : i = p := by omega
  obtain rfl : j = q := by omega
  exact a

lemma filtered : IsFilteredComplex (Tot A) (dTot A dh dv) (koszulFilt A) := by
  refine ⟨fun n => top_unique ?_,fun p n x hx ab l => hx ab (by omega),?_⟩
  · intro x _ ab l
    omega
  intro p n x hx
  rintro ⟨⟨a,b⟩,h⟩ l
  change a < p at l
  change dHorizAt A dh n x a b h + dVertAt A dv n x a b h = 0
  have hor : dHorizAt A dh n x a b h = 0 := by
    cases a with
    | zero => rfl
    | succ i =>
      rw [dHorizAt, lower hx _ (show i < p by omega), map_zero]
  rw [hor,zero_add]
  cases b with
  | zero => rfl
  | succ j => simp [dVertAt,lower hx (show a+j=n by omega) l,altSign]

lemma lead {x : Tot A n} (hx : x ∈ koszulFilt A p n) (h : p+q=n) :
    dTot A dh dv n x ⟨(p,q+1),by omega⟩ = altSign p (dv p q (x ⟨(p,q),h⟩)) := by
  cases p with
  | zero => simp [dTot,dHorizAt,dVertAt]
  | succ i =>
    have a := lower hx (show i+(q+1)=n by omega) (by omega)
    simp [dTot,dHorizAt,dVertAt,a]

lemma cycleOne {x : Tot A n} (h : p+q=n) :
    IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p n x ↔
      x ∈ koszulFilt A p n ∧ dv p q (x ⟨(p,q),h⟩) = 0 := by
  unfold IsSSCycle
  apply and_congr_right
  intro hx
  rw [higher ((filtered dh dv).2.2 _ _ _ hx) (show p+(q+1)=n+1 by omega),lead dh dv hx h]
  unfold altSign
  split <;> simp

noncomputable def spike (h : p+q=n) (u : A p q) : Tot A n := by
  classical
  exact Pi.single (M := fun ab : {ab : ℕ × ℕ // ab.1 + ab.2 = n} => A ab.1.1 ab.1.2)
    ⟨(p,q),h⟩ u

lemma spot (h : p+q=n) (u : A p q) : spike h u ⟨(p,q),h⟩ = u := by
  simp [spike]

lemma off (h : p+q=n) (u : A p q) {a b : ℕ} (g : a+b=n) (l : a ≠ p) :
    spike h u ⟨(a,b),g⟩ = 0 := by
  apply Pi.single_eq_of_ne
  intro t
  exact l (congrArg (fun z => z.val.1) t)

lemma inside (h : p+q=n) (u : A p q) : spike h u ∈ koszulFilt A p n := by
  rintro ⟨⟨a,b⟩,g⟩ l
  exact off h u g (Nat.ne_of_lt l)

lemma vert (h : p+q=n+1) (u : A p q) :
    IsVertCoboundary A dv p q u ↔
      ∃ y : Tot A n, y ∈ koszulFilt A p n ∧ dTot A dh dv n y ⟨(p,q),h⟩ = u := by
  cases q with
  | zero =>
    constructor
    · intro hu
      change u = 0 at hu
      exact ⟨0, zero_mem _, by rw [hu,map_zero]; rfl⟩
    · rintro ⟨y,hy,rfl⟩
      change dTot A dh dv n y _ = 0
      cases p with
      | zero => omega
      | succ i =>
        have a := lower hy (show i+0=n by omega) (by omega)
        simp [dTot,dHorizAt,dVertAt,a]
  | succ j =>
    have g : p+j=n := by omega
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨_,inside g (altSign p v),?_⟩
      rw [lead dh dv (inside g _) g,spot]
      unfold altSign
      split <;> simp
    · rintro ⟨y,hy,rfl⟩
      refine ⟨altSign p (y ⟨(p,j),g⟩),?_⟩
      rw [lead dh dv hy g]
      unfold altSign
      split <;> simp

lemma nextSpot (h : p+q=n) (u : A p q) :
    dTot A dh dv n (spike h u) ⟨(p+1,q),by omega⟩ = dh p q u := by
  cases q with
  | zero => simp [dTot,dHorizAt,dVertAt,spot]
  | succ j =>
    have t := off h u (show p+1+j=n by omega) (by omega)
    simp [dTot,dHorizAt,dVertAt,spot,t,altSign]

lemma atBound {x : Tot A (n+1)} (hx : x ∈ koszulFilt A p (n+1)) (h : p+q=n+1)
    {y : Tot A n} (hy : dTot A dh dv n y ∈ koszulFilt A p (n+1)) :
    x - dTot A dh dv n y ∈ koszulFilt A (p+1) (n+1) ↔
      dTot A dh dv n y ⟨(p,q),h⟩ = x ⟨(p,q),h⟩ := by
  rw [higher ((koszulFilt A _ _).sub_mem hx hy) h,Pi.sub_apply,sub_eq_zero,eq_comm]

lemma firstB (h : p+q=n) {x : Tot A n} (hx : x ∈ koszulFilt A p n)
    (a : p+1-r=p) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) r p n x ↔
      IsVertCoboundary A dv p q (x ⟨(p,q),h⟩) := by
  cases n with
  | zero =>
    obtain rfl : q = 0 := by omega
    exact higher hx h
  | succ m =>
    rw [bound (filtered dh dv),a,vert dh dv h]
    exact exists_congr fun y => and_congr_right fun hy =>
      atBound dh dv hx h ((filtered dh dv).2.2 _ _ _ hy)

lemma secondB (hn : p+q=n) {x : Tot A n} (hx : x ∈ koszulFilt A p n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p n x ↔
      IsE2Coboundary A dh dv p q (x ⟨(p,q),hn⟩) := by
  cases p with
  | zero => exact firstB dh dv hn hx (by omega)
  | succ i =>
    cases n with
    | zero => omega
    | succ m =>
      have g : i+q=m := by omega
      have k := filtered dh dv
      rw [bound k,show i+1+1-2=i by omega,IsE2Coboundary]
      constructor
      · rintro ⟨y,hy,byx⟩
        have dy : dTot A dh dv m y ∈ koszulFilt A (i+1) (m+1) := by
          simpa using (koszulFilt A (i+1) _).sub_mem hx (k.2.1 _ _ byx)
        have eq := (atBound dh dv hx hn dy).mp byx
        let w := y ⟨(i,q),g⟩
        refine ⟨w,((cycleOne dh dv g).mp ⟨hy,dy⟩).2,?_⟩
        apply (vert dh dv hn _).mpr
        refine ⟨y - spike g w, (higher ((koszulFilt A i m).sub_mem hy (inside g w)) g).mpr ?_,?_⟩
        · rw [Pi.sub_apply,spot]; exact sub_self _
        · rw [map_sub,Pi.sub_apply,eq,nextSpot]
      · rintro ⟨w,hw,bw⟩
        obtain ⟨z,hz,ez⟩ := (vert dh dv hn _).mp bw
        have ds := ((cycleOne dh dv g).mpr ⟨inside g w,by rw [spot,hw]⟩).2
        refine ⟨spike g w + z,(koszulFilt A _ _).add_mem (inside g w) (k.2.1 _ _ hz),?_⟩
        have dy : dTot A dh dv m (spike g w + z) ∈ koszulFilt A (i+1) (m+1) := by
          rw [map_add]; exact (koszulFilt A _ _).add_mem ds (k.2.2 _ _ _ hz)
        apply (atBound dh dv hx hn dy).mpr
        rw [map_add,Pi.add_apply,nextSpot,ez,add_sub_cancel]

lemma liftTwo (u : A p q) (hu : dv p q u = 0)
    (bu : IsVertCoboundary A dv (p+1) q (dh p q u)) :
    ∃ x : Tot A (p+q), IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p+q) x ∧
      x ⟨(p,q),rfl⟩ = u := by
  have g : p+1+q=p+q+1 := by omega
  obtain ⟨z,hz,ez⟩ := (vert dh dv g _).mp bu
  have k := filtered dh dv
  have ds := ((cycleOne dh dv rfl).mpr ⟨inside rfl u,by rw [spot,hu]⟩).2
  refine ⟨spike rfl u - z,⟨(koszulFilt A _ _).sub_mem (inside rfl u) (k.2.1 _ _ hz),?_⟩,?_⟩
  · rw [map_sub]
    apply (atBound dh dv ds g (k.2.2 _ _ _ hz)).mpr
    rw [ez,nextSpot]
  · rw [Pi.sub_apply,spot,lower hz (show p+q=p+q from rfl) (by omega),sub_zero]

lemma readTwo {x : Tot A (p+q)}
    (hx : IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p+q) x) :
    IsVertCoboundary A dv (p+1) q (dh p q (x ⟨(p,q),rfl⟩)) := by
  have g : p+1+q=p+q+1 := by omega
  let u := x ⟨(p,q),rfl⟩
  apply (vert dh dv g _).mpr
  refine ⟨spike rfl u - x,(higher ((koszulFilt A _ _).sub_mem (inside rfl u) hx.1) rfl).mpr ?_,?_⟩
  · rw [Pi.sub_apply,spot]; exact sub_self _
  · rw [map_sub,Pi.sub_apply,nextSpot,lower hx.2 g (by omega),sub_zero]

set_option maxHeartbeats 1500000 in
lemma square (hh : ∀ a b (x : A a b), dh (a+1) b (dh a b x) = 0)
    (vv : ∀ a b (x : A a b), dv a (b+1) (dv a b x) = 0)
    (hv : ∀ a b (x : A a b), dh a (b+1) (dv a b x) = dv (a+1) b (dh a b x)) :
    IsCochainComplex (Tot A) (dTot A dh dv) := by
  intro n x
  funext ab
  rcases ab with ⟨⟨a,b⟩,h⟩
  match a,b with
  | 0,0 | 0,1 | 0,b+2 | 1,0 | 1,1 | 1,b+2 | a+2,0 | a+2,1 | a+2,b+2 =>
    simp [dTot,dHorizAt,dVertAt,altSign,hh,vv,hv] <;>
      split_ifs <;> simp [hv,vv] <;> omega

end SS513028
open SS513028

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_513028.main := by
  refine ⟨?_,?_,?_⟩
  · intro A inst dh dv hh vv hv
    refine ⟨square dh dv hh vv hv,filtered dh dv,?_,?_,?_⟩
    · intro n
      apply bot_unique
      intro x hx
      rw [AddSubgroup.mem_bot]
      funext ab
      exact hx ab (by have := ab.property; omega)
    · intro p q x
      exact ⟨cycleOne dh dv rfl,fun hx => firstB dh dv rfl hx.1 (by omega)⟩
    · intro p q
      refine ⟨liftTwo dh dv,?_⟩
      intro x hx
      have c : IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p+q) x :=
        ⟨hx.1,(filtered dh dv).2.1 _ _ hx.2⟩
      exact ⟨((cycleOne dh dv rfl).mp c).2,readTwo dh dv hx,secondB dh dv rfl hx.1⟩
  · intro A inst dh dv f hf
    have k := filtered dh dv
    constructor
    · intro p n x hx
      simpa using (koszulFilt A p n).add_mem (k.2.1 _ _ (hf p n x hx)) hx
    · intro p n
      constructor
      · intro x hx hb
        apply trivialB
        have b : f n x ∈ koszulFilt A (p+1) n := by
          cases n <;> simpa [IsSSBound] using hb
        simpa using (koszulFilt A _ _).sub_mem b (hf p n x hx.1)
      · intro x hx
        refine ⟨x,hx,trivialB ?_⟩
        simpa using (koszulFilt A _ _).neg_mem (hf p n x hx.1)
  · intro C inst d F D inst' e G f hd he h k hf kg
    have prop (r : ℕ) (iso : ∀ p n, IsSSIsoAt C d F D e G f r p n)
        (s : ℕ) (rs : r ≤ s) : ∀ p n, IsSSIsoAt C d F D e G f s p n := by
      induction rs with
      | refl => exact iso
      | step _ ih => exact fun _ _ => SS513028.step hd he h k hf kg ih
    exact ⟨prop,fun fin gin iso n =>
      converge hd he h k hf fin gin (prop 2 iso (n+2) (by omega))⟩
