import OMAStatements.S_mo_444915
import Mathlib

open OMA.S_mo_444915
namespace Cover

abbrev V (G : FinGrp) := Fin G.card

def C (G : FinGrp) (g : V G) := Finset.univ.filter fun a => G.conj a g = g

lemma cc (G : FinGrp) (g : V G) : G.centCard g = (C G g).card := by
  unfold FinGrp.centCard
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
  congr 1
  ext
  simp [C]

lemma cancel (G : FinGrp) (a b c : V G) : G.mul a b = G.mul a c ↔ b = c := by
  constructor
  · intro e
    simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using congrArg (G.mul (G.inv a)) e
  · rintro rfl
    rfl

lemma comp (G : FinGrp) (a b g : V G) :
    G.conj (G.mul a b) g = G.conj a (G.conj b g) := by
  have e : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
    apply (cancel G (G.mul a b) _ _).mp
    rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]
  simp only [FinGrp.conj, e, G.mul_assoc]

lemma undo (G : FinGrp) (a g : V G) : G.conj (G.inv a) (G.conj a g) = g := by
  rw [← comp, G.inv_mul, FinGrp.conj, G.one_mul,
    show G.inv G.one = G.one by simpa only [G.mul_one] using G.inv_mul G.one, G.mul_one]

lemma count (G : FinGrp) {B : Type} [DecidableEq B] (f : V G → B)
    (t : Finset B) (h : ∀ b ∈ t, ∃ a, f a = b)
    (s : Finset (V G)) (hs : ∀ a x, f (G.mul a x) = f a ↔ x ∈ s) :
    (Finset.univ.filter fun a => f a ∈ t).card = t.card * s.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) (s := Finset.univ.filter fun a => f a ∈ t)
    (fun x hx => (Finset.mem_filter.mp hx).2)]
  trans ∑ _b ∈ t, s.card
  · apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨a, rfl⟩ := h b hb
    symm
    apply Finset.card_bij' (fun x _ => G.mul a x) (fun y _ => G.mul (G.inv a) y)
    · intro x hx
      simp [(hs a x).mpr hx, hb]
    · intro y hy
      rw [← hs a]
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      exact (Finset.mem_filter.mp hy).2
    · intros
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
    · intros
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  · simp

variable {S : ProfiniteSys}

lemma liftVal (S : ProfiniteSys) (n : ℕ) (x : V (S.grp n)) :
    ∃ y : Elem S, y.val n = x := by
  induction n generalizing S with
  | zero =>
    choose f hf using S.proj_surj
    exact ⟨⟨Nat.rec (motive := fun i => V (S.grp i)) x f, fun i => hf i _⟩, rfl⟩
  | succ n ih =>
    let T : ProfiniteSys := ⟨fun i => S.grp (i+1), fun i => S.proj (i+1),
      fun i => S.proj_mul (i+1), fun i => S.proj_surj (i+1)⟩
    obtain ⟨y, hy⟩ := ih T x
    exact ⟨⟨fun j => Nat.casesOn (motive := fun i => V (S.grp i)) j (S.proj 0 (y.val 0)) y.val,
      by rintro (_|i); exact rfl; exact y.compat i⟩, hy⟩

lemma down {m k : ℕ} (h : m ≤ k) {x y : Elem S} (e : x.val k = y.val k) :
    x.val m = y.val m := by
  induction k, h using Nat.le_induction with
  | base => exact e
  | succ i _ ih => apply ih; rw [← x.compat i, ← y.compat i, e]

lemma extE {x y : Elem S} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; exact funext h

def Full (g : Elem S) (m : ℕ) :=
  ∀ y : Elem S, y.val m = g.val m → ∀ i, ∃ a, (S.grp i).conj a (g.val i) = y.val i

lemma rigid {g : Elem S} {m : ℕ} (h : Full g m) (k : ℕ) (hk : m ≤ k) :
    (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    let G := S.grp (i+1)
    let H := S.grp i
    let p := S.proj i
    let u := g.val (i+1)
    let v := g.val i
    let t := Finset.univ.filter fun a => p a = v
    let K := Finset.univ.filter fun a => p a = H.one
    have cp : ∀ a x, p (G.mul a x) = p a ↔ x ∈ K := by
      intro a x
      rw [show p (G.mul a x) = H.mul (p a) (p x) from S.proj_mul i a x]
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [H.mul_one] using cancel H (p a) (p x) H.one
    have ct : t.card = K.card := by
      simpa [t] using count G p {v} (fun b _ => S.proj_surj i b) K cp
    have sur : ∀ b ∈ t, ∃ a, G.conj a u = b := by
      intro b hb
      obtain ⟨y, rfl⟩ := liftVal S (i+1) b
      apply h y (down hi _)
      rw [← y.compat i]
      exact (Finset.mem_filter.mp hb).2
    have eq := count G (fun a => G.conj a u) t sur (C G u) (by
      intro a x
      simp only [comp, C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun e => by simpa only [undo] using congrArg (G.conj (G.inv a)) e,
        fun e => by rw [e]⟩)
    have ep : ∀ a, p (G.conj a u) = H.conj (p a) v := by
      intro a
      obtain ⟨y, rfl⟩ := liftVal S (i+1) a
      exact (elemConj S y g).compat i |>.trans (by
        change H.conj (y.val i) v = _
        rw [← y.compat i])
    have ef : (Finset.univ.filter fun a => G.conj a u ∈ t) =
        (Finset.univ.filter fun a => p a ∈ C H v) := by
      ext a
      simp [t, C, ep]
    rw [ef, count G p (C H v) (fun b _ => S.proj_surj i b) K cp, ← ct,
      Nat.mul_comm] at eq
    rw [← ih, cc, cc]
    exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨u, by simp [t, p, u, v, g.compat]⟩) eq.symm

lemma tors {g : Elem S} {m : ℕ} (h : Full g m) :
    elemPow S g (fact ((S.grp m).centCard (g.val m))) = elemOne S := by
  apply extE
  intro n
  let k := max m n
  apply down (show n ≤ k from le_max_right _ _)
  rw [← rigid h k (le_max_left _ _), cc]
  let G := S.grp k
  let u := g.val k
  let p := fun i => (elemPow S g i).val k
  have ps : ∀ i, p (i+1) = G.mul u (p i) := fun i => rfl
  have pa : ∀ i j, p (i+j) = G.mul (p i) (p j) := by
    intro i j
    induction i with
    | zero => rw [Nat.zero_add]; exact (G.one_mul _).symm
    | succ i ih => rw [Nat.succ_add, ps, ps, ih, G.mul_assoc]
  have pc (i) : p i ∈ C G u := by
    have e : G.mul (p i) u = G.mul u (p i) := by
      have e1 : p 1 = u := G.mul_one _
      rw [← e1, ← pa, ← pa, Nat.add_comm]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold FinGrp.conj
    rw [e, G.mul_assoc, G.mul_inv, G.mul_one]
  let d := (C G u).card
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (d+1) => (⟨p i.val, pc _⟩ : ↥(C G u))) (by simp [d])
  have ep : p i.val = p j.val := congrArg Subtype.val e
  have dif : i.val ≠ j.val := fun a => ne (Fin.ext a)
  have ex : ∃ a b, a < b ∧ b ≤ d ∧ p a = p b := by
    rcases lt_or_gt_of_ne dif with l|l
    · exact ⟨_,_,l,Nat.le_of_lt_succ j.isLt,ep⟩
    · exact ⟨_,_,l,Nat.le_of_lt_succ i.isLt,ep.symm⟩
  obtain ⟨a,b,l,bd,ab⟩ := ex
  have pe : p (b-a) = G.one := by
    apply (cancel G (p a) _ _).mp
    rw [← pa, Nat.add_sub_of_le l.le, G.mul_one, ab]
  have ff (i) : fact i = i.factorial := by
    induction i with
    | zero => rfl
    | succ i ih => rw [fact, ih, Nat.factorial_succ]
  change p (fact d) = G.one
  rw [ff]
  obtain ⟨r, hr⟩ := Nat.dvd_factorial (show 0 < b-a by omega) (show b-a ≤ d by omega)
  rw [hr]
  clear hr
  induction r with
  | zero => rw [Nat.mul_zero]; rfl
  | succ r ih => rw [Nat.mul_succ, pa, ih, pe, G.mul_one]

lemma cylinder (z : Elem S) (P : ∀ i : ℕ, ℕ → V (S.grp i) → Prop)
    (cov : ∀ x : Elem S, ∃ n, ∀ i, P i n (x.val i)) :
    ∃ (x : Elem S) (m n : ℕ), x.val 0 = z.val 0 ∧
      ∀ y : Elem S, y.val m = x.val m → ∀ i, P i n (y.val i) := by
  classical
  by_contra! h
  let B := {x : Elem S // x.val 0 = z.val 0} × ℕ
  have step (n : ℕ) (b : B) : ∃ c : B, b.2 < c.2 ∧
      c.1.val.val b.2 = b.1.val.val b.2 ∧
      ∀ y : Elem S, y.val c.2 = c.1.val.val c.2 → ¬ ∀ i, P i n (y.val i) := by
    obtain ⟨y,ey,i,hi⟩ := h b.1.val b.2 n b.1.property
    refine ⟨(⟨y, (down (Nat.zero_le _) ey).trans b.1.property⟩, max (b.2+1) i),
      le_max_left (b.2+1) i, ey, ?_⟩
    intro w ew hw
    exact hi (down (le_max_right _ i) ew ▸ hw i)
  choose f hf using step
  let b : ℕ → B := Nat.rec (motive := fun _ => B) (⟨z,rfl⟩,0) f
  let x := fun n => (b n).1.val
  let r := fun n => (b n).2
  have inc : StrictMono r := strictMono_nat_of_lt_succ fun i => (hf i (b i)).1
  have adj (i) : (x (i+1)).val (r i) = (x i).val (r i) := (hf i (b i)).2.1
  let y : Elem S := ⟨fun i => (x i).val i, fun i =>
    ((x (i+1)).compat i).trans (down (inc.id_le i) (adj i))⟩
  have stable (i j) (ij : i ≤ j) : (x j).val (r i) = (x i).val (r i) := by
    induction j, ij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (down (inc.monotone hj) (adj j)).trans ih
  obtain ⟨n,hn⟩ := cov y
  exact (hf n (b n)).2.2 y (stable _ _ (inc.id_le (n+1))) hn

lemma interior (z : Elem S) (cov : CoveredByCountableConj S) :
    ∃ (x : Elem S) (m : ℕ), x.val 0 = z.val 0 ∧ Full x m := by
  obtain ⟨g,hg⟩ := cov
  obtain ⟨x,m,n,hx,h⟩ := cylinder z (fun i n v => ∃ a, (S.grp i).conj a ((g n).val i) = v)
    (by
      intro y
      obtain ⟨n,a,rfl⟩ := hg y
      exact ⟨n,fun i => ⟨a.val i,rfl⟩⟩)
  refine ⟨x,m,hx,fun y hy i => ?_⟩
  obtain ⟨a,ha⟩ := h x rfl i
  obtain ⟨b,hb⟩ := h y hy i
  exact ⟨(S.grp i).mul b ((S.grp i).inv a), by rw [comp, ← ha, undo, hb]⟩

lemma unbounded (inf : IsInfiniteSys S) (m d : ℕ) :
    ∃ k, m ≤ k ∧ d < (S.grp k).card := by
  have mono : Monotone (fun i => (S.grp i).card) := by
    apply monotone_nat_of_le_succ
    intro i
    simpa using Fintype.card_le_of_surjective (S.proj i) (S.proj_surj i)
  induction d with
  | zero => exact ⟨m,le_rfl,(S.grp m).card_pos⟩
  | succ d ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨j,hj⟩ := inf k
    exact ⟨j,hk.trans (le_of_not_gt fun e => hj.not_ge (mono e.le)),lt_of_le_of_lt h hj⟩

lemma noCentral (inf : IsInfiniteSys S) {x : Elem S} {m} (h : Full x m)
    (hc : ∀ i a, (S.grp i).conj a (x.val i) = x.val i) : False := by
  obtain ⟨k,hk,hlt⟩ := unbounded inf m ((S.grp m).centCard (x.val m))
  rw [← rigid h k hk, cc] at hlt
  simp [C,hc] at hlt

lemma torsFree (S : ProfiniteSys) (inf : IsInfiniteSys S) (tf : IsTorsionFree S)
    (cov : CoveredByCountableConj S) : False := by
  obtain ⟨x,m,_,h⟩ := interior (elemOne S) cov
  have e : x = elemOne S := by
    by_contra ne
    have pos (i) : 1 ≤ fact i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => rw [fact]; exact Nat.mul_pos (Nat.succ_pos _) ih
    exact tf x ne _ (pos _) (tors h)
  apply noCentral inf h
  intro i a
  rw [e]
  exact ((congrArg (fun b => (S.grp i).mul b ((S.grp i).inv a)) ((S.grp i).mul_one a))).trans
    ((S.grp i).mul_inv a)

lemma abNo (inf : IsInfiniteSys S) (ab : IsAbelianSys S) (cov : CoveredByCountableConj S) :
    False := by
  obtain ⟨x,m,_,h⟩ := interior (elemOne S) cov
  apply noCentral inf h
  intro i a
  rw [FinGrp.conj, ab i a, (S.grp i).mul_assoc, (S.grp i).mul_inv, (S.grp i).mul_one]

lemma quotient (S A : ProfiniteSys) (inf : IsInfiniteSys A) (ab : IsAbelianSys A)
    (ex : ∃ f : Elem S → Elem A, (∀ x y, f (elemMul S x y) = elemMul A (f x) (f y)) ∧
        (∀ y, ∃ x, f x = y)) (cov : CoveredByCountableConj S) : False := by
  obtain ⟨f,h,s⟩ := ex
  obtain ⟨g,c⟩ := cov
  apply abNo inf ab
  refine ⟨fun n => f (g n), fun y => ?_⟩
  obtain ⟨x,rfl⟩ := s y
  obtain ⟨n,a,rfl⟩ := c x
  refine ⟨n,elemOne A,?_⟩
  have e : f (elemOne S) = elemOne A := by
    obtain ⟨b,hb⟩ := s (elemOne A)
    have t := h (elemOne S) b
    rw [show elemMul S (elemOne S) b = b from extE fun i => (S.grp i).one_mul _, hb,
      show elemMul A (f (elemOne S)) (elemOne A) = f (elemOne S) from
        extE fun i => (A.grp i).mul_one _] at t
    exact t.symm
  have t := h a (elemInv S a)
  rw [show elemMul S a (elemInv S a) = elemOne S from extE fun i => (S.grp i).mul_inv _, e] at t
  unfold elemConj
  rw [h,h]
  apply extE
  intro i
  have ti := congrArg (fun w : Elem A => w.val i) t
  dsimp only [elemMul, elemOne, elemInv] at ti
  dsimp only [elemMul,elemInv,elemOne]
  rw [(A.grp i).one_mul, ab i ((f a).val i), (A.grp i).mul_assoc, ← ti,
    show (A.grp i).inv (A.grp i).one = (A.grp i).one by
      simpa only [(A.grp i).mul_one] using (A.grp i).inv_mul (A.grp i).one]

lemma snd (G H : FinGrp) (q : V G) (r : V H) : pairSnd G H (pairMk G H q r) = r := by
  apply Fin.ext
  dsimp only [pairMk,pairSnd]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

lemma oneConj (G : FinGrp) (a : V G) : G.conj a G.one = G.one := by
  rw [FinGrp.conj,G.mul_one,G.mul_inv]

lemma product (F : ℕ → FinGrp) (h : ∀ i, 2 ≤ (F i).card)
    (cov : CoveredByCountableConj (prodSys F)) : False := by
  obtain ⟨x,m,_,hx⟩ := interior (elemOne _) cov
  let G := prodFinGrp F m
  let H := F m
  let u : V (pairFinGrp G H) := x.val (m+1)
  have all (r : V H) : ∃ a, H.conj a (pairSnd G H u) = r := by
    obtain ⟨y,hy⟩ := liftVal (prodSys F) (m+1) (pairMk G H (x.val m) r)
    have ey : y.val m = x.val m := by
      rw [← y.compat m,hy]
      apply Fin.ext
      change ((x.val m).val * H.card + r.val) / H.card = _
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    obtain ⟨a,ha⟩ := hx y ey (m+1)
    rw [hy] at ha
    change (pairFinGrp G H).conj a u = pairMk G H (x.val m) r at ha
    have e := congrArg (pairSnd G H) ha
    simp only [FinGrp.conj, pairFinGrp, snd] at e
    exact ⟨pairSnd G H a,e.trans (snd G H (x.val m) r)⟩
  obtain ⟨a,ha⟩ := all H.one
  have eu : pairSnd G H u = H.one := by
    rw [← undo H a (pairSnd G H u),ha,oneConj]
  have same (r : V H) : r = H.one := by
    obtain ⟨b,hb⟩ := all r
    rw [eu,oneConj] at hb
    exact hb.symm
  have e := (same ⟨0, H.card_pos⟩).trans (same ⟨1,h m⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val e)

lemma zno : ¬ CoveredByCountableConj z2Sys := by
  apply abNo
  · intro n
    refine ⟨n+1, ?_⟩
    change 2^(n+1) < (2:ℕ)^(n+1+1)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  · intro n a b
    apply Fin.ext
    dsimp only [z2Sys,cyclicGrp]
    rw [Nat.add_comm]

def N (n : ℕ) := 3^(n+1)

lemma pos (n) : 0 < N n := Nat.pow_pos (by decide)

lemma nextN (n) : N (n+1) = N n * 3 := Nat.pow_succ _ _

lemma divMk {d : ℕ} (s x : ℕ) (h : x < d) : (s*d+x)/d = s := by
  rw [Nat.mul_comm,Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt h,Nat.add_zero]

lemma modMk {d : ℕ} (s x : ℕ) (h : x < d) : (s*d+x)%d = x := by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

lemma sign (x : Elem dih3Sys) (i : ℕ) :
    (x.val i).val / N i = (x.val 0).val / N 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← x.compat i]
    exact (divMk _ _ (Nat.mod_lt _ (pos i))).symm

lemma rotComm {d} (hd : 0 < d) (x : Fin (2*d)) (hx : x.val / d = 0)
    (a : Fin d) : (dihGrp d hd).conj ⟨a.val,by change a.val < 2*d; omega⟩ x = x := by
  let G := dihGrp d hd
  let b : V G := ⟨a.val,by change a.val < 2*d; omega⟩
  have e : G.mul b x = G.mul x b := by
    apply Fin.ext
    dsimp only [G,b,dihGrp,dihMk,dihMulCoord]
    rw [Nat.div_eq_of_lt a.isLt,hx]
    simp [Nat.add_comm]
  change G.mul (G.mul b x) (G.inv b) = x
  erw [e,G.mul_assoc,G.mul_inv,G.mul_one]

lemma dno (cov : CoveredByCountableConj dih3Sys) : False := by
  obtain ⟨x,m,hx,h⟩ := interior (elemOne _) cov
  let d := (dih3Sys.grp m).centCard (x.val m)
  let k := max m d
  have hk : d < N k := lt_of_le_of_lt (le_max_right _ _)
    (lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_self (by decide : 1 < 3)))
  have hs : (x.val k).val / N k = 0 := by rw [sign,hx]; rfl
  let G := dih3Sys.grp k
  let f : Fin (N k) → V G := fun a => ⟨a.val,by change a.val < 2*N k; omega⟩
  have le : N k ≤ (C G (x.val k)).card := by
    rw [← Fintype.card_fin (N k), ← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun a : Fin (N k) =>
      (⟨f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rotComm (pos k) _ hs a⟩⟩ :
        ↥(C G (x.val k))))
    intro a b e
    exact Fin.ext (congrArg (fun z : ↥(C G (x.val k)) => z.val.val) e)
  rw [← cc, rigid h k (le_max_left _ _)] at le
  exact hk.not_ge le

def half (i v : ℕ) := ((N i + 1) / 2 * v) % N i

lemma double (i v : ℕ) : (half i v + half i v) % N i = v % N i := by
  have odd : N i % 2 = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [nextN,Nat.mul_mod,ih]
  unfold half
  rw [← Nat.add_mod, ← Nat.add_mul, show (N i + 1)/2 + (N i + 1)/2 = N i + 1 by omega,
    Nat.add_mul, Nat.one_mul,Nat.mul_add_mod]

lemma halfCompat (i v : ℕ) : half (i+1) v % N i = half i (v % N (i+1) % N i) := by
  have dvd : N i ∣ N (i+1) := ⟨3,nextN i⟩
  unfold half
  rw [Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd,
    show (N (i+1) + 1)/2 = N i + (N i + 1)/2 by rw [nextN]; omega,
    Nat.add_mul,Nat.mul_add_mod,Nat.mul_mod_mod]

lemma flipCalc {d} (hd : 0 < d) (x : Fin (2*d)) (hx : x.val / d = 1)
    (a : Fin d) (ha : (a.val + a.val) % d = x.val % d) :
    (dihGrp d hd).conj ⟨a.val,by change a.val < 2*d; omega⟩
      (dihMk d 1 0 (by decide) hd) = x := by
  let G := dihGrp d hd
  let b : V G := ⟨a.val,by change a.val < 2*d; omega⟩
  let s : V G := dihMk d 1 0 (by decide) hd
  have e : G.mul b s = G.mul x b := by
    apply Fin.ext
    dsimp only [G,b,s,dihGrp,dihMk,dihMulCoord]
    simp only [Nat.one_mul,Nat.add_zero,Nat.div_self hd,Nat.mod_self,
      Nat.div_eq_of_lt a.isLt,Nat.mod_eq_of_lt a.isLt,hx,Nat.zero_add,↓reduceIte,
      one_ne_zero]
    rw [← ha,Nat.mod_add_mod,Nat.add_assoc,
      show a.val + (d - a.val) = d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
  change G.mul (G.mul b s) (G.inv b) = x
  erw [e,G.mul_assoc,G.mul_inv,G.mul_one]

lemma flipOpen : HasOpenConjClass dih3Sys dih3Flip 0 := by
  intro x hx
  let r := fun i => half i (x.val i).val
  have hr (i) : r i < N i := Nat.mod_lt _ (pos i)
  let a : Elem dih3Sys := {
    val := fun i => ⟨r i, by change r i < 2*N i; have := hr i; omega⟩
    compat := by
      intro i
      apply Fin.ext
      change r (i+1) / N (i+1) * N i + r (i+1) % N (i+1) % N i = r i
      rw [Nat.div_eq_of_lt (hr _),Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (hr _)]
      unfold r
      rw [halfCompat, ← x.compat i]
      change half i _ = half i ((x.val (i+1)).val / N (i+1) * N i +
        (x.val (i+1)).val % N (i+1) % N i)
      unfold half
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm _ (N i),Nat.mul_add_mod] }
  refine ⟨a,extE fun i => ?_⟩
  have hs : (x.val i).val / N i = 1 := by
    rw [sign, show x.val 0 = dih3Flip.val 0 from hx]
    rfl
  exact flipCalc (pos i) _ hs ⟨r i,hr i⟩ (double i _)

end Cover

open Cover

theorem OMA.solution : type_of% @OMA.S_mo_444915.main := by
  refine ⟨⟨?_, torsFree⟩, quotient, ⟨flipOpen, dno⟩, product, ?_, ?_, zno⟩
  · intro S g m h
    have hf : Full g m := by
      intro y hy i
      obtain ⟨a,rfl⟩ := h y hy
      exact ⟨a.val i,rfl⟩
    exact ⟨rigid hf,tors hf⟩
  · intro m x
    let n := (x.val m).val
    refine ⟨n,natToZ2 n,⟨elemOne _,extE fun i => by
      change (z2Sys.grp i).conj (z2Sys.grp i).one ((natToZ2 n).val i) = _
      let G := z2Sys.grp i
      have e : G.inv G.one = G.one := by simpa only [G.mul_one] using G.inv_mul G.one
      rw [FinGrp.conj, (z2Sys.grp i).one_mul, show (z2Sys.grp i).inv (z2Sys.grp i).one =
        (z2Sys.grp i).one from e, (z2Sys.grp i).mul_one]⟩,?_⟩
    exact Fin.ext (Nat.mod_eq_of_lt (x.val m).isLt)
  · exact fun h => zno ⟨natToZ2,h⟩
