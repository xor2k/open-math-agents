import OMAStatements.S_mo_356334
import Mathlib
open OMA.S_mo_356334
namespace OMA_Helpers

instance (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.neg_add
  nsmul := abNsmul A
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := abZsmul A
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

variable {G Q : Grp} (π : GrpQuot G Q) (M : GMod Q)

lemma inject (a b : Q.Carrier → M.ab.Carrier)
    (h : CohomEq (inflateMod π M) (inflateCocycle π M a) (inflateCocycle π M b)) :
    CohomEq M a b := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x, fun q => ?_⟩
  obtain ⟨g,rfl⟩ := π.surj q
  exact hx g

lemma descend (a : G.Carrier → M.ab.Carrier) (ha : IsCocycle (inflateMod π M) a) :
    VanishesOnKer π M a ↔ ∃ b, IsCocycle M b ∧ a = inflateCocycle π M b := by
  constructor
  · intro h
    choose s hs using π.surj
    have e (g : G.Carrier) : a g = a (s (π.toFun g)) := by
      let t := s (π.toFun g)
      have ht : π.toFun t = π.toFun g := hs _
      have hk : π.toFun (G.mul g (G.inv t)) = Q.one := by
        rw [π.map_mul, ← ht, ← π.map_mul, G.mul_inv]
        have H := π.map_mul G.one t
        rw [G.one_mul] at H
        have E := congrArg (fun x => Q.mul x (Q.inv (π.toFun t))) H
        simp only [Q.mul_inv, Q.mul_assoc, Q.mul_one] at E
        exact E.symm
      have H := ha (G.mul g (G.inv t)) t
      simp only [G.mul_assoc, G.inv_mul, G.mul_one, h _ hk, inflateMod, hk,
        M.act_one, M.ab.zero_add] at H
      exact H
    refine ⟨fun q => a (s q), ?_, funext e⟩
    intro q r
    have H := ha (s q) (s r)
    rw [e (G.mul _ _), π.map_mul, hs, hs] at H
    simpa only [inflateMod, hs] using H
  · rintro ⟨b,hb,rfl⟩ g hg
    have H := hb Q.one Q.one
    rw [Q.one_mul, M.act_one] at H
    simp only [inflateCocycle, hg]
    exact add_left_cancel (show b Q.one + b Q.one = b Q.one + 0 from
      H.symm.trans (add_zero _).symm)

lemma sah (z : Q.Carrier) (l : ℤ) (hz : ∀ g, Q.mul z g = Q.mul g z)
    (hl : ∀ x, M.act z x = abZsmul M.ab l x) (a) (ha : IsCocycle M a) :
    IsCoboundary M (mapZsmul M (l-1) a) := by
  refine ⟨a z, fun g => ?_⟩
  have H := ha z g
  rw [hz, ha, hl] at H
  change a g + M.act g (a z) = a z + l • a g at H
  change (l-1) • a g = M.act g (a z) + -a z
  rw [sub_smul, one_smul, ← sub_eq_iff_eq_add'.mpr H.symm]
  abel

def delta : M.ab.Carrier →+ (Q.Carrier → M.ab.Carrier) :=
  AddMonoidHom.mk' (fun x g => M.act g x - x) (by
    intro x y
    funext g
    change M.act g (M.ab.add x y) - (x+y) = (M.act g x - x) + (M.act g y - y)
    rw [M.act_add]
    change (M.act g x + M.act g y) - (x+y) = _
    abel)

abbrev cl := QuotientAddGroup.mk' (delta M).range

lemma ce (a b : Q.Carrier → M.ab.Carrier) :
    CohomEq M a b ↔ cl M a = cl M b := by
  rw [← sub_eq_zero, ← map_sub, show ∀ x, cl M x = 0 ↔ x ∈ (delta M).range from fun x => QuotientAddGroup.eq_zero_iff _]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, funext fun g => (h g).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨x, fun g => congrFun h.symm g⟩

lemma cb (a : Q.Carrier → M.ab.Carrier) :
    IsCoboundary M a ↔ cl M a = 0 := by
  rw [show ∀ x, cl M x = 0 ↔ x ∈ (delta M).range from fun x => QuotientAddGroup.eq_zero_iff _]
  exact ⟨fun ⟨x,h⟩ => ⟨x,(funext h).symm⟩, fun ⟨x,h⟩ => ⟨x, congrFun h.symm⟩⟩

variable {r : ℕ} {ds : List ℕ} {P : ∀ j : Fin ds.length, 0 < ds.get j}
  [nz : ∀ j : Fin ds.length, NeZero (ds.get j)]
  {p : ℕ} {π : GrpQuot G Q} (K : KummerSystem r P p G Q π)

lemma fs (n : ℕ) (x : FGAb r ds) : fgNsmul P n x = n • x := by
  induction n with
  | zero =>
    rw [zero_smul]
    ext <;> simp [fgNsmul]
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    apply Prod.ext
    · funext i
      change ((↑(n+1 : ℕ) : ℤ) * x.1 i) = n * x.1 i + x.1 i
      simp [add_mul]
    · funext j
      apply Fin.ext
      change ((n+1) * (x.2 j).val) % ds.get j =
        (n * (x.2 j).val % ds.get j + (x.2 j).val) % ds.get j
      rw [Nat.mod_add_mod, Nat.succ_mul]

def D {A : Type} [AddCommGroup A] (n : ℕ) (x : A) := ∃ y, x = n • y

lemma fd (n : ℕ) (x : FGAb r ds) : fgMulSub P n x ↔ D n x := by
  simp only [fgMulSub, fs, D]

abbrev T (N : ℕ) := inflateMod π (K.torsMod N)

noncomputable def k (N : ℕ) : FGAb r ds →+ ((G.Carrier → (T K N).ab.Carrier) ⧸ (delta (T K N)).range) :=
  AddMonoidHom.mk' (fun x => cl (T K N) (K.kummer N x)) (by
    intro x y
    refine ((ce _ _ _).mp (K.kummer_add N x y)).trans ?_
    exact map_add (cl (T K N)) (K.kummer N x) (K.kummer N y))

lemma ker (N : ℕ) (x : FGAb r ds) : k K N x = 0 ↔ D (p^N) x := by
  rw [← fd (P := P), ← K.kummer_ker]
  refine Iff.trans ?_ (ce (T K N) _ _).symm
  change _ ↔ k K N x = cl (T K N) 0
  rw [map_zero]

def sub (C : FGSubgroup r P) : AddSubgroup (FGAb r ds) where
  carrier := {x | C.mem x}
  zero_mem' := C.zero_mem
  add_mem' := C.add_mem
  neg_mem' := C.neg_mem

section
variable {A : Type} [AddCommGroup A] {x y : A} {a b : ℕ}

lemma down (h : a ∣ b) (hx : D b x) : D a x := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨z,rfl⟩ := hx
  exact ⟨_, mul_smul a d z⟩

lemma diff (hx : D a x) (hy : D a y) : D a (x-y) := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨z-w, (smul_sub _ _ _).symm⟩

lemma cancelD (h : a.Coprime b) (hx : D b (a • x)) : D b x := by
  obtain ⟨z,hz⟩ := hx
  have he := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one, Nat.cast_one, mul_comm, mul_comm (b : ℤ)] at he
  refine ⟨a.gcdA b • z + a.gcdB b • x, ?_⟩
  have H := congrArg (fun t : ℤ => t • x) he
  simp only [one_smul, add_smul, mul_smul, natCast_zsmul, hz] at H
  exact H.trans (by rw [smul_add, smul_comm b (a.gcdA b), smul_comm b (a.gcdB b)])

lemma combine (h : a.Coprime b) (hx : D a x) (hy : D b x) : D (a*b) x := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,hw⟩ := cancelD h hy
  exact ⟨w, by rw [hw, mul_smul]⟩

lemma splitIndex (p n : ℕ) (hn : 0 < n) :
    ∃ b d : ℕ, d.Coprime p ∧ n ∣ p^b*d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n.Coprime p
    · exact ⟨0,n,h,by simp⟩
    have hg : 1 < n.gcd p := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left p hn) (Ne.symm h)
    obtain ⟨m,hm⟩ := Nat.gcd_dvd_left n p
    have hm' : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hm; omega)
    obtain ⟨b,d,hd,he⟩ := ih m (by nlinarith) hm'
    refine ⟨b+1,d,hd,?_⟩
    rw [pow_succ', mul_assoc]
    exact hm.symm ▸ (Nat.mul_dvd_mul (Nat.gcd_dvd_right n p) he)
end

variable (C : FGSubgroup r P)

lemma effective (sep : ∀ x, IsEllTors P p x → C.mem x → x = fgZero P)
    {b d : ℕ} (hd : d.Coprime p) (hc : ∀ x, fgMulSub P (p^b*d) x → C.mem x)
    (m e : ℕ) (x : FGAb r ds) (hx : C.mem x)
    (h : D (p^(m+b+e)) (p^e • x)) : D (p^m) x := by
  obtain ⟨y,hy⟩ := h
  rw [pow_add, mul_comm, mul_smul] at hy
  have hm : p^b*d ∣ d*p^(m+b) := by
    rw [mul_comm d, pow_add, mul_assoc]
    exact dvd_mul_left _ _
  have H : d • (p^(m+b) • y) ∈ sub C :=
    hc _ ((fd _ _).mpr (down hm ⟨y,(mul_smul ..).symm⟩))
  have he : d • x - d • (p^(m+b) • y) = 0 := by
    apply sep
    · refine ⟨e, ?_⟩
      rw [fs, smul_sub, smul_comm _ d, smul_comm (p^e) d, hy, sub_self]
      rfl
    · exact (sub C).sub_mem ((sub C).nsmul_mem hx d) H
  apply cancelD (hd.pow_right m)
  rw [sub_eq_zero.mp he, smul_comm d, pow_add, mul_smul]
  exact ⟨_,rfl⟩

lemma killed (N e : ℕ) (x : FGAb r ds)
    (h : IsCoboundary (T K N) (mapNsmul (T K N) (p^e) (K.kummer N x))) :
    D (p^N) (p^e • x) := by
  rw [← ker K, map_nsmul]
  exact (map_nsmul (cl (T K N)) (p^e) (K.kummer N x)).symm.trans ((cb _ _).mp h)

omit nz in
lemma vanish {N : ℕ} {x : FGAb r ds} (h : InCongLevel K N x) :
    VanishesOnKer π (K.torsMod N) (K.kummer N x) := by
  obtain ⟨c,_,hv,m,hm⟩ := h
  intro g hg
  change (K.torsMod N).ab.Carrier at m
  have H := hm g
  simp only [mapAdd, mapNeg, inflateMod, hv g hg, hg, (K.torsMod N).act_one] at H
  change K.kummer N x g + -(0 : (K.torsMod N).ab.Carrier) = m + -m at H
  change K.kummer N x g = 0
  simpa using H

omit nz in
lemma lower (N : ℕ) (x : FGAb r ds)
    (h : VanishesOnKer π (K.torsMod (N+1)) (K.kummer (N+1) x)) :
    VanishesOnKer π (K.torsMod N) (K.kummer N x) := by
  obtain ⟨m,hm⟩ := K.kummer_compat N x
  intro g hg
  let f : (K.torsMod (N+1)).ab.Carrier →+ (K.torsMod N).ab.Carrier :=
    AddMonoidHom.mk' _ (K.proj N).map_add
  change (K.torsMod N).ab.Carrier at m
  have H := hm g
  simp only [mapAdd, mapNeg, inflateMod, h g hg, hg, (K.torsMod N).act_one] at H
  change f 0 + -K.kummer N x g = (m : (K.torsMod N).ab.Carrier) + -m at H
  change K.kummer N x g = 0
  simpa using H

lemma equalK (N : ℕ) (x y : FGAb r ds) (h : D (p^N) (x-y)) :
    CohomEq (T K N) (K.kummer N x) (K.kummer N y) := by
  have H := (ker K N _).mpr h
  rw [map_sub, sub_eq_zero] at H
  exact (ce _ _ _).mpr H

lemma defect (hi : IsFiniteIndex P C)
    (sep : ∀ x, IsEllTors P p x → C.mem x → x = fgZero P)
    (ht : H1MonodromyTorsion K)
    (s : ℕ → FGAb r ds) (hs : ∀ N, D (p^N) (s (N+1) - s N))
    (hv : ∀ N, InCongLevel K N (s N) ∧ C.mem (s N)) :
    ∀ m, D (p^m) (s m) := by
  choose f hf he using fun N => (descend π _ _ (K.kummer_cocycle N (s N))).mp
    (vanish K (hv N).1)
  have hc (N : ℕ) : CohomEq (K.torsMod N)
      (fun q => (K.proj N).toFun (f (N+1) q)) (f N) := by
    apply inject π
    have H := ((ce _ _ _).mp (K.kummer_compat N (s (N+1)))).trans
      ((ce _ _ _).mp (equalK K N _ _ (hs N)))
    rw [he (N+1), he N] at H
    exact (ce _ _ _).mpr H
  obtain ⟨e,he'⟩ := ht f hf hc
  obtain ⟨n,hn,hn'⟩ := hi
  obtain ⟨b,d,hd,hd'⟩ := splitIndex p n hn
  intro m
  have H (j : ℕ) : D (p^m) (s (m+j)) → D (p^m) (s m) := by
    induction j with
    | zero => exact id
    | succ j ih =>
      intro h
      apply ih
      simpa [Nat.add_assoc] using diff h (down (pow_dvd_pow p (Nat.le_add_right m j)) (hs (m+j)))
  apply H (b+e)
  rw [← Nat.add_assoc]
  refine effective C sep hd (fun x h => hn' x ((fd _ _).mpr (down hd' ((fd _ _).mp h))))
    m e _ (hv _).2 (killed K _ _ _ ?_)
  generalize m+b+e = N
  rw [he N]
  obtain ⟨z,hz⟩ := he' N
  exact ⟨z,fun g => hz (π.toFun g)⟩

open Filter

lemma pick (x : ℕ → FGAb r ds) (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ᶠ j in (Ultrafilter.of (atTop : Filter ℕ)).toFilter, D n (x i - x j) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let f (i : ℕ) := ((fun t : Fin r => ((x i).1 t : ZMod n)), (x i).2)
  have he : ∃ᶠ i in (Ultrafilter.of (atTop : Filter ℕ)).toFilter, ∃ a, f i = a :=
    (Eventually.of_forall fun i => Exists.intro (f i) rfl).frequently
  obtain ⟨a,ha⟩ := frequently_exists.mp he
  have H := ha.eventually
  obtain ⟨i,hi,hi'⟩ := (H.and ((eventually_ge_atTop N).filter_mono (Ultrafilter.of_le atTop))).exists
  refine ⟨i,hi',H.mono fun j hj => ?_⟩
  have h := hj.trans hi.symm
  have h₂ := congrArg Prod.snd h
  change (x j).2 = (x i).2 at h₂
  have h₁ (t : Fin r) : (n : ℤ) ∣ (x i).1 t - (x j).1 t :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (congrFun (congrArg Prod.fst h) t))
  choose y hy using h₁
  refine ⟨(y,0),Prod.ext ?_ ?_⟩
  · funext t
    change (x i).1 t - (x j).1 t = n • y t
    rw [nsmul_eq_mul, hy]
  · change (x i).2 - (x j).2 = n • (0 : (j : Fin ds.length) → Fin (ds.get j))
    rw [h₂, sub_self, smul_zero]

lemma uniform (hp : 2 ≤ p) (hi : IsFiniteIndex P C)
    (sep : ∀ x, IsEllTors P p x → C.mem x → x = fgZero P)
    (ht : H1MonodromyTorsion K) (m : ℕ) :
    ∃ N, m ≤ N ∧ ∀ x, InCongLevel K N x → C.mem x → fgMulSub P (p^m) x := by
  by_contra! h
  choose x hx hc hn using fun i => h (m+i) (Nat.le_add_right _ _)
  choose i hi' he using fun N => pick x (p^N) (pow_pos (by omega) _) N
  have hs (N : ℕ) : D (p^N) (x (i (N+1)) - x (i N)) := by
    obtain ⟨j,hj,hj'⟩ := ((he (N+1)).and (he N)).exists
    simpa using diff (down (pow_dvd_pow p (Nat.le_succ N)) hj) hj'
  apply hn (i m)
  apply (fd _ _).mpr
  refine defect K C hi sep ht (fun N => x (i N)) hs ?_ m
  intro N
  refine ⟨⟨_,K.kummer_cocycle N _,?_,(ce _ _ _).mpr rfl⟩, hc _⟩
  have H := vanish K (hx (i N))
  have L : N ≤ m+i N := by have := hi' N; omega
  generalize m+i N = t at L H
  induction L with
  | refl => exact H
  | step _ ih => exact ih (lower K _ _ H)

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356334.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro G Q π M
    exact ⟨fun a b _ _ => inject π M a b, descend π M⟩
  · intro G M
    exact sah M
  · intro r ds P p hp G Q π K h
    let _ : ∀ j : Fin ds.length, NeZero (ds.get j) := fun j => ⟨(P j).ne'⟩
    by_contra hr
    let x : FGAb r ds := (fun _ => 1,0)
    obtain ⟨e,he⟩ := h (fun _ => x) (by
      intro N
      apply (fd _ _).mpr
      change D (p^N) (x + -x)
      exact ⟨0, by rw [add_neg_cancel, smul_zero]⟩)
    obtain ⟨y,hy⟩ := killed K (e+1) e x (he _)
    let i : Fin r := ⟨0,by omega⟩
    have H := congrArg (fun z : FGAb r ds => z.1 i) hy
    change p^e • (1 : ℤ) = p^(e+1) • y.1 i at H
    rw [nsmul_eq_mul, mul_one, nsmul_eq_mul] at H
    have hd : p^(e+1) ∣ p^e := Int.natCast_dvd_natCast.mp ⟨_,H⟩
    exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) hd)) (pow_lt_pow_right₀ hp (Nat.lt_succ_self e))
  · intro r ds P p hp G Q π K C hi sep
    let _ : ∀ j : Fin ds.length, NeZero (ds.get j) := fun j => ⟨(P j).ne'⟩
    constructor
    · intro ht
      refine ⟨?_,uniform K C hp hi sep ht⟩
      intro s hs hv N
      apply (fd _ _).mpr
      change D (p^N) (s N + -0)
      rw [neg_zero, add_zero]
      exact defect K C hi sep ht s (fun j => by rw [sub_eq_add_neg]; exact (fd _ _).mp (hs j)) hv N
    · intro c b d hd hc hk m x hx hm
      apply (fd _ _).mpr
      apply effective C sep hd hc m c x hm
      apply killed K
      obtain ⟨f,hf,he⟩ := (descend π _ _ (K.kummer_cocycle _ x)).mp (vanish K hx)
      rw [he]
      obtain ⟨z,hz⟩ := hk _ f hf
      exact ⟨z,fun g => hz (π.toFun g)⟩
  · intro r ds P Cong fin inter prime U
    let _ : ∀ j : Fin ds.length, NeZero (ds.get j) := fun j => ⟨(P j).ne'⟩
    constructor
    · rintro ⟨n,hn,hu⟩
      suffices ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub P n x by
        obtain ⟨C,hC,h⟩ := this
        exact ⟨C,hC,fun x hx => hu x (h x hx)⟩
      clear hu
      induction n using Nat.recOnPrimeCoprime with
      | zero => omega
      | prime_pow p n h =>
        apply prime p n
        refine ⟨h.two_le, fun a b he => ?_⟩
        simpa only [Nat.isUnit_iff] using h.isUnit_or_isUnit he
      | coprime a b ha hb h ia ib =>
        obtain ⟨A,hA,hA'⟩ := ia (by omega)
        obtain ⟨B,hB,hB'⟩ := ib (by omega)
        obtain ⟨C,hC,hC'⟩ := inter A B hA hB
        refine ⟨C,hC,fun x hx => (fd _ _).mpr ?_⟩
        obtain ⟨u,v⟩ := hC' x hx
        exact combine h ((fd _ _).mp (hA' x u)) ((fd _ _).mp (hB' x v))
    · rintro ⟨C,hC,h⟩
      obtain ⟨n,hn,he⟩ := fin C hC
      exact ⟨n,hn,fun x hx => h x (he x hx)⟩
