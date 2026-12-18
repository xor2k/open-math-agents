import OMAStatements.S_mo_242929
import Mathlib

open OMA.S_mo_242929
namespace Transfer

section
variable {A B : Type} {z : A} {a : A → A → A} {i : A → A}
  {w : B} {b : B → B → B} {j : B → B} {f : A → B}

lemma rz (G : IsAbGroup A z a i) (x) : a x z = x :=
  (G.2.1 _ _).trans (G.2.2.1 x)

lemma uniq (G : IsAbGroup A z a i) {x y} (e : a x y = z) : x = i y := by
  rw [← rz G x, ← G.2.2.2 y, G.2.1 (i y), ← G.1, e, G.2.2.1]

lemma iz (G : IsAbGroup A z a i) : i z = z :=
  (uniq G (G.2.2.1 z)).symm

lemma ii (G : IsAbGroup A z a i) (x) : i (i x) = x :=
  (uniq G ((G.2.1 x (i x)).trans (G.2.2.2 x))).symm

lemma swap (G : IsAbGroup A z a i) (x y u v) :
    a (a x y) (a u v) = a (a x u) (a y v) := by
  rw [G.1, ← G.1 y, G.2.1 y u, G.1 u, G.1]

lemma ia (G : IsAbGroup A z a i) (x y) : i (a x y) = a (i x) (i y) := by
  symm
  apply uniq G
  rw [swap G, G.2.2.2, G.2.2.2, G.2.2.1]

lemma hz (G : IsAbGroup A z a i) (H : IsAbGroup B w b j) (F : IsHom a b f) :
    f z = w := by
  have e := F z z
  rw [G.2.2.1] at e
  have t := congrArg (b (j (f z))) e
  rw [H.2.2.2, ← H.1, H.2.2.2, H.2.2.1] at t
  exact t.symm

lemma hi (G : IsAbGroup A z a i) (H : IsAbGroup B w b j) (F : IsHom a b f) (x) :
    f (i x) = j (f x) := by
  apply uniq H
  rw [← F, G.2.2.2, hz G H F]

lemma sndZ (p : A × B) (m : ℤ) :
    (zsmul (z,w) (fun x y => (a x.1 y.1,b x.2 y.2)) (fun x => (i x.1,j x.2)) m p).2 =
    zsmul w b j m p.2 := by
  have e (n : ℕ) :
      (nsmul (z,w) (fun x y => (a x.1 y.1,b x.2 y.2)) n p).2 = nsmul w b n p.2 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [nsmul, ih]
  cases m <;> simp only [zsmul, e]

end

def val (k n : ℕ) (x : SphereObj k n) : ℤ :=
  if h : n = k then cast (by simp [SphereObj, h]) x else 0

lemma inj (k n : ℕ) : Function.Injective (val k n) := by
  by_cases h : n = k
  · subst n
    intro x y e
    simp only [val] at e
    have t := congrArg (cast (by simp [SphereObj] : ℤ = SphereObj k k)) e
    simpa using t
  · have : Subsingleton (SphereObj k n) := by simp [SphereObj, h]; infer_instance
    exact fun _ _ _ => Subsingleton.elim _ _

lemma transport₂ {A B : Type} (e : A = B) (f : B → B → B) (x y : A) :
    cast e ((show (A → A → A) = (B → B → B) by rw [e]).mpr f x y) =
      f (cast e x) (cast e y) := by cases e; rfl

@[simp] lemma va (k n : ℕ) (x y : SphereObj k n) :
    val k n (sphereAdd k n x y) = val k n x + val k n y := by
  by_cases h : n = k
  · simp only [val, sphereAdd, dif_pos h]
    exact transport₂ (by simp [SphereObj,h] : SphereObj k n = ℤ) (· + ·) x y
  · simp [val,h]

lemma transport {A B : Type} (e : A = B) (f : B → B) (x : A) :
    cast e ((show (A → A) = (B → B) by rw [e]).mpr f x) = f (cast e x) := by
  cases e
  rfl

@[simp] lemma vz (k n) : val k n (sphereZero k n) = 0 := by
  by_cases h : n = k
  · simp only [val, sphereZero, dif_pos h]
    exact (show ∀ {A : Type} (e : A = ℤ), cast e (e.mpr (0 : ℤ)) = 0 from
      fun e => by simp) (by simp [SphereObj,h] : SphereObj k n = ℤ)
  · simp [val,h]

@[simp] lemma vi (k n) (x : SphereObj k n) :
    val k n (sphereNeg k n x) = -val k n x := by
  by_cases h : n = k
  · simp only [val, sphereNeg, dif_pos h]
    exact transport (by simp [SphereObj,h] : SphereObj k n = ℤ) Neg.neg x
  · simp [val,h]

@[simp] lemma vd (k n) (q : ℤ) (x : SphereObj k n) :
    val k n (sphereDegMap k q n x) = q * val k n x := by
  by_cases h : n = k
  · simp only [val, sphereDegMap, dif_pos h]
    exact transport (by simp [SphereObj,h] : SphereObj k n = ℤ) (q * ·) x
  · simp [val,h]

lemma scale {A : Type} (z : A) (a : A → A → A) (i : A → A) (f : A → ℤ)
    (Z : f z = 0) (P : ∀ x y, f (a x y) = f x + f y) (N : ∀ x, f (i x) = -f x)
    (m : ℤ) (x : A) : f (zsmul z a i m x) = m * f x := by
  have t (n : ℕ) : f (nsmul z a n x) = n * f x := by
    induction n with
    | zero => simp [nsmul,Z]
    | succ n ih => rw [nsmul,P,ih]; push_cast; ring
  cases m <;> simp [zsmul,N,t,Int.negSucc_eq] <;> ring

abbrev C (k : ℕ) := ConeObj (SphereObj k) (SphereObj k)
abbrev Z (k) := coneZero (sphereZero k) (sphereZero k)
abbrev A (k) := coneAdd (sphereAdd k) (sphereAdd k)
abbrev I (k) := coneNeg (sphereNeg k) (sphereNeg k)

def fst (k : ℕ) : ∀ n, C k n → SphereObj k n
  | 0, x => x
  | _+1, x => x.1

@[simp] lemma vs (k n) (m : ℤ) (x : C k n) :
    val k n (fst k n (zsmul (Z k n) (A k n) (I k n) m x)) = m * val k n (fst k n x) := by
  apply scale (Z k n) (A k n) (I k n) (fun y => val k n (fst k n y))
  · cases n <;> exact vz _ _
  · cases n <;> exact fun _ _ => va _ _ _ _
  · cases n <;> exact fun _ => vi _ _ _

@[simp] lemma vt (k n) (m : ℤ) (x : C k (n+1)) :
    val k n (zsmul (Z k (n+1)) (A k (n+1)) (I k (n+1)) m x).2 = m * val k n x.2 :=
  scale _ _ _ (fun y : C k (n+1) => val k n y.2) (vz k n)
    (fun _ _ => va _ _ _ _) (fun _ => vi _ _ _) m x

lemma linear (k n) (f : SphereObj k n → ℤ)
    (P : ∀ x y, f (sphereAdd k n x y) = f x + f y) (q : ℤ) (x : SphereObj k n) :
    f (sphereDegMap k q n x) = q * f x := by
  have E (y) : sphereAdd k n (sphereNeg k n y) y = sphereZero k n := by
    apply inj k n
    simp
  have B : sphereNeg k n (sphereZero k n) = sphereZero k n := by
    apply inj k n
    simp
  have L (y) := P (sphereNeg k n y) y
  simp only [E] at L
  have O := L (sphereZero k n)
  rw [B] at O
  have W : f (sphereZero k n) = 0 := by omega
  have R : sphereDegMap k q n x =
      zsmul (sphereZero k n) (sphereAdd k n) (sphereNeg k n) q x := by
    apply inj k n
    rw [vd, scale _ _ _ _ (vz k n) (va k n) (vi k n)]
  rw [R, scale _ _ _ _ W P (fun y => by have := L y; omega)]

abbrev D (k q) := coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k)
  (sphereDiff k) (sphereDegMap k q)
abbrev inc (k) := coneIncl (X := SphereObj k) (sphereZero k)

lemma diff (k n q) (y : C k (n+1)) :
    D k q n y = inc k n (sphereDegMap k q n y.2) := by
  obtain ⟨x,s⟩ := y
  cases n
  · apply inj k 0
    simp [D, coneDiff, sphereDiff, inc, coneIncl]
  · apply Prod.ext
    · apply inj k _
      simp [D, coneDiff, sphereDiff, inc, coneIncl]
    · apply inj k _
      simp [D, coneDiff, sphereDiff, inc, coneIncl]

lemma fa (k n) (x y : C k n) :
    fst k n (A k n x y) = sphereAdd k n (fst k n x) (fst k n y) := by
  cases n <;> rfl

lemma fi (k n) (x : SphereObj k n) : fst k n (inc k n x) = x := by
  cases n <;> rfl

end Transfer
open Transfer

theorem OMA.solution : type_of% @OMA.S_mo_242929.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X S Z A I D z a i d c H G F
    have dz (n) := hz (H.1 _) (H.1 _) (H.2.1 n)
    have ez (n) := hz (G.1 _) (G.1 _) (G.2.1 n)
    have cz (n) := hz (G.1 _) (H.1 _) (F.1 n)
    have add (n) (x y : X (n+1)) (s t : S n) :
        A n (D n (A _ x y)) (c n (a n s t)) =
        A n (A n (D n x) (c n s)) (A n (D n y) (c n t)) := by
      rw [H.2.1 n, F.1 n, swap (H.1 n)]
    have sq (n) (x : X (n+2)) (s : S (n+1)) :
        A n (D n (A _ (D _ x) (c _ s))) (c n (i n (d n s))) = Z n := by
      rw [H.2.1 n, H.2.2, (H.1 n).2.2.1, F.2, hi (G.1 n) (H.1 n) (F.1 n),
        (H.1 n).2.1, (H.1 n).2.2.2]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro (_|n)
      · exact H.1 0
      · exact ⟨fun _ _ _ => Prod.ext ((H.1 _).1 _ _ _) ((G.1 _).1 _ _ _),
          fun _ _ => Prod.ext ((H.1 _).2.1 _ _) ((G.1 _).2.1 _ _),
          fun _ => Prod.ext ((H.1 _).2.2.1 _) ((G.1 _).2.2.1 _),
          fun _ => Prod.ext ((H.1 _).2.2.2 _) ((G.1 _).2.2.2 _)⟩
    · rintro (_|n) ⟨x,s⟩ ⟨y,t⟩
      · exact add 0 x y s t
      · exact Prod.ext (add _ x y s t)
          ((congrArg (i n) (G.2.1 n s t)).trans (ia (G.1 n) _ _))
    · rintro (_|n) ⟨x,s⟩
      · exact sq 0 x s
      · refine Prod.ext (sq _ x s) ?_
        change i n (d n (i _ (d _ s))) = z n
        rw [hi (G.1 _) (G.1 _) (G.2.1 n), ii (G.1 n), G.2.2]
    · rintro (_|n) x y
      · rfl
      · exact Prod.ext rfl ((G.1 n).2.2.1 _).symm
    · rintro (_|n) x
      · exact (congrArg (A 0 (D 0 x)) (cz 0)).trans (rz (H.1 0) _)
      · exact Prod.ext ((congrArg (A _ (D _ x)) (cz _)).trans (rz (H.1 _) _))
          ((congrArg (i n) (ez n)).trans (iz (G.1 n)))
    · rintro (_|n) x y <;> rfl
    · rintro (_|n) x <;> rfl
    · rintro (_|n) x <;> rfl
    · refine ⟨fun n s => (Z (n+1),s), fun n x y => Prod.ext ((H.1 _).2.2.1 _).symm rfl, ?_, ?_⟩
      · intro s
        change A 0 (c 0 s) (I 0 (Z 0)) = A 0 (D 0 (Z 1)) (c 0 s)
        rw [iz (H.1 _), dz, rz (H.1 _), (H.1 _).2.2.1]
      · intro n s
        apply Prod.ext
        · change A _ (c _ s) (I _ (Z _)) = A _ (A _ (D _ (Z _)) (c _ s)) (Z (n+1))
          rw [iz (H.1 _), dz, rz (H.1 _), rz (H.1 _), (H.1 _).2.2.1]
        · exact ((G.1 n).2.2.1 _).trans ((iz (G.1 n)).trans ((G.1 n).2.2.2 _).symm)
  · intro X S Z A I D z a i d c m tau G T
    obtain ⟨h,hh,_,e⟩ := T
    refine ⟨fun n x => i n (h n x).2, ?_, fun _ => rfl, ?_⟩
    · intro n x y
      exact (congrArg (fun p : X (n+1) × S n => i n p.2) (hh n x y)).trans
        (ia (G.1 n) _ _)
    · rintro n ⟨x,s⟩
      let y : X (n+1) × S n := (x,s)
      let u := (h (n+1) y).2
      let v := (h n (coneDiff A i D d c n y)).2
      have t := congrArg (fun p : X (n+1) × S n => p.2) (e n y)
      change a n (z n) (i n (zsmul (Z (n+1),z n)
        (fun x y => (A _ x.1 y.1,a n x.2 y.2)) (fun x => (I _ x.1,i n x.2)) m y).2) =
        a n (i n (d n u)) v at t
      rw [(G.1 n).2.2.1, sndZ] at t
      change a n (zsmul (z n) (a n) (i n) m y.2) (i n (z n)) =
        a n (i n (d n (i _ u))) (i n v)
      rw [iz (G.1 n), rz (G.1 n), hi (G.1 _) (G.1 _) (G.2.1 n), ← ia (G.1 n),
        ← t, ii (G.1 n)]
  · intro k q m
    constructor
    · rintro ⟨tau, _, h, hh, _, e⟩
      let f := fun x => val k k (h k (inc k k x)).2
      have P (x y) : f (sphereAdd k k x y) = f x + f y := by
        have J (n) (s t : SphereObj k n) :
            inc k n (sphereAdd k n s t) = A k n (inc k n s) (inc k n t) := by
          cases n
          · rfl
          · refine Prod.ext rfl ?_
            apply inj k _
            simp [inc, coneIncl, A, coneAdd]
        unfold f
        rw [J, hh k]
        exact va _ _ _ _
      let s := cast (by simp [SphereObj] : ℤ = SphereObj k k) (1 : ℤ)
      have one : val k k s = 1 := by simp [val,s]
      let y : C k (k+1) := (sphereZero k _,s)
      have T := congrArg (fun p : C k (k+1) => val k k p.2) (e k y)
      change val k k (sphereAdd k k (sphereZero k k)
        (sphereNeg k k (zsmul (Z k _) (A k _) (I k _) m y).2)) =
        val k k (sphereAdd k k (sphereNeg k k (sphereZero k k)) (h k (D k q k y)).2) at T
      rw [va, vz, vi, vt, va, vi, vz, diff] at T
      change 0 + -(m * val k k s) = -0 + f (sphereDegMap k q k s) at T
      rw [one, linear k k f P] at T
      exact ⟨-f s, by rw [mul_neg]; omega⟩
    · rintro ⟨r, rfl⟩
      let h : ∀ n, C k n → C k (n+1) :=
        fun n y => (sphereZero k _, sphereDegMap k (-r) n (fst k n y))
      refine ⟨fun n _ => sphereZero k n, ⟨?_, fun _ _ => rfl⟩, h, ?_, ?_, ?_⟩
      · intro n x y
        apply inj k n
        simp
      · intro n x y
        apply Prod.ext
        · apply inj k (n+1)
          change val k _ (sphereZero k _) = val k _ (sphereAdd k _ (sphereZero k _) (sphereZero k _))
          simp
        · apply inj k n
          change val k n (sphereDegMap k (-r) n (fst k n (A k n x y))) =
            val k n (sphereAdd k n (sphereDegMap k (-r) n (fst k n x))
              (sphereDegMap k (-r) n (fst k n y)))
          simp [fa, mul_add]
      · intro x
        apply inj k 0
        change val k 0 (sphereAdd k 0 (sphereZero k 0)
          (sphereNeg k 0 (fst k 0 (zsmul (Z k 0) (A k 0) (I k 0) (q*r) x)))) =
          val k 0 (fst k 0 (D k q 0 (h 0 x)))
        rw [diff, fi, va, vz, vi, vs, vd]
        change 0 + -(q*r*val k 0 (fst k 0 x)) =
          q * val k 0 (sphereDegMap k (-r) 0 (fst k 0 x))
        rw [vd]
        ring
      · intro n x
        apply Prod.ext
        · apply inj k (n+1)
          change val k _ (sphereAdd k _ (sphereZero k _)
            (sphereNeg k _ (fst k (n+1) (zsmul (Z k _) (A k _) (I k _) (q*r) x)))) =
            val k _ (sphereAdd k _ (fst k (n+1) (D k q _ (h _ x))) (sphereZero k _))
          rw [diff, fi, va, vz, vi, vs, va, vz, vd]
          dsimp only [h]
          rw [vd]
          ring
        · apply inj k n
          change val k n (sphereAdd k n (sphereZero k n)
            (sphereNeg k n (zsmul (Z k _) (A k _) (I k _) (q*r) x).2)) =
            val k n (sphereAdd k n (sphereNeg k n (sphereZero k n))
              (sphereDegMap k (-r) n (fst k n (D k q n x))))
          rw [diff, fi, va, vz, vi, vt, va, vi, vz, vd, vd]
          ring
