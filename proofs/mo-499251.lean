import OMAStatements.S_mo_499251

open OMA.S_mo_499251 CA

section
variable {A : Type} [CA A]

lemma app_I (a : A) : app (app (app S K) K) a = a := by
  rw [app_S, app_K]

lemma p0_pair (x y : A) : p0 (pair x y) = x := by
  simp only [p0, pair, app_S, app_K]

lemma p1_pair (x y : A) : p1 (pair x y) = y := by
  simp only [p1, pair, app_S, app_K]

def Bc (f g : A) : A := app (app S (app K f)) g

lemma app_Bc (f g x : A) : app (Bc f g) x = app f (app g x) := by
  unfold Bc
  rw [app_S, app_K]

def Cc (g : A) : A := app (app S (app (app S (app K S)) K)) (app K g)

lemma app_Cc (g e : A) : app (Cc g) e = Bc e g := by
  unfold Cc Bc
  rw [app_S, app_S, app_K, app_K]

def lift2 (g h : A) : A :=
  app (app S (Bc S (Bc (app S (app (app S K) K)) (Bc K g)))) (Bc K h)

lemma app_lift2 (g h e : A) : app (lift2 g h) e = pair (app g e) (app h e) := by
  unfold lift2 pair
  rw [app_S]
  simp only [app_Bc]

def P0 : A := app (app S (app (app S K) K)) (app K K)

def P1 : A := app (app S (app (app S K) K)) (app K (app K (app (app S K) K)))

lemma app_P0 (e : A) : app P0 e = p0 e := by
  unfold P0 p0
  rw [app_S, app_I, app_K]

lemma app_P1 (e : A) : app P1 e = p1 e := by
  unfold P1 p1
  rw [app_S, app_I, app_K]

def J : Shape → A
  | .atom => K
  | .and a b => pair (J a) (J b)
  | .imp _ b => app K (app K (J b))
  | .all a => app K (J a)
  | .ex a => J a

lemma exists_XY (s : Shape) : ∃ X Y : A, ∀ p : Fm A s,
    (∀ e, Real p e → Real (rz p (app X e)) (J s)) ∧
    (∀ x d, Real (rz p x) d → Real p (app Y x)) ∧
    (∀ x d, Real (rz p x) d → Real (rz p x) (J s)) := by
  induction s with
  | atom =>
    refine ⟨K, K, fun p => ?_⟩
    cases p with
    | atom P =>
      refine ⟨fun e h => ?_, fun x d h => ?_, fun x d h => ?_⟩
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        exact h
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        exact h
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        exact h
  | and a b iha ihb =>
    obtain ⟨Xa, Ya, ha⟩ := iha
    obtain ⟨Xb, Yb, hb⟩ := ihb
    refine ⟨lift2 (Bc Xa P0) (Bc Xb P1), lift2 (Bc Ya P0) (Bc Yb P1), fun p => ?_⟩
    cases p with
    | and p q =>
      refine ⟨fun e h => ?_, fun x d h => ?_, fun x d h => ?_⟩
      · simp only [rz, OMA.S_mo_499251.Real, J, app_lift2, app_Bc, app_P0, app_P1, p0_pair, p1_pair]
        exact ⟨(ha p).1 _ h.1, (hb q).1 _ h.2⟩
      · simp only [OMA.S_mo_499251.Real, app_lift2, app_Bc, app_P0, app_P1, p0_pair, p1_pair]
        exact ⟨(ha p).2.1 _ _ h.1, (hb q).2.1 _ _ h.2⟩
      · simp only [rz, OMA.S_mo_499251.Real, J, p0_pair, p1_pair]
        exact ⟨(ha p).2.2 _ _ h.1, (hb q).2.2 _ _ h.2⟩
  | imp a b iha ihb =>
    obtain ⟨Xa, Ya, ha⟩ := iha
    obtain ⟨Xb, Yb, hb⟩ := ihb
    refine ⟨Bc (app S (app K Xb)) (Cc Ya), Bc (app S (app K Yb)) (Cc Xa), fun p => ?_⟩
    cases p with
    | imp p q =>
      have comp : ∀ f g e y : A, app (app (Bc (app S (app K f)) (Cc g)) e) y = app f (app e (app g y)) := by
        intro f g e y
        rw [app_Bc, app_Cc]
        change app (Bc f (Bc e g)) y = _
        rw [app_Bc, app_Bc]
      have hx := comp Xb Ya
      have hy := comp Yb Xa
      refine ⟨fun e h => ?_, fun x d h => ?_, fun x d h => ?_⟩
      · intro y d hd
        rw [hx]
        simp only [J, app_K]
        exact (hb q).1 _ (h _ ((ha p).2.1 _ _ hd))
      · intro c hc
        rw [hy]
        exact (hb q).2.1 _ _ (h (app Xa c) (J a) ((ha p).1 c hc))
      · intro y d' hd
        simp only [J, app_K]
        exact (hb q).2.2 _ _ (h y d' hd)
  | all a iha =>
    obtain ⟨Xa, Ya, ha⟩ := iha
    refine ⟨app S (app K Xa), app S (app K Ya), fun p => ?_⟩
    cases p with
    | all f =>
      have h' : ∀ g e z : A, app (app (app S (app K g)) e) z = app g (app e z) := by
        intro g e z
        rw [app_S, app_K]
      refine ⟨fun e h => ?_, fun x d h => ?_, fun x d h => ?_⟩
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        intro z
        rw [h']
        simp only [J, app_K]
        exact (ha (f z)).1 _ (h z)
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        intro z
        rw [h']
        exact (ha (f z)).2.1 _ _ (h z)
      · simp only [rz, OMA.S_mo_499251.Real] at h ⊢
        intro z
        simp only [J, app_K]
        exact (ha (f z)).2.2 _ _ (h z)
  | ex a iha =>
    obtain ⟨Xa, Ya, ha⟩ := iha
    refine ⟨lift2 P0 (Bc Xa P1), lift2 P0 (Bc Ya P1), fun p => ?_⟩
    cases p with
    | ex f =>
      refine ⟨fun e h => ?_, fun x d h => ?_, fun x d h => ?_⟩
      · simp only [rz, J, app_lift2, app_Bc, app_P0, app_P1, p0_pair, p1_pair]
        exact (ha _).1 _ h
      · simp only [OMA.S_mo_499251.Real, app_lift2, app_Bc, app_P0, app_P1, p0_pair, p1_pair]
        exact (ha _).2.1 _ _ h
      · exact (ha _).2.2 _ _ h

end

theorem OMA.solution : type_of% @OMA.S_mo_499251.main := by
  intro A _
  have noex : ∀ s : Shape, NoEx (rzShape s) := by
    intro s
    induction s with
    | atom => trivial
    | and a b x y => exact ⟨x, y⟩
    | imp a b x y => exact ⟨x, y⟩
    | all a x => exact x
    | ex a x => exact x
  have main : ∀ s : Shape, ∃ f g : A, ∀ p : Fm A s,
      (∀ e, Real p e → Real (Fm.ex fun x => rz p x) (app f e)) ∧
      (∀ d, Real (Fm.ex fun x => rz p x) d → Real p (app g d)) := by
    intro s
    obtain ⟨X, Y, h⟩ := exists_XY (A := A) s
    refine ⟨lift2 X (app K (J s)), Bc Y P0, fun p => ⟨fun e he => ?_, fun d hd => ?_⟩⟩
    · simp only [OMA.S_mo_499251.Real, app_lift2, p0_pair, p1_pair, app_K]
      exact (h p).1 e he
    · rw [app_Bc, app_P0]
      exact (h p).2.1 _ _ hd
  refine ⟨noex, ?_, main, ?_, ?_⟩
  · intro s
    obtain ⟨X, Y, h⟩ := exists_XY (A := A) s
    exact ⟨J s, fun p x d hd => (h p).2.2 x d hd⟩
  · intro s p
    obtain ⟨X, Y, h⟩ := exists_XY (A := A) s
    exact ⟨fun ⟨e, he⟩ => ⟨_, _, (h p).1 e he⟩, fun ⟨x, d, hd⟩ => ⟨_, (h p).2.1 x d hd⟩⟩
  · rintro ⟨a, b, hab⟩ ⟨dec, hdec⟩
    obtain ⟨g, hg⟩ : ∃ g : A, ∀ x : A, app g x = app (app (app (app dec x) a) b) a :=
      ⟨app (app S (app (app S (app (app S dec) (app K a))) (app K b))) (app K a), fun x => by
        rw [app_S, app_S, app_S, app_K, app_K]⟩
    obtain ⟨w, hw⟩ : ∃ w : A, ∀ v : A, app w v = app g (app v v) :=
      ⟨app (app S (app K g)) (app (app S (app (app S K) K)) (app (app S K) K)), fun v => by
        rw [app_S, app_K, app_S, app_I]⟩
    have fix : app g (app w w) = app w w := (hw w).symm
    have h := hg (app w w)
    rw [fix] at h
    rcases hdec (app w w) a with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2, app_K] at h
      exact hab (e1.symm.trans h)
    · rw [e2, app_K, app_I] at h
      exact e1 h
