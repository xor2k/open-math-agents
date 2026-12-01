import OMAStatements.S_mo_224388

open OMA.S_mo_224388

theorem OMA.solution : type_of% @OMA.S_mo_224388.main := by
  intro I P F S G inc T A B a b X μ hX hμ hgen
  classical
  let bT : Ops P S B := fun i f => b i (T i f)
  let evalA : Term P S X → A := Term.eval a Subtype.val
  let evalB : Term P S X → B := Term.eval bT μ
  have eval_hom (g : A → B) (hg : ∀ x : X, g x.val = μ x)
      (hhom : IsHom a bT g) (t : Term P S X) : g (evalA t) = evalB t := by
    induction t with
    | var x => exact hg x
    | app i f ts ih =>
      change g (a i f (fun j => evalA (ts j))) = bT i f (fun j => evalB (ts j))
      rw [hhom i f]
      exact congrArg (bT i f) (funext ih)
  constructor
  · rintro ⟨g, ⟨hg, hhom⟩, _⟩ s t hst
    exact (eval_hom g hg hhom s).symm.trans
      ((congrArg g hst).trans (eval_hom g hg hhom t))
  · intro hrel
    have hrange : Set.range evalA = Set.univ := by
      apply hgen
      · intro x hx
        exact ⟨.var ⟨x, hx⟩, rfl⟩
      · intro i f x hx
        choose ts hts using hx
        refine ⟨.app i f ts, ?_⟩
        change a i f (fun j => evalA (ts j)) = a i f x
        exact congrArg (a i f) (funext hts)
    have hsurj : Function.Surjective evalA := Set.range_eq_univ.mp hrange
    choose rep hrep using hsurj
    let g : A → B := fun x => evalB (rep x)
    have g_eval (t : Term P S X) : g (evalA t) = evalB t :=
      hrel (rep (evalA t)) t (hrep (evalA t))
    refine ⟨g, ⟨fun x => g_eval (.var x), ?_⟩, ?_⟩
    · intro i f x
      have happ : evalA (.app i f (fun j => rep (x j))) = a i f x := by
        change a i f (fun j => evalA (rep (x j))) = a i f x
        exact congrArg (a i f) (funext fun j => hrep (x j))
      rw [← happ]
      exact g_eval (.app i f (fun j => rep (x j)))
    · rintro g' ⟨hg', hhom'⟩
      funext x
      calc
        g' x = g' (evalA (rep x)) := congrArg g' (hrep x).symm
        _ = evalB (rep x) := eval_hom g' hg' hhom' (rep x)
        _ = g x := rfl
