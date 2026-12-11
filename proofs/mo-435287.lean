import OMAStatements.S_mo_435287

namespace OMA.Mo435287Helper

open OMA.S_mo_435287
open ModalFormula

private def formulaCode : ArithFormula → Nat
  | .prf _ n => n + 1
  | _ => 0

private def proofCode : List ArithFormula → Nat
  | [] => 0
  | a :: p => (max (formulaCode a) (proofCode p)).succ

private theorem proofCode_gt (p : List ArithFormula) (a : ArithFormula) (h : a ∈ p) :
    formulaCode a < proofCode p := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih hp)) (Nat.le_max_right _ _))

theorem coding : Nonempty MonotoneCoding :=
  ⟨⟨formulaCode, proofCode, fun _ _ => Nat.lt_succ_self _, proofCode_gt⟩⟩

private theorem app {Γ a b c}
    (f : ProvK4With Γ (imp a (imp b c))) (g : ProvK4With Γ (imp a b)) :
    ProvK4With Γ (imp a c) :=
  .mp (.mp (.ax_s a b c) f) g

private theorem weak {Γ a b} (h : ProvK4With Γ b) : ProvK4With Γ (imp a b) :=
  .mp (.ax_k b a) h

private theorem ident {Γ} (a : ModalFormula) : ProvK4With Γ (imp a a) :=
  app (.ax_k a (imp a a)) (.ax_k a a)

private theorem comp {Γ a b c}
    (f : ProvK4With Γ (imp a b)) (g : ProvK4With Γ (imp b c)) :
    ProvK4With Γ (imp a c) :=
  app (weak g) f

private theorem boxImp {Γ a b} (f : ProvK4With Γ (imp a b)) :
    ProvK4With Γ (imp (box a) (box b)) :=
  .mp (.ax_dist a b) (.nec f)

theorem fixed {Γ a d} (r : ProvK4With Γ (imp (box d) d))
    (f : ProvK4With Γ (imp a (imp (box a) d)))
    (g : ProvK4With Γ (imp (imp (box a) d) a)) :
    ProvK4With Γ a ∧ ProvK4With Γ d := by
  have hb : ProvK4With Γ (imp (box a) (box d)) :=
    app (comp (boxImp f) (.ax_dist (box a) d)) (.ax_four a)
  have hd := comp hb r
  have ha := ProvK4With.mp g hd
  exact ⟨ha, .mp hd (.nec ha)⟩

theorem guarded {Γ a c} (r : ProvK4With Γ (imp (box c) c))
    (f : ProvK4With Γ (imp a (imp (box a) (box c))))
    (g : ProvK4With Γ (imp (imp (box a) (box c)) a)) :
    ProvK4With Γ a ∧ ProvK4With Γ (box c) ∧ ProvK4With Γ c := by
  obtain ⟨ha, hc⟩ := fixed (boxImp r) f g
  exact ⟨ha, hc, .mp r hc⟩

theorem iff_of_proofs {Γ a b} (ha : ProvK4With Γ a) (hb : ProvK4With Γ b) :
    ProvK4With Γ (mIff a b) := by
  change ProvK4With Γ (imp (imp (imp a b) (imp (imp b a) bot)) bot)
  exact app (app (ident _) (weak (weak hb))) (weak (weak ha))

theorem soundK {Γ : ModalFormula → Prop} {F : KripkeFrame} {V : Nat → F.W → Prop}
    (ht : F.IsTransitive) (hg : ∀ a, Γ a → ∀ w, forces F V w a)
    {a : ModalFormula} (d : ProvK4With Γ a) : ∀ w, forces F V w a := by
  classical
  induction d with
  | ax_global h => exact hg _ h
  | ax_k => exact fun _ h _ => h
  | ax_s => exact fun _ h g x => h x (g x)
  | ax_efq a => exact fun w h => Classical.byContradiction h
  | ax_dist => exact fun _ h g u hwu => h u hwu (g u hwu)
  | ax_four => exact fun w h u hwu v huv => h v (ht w u v hwu huv)
  | mp _ _ hf ha => exact fun w => hf w (ha w)
  | nec _ ih => exact fun _ u _ => ih u

private theorem lobValid {F : KripkeFrame} {V : Nat → F.W → Prop}
    (ht : F.IsTransitive) (hw : F.IsConvWellFounded) (a : ModalFormula) (w : F.W) :
    forces F V w (imp (box (imp (box a) a)) (box a)) := by
  intro h u
  induction u using hw.induction with
  | h u ih =>
    intro hwu
    exact h u hwu (fun v huv => ih v huv (ht w u v hwu huv))

theorem soundGL {F : KripkeFrame} {V : Nat → F.W → Prop}
    (ht : F.IsTransitive) (hw : F.IsConvWellFounded)
    {a : ModalFormula} (d : ProvGL a) : ∀ w, forces F V w a := by
  classical
  change ProvGLWith (fun _ => False) a at d
  induction d with
  | ax_global h => exact False.elim h
  | ax_k => exact fun _ h _ => h
  | ax_s => exact fun _ h g x => h x (g x)
  | ax_efq a => exact fun w h => Classical.byContradiction h
  | ax_dist => exact fun _ h g u hwu => h u hwu (g u hwu)
  | ax_four => exact fun w h u hwu v huv => h v (ht w u v hwu huv)
  | ax_lob a => exact lobValid ht hw a
  | mp _ _ hf ha => exact fun w => hf w (ha w)
  | nec _ ih => exact fun _ u _ => ih u

private def loop : KripkeFrame := ⟨Unit, fun _ _ => True⟩

private theorem loopTrans : loop.IsTransitive := fun _ _ _ _ _ => True.intro

private theorem unguardedValid (h c : Nat) :
    ∀ a, CritchUnguardedAxioms h c a → ∀ w, forces loop (fun _ _ => False) w a := by
  intro a ha w
  rcases ha with rfl | rfl | rfl
  · intro hn
    exact hn (fun hf => False.elim hf) (fun hb => hb w True.intro)
  · exact fun hf => False.elim hf
  · exact fun hb => hb w True.intro

theorem unguarded (h c n : Nat) :
    ¬ ProvK4With (CritchUnguardedAxioms h c) (atom n) :=
  fun d => soundK loopTrans (unguardedValid h c) d ()

theorem lobNotK (p : Nat) : ¬ ProvK4 (imp (box (imp (box (atom p)) (atom p))) (box (atom p))) := by
  intro d
  have f := soundK (V := fun _ _ => False) loopTrans (fun _ h => False.elim h) d ()
  exact f (fun w _ hb => hb w True.intro) () True.intro

theorem henkin {Γ h} (r : ProvGLWith Γ (imp (box h) h)) : ProvGLWith Γ h :=
  .mp r (.mp (.ax_lob h) (.nec r))

end OMA.Mo435287Helper

open OMA.S_mo_435287 OMA.Mo435287Helper

theorem OMA.solution : type_of% @OMA.S_mo_435287.main := by
  refine ⟨⟨coding, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro M C p hp
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (M.proof_gt_mem p _ hp))) (M.prf_gt_arg _ _)
  · intro F a ht d V _ w
    exact soundK ht (fun _ h => False.elim h) d w
  · intro h c
    exact ⟨unguarded h c c, unguarded h c h⟩
  · intro Γ C r
    refine ⟨fun _ f g => fixed r f g, fun _ f g => guarded r f g, ?_⟩
    intro Ψ Q f g fq gq
    exact iff_of_proofs (fixed r f g).1 (guarded r fq gq).1
  · intro F a ht hw d V _ w
    exact soundGL ht hw d w
  · intro p
    exact ⟨ProvGLWith.ax_lob _, lobNotK p⟩
  · intro Γ H C r
    exact ⟨henkin r, fun f s => .mp s (.mp f (henkin r))⟩
