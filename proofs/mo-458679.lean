import OMAStatements.S_mo_458679

namespace OMA.S_mo_458679

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finiteCheck :
    ∀ n : Fin 8, ∀ lam ∈ partitions n.val, ∀ r : Fin (n.val + 1),
      (syt lam).length =
        (((List.range (lam.length + 1)).filter (fun a => isAddable lam a)).map (fun a =>
          ((syt (addCell lam a)).filter (fun w => decide (maj w % (n.val + 1) = r.val))).length)).sum := by
  decide +kernel

end OMA.S_mo_458679

theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  intro n hn lam hlam r hr
  exact OMA.S_mo_458679.finiteCheck ⟨n, Nat.lt_succ_of_le hn⟩ lam hlam ⟨r, Nat.lt_succ_of_le hr⟩
