import OMAStatements.S_mo_231781

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  constructor
  · rintro T U V shT shU tensor h s hs ⟨t, ht⟩ hinj
    apply ht
    apply hinj
    exact (h t s).trans (congrArg (tensor t) hs)
  · intro T _ sh t ht
    apply strictMono_int_of_lt_succ
    intro n
    rw [zpow_add_one]
    exact (sh ^ n).strictMono ht
