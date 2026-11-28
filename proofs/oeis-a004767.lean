import OMAStatements.S_oeis_a004767

-- Problem: A004767: a(n) = 4*n + 3.
-- Upstream: formal-conjectures statements/oeis-a004767.lean:0 (declaration OMA.S_oeis_a004767.main)
-- Credit: @jagraj28 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a004767.main := by
  intro m hm
  obtain ⟨t, rfl⟩ := hm
  have h : (3 * (2 * t + 1) + 1) / 2 = 3 * t + 2 := by omega
  rw [h]
  constructor
  · rintro ⟨⟨s, hs⟩, _⟩
    exact ⟨(t - 1) / 2, by unfold OMA.S_oeis_a004767.a; omega⟩
  · rintro ⟨n, hn⟩
    unfold OMA.S_oeis_a004767.a at hn
    exact ⟨⟨(3 * t + 1) / 2, by omega⟩, by omega⟩
