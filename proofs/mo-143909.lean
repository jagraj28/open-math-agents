import OMAStatements.S_mo_143909

namespace OMA.P_mo_143909

theorem fin_le {G : Type*} [Group G]
    (hP : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) [DecidableEq G] :
    ∀ S : Finset G, ∃ c : G, Subgroup.closure (S : Set G) ≤ Subgroup.zpowers c := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a S _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, n, m, ha, hcd⟩ := hP a c
    refine ⟨d, ?_⟩
    have hcz : Subgroup.zpowers c ≤ Subgroup.zpowers d := by
      rw [Subgroup.zpowers_le, hcd]
      exact Subgroup.zpow_mem_zpowers d m
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · rw [ha]
      exact Subgroup.zpow_mem_zpowers d n
    · exact hcz (hc (Subgroup.subset_closure hx))

end OMA.P_mo_143909

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · intro hP a b
    obtain ⟨c, n, m, rfl, rfl⟩ := hP a b
    exact ((Commute.refl c).zpow_zpow n m).eq
  · intro hP H hH
    classical
    obtain ⟨S, hS⟩ := hH
    obtain ⟨c, hc⟩ := OMA.P_mo_143909.fin_le hP S
    rw [hS] at hc
    exact Subgroup.isCyclic_of_le hc
  · intro h a b
    classical
    have hfg : (Subgroup.closure ({a, b} : Set G)).FG :=
      ⟨{a, b}, by simp⟩
    have hcyc := h _ hfg
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp hcyc
    have ha : a ∈ Subgroup.zpowers g := by
      rw [hg]
      exact Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.zpowers g := by
      rw [hg]
      exact Subgroup.subset_closure (by simp)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨g, n, m, hn.symm, hm.symm⟩
