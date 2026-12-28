import Cross
namespace CR
variable {a b : Side} {i : ℕ}
theorem emptyLose (h : Fits a b) (e : a 0 = 0) : Losing a b :=
  ⟨0,⟨h,by intros; omega,by omega,by intros; omega⟩,Or.inl rfl⟩
theorem hookReply (s : Safe a b 1) (pos : 0 < a i) :
    Reply (dropAt a i) (cut b i) := by
  have h := s.1
  have u : 1 < a 0 ∧ 1 < b 0 := by
    rcases s.2 with t|t|t|⟨x,_,k,l,e⟩
    · omega
    · exact t
    · omega
    have : k=0 := by omega
    subst k
    change a 0 = 1 at x
    omega
  have := h.low
  have := h.symm.low
  have := h.align 0 (by omega)
  by_cases z : i=0
  · subst i
    right
    refine ⟨0,by unfold cut; split <;> omega,emptyLose ((h.fits.row 0).col 0) ?_⟩
    simp only [cut,dropAt,show 0+1=1 by rfl]
    split_ifs <;> omega
  have := h.fits.down (show 1 ≤ i by omega)
  have e : a i=1 := by omega
  have := h.fits i 0
  by_cases b2 : b 0=2
  · left
    refine ⟨0,by simp [dropAt,show 0<i by omega]; omega,
      emptyLose ((h.fits.row i).row 0) ?_⟩
    have := h.fits 2 0
    simp only [dropAt,show 0+1=1 by rfl,show 1+1=2 by rfl]
    split_ifs <;> omega
  by_cases b3 : b 0=3
  · exact crossTail s (by omega) e (by omega) le_rfl u.1 (by change a 1 < a 0; omega) (by omega)
      (fun _ => Or.inl (by simp only [show 1-1=0 by rfl]; omega))
  have m : 1+2 ≤ b (1-1) := by change 3 ≤ b 0; omega
  exact pairTail s (by omega) e (by omega) le_rfl m
    (by intro; change b 1+2 ≤ b 0; omega) (by omega)
    (by intro _ eq; change b 0=3 at eq; contradiction)
end CR
