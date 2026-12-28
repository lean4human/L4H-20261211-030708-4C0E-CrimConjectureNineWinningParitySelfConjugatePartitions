import Cross
namespace CR
variable {a b : Side} {d i k : ℕ}
theorem shortRow (s : Safe a b d) (hi : d ≤ i) (e : a i = k)
    (hk : 0 < k) (l : k < d) : Reply (dropAt a i) (cut b i) := by
  have h := s.1
  have x := h.fits i k
  have y := h.fits i (k-1)
  have z := h.tall k l
  by_cases many : b k + 2 ≤ b (k-1)
  · exact pairTail s hi e hk (by omega) (by omega) (by omega) (by omega) (by omega)
  have := h.align k l
  have := h.align (k-1) (by omega)
  have := h.wide k l
  have := h.fits.down (show k-1 ≤ k by omega)
  exact crossTail s hi e hk (by omega) (by omega) (by omega) (by omega) (by omega)

theorem singleFull (h : Core a b d) (hi : d ≤ i) (e : a i = d)
    (one : b (d-1)=d+1) (hd : 2 ≤ d) (v : d < a (d-1)) (w : d+2 ≤ b (d-2)) :
    Reply (dropAt a i) (cut b i) := by
  let x := dropAt (dropAt a i) (d-1)
  let y := cut (cut b i) (d-1)
  have xa : ∀ t, t < d-1 → x t = a t := by
    intro t u
    simp [x,dropAt,show t<i by omega,u]
  have yb : ∀ t, t < d-1 → y t = b t-2 := by
    intro t u
    have := h.fits i t
    have := h.fits.flip.down (show t ≤ d-2 by omega)
    unfold y cut
    split_ifs <;> omega
  left
  refine ⟨d-1,by rw [dropAt,ite_eq_left (by omega : d-1<i)]; omega,d-1,?_,?_⟩
  · refine ⟨(h.fits.row i).row (d-1),?_,?_,?_⟩
    · intro t u
      change d-1 ≤ x t
      rw [xa t u]
      have := h.wide t (by omega)
      omega
    · have aLow : a (d+1) ≤ d-1 := by
        have := h.fits (d+1) (d-1)
        omega
      have := h.fits i (d-1)
      have := tailLow h i
      have := h.fits.down (show d ≤ d+1 by omega)
      simp only [dropAt,show d-1+1=d by omega]
      split_ifs <;> omega
    · intro t u
      change x t%2=y t%2
      rw [xa t u,yb t u]
      have := h.align t (by omega)
      have := h.tall t (by omega)
      omega
  · right; left
    change d-1 < x (d-1-1) ∧ d-1 < y (d-1-1)
    rw [show d-1-1=d-2 by omega,xa _ (by omega),yb _ (by omega)]
    have := h.wide (d-2) (by omega)
    omega
theorem below (s : Safe a b d) (hi : d ≤ i) (hd : 2 ≤ d) (pos : 0 < a i) :
    Reply (dropAt a i) (cut b i) := by
  have h := s.1
  have := h.fits.down hi
  have := h.low
  have := h.symm.low
  by_cases lt : a i < d
  · exact shortRow s hi rfl pos lt
  have e : a i = d := by omega
  have := h.fits i (d-1)
  have := h.fits i d
  have := h.align (d-1) (by omega)
  have := h.wide (d-1) (by omega)
  have := h.fits.flip.down (show d-2 ≤ d-1 by omega)
  have := h.align (d-2) (by omega)
  by_cases m : b (d-1) = d+1
  · by_cases u : a (d-2)%2 = a (d-1)%2
    · exact crossTail s hi e (by omega) le_rfl (by omega) (by omega) (by omega)
        (fun _ => Or.inr ⟨hd,u⟩)
    exact singleFull h hi e m hd (by omega) (by omega)
  by_cases guard : b (d-1) = d+2 → d < a (d-1) →
      2 ≤ d ∧ a (d-2)%2 = a (d-1)%2
  · exact pairTail s hi e (by omega) le_rfl (by omega) (by omega) (by omega)
      (fun _ => guard)
  have extra : d < a (d-1) := by
    apply Nat.lt_of_not_ge
    intro l
    exact guard (fun _ x => False.elim (by omega))
  have eq : b (d-1) = d+2 := by
    by_cases y : b (d-1) = d+2
    · exact y
    exact False.elim (guard (fun z _ => False.elim (y z)))
  exact crossTail s hi e (by omega) le_rfl extra (by omega) (by omega)
    (fun _ => Or.inl (by omega))
end CR
