import TwoRows
namespace CR
variable {a b : Side} {d i : ℕ}
theorem twoMiddle (h : Core a b d) (hd : 2 ≤ d) (l : d-2 ≤ i) (u : i < d)
    (z : b (d-1)=d) (w : d+2 ≤ b (d-2)) (e : a (d-2)%2=a (d-1)%2) :
    Reply (dropAt a i) (cut b i) := by
  have v : a d=d-1 := by
    have := h.fits d (d-2)
    have := h.fits d (d-1)
    omega
  have r : a (d+1)=d-1 := by
    have := h.fits (d+1) (d-2)
    have := h.fits (d+1) (d-1)
    omega
  have xa : ∀ t, t < d-1 → dropAt (dropAt a i) (d-1) t = a (if t<i then t else t+1) := by
    intro t m
    simp only [dropAt,ite_eq_left m]
    split <;> rfl
  have yb : ∀ t, t < d-1 → cut (cut b i) (d-1) t=b t-2 := by
    intro t m
    have := h.fits.flip.down (show t ≤ d-2 by omega)
    unfold cut
    split_ifs <;> omega
  left
  refine ⟨d-1,by rw [dropAt,ite_eq_right (by omega : ¬d-1<i),show d-1+1=d by omega]; omega,
    d-1,⟨(h.fits.row i).row (d-1),?_,?_,?_⟩,Or.inr (Or.inl ?_)⟩
  · intro t m
    rw [xa t m]
    have := h.wide (if t<i then t else t+1) (by split <;> omega)
    omega
  · simp only [dropAt,show d-1+1=d by omega]
    split_ifs <;> omega
  · intro t m
    rw [xa t m,yb t m]
    have := h.align t (by omega)
    have := h.tall t (by omega)
    split
    · omega
    · have eq : t=d-2 := by omega
      subst t
      rw [show d-2+1=d-1 by omega]
      omega
  · rw [show d-1-1=d-2 by omega,xa _ (by omega),yb _ (by omega)]
    have := h.wide (if d-2<i then d-2 else d-2+1) (by split <;> omega)
    omega

theorem repeatCase (h : Core a b d) (hd : 2 ≤ d) (u : i < d)
    (tight : a (d-1)=d ∨ b (d-1)=d) (e : a (d-2)%2=a (d-1)%2) :
    Reply (dropAt a i) (cut b i) := by
  by_cases early : i < d-2
  · apply mirrorRepeat h u (by omega)
    rw [ite_eq_right (by omega : ¬ d-3<i),ite_eq_right (by omega : ¬ d-2<i)]
    exact e
  have l : d-2 ≤ i := by omega
  have := h.align (d-2) (by omega)
  have := h.align (d-1) (by omega)
  have := h.tall (d-1) (by omega)
  have := h.tall (d-2) (by omega)
  by_cases last : b (d-1)=d
  · by_cases prev : b (d-2)=d
    · by_cases w : d=2 ∨ d < b (d-3)
      · exact twoNarrow h hd l u prev w
      apply mirrorRepeat h u (by omega)
      rw [ite_eq_left (by omega : d-3<i)]
      have := h.tall (d-3) (by omega)
      have := h.align (d-3) (by omega)
      split <;> omega
    exact twoMiddle h hd l u last (by omega) e
  exact twoWide h hd l u (by omega) e (by omega)
end CR
