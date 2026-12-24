import Shape
namespace CR
variable {a b : Side} {d : ℕ}
def Special (a b : Side) (d : ℕ) : Prop :=
  Core a b d ∧ 0 < d ∧ a (d-1)=d ∧ b (d-1)=d ∧
  ∀ k, k < d → a k%2 ≠ k%2

theorem specialWin (s : Special a b d) : Reply a b := by
  obtain ⟨h,hd,x,y,alt⟩ := s
  have := h.wide 0 hd
  have high : ∀ k, k < d-1 → d < b k := by
    intro k l
    have y' := h.tall k (by omega)
    have := h.align (d-2) (by omega)
    have := alt (d-2) (by omega)
    have := h.fits.flip.down (show k ≤ d-2 by omega)
    have := h.tall (d-2) (by omega)
    omega
  left
  refine ⟨0,by omega,d-1,⟨h.fits.row 0,?_,?_,?_⟩,?_⟩
  · intro k l
    have := h.wide (k+1) (by omega)
    rw [dropAt,ite_eq_right (by omega : ¬k<0)]
    omega
  · rw [dropAt,ite_eq_right (by omega : ¬d-1<0),show d-1+1=d by omega]
    have := h.fits d (d-1)
    omega
  · intro k l
    have := h.align k (by omega)
    have := alt k (by omega)
    have := alt (k+1) (by omega)
    have := high k l
    rw [dropAt,ite_eq_right (by omega : ¬k<0),cut]
    split <;> omega
  · by_cases m : d=1
    · left; omega
    right; left
    have := high (d-2) (by omega)
    rw [show d-1-1=d-2 by omega,dropAt,ite_eq_right (by omega : ¬d-2<0),
      show d-2+1=d-1 by omega,cut]
    split <;> omega
end CR
