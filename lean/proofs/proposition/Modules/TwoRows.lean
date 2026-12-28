import Mirror
namespace CR
variable {a b : Side} {d i : ℕ}
def doubleRow (a : Side) (d i : ℕ) := dropAt (dropAt a i) (d-2)
def doubleCol (b : Side) (d i : ℕ) := cut (cut b i) (d-2)
theorem doubleEq (a : Side) (hd : 2 ≤ d) (l : d-2 ≤ i) (u : i < d) (t : ℕ) :
    doubleRow a d i t = if t < d-2 then a t else a (t+2) := by
  unfold doubleRow dropAt
  split_ifs <;> first | rfl | omega
theorem colEq (b : Side) (l : d-2 ≤ i) (u : i < d) {t : ℕ} (v : d ≤ b t) :
    doubleCol b d i t = b t-2 := by
  unfold doubleCol cut
  split_ifs <;> omega
theorem twoReply (h : Core a b d) (hd : 2 ≤ d) (l : d-2 ≤ i) (u : i < d)
    (s : Losing (doubleRow a d i) (doubleCol b d i)) :
    Reply (dropAt a i) (cut b i) := by
  have := h.wide (d-1) (by omega)
  have := h.wide (d-2) (by omega)
  left
  refine ⟨d-2,?_,s⟩
  simp only [dropAt,show d-2+1=d-1 by omega]
  split <;> omega
theorem twoWide (h : Core a b d) (hd : 2 ≤ d) (l : d-2 ≤ i) (u : i < d)
    (w : d+2 ≤ b (d-1)) (e : a (d-2)%2=a (d-1)%2) (z : a (d-1)=d) :
    Reply (dropAt a i) (cut b i) := by
  have v : ∀ t, d ≤ t → t ≤ d+1 → a t=d := by
    intro t m n
    have := h.fits.down m
    have := h.low
    have := h.fits t (d-1)
    omega
  have eq : ∀ t, d-2 ≤ t → t < d → doubleRow a d i t=d := by
    intro t m n
    rw [doubleEq a hd l u,ite_eq_right (by omega : ¬ t<d-2)]
    exact v _ (by omega) (by omega)
  apply twoReply h hd l u
  refine ⟨d,⟨(h.fits.row i).row (d-2),?_,?_,?_⟩,Or.inr (Or.inr (Or.inl ⟨hd,?_⟩))⟩
  · intro t m
    rw [doubleEq a hd l u]
    have := h.wide t m
    split
    · assumption
    rw [v _ (by omega) (by omega)]
  · rw [doubleEq a hd l u]
    have := h.fits.down (show d ≤ d+2 by omega)
    have := h.low
    split <;> omega
  · intro t m
    rw [colEq b l u (h.tall t m)]
    have := h.tall t m
    have := h.align t m
    by_cases r : t < d-2
    · rw [doubleEq a hd l u,ite_eq_left r]
      omega
    rw [eq _ (by omega) m]
    rcases (show t=d-2 ∨ t=d-1 by omega) with r|r <;> subst t <;> omega
  · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
theorem twoNarrow (h : Core a b d) (hd : 2 ≤ d) (l : d-2 ≤ i) (u : i < d)
    (z : b (d-2)=d) (w : d=2 ∨ d < b (d-3)) :
    Reply (dropAt a i) (cut b i) := by
  apply twoReply h hd l u
  refine ⟨d-2,⟨(h.fits.row i).row (d-2),?_,?_,?_⟩,?_⟩
  · intro t m
    rw [doubleEq a hd l u,ite_eq_left m]
    have := h.wide t (by omega)
    omega
  · rw [doubleEq a hd l u,ite_eq_right (by omega : ¬ d-2<d-2),show d-2+2=d by omega]
    have := h.fits d (d-2)
    omega
  · intro t m
    rw [doubleEq a hd l u,ite_eq_left m,colEq b l u (h.tall t (by omega))]
    have := h.align t (by omega)
    have := h.tall t (by omega)
    omega
  · rcases w with w|w
    · left; omega
    by_cases eq : d=2
    · left; omega
    right; left
    rw [show d-2-1=d-3 by omega,doubleEq a hd l u,ite_eq_left (by omega : d-3<d-2),
      colEq b l u (h.tall _ (by omega))]
    have := h.wide (d-3) (by omega)
    omega
end CR
