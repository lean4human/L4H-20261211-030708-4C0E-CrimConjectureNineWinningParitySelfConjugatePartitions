import Tail
namespace CR
variable {a b : Side} {d i k : ℕ}
theorem crossTail (s : Safe a b d) (hi : d ≤ i) (e : a i = k)
    (hk : 0 < k) (l : k ≤ d) (extra : d < a (k-1))
    (bd : a k < a (k-1))
    (gap : k<d → a (k-1)%2 ≠ a k%2)
    (full : k=d → (d+1 < a (d-1) ∧ d+1 < b (d-1)) ∨
      (2 ≤ d ∧ a (d-2)%2 = a (d-1)%2)) :
    Reply (dropAt a i) (cut b i) := by
  have h := s.1
  let j := a (k-1)-1
  have jd : d ≤ j := by unfold j; omega
  have bj : b j = k := by
    have v := (h.fits (k-1) j).mp (by unfold j; omega)
    have w := h.fits k j
    have m : a k ≤ j := by unfold j; omega
    omega
  let x := cut (dropAt a i) j
  let y := dropAt (cut b i) j
  have xa : ∀ t, t < d → x t = if t < k then a t-1 else a t := by
    intro t u
    have v := h.fits t j
    simp only [x,cut,dropAt,ite_eq_left (show t<i by omega)]
    split_ifs <;> omega
  have yb : ∀ t, t < d → y t = if t < k then b t-1 else b t := by
    intro t u
    have v := h.fits i t
    simp only [y,dropAt,ite_eq_left (show t<j by omega),cut]
    split_ifs <;> omega
  right
  refine ⟨j,by unfold cut; split <;> omega,d,?_,?_⟩
  · refine ⟨(h.fits.row i).col j,?_,?_,?_⟩
    · intro t u
      change d ≤ x t
      rw [xa t u]
      have := h.wide t u
      have := h.fits t j
      split <;> omega
    · have := tailLow h i
      change (if j < dropAt a i d then dropAt a i d - 1 else dropAt a i d) ≤ d
      split <;> omega
    · intro t u
      change x t % 2 = y t % 2
      rw [xa t u,yb t u]
      have := h.wide t u
      have := h.tall t u
      have := h.align t u
      split <;> omega
  · change d = 0 ∨ (d < x (d-1) ∧ d < y (d-1)) ∨
      (2 ≤ d ∧ x (d-2)%2 = x (d-1)%2) ∨
      (x (d-1) = d ∧ y (d-1) = d ∧ ∃ t, t < d ∧ x t%2 = t%2)
    have w := h.wide (d-2) (by omega)
    have v := h.wide (d-1) (by omega)
    rw [xa _ (by omega),xa _ (by omega),yb _ (by omega)]
    rcases Nat.eq_or_lt_of_le l with kd|lt
    · rcases full kd with r|r
      · exact Or.inr (Or.inl (by split_ifs <;> omega))
      exact Or.inr (Or.inr (Or.inl (by split_ifs <;> omega)))
    rw [ite_eq_right (show ¬d-1<k by omega),ite_eq_right (show ¬d-1<k by omega)]
    have ne := gap lt
    by_cases z : k=d-1
    · rw [z,show d-1-1=d-2 by omega] at ne
      exact Or.inr (Or.inr (Or.inl (by split <;> omega)))
    rw [ite_eq_right (show ¬d-2<k by omega)]
    rcases s.2 with z0|r|r|⟨p,q,_,_,_⟩
    · omega
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Or.inl r))
    right; right; right
    refine ⟨p,q,?_⟩
    have w' := h.wide (k-1) (by omega)
    by_cases eq : a k%2=k%2
    · exact ⟨k,lt,by rw [xa k lt,ite_eq_right (by omega : ¬ k<k),eq]⟩
    refine ⟨k-1,by omega,?_⟩
    rw [xa _ (by omega),ite_eq_left (by omega : k-1<k)]
    omega
end CR
