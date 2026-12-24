import Shape
namespace CR
variable {a b : Side} {d i k : ℕ}
theorem tailLow (h : Core a b d) (i : ℕ) : dropAt a i d ≤ d := by
  have := h.low
  have := h.fits.down (show d ≤ d+1 by omega)
  unfold dropAt
  split <;> omega
theorem pairTail (s : Safe a b d) (hi : d ≤ i) (e : a i = k)
    (hk : 0 < k) (l : k ≤ d) (extra : d+2 ≤ b (k-1))
    (many : k=d → b d + 2 ≤ b (k-1))
    (multi : k<d → b k + 2 ≤ b (k-1))
    (guard : k=d → b (d-1) = d+2 → d < a (d-1) →
      2 ≤ d ∧ a (d-2)%2 = a (d-1)%2) :
    Reply (dropAt a i) (cut b i) := by
  have h := s.1
  let j := b (k-1)-2
  have bd : b k + 2 ≤ b (k-1) := by
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · exact many rfl
    · exact multi lt
  have jd : d ≤ j := by unfold j; omega
  have lo : k-1 < dropAt a i j := by
    apply ((h.fits.row i) j (k-1)).mpr
    unfold cut j
    split <;> omega
  have up : dropAt a i j ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have := ((h.fits.row i) j k).mp lt
    unfold cut j at this
    split at this <;> omega
  let x := dropAt (dropAt a i) j
  let y := cut (cut b i) j
  have xa : ∀ t, t < d → x t = a t := by
    intro t u
    simp [x,dropAt,show t<i by omega,show t<j by omega]
  have yb : ∀ t, y t = if t < k then b t-2 else b t := by
    intro t
    have v := h.fits i t
    have w := (h.fits.row i) j t
    change cut (cut b i) j t = _
    by_cases z : t < k
    · rw [ite_eq_left z]
      have v' : i < b t := v.mp (by omega)
      have w' : j < cut b i t := w.mp (by omega)
      unfold cut at *
      rw [ite_eq_left w',ite_eq_left v']
      omega
    · rw [ite_eq_right z]
      have v' : ¬ i < b t := fun u => z (e ▸ v.mpr u)
      have w' : ¬ j < cut b i t := by intro u; have := w.mpr u; omega
      unfold cut at *
      rw [ite_eq_right w',ite_eq_right v']
  left
  refine ⟨j,by omega,d,?_,?_⟩
  · refine ⟨(h.fits.row i).row j,?_,?_,?_⟩
    · intro t u
      change d ≤ x t
      rw [xa t u]
      exact h.wide t u
    · have m := tailLow h i
      have := (h.fits.row i).down (show d ≤ d+1 by omega)
      change dropAt (dropAt a i) j d ≤ d
      change (if d < j then dropAt a i d else dropAt a i (d+1)) ≤ d
      split <;> omega
    · intro t u
      change x t % 2 = y t % 2
      rw [xa t u,yb]
      have := h.align t u
      split
      · next z =>
          have := h.fits.flip.down (show t ≤ k-1 by omega)
          omega
      · assumption
  · change d = 0 ∨ (d < x (d-1) ∧ d < y (d-1)) ∨
      (2 ≤ d ∧ x (d-2)%2 = x (d-1)%2) ∨
      (x (d-1) = d ∧ y (d-1) = d ∧ ∃ t, t < d ∧ x t%2 = t%2)
    rw [xa _ (by omega),xa _ (by omega),yb]
    rcases s.2 with z|⟨u,v⟩|r|⟨u,v,t,w,m⟩
    · omega
    · by_cases lt : k<d
      · exact Or.inr (Or.inl ⟨u,by split <;> omega⟩)
      have kd : k=d := by omega
      rw [kd] at extra ⊢
      by_cases eq : b (d-1)=d+2
      · exact Or.inr (Or.inr (Or.inl (guard kd eq u)))
      exact Or.inr (Or.inl ⟨u,by split <;> omega⟩)
    · exact Or.inr (Or.inr (Or.inl r))
    · have lt : k < d := by
        by_cases kd : k=d
        · subst kd; omega
        omega
      exact Or.inr (Or.inr (Or.inr ⟨u,by split <;> omega,t,w,by rw [xa t w,m]⟩))
end CR
