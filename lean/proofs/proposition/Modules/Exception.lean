import Mirror
namespace CR
variable {a b : Side} {d i : ℕ}
theorem prefixFix (h : Core a b d) (hd : 2 ≤ d) (hi : i < d-1)
    (v : d < b (d-2)) (z : b (d-1) = d) (ne : a (d-2)%2 ≠ d%2)
    (alt : ∀ k, k < d-1 → dropAt a i k%2 = k%2)
    (t : ℕ) (ht : 0 < t) (ut : t ≤ d-1)
    (bad : ∀ k, k < d-1 → (dropAt a i k%2 = cut b i k%2 ↔ t ≤ k)) :
    Reply (dropAt a i) (cut b i) := by
  let x := dropAt a i
  let y := cut b i
  have f : Fits x y := h.fits.row i
  have large : ∀ k, k < d-1 → d ≤ x k := by
    intro k l
    have := h.wide k (by omega)
    have := h.wide (k+1) (by omega)
    unfold x dropAt
    split <;> omega
  have high : ∀ k, k < d-1 → d ≤ y k := by
    intro k l
    have := h.fits.flip.down (show k ≤ d-2 by omega)
    unfold y cut
    split <;> omega
  have low : x (d-1) ≤ d-1 := by
    unfold x dropAt
    rw [ite_eq_right (by omega : ¬d-1<i),show d-1+1=d by omega]
    have := h.fits d (d-1)
    omega
  let j := x (t-1)-1
  have jl : d-1 ≤ j := by
    have := large (t-1) (by omega)
    unfold j; omega
  have len : y j = t := by
    have m := large (t-1) (by omega)
    have p := f (t-1) j
    have q := f t j
    have r : x t < x (t-1) := by
      by_cases l : t=d-1
      · subst t; omega
      have := f.down (show t-1 ≤ t by omega)
      have a1 : x t%2 = t%2 := alt t (by omega)
      have a2 : x (t-1)%2 = (t-1)%2 := alt (t-1) (by omega)
      omega
    unfold j at *
    omega
  have eq : ∀ k, k < d-1 → cut x j k%2 = dropAt y j k%2 := by
    intro k l
    have w := large k l
    have b' : x k%2 = y k%2 ↔ t ≤ k := bad k l
    have := f k j
    rw [dropAt,ite_eq_left (by omega : k<j),cut]
    split <;> omega
  right
  change (∃ j, 0 < y j ∧ Losing (cut x j) (dropAt y j))
  refine ⟨j,show 0 < y j by omega,d-1,⟨f.col j,?_,?_,eq⟩,Or.inr (Or.inl ?_)⟩
  · intro k l
    have := large k l
    unfold cut
    split <;> omega
  · unfold cut; split <;> omega
  · rw [show d-1-1=d-2 by omega]
    have w := large (d-2) (by omega)
    have u := high (d-2) (by omega)
    have m := eq (d-2) (by omega)
    have r : y (d-2)%2=d%2 := by
      have := h.align (d-2) (by omega)
      have := alt (d-2) (by omega)
      unfold y cut
      split <;> omega
    rw [dropAt,ite_eq_left (by omega : d-2<j)] at m ⊢
    unfold cut at m ⊢
    split_ifs at m ⊢ <;> omega
end CR
