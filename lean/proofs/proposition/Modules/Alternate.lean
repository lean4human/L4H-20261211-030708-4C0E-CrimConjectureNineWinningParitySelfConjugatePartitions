import Exception
namespace CR
variable {a b : Side} {d i : ℕ}
theorem alternate (h : Core a b d) (hd : 2 ≤ d) (hi : i < d-1)
    (z : b (d-1) = d) (ne : a (d-2)%2 ≠ d%2)
    (w : ∃ k, k < d ∧ a k%2=k%2)
    (alt : ∀ k, k < d-1 → dropAt a i k%2 = k%2) :
    Reply (dropAt a i) (cut b i) := by
  let t := if a i%2=i%2 then i+1 else i
  have ut : t ≤ d-1 := by unfold t; split <;> omega
  have ht : 0 < t := by
    by_cases j : i=0
    · subst i
      obtain ⟨k,l,m⟩ := w
      by_cases k0 : k=0
      · subst k
        unfold t; split <;> omega
      have v := alt (k-1) (by omega)
      rw [dropAt,ite_eq_right (by omega : ¬k-1<0),show k-1+1=k by omega] at v
      omega
    unfold t; split <;> omega
  have v := h.tall (d-2) (by omega)
  have := h.align (d-2) (by omega)
  apply prefixFix h hd hi (by omega) z ne alt t ht ut
  intro k l
  have := h.tall k (by omega)
  have := h.align k (by omega)
  have := alt k l
  rw [cut,ite_eq_left (by omega : i<b k)]
  by_cases lt : k < i
  · rw [dropAt,ite_eq_left lt]
    unfold t; split <;> omega
  by_cases eq : k=i
  · subst k
    unfold t
    split <;> omega
  have v' := alt (k-1) (by omega)
  rw [dropAt,ite_eq_right (by omega : ¬k-1<i),show k-1+1=k by omega] at v'
  unfold t; split <;> omega

theorem tightDiff (h : Core a b d) (hd : 2 ≤ d) (u : i < d)
    (x : a (d-1)=d) (y : b (d-1)=d) (ne : a (d-2)%2 ≠ d%2)
    (w : ∃ k, k < d ∧ a k%2=k%2) :
    Reply (dropAt a i) (cut b i) := by
  by_cases last : i=d-1
  · apply useBoth h u hd
    refine ⟨bothCore h u,Or.inr (Or.inl ?_)⟩
    have := h.wide (d-2) (by omega)
    have := h.tall (d-2) (by omega)
    have := h.align (d-2) (by omega)
    rw [show d-1-1=d-2 by omega,bothVal h u (by omega),bothVal h.symm u (by omega),
      ite_eq_left (by omega : d-2<i)]
    omega
  have hi : i < d-1 := by omega
  by_cases ex : ∃ k, k < d-1 ∧ dropAt a i k%2 ≠ k%2
  · obtain ⟨k,l,e⟩ := ex
    apply useBoth h u hd
    refine ⟨bothCore h u,Or.inr (Or.inr (Or.inr ⟨?_,?_,k,l,?_⟩))⟩
    · rw [show d-1-1=d-2 by omega,bothVal h u (by omega),
        ite_eq_right (by omega : ¬d-2<i),show d-2+1=d-1 by omega,x]
    · rw [show d-1-1=d-2 by omega,bothVal h.symm u (by omega),
        ite_eq_right (by omega : ¬d-2<i),show d-2+1=d-1 by omega,y]
    · rw [bothVal h u l]
      have := h.wide (if k<i then k else k+1) (by split <;> omega)
      unfold dropAt at e
      split_ifs at * <;> omega
  exact alternate h hd hi y ne w (fun k l => Classical.byContradiction (fun m => ex ⟨k,l,m⟩))
end CR
