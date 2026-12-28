import Shape
namespace CR
variable {a b : Side} {d i : ℕ}
def both (a : Side) (i : ℕ) := cut (dropAt a i) i
theorem bothEq (a : Side) (i : ℕ) : dropAt (cut a i) i = both a i := by
  funext k
  unfold both cut dropAt
  split <;> simp_all
theorem bothVal (h : Core a b d) (hi : i < d) {k : ℕ} (l : k < d-1) :
    both a i k = a (if k < i then k else k+1) - 1 := by
  unfold both cut dropAt
  have := h.wide k (by omega)
  have := h.wide (k+1) (by omega)
  split_ifs <;> omega
theorem bothCore (h : Core a b d) (hi : i < d) : Core (both a i) (both b i) (d-1) := by
  have f := (h.fits.row i).col i
  rw [bothEq] at f
  refine ⟨f,?_,?_,?_⟩
  · intro k l
    rw [bothVal h hi l]
    have := h.wide (if k < i then k else k+1) (by split <;> omega)
    omega
  · unfold both cut dropAt
    rw [ite_eq_right (by omega : ¬ d-1 < i),show d-1+1=d by omega]
    have := h.low
    split <;> omega
  · intro k l
    rw [bothVal h hi l,bothVal h.symm hi l]
    let j := if k < i then k else k+1
    have u : j < d := by unfold j; split <;> omega
    have := h.wide j u
    have := h.tall j u
    have := h.align j u
    change (a j-1)%2=(b j-1)%2
    omega
theorem useBoth (h : Core a b d) (hi : i < d) (hd : 2 ≤ d)
    (s : Safe (both a i) (both b i) (d-1)) :
    Reply (dropAt a i) (cut b i) := by
  have := h.tall i hi
  right
  refine ⟨i,by unfold cut; split <;> omega,d-1,?_⟩
  rwa [bothEq]
theorem mirrorLoose (h : Core a b d) (hi : i < d) (hd : 2 ≤ d)
    (x : d < a (d-1)) (y : d < b (d-1)) :
    Reply (dropAt a i) (cut b i) := by
  apply useBoth h hi hd
  refine ⟨bothCore h hi,Or.inr (Or.inl ?_)⟩
  have l : d-1-1 < d-1 := by omega
  rw [bothVal h hi l,bothVal h.symm hi l]
  have u : (if d-1-1<i then d-1-1 else d-1-1+1) ≤ d-1 := by split <;> omega
  have := h.fits.down u
  have := h.fits.flip.down u
  constructor <;> omega
theorem mirrorRepeat (h : Core a b d) (hi : i < d) (hd : 3 ≤ d)
    (e : a (if d-3<i then d-3 else d-2)%2 =
      a (if d-2<i then d-2 else d-1)%2) :
    Reply (dropAt a i) (cut b i) := by
  apply useBoth h hi (by omega)
  refine ⟨bothCore h hi,Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩))⟩
  rw [bothVal h hi (by omega : d-1-2<d-1),bothVal h hi (by omega : d-1-1<d-1)]
  rw [show d-1-2=d-3 by omega,show d-1-1=d-2 by omega,
      show d-3+1=d-2 by omega,show d-2+1=d-1 by omega]
  have := h.wide (if d-3<i then d-3 else d-2) (by split <;> omega)
  have := h.wide (if d-2<i then d-2 else d-1) (by split <;> omega)
  omega
end CR
