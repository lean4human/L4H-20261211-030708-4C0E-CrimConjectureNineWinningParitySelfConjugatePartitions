import Mathlib.Data.Nat.Basic
namespace CR
abbrev Side := ℕ → ℕ
def Fits (a b : Side) := ∀ i j, j < a i ↔ i < b j
def dropAt (a : Side) (i k : ℕ) := if k < i then a k else a (k+1)
def cut (a : Side) (j k : ℕ) := if j < a k then a k - 1 else a k
theorem Fits.flip {a b : Side} (h : Fits a b) : Fits b a := fun i j => (h j i).symm
theorem Fits.down {a b : Side} (h : Fits a b) {i j : ℕ} (l : i ≤ j) : a j ≤ a i := by
  apply Nat.le_of_not_gt
  intro c
  have := (h i (a i)).mpr (lt_of_le_of_lt l ((h j _).mp c))
  omega
theorem Fits.row {a b : Side} (h : Fits a b) (i : ℕ) :
    Fits (dropAt a i) (cut b i) := by
  intro k j
  have := h k j
  have := h (k+1) j
  unfold dropAt cut
  split_ifs <;> omega
theorem Fits.col {a b : Side} (h : Fits a b) (i : ℕ) :
    Fits (cut a i) (dropAt b i) := (h.flip.row i).flip

structure Core (a b : Side) (d : ℕ) : Prop where
  fits : Fits a b
  wide : ∀ k, k < d → d ≤ a k
  low : a d ≤ d
  align : ∀ k, k < d → a k % 2 = b k % 2

def Safe (a b : Side) (d : ℕ) : Prop :=
  Core a b d ∧ (d = 0 ∨
    (d < a (d-1) ∧ d < b (d-1)) ∨
    (2 ≤ d ∧ a (d-2)%2 = a (d-1)%2) ∨
    (a (d-1) = d ∧ b (d-1) = d ∧ ∃ k, k < d ∧ a k%2 = k%2))

def Losing (a b : Side) := ∃ d, Safe a b d
def Reply (a b : Side) :=
  (∃ i, 0 < a i ∧ Losing (dropAt a i) (cut b i)) ∨
  (∃ j, 0 < b j ∧ Losing (cut a j) (dropAt b j))

variable {a b : Side} {d : ℕ}
theorem Core.tall (h : Core a b d) (k : ℕ) (l : k < d) : d ≤ b k := by
  have hw := h.wide (d-1) (by omega)
  have := (h.fits (d-1) k).mp (by omega)
  omega
theorem Core.symm (h : Core a b d) : Core b a d := by
  refine ⟨h.fits.flip,h.tall,?_,fun k l => (h.align k l).symm⟩
  have := h.fits d d
  have := h.low
  omega
theorem Safe.symm (h : Safe a b d) : Safe b a d := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with z|⟨x,y⟩|⟨l,e⟩|⟨x,y,k,l,e⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl ⟨y,x⟩)
  · right; right; left
    exact ⟨l,by rw [← h.1.align _ (by omega),← h.1.align (d-1) (by omega),e]⟩
  · right; right; right
    exact ⟨y,x,k,l,(h.1.align k l).symm.trans e⟩
theorem Losing.symm (h : Losing a b) : Losing b a := by
  obtain ⟨d,s⟩ := h
  exact ⟨d,s.symm⟩
theorem Reply.symm (h : Reply a b) : Reply b a := by
  rcases h with ⟨i,l,s⟩|⟨j,l,s⟩
  · exact Or.inr ⟨i,l,s.symm⟩
  · exact Or.inl ⟨j,l,s.symm⟩
end CR
