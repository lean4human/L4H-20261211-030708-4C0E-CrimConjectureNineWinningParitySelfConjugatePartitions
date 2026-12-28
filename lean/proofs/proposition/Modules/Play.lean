import Diagram
namespace CR
noncomputable section
def Measure (p : List ℕ) := p.length + (trans p).length
variable {p q : List ℕ}
theorem measureFlip (h : Valid p) : Measure (trans p) = Measure p := by
  unfold Measure
  rw [invol h,Nat.add_comm]
theorem sumBound (h : Valid p) : Measure p ≤ p.sum + 1 := by
  have aux : ∀ l : List ℕ, Valid l → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro v
      obtain ⟨_,vl,hx⟩ := validCons.mp v
      have := ih vl
      simp only [List.length_cons,List.sum_cons]
      omega
  unfold Measure
  rw [transLength]
  cases p with
  | nil => simp [atRow,crimPart]
  | cons x p =>
    have := aux p (validCons.mp h).2.1
    rw [headCons,List.sum_cons,List.length_cons]
    omega
theorem eraseBound (h : Valid p) {i : ℕ} (l : i < p.length) :
    Measure (p.eraseIdx i) < Measure p := by
  unfold Measure
  rw [transLength,transLength,eraseSide,List.length_eraseIdx_of_lt l]
  have := anti h (Nat.zero_le (0+1))
  unfold dropAt
  split <;> omega
theorem moveDown (h : Valid p) (m : q ∈ crimMoves p) :
    Valid q ∧ Measure q < Measure p := by
  rcases List.mem_append.mp m with r|c
  · obtain ⟨i,l,rfl⟩ := rowsIff.mp r
    exact ⟨eraseValid h i,eraseBound h l⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp c
  obtain ⟨i,l,rfl⟩ := rowsIff.mp hw
  have v := eraseValid (transValid h) i
  refine ⟨transValid v,?_⟩
  rw [measureFlip v,← measureFlip h]
  exact eraseBound (transValid h) l

def Cold (p : List ℕ) := Losing (atRow p) (atRow (trans p))
def Responds (p : List ℕ) := Reply (atRow p) (atRow (trans p))
theorem realise (h : Valid p) (r : Responds p) :
    ∃ q ∈ crimMoves p, Cold q := by
  rcases r with ⟨i,l,e⟩|⟨i,l,e⟩
  · refine ⟨p.eraseIdx i,List.mem_append.mpr (Or.inl (rowsIff.mpr
      ⟨i,(positive h i).mp l,rfl⟩)),?_⟩
    unfold Cold
    rwa [eraseSide,eraseOther h]
  refine ⟨trans ((trans p).eraseIdx i),List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨_,rowsIff.mpr ⟨i,(positive (transValid h) i).mp l,rfl⟩,rfl⟩)),?_⟩
  unfold Cold
  rwa [invol (eraseValid (transValid h) i),eraseOther (transValid h),invol h,eraseSide]
def Strategy := ∀ {a b : Side} {d i : ℕ}, Safe a b d → 0 < a i →
    Reply (dropAt a i) (cut b i)
theorem response (s : Strategy) (h : Valid p) (e : Cold p)
    (m : q ∈ crimMoves p) : Responds q := by
  obtain ⟨d,hd⟩ := e
  unfold Responds
  rcases List.mem_append.mp m with r|c
  · obtain ⟨i,l,rfl⟩ := rowsIff.mp r
    rw [eraseSide,eraseOther h]
    exact s hd ((positive h i).mpr l)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp c
  obtain ⟨i,l,rfl⟩ := rowsIff.mp hw
  rw [invol (eraseValid (transValid h) i),eraseOther (transValid h),invol h,eraseSide]
  exact (s hd.symm ((positive (transValid h) i).mpr l)).symm

theorem winStep (n : ℕ) : crimWinningAtFuel (n+1) p = true ↔
    ∃ q ∈ crimMoves p, crimWinningAtFuel n q = false := by
  change (crimMoves p).any (fun q => !(crimWinningAtFuel n q)) = true ↔ _
  simp
theorem coldLoses (s : Strategy) (n : ℕ) (h : Valid p) (e : Cold p)
    (l : Measure p ≤ n+1) : crimWinningAtFuel n p = false := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      apply Bool.eq_false_iff.mpr
      intro w
      obtain ⟨q,m,u⟩ := (winStep n).mp w
      obtain ⟨v,b⟩ := moveDown h m
      obtain ⟨r,k,f⟩ := realise v (response s h e m)
      obtain ⟨z,c⟩ := moveDown v k
      cases n with
      | zero =>
        have : 0 < Measure q := Nat.lt_of_le_of_lt (Nat.zero_le _) c
        have pos : 1 < Measure q := by
          have a := positive v 0
          unfold Measure at *
          rw [transLength] at *
          omega
        omega
      | succ n =>
        have win := (winStep n).mpr ⟨r,k,ih n (by omega) z f (by omega)⟩
        simp [u] at win
end
end CR
