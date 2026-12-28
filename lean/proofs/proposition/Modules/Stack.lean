import Peel
namespace CR
noncomputable section
def Stacked (p : List ℕ) := ∃ l, crimOddHookStack l = some p
theorem wrapLen {q : List ℕ} {m : ℕ} (l : q.length < m) :
    (wrap m q).length = m := by simp [wrap]; omega
theorem undo {p : List ℕ} (h : Valid p) (m : ℕ) (w : atRow p 0=m) (l : p.length=m)
    (hm : 0 < m) :
    (peel p).length < m ∧ atRow (peel p) 0 < m ∧ wrap m (peel p) = p := by
  have k : (peel p).length < m := by
    have := positive (peelValid h) (m-1)
    rw [peelRows h,show m-1+1=m by omega] at this
    have := positive h m
    omega
  have := anti h (Nat.zero_le (0+1))
  refine ⟨k,by rw [peelRows h]; omega,?_⟩
  apply List.ext_getElem ((wrapLen k).trans l.symm)
  intro i hi hj
  have e : atRow (wrap m (peel p)) i = atRow p i := by
    cases i with
    | zero => exact w.symm
    | succ i =>
      rw [wrapRows m _ k,ite_eq_left (by omega : i+1<m),peelRows h]
      have := (positive h _).mpr hj
      omega
  simpa [atRow,crimPart,hi,hj] using e

theorem toStack {p : List ℕ} (h : Valid p) {d : ℕ}
    (s : Special (atRow p) (atRow (trans p)) d)
    (e : atRow p = atRow (trans p)) : Stacked p := by
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    have eq := boardExt h (transValid h) e
    have l : p.length = atRow p 0 := by
      have := transLength p
      rw [← eq] at this
      exact this
    have hd := s.2.1
    have big := s.1.wide 0 hd
    by_cases one : d=1
    · subst d
      have x : atRow p 0=1 := s.2.2.1
      have pl : p=[1] := by
        cases p with
        | nil => simp [atRow,crimPart] at x
        | cons a p =>
          rw [headCons] at x l
          simp [x] at l
          simp [x,l]
      exact ⟨[],by rw [pl]; rfl⟩
    have es : atRow (peel p) = atRow (trans (peel p)) := by
      funext i; rw [peelRows h,peelCols h,← eq]
    obtain ⟨b,hb⟩ := ih (d-1) (by omega) (peelValid h) (peelSpecial h (by omega) s) es
    obtain ⟨a,c,r⟩ := undo h _ rfl l (by omega)
    have odd : atRow p 0%2=1 := by have := s.2.2.2.2 0 hd; omega
    refine ⟨atRow p 0::b,?_⟩
    unfold crimOddHookStack at hb ⊢
    simp only [hb]
    change (if atRow p 0%2=1 ∧ (peel p).length < atRow p 0 ∧
        atRow (peel p) 0 < atRow p 0 then some (wrap (atRow p 0) (peel p)) else none) = some p
    rw [ite_eq_left ⟨odd,a,c⟩,r]
end
end CR
