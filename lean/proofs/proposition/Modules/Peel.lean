import Diagram
import Dichotomy
namespace CR
noncomputable section
def peel (p : List ℕ) := trans ((trans (p.eraseIdx 0)).eraseIdx 0)
theorem peelValid {p : List ℕ} (h : Valid p) : Valid (peel p) :=
  transValid (eraseValid (transValid (eraseValid h 0)) 0)
theorem peelRows {p : List ℕ} (h : Valid p) (k : ℕ) :
    atRow (peel p) k = atRow p (k+1)-1 := by
  unfold peel
  rw [eraseOther (transValid (eraseValid h 0)),invol (eraseValid h 0),eraseSide]
  simp [cut,dropAt]
  omega
theorem peelCols {p : List ℕ} (h : Valid p) (k : ℕ) :
    atRow (trans (peel p)) k = atRow (trans p) (k+1)-1 := by
  unfold peel
  rw [invol (eraseValid (transValid (eraseValid h 0)) 0),eraseSide,eraseOther h]
  simp [cut,dropAt]
  omega
theorem peelSpecial {p : List ℕ} (h : Valid p) {d : ℕ} (hd : 2 ≤ d)
    (s : Special (atRow p) (atRow (trans p)) d) :
    Special (atRow (peel p)) (atRow (trans (peel p))) (d-1) := by
  obtain ⟨c,_,x,y,alt⟩ := s
  refine ⟨⟨diagram (peelValid h),?_,?_,?_⟩,by omega,?_,?_,?_⟩
  · intro k l
    rw [peelRows h]
    have := c.wide (k+1) (by omega)
    omega
  · rw [peelRows h,show d-1+1=d by omega]
    have := c.low
    omega
  · intro k l
    rw [peelRows h,peelCols h]
    have := c.align (k+1) (by omega)
    have := c.wide (k+1) (by omega)
    have := c.tall (k+1) (by omega)
    omega
  · rw [peelRows h,show d-1-1+1=d-1 by omega,x]
  · rw [peelCols h,show d-1-1+1=d-1 by omega,y]
  · intro k l
    rw [peelRows h]
    have := alt (k+1) (by omega)
    have := c.wide (k+1) (by omega)
    omega
def wrap (m : ℕ) (q : List ℕ) :=
    m :: (q.map (fun a => a+1) ++ List.replicate (m-1-q.length) 1)
theorem wrapRows (m : ℕ) (q : List ℕ) (l : q.length < m) (k : ℕ) :
    atRow (wrap m q) (k+1) = if k+1<m then atRow q k+1 else 0 := by
  rw [wrap,atCons]
  by_cases a : k<q.length
  · rw [ite_eq_left (by omega : k+1<m)]
    simp [atRow,crimPart,List.getElem?_append_left,a]
  by_cases b : k+1<m
  · rw [ite_eq_left b]
    unfold atRow crimPart
    rw [List.getElem?_append_right (by simp; omega)]
    simp [a,show k-q.length < m-1-q.length by omega]
  rw [ite_eq_right b]
  unfold atRow crimPart
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl
end
end CR
