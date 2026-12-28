import Play
import Below
import Hook
import Repeat
import Alternate
namespace CR
theorem strategy : Strategy := by
  intro a b d i s pos
  have h := s.1
  have dn : d ≠ 0 := by
    intro e
    subst d
    have := h.low
    have := h.fits.down (Nat.zero_le i)
    omega
  by_cases one : d=1
  · subst d; exact hookReply s pos
  have hd : 2 ≤ d := by omega
  by_cases out : d ≤ i
  · exact below s out hd pos
  have u : i < d := by omega
  have := h.wide (d-1) (by omega)
  have := h.tall (d-1) (by omega)
  by_cases t : a (d-1)=d ∨ b (d-1)=d
  · by_cases e : a (d-2)%2=a (d-1)%2
    · exact repeatCase h hd u t e
    rcases s.2 with z|r|r|⟨x,y,w⟩
    · omega
    · omega
    · omega
    exact tightDiff h hd u x y (by omega) w
  exact mirrorLoose h u hd (by omega) (by omega)
theorem losingResult {p : List ℕ} (h : Valid p) (e : Cold p) :
    crimWinningAtFuel p.sum p = false := coldLoses strategy _ h e (sumBound h)
theorem winningResult {p : List ℕ} (h : Valid p) (r : Responds p) :
    crimWinningAtFuel p.sum p = true := by
  obtain ⟨q,m,c⟩ := realise h r
  obtain ⟨v,l⟩ := moveDown h m
  have := sumBound h
  have pos : 0 < p.sum := by
    cases p with
    | nil => simp [Measure,trans,crimConjugate,crimPart] at l
    | cons x p =>
      have := (validCons.mp h).2.2
      rw [List.sum_cons]
      omega
  rw [← Nat.sub_add_cancel pos]
  exact (winStep _).mpr ⟨q,m,coldLoses strategy _ v c (by omega)⟩
end CR
