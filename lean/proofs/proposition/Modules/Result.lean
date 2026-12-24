import Build
import Strategy
namespace CR
theorem squareExists {p : List ℕ} (h : Valid p) (par : crimParitySelfConjugate p) :
    ∃ d, Core (atRow p) (atRow (trans p)) d := by
  have aux : ∀ n, atRow p n ≤ n → ∃ d, d ≤ n ∧ atRow p d ≤ d ∧
      ∀ k, k<d → d ≤ atRow p k := by
    intro n
    induction n with
    | zero => exact fun v => ⟨0,le_rfl,v,by intros; omega⟩
    | succ n ih =>
      intro v
      by_cases e : atRow p n ≤ n
      · obtain ⟨d,l,x,y⟩ := ih e
        exact ⟨d,by omega,x,y⟩
      refine ⟨n+1,le_rfl,v,?_⟩
      intro k l
      have := anti h (show k≤n by omega)
      omega
  have := positive h p.length
  obtain ⟨d,_,x,y⟩ := aux p.length (by omega)
  exact ⟨d,diagram h,y,x,fun k _ => par k⟩
theorem result (p : List ℕ) (h : Valid p) (par : crimParitySelfConjugate p) :
    crimWinningAtFuel p.sum p = true ↔ Stacked p := by
  constructor
  · intro w
    obtain ⟨d,g⟩ := squareExists h par
    rcases dichotomy g par with c|s
    · have := losingResult h ⟨d,c⟩
      simp [this] at w
    exact toStack h s (specialEq s par)
  intro e
  obtain ⟨d,s⟩ := stackSpecial h e par
  exact winningResult h (specialWin s)
end CR
