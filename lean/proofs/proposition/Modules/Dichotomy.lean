import Classify
namespace CR
variable {a b : Side} {d : ℕ}
theorem boundary (h : Core a b d) (p : ∀ k, a k%2=b k%2)
    (hd : 0 < d) (x : a (d-1)=d) (y : d < b (d-1)) :
    2 ≤ d ∧ a (d-2)%2=a (d-1)%2 := by
  have := h.fits d (d-1)
  have := h.low
  have := h.fits (d-1) d
  have := p d
  have m : b d < d-1 := by omega
  have := h.fits (d-2) d
  have := h.wide (d-2) (by omega)
  omega

theorem dichotomy (h : Core a b d) (p : ∀ k, a k%2=b k%2) :
    Safe a b d ∨ Special a b d := by
  by_cases hd : d=0
  · exact Or.inl ⟨h,Or.inl hd⟩
  have := h.wide (d-1) (by omega)
  have := h.tall (d-1) (by omega)
  by_cases x : a (d-1)=d
  · by_cases y : b (d-1)=d
    · by_cases w : ∃ k, k<d ∧ a k%2=k%2
      · exact Or.inl ⟨h,Or.inr (Or.inr (Or.inr ⟨x,y,w⟩))⟩
      exact Or.inr ⟨h,by omega,x,y,fun k l e => w ⟨k,l,e⟩⟩
    exact Or.inl ⟨h,Or.inr (Or.inr (Or.inl (boundary h p (by omega) x (by omega))))⟩
  by_cases y : b (d-1)=d
  · have e := boundary h.symm (fun k => (p k).symm) (by omega) y (by omega)
    exact Or.inl (Safe.symm ⟨h.symm,Or.inr (Or.inr (Or.inl e))⟩)
  exact Or.inl ⟨h,Or.inr (Or.inl (by omega))⟩

theorem specialEq (s : Special a b d) (p : ∀ k, a k%2=b k%2) : a=b := by
  obtain ⟨h,hd,x,y,alt⟩ := s
  have inject : ∀ (u v : Side), Core u v d → (∀ k, k < d → u k%2 ≠ k%2) →
      ∀ k, d ≤ k → v k ≤ v (k+1)+1 := by
    intro u v g r k l
    have := g.fits.flip.down l
    have := g.symm.low
    apply Nat.le_of_not_gt
    intro c
    let j := v (k+1)
    have := g.fits j k
    have := g.fits (j+1) k
    have := g.fits j (k+1)
    have := g.fits (j+1) (k+1)
    have m : j+1<d := by unfold j; omega
    have := r j (by omega)
    have := r (j+1) m
    unfold j at *
    omega
  have f := inject a b h alt
  have g := inject b a h.symm (fun k l => by rw [← p]; exact alt k l)
  have tailEq : ∀ k, d ≤ k → a k=b k := by
    intro k l
    induction k, l using Nat.le_induction with
    | base =>
      have := h.fits d (d-1)
      have := h.fits (d-1) d
      have baseA : a d ≤ d-1 := by omega
      have baseB : b d ≤ d-1 := by omega
      by_cases dn : d=1
      · omega
      have := h.wide (d-2) (by omega)
      have := h.tall (d-2) (by omega)
      have := alt (d-2) (by omega)
      have := p (d-2)
      have := h.fits d (d-2)
      have := h.fits (d-2) d
      omega
    | succ k l ih =>
      have := f k l
      have := g k l
      have := p (k+1)
      have := h.fits.down (show k≤k+1 by omega)
      have := h.fits.flip.down (show k≤k+1 by omega)
      omega
  funext i
  by_cases l : d ≤ i
  · exact tailEq i l
  have := h.wide i (by omega)
  have := h.tall i (by omega)
  have r := h.fits i (a i)
  have t := h.fits (b i) i
  rw [← tailEq _ (by omega)] at r
  rw [tailEq _ (by omega)] at t
  have := h.fits (a i) i
  have := h.fits i (b i)
  omega
end CR
