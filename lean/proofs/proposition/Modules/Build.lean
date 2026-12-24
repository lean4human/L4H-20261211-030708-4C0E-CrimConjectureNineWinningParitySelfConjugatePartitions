import Stack
namespace CR
noncomputable section
def Pattern (p : List ℕ) (d : ℕ) := 0<d ∧ d ≤ p.length ∧
  atRow p (d-1)=d ∧ atRow p d < d ∧
  (∀ k, k<d → d ≤ atRow p k ∧ atRow p k%2 ≠ k%2)
theorem patternOfStack {p : List ℕ} (e : Stacked p) : ∃ d, Pattern p d := by
  obtain ⟨l,h⟩ := e
  induction l generalizing p with
  | nil =>
    change some [1] = some p at h
    cases h
    refine ⟨1,by decide,by decide,rfl,by decide,?_⟩
    intro k u
    have : k=0 := by omega
    subst k
    decide
  | cons m l ih =>
    have step : crimOddHookStack (m::l) =
        match crimOddHookStack l with
        | none => none
        | some q => if m%2=1 ∧ q.length<m ∧ atRow q 0<m then some (wrap m q) else none := rfl
    rw [step] at h
    cases eq : crimOddHookStack l with
    | none => simp [eq] at h
    | some q =>
      rw [eq] at h
      change (if m%2=1 ∧ q.length<m ∧ atRow q 0<m then some (wrap m q) else none) = some p at h
      split at h
      · next v =>
        obtain ⟨odd,len,b⟩ := v
        cases h
        obtain ⟨d,hd,dl,x,y,alt⟩ := ih eq
        refine ⟨d+1,by omega,by rw [wrapLen len]; omega,?_,?_,?_⟩
        · rw [show d+1-1=d-1+1 by omega,wrapRows m q len,ite_eq_left (by omega : d-1+1<m),x]
        · rw [wrapRows m q len]; split <;> omega
        · intro k u
          cases k with
          | zero => change d+1 ≤ m ∧ m%2 ≠ 0%2; omega
          | succ k =>
            rw [wrapRows m q len,ite_eq_left (by omega : k+1<m)]
            have := alt k (by omega)
            omega
      · contradiction
theorem stackSpecial {p : List ℕ} (h : Valid p) (e : Stacked p)
    (par : crimParitySelfConjugate p) :
    ∃ d, Special (atRow p) (atRow (trans p)) d := by
  obtain ⟨d,hd,_,x,y,alt⟩ := patternOfStack e
  have v := cell h d (d-1)
  have w := cell h (d-1) (d-1)
  exact ⟨d,⟨diagram h,fun k l => (alt k l).1,by omega,fun k _ => par k⟩,
    hd,x,by omega,fun k l => (alt k l).2⟩
end
end CR
