import Mathlib

private def crimIsPartition (p : List ℕ) : Prop :=
  p.Pairwise (fun a b => b ≤ a) ∧ ∀ a ∈ p, 0 < a

-- Coordinates are numbered from zero, with absent parts equal to zero.
private def crimPart (p : List ℕ) (i : ℕ) : ℕ :=
  (p[i]?).getD 0

private def crimConjugate (p : List ℕ) : List ℕ :=
  (List.range (crimPart p 0)).map
    (fun j => (p.filter (fun a => decide (j < a))).length)

private def crimParitySelfConjugate (p : List ℕ) : Prop :=
  ∀ i : ℕ, crimPart p i % 2 = crimPart (crimConjugate p) i % 2

-- A row move deletes one part.
private def crimRowMoves (p : List ℕ) : List (List ℕ) :=
  List.rec [] (fun a tail rest => tail :: rest.map (a :: ·)) p

private def crimMoves (p : List ℕ) : List (List ℕ) :=
  crimRowMoves p ++ (crimRowMoves (crimConjugate p)).map crimConjugate

-- Each legal move removes at least one cell from a partition.
-- Fuel equal to the total cell count suffices for normal-play evaluation.
private def crimWinningAtFuel : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun _ => false)
    (fun _ previous p => (crimMoves p).any (fun q => !(previous q)))

-- The list consists of the side lengths of the outer hooks, in order.
-- Its empty case represents the final one-cell partition.
-- A hook has Durfee length one. The inner part must fit into its tail
-- of ones, and its maximum row length must be strictly less than m.
private def crimOddHookStack : List ℕ → Option (List ℕ) :=
  List.rec (motive := fun _ => Option (List ℕ)) (some [1])
    (fun m _ innerResult =>
      match innerResult with
      | none => none
      | some inner =>
        if m % 2 = 1 ∧ inner.length < m ∧ crimPart inner 0 < m then
          some (m :: (inner.map (fun a => a + 1) ++
            List.replicate (m - 1 - inner.length) 1))
        else none)

def wishpool_target_prop : Prop :=
  ∀ p : List ℕ, crimIsPartition p → crimParitySelfConjugate p →
    (crimWinningAtFuel p.sum p = true ↔
      ∃ hookSizes : List ℕ, crimOddHookStack hookSizes = some p)
