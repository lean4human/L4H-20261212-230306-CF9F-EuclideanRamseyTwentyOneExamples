import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

def ramseyCongruentToInterval (t v : ℝ) (bounds : Set ℝ) : Prop :=
  ∃ x ∈ bounds, ∃ z : ℤ, v = x + z*t

noncomputable def ramseySphericalColor (p s : ℕ) {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) : Bool :=
  decide (⌊‖a‖^2⌋ % (p : ℤ) < (s : ℤ))

def ramseyAvoidsColor {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → Bool)
    (length : ℕ) (squaredSpacing : ℝ) (color : Bool) : Prop :=
  ∀ a d, ‖d‖^2 = squaredSpacing → ∃ j : Fin length, c (a+j.val • d) ≠ color

def ramseyTwentyOneExample (p s : ℕ) (q R U gap : ℝ) : Prop :=
  U = q * R ∧ 4 * s < p ∧
  ramseyCongruentToInterval ((p : ℝ) / 2) R (Set.Icc (s : ℝ) ((p : ℝ) / 2 - s)) ∧
  ramseyMaxGap p 21 U = gap ∧ gap ≤ (s : ℝ) ∧
  ∀ n : ℕ,
    ramseyAvoidsColor (ramseySphericalColor (n := n) p s) 3 R true ∧
    ramseyAvoidsColor (ramseySphericalColor (n := n) p s) 21 U false

def ramseyTwentyOneExamples : Prop :=
  ramseyTwentyOneExample 5 1 (2/23) 1 (2/23) (203/207) ∧
  ramseyTwentyOneExample 9 2 (1/8) (23/2) (23/16) 2 ∧
  ramseyTwentyOneExample 33 8 (1/10) (115/2) (23/4) 8 ∧
  ramseyTwentyOneExample 5 1 (2/11) (27/2) (27/11) (75/77)

def wishpool_target_prop : Prop := ramseyTwentyOneExamples
