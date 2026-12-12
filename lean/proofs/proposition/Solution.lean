-- trureturing-ref: 1c5fcd13fc7d041dd64ee6ff2bb9a69d4f4085b6
import Target
import D5.S1.Recurrence.Parity.IterateProductTwoThreeModFour

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Parity.IterateProductTwoThreeModFour (all_odd generatingSeries generating_unique)

theorem wishpool_solution : wishpool_target_prop := by
  intro A h0 equation n hn
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' h0
  have hOne : iterate A 1 = A := by
    simpa only [iterate] using subst_X (R := ℤ) hA
  have hTwo : iterate A 2 = A.subst A := by
    change (iterate A 1).subst A = _
    rw [hOne]
  have hThree : iterate A 3 = A.subst (A.subst A) := by
    change (iterate A 2).subst A = _
    rw [hTwo]
    exact subst_comp_subst_apply hA hA A
  have hUnique : A = generatingSeries :=
    generating_unique A h0 (by simpa only [hTwo, hThree] using equation)
  rw [hUnique]
  simpa only [generatingSeries, coeff_mk] using all_odd n hn
