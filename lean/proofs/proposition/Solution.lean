-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Recurrence.Parity.IterateProductTwoThreeModFour

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Parity.IterateProductTwoThreeModFour (all_odd generatingSeries generating_unique)

theorem wishpool_solution : wishpool_target_prop := by
  intro A h0 hA n hn
  have hSub : HasSubst A := HasSubst.of_constantCoeff_zero' h0
  have hSeries : A = generatingSeries :=
    generating_unique A h0 (by
      simpa only [iterate, subst_X (R := ℤ) hSub] using hA)
  rw [hSeries]
  simpa only [generatingSeries, coeff_mk] using all_odd n hn
