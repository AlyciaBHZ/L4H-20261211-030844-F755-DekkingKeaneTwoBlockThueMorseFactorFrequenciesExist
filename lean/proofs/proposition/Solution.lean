import Target
import Factor

theorem wishpool_solution : wishpool_target_prop := by
  intro x _ _ h m w
  exact Averages.factors h m w
