import Target
import ProbeGraph
theorem wishpool_solution : wishpool_target_prop := by
  intro V fin G hg
  let : Fintype V := Fintype.ofFinite V
  let : Nonempty V := hg.nonempty
  exact PC.existsHost G
