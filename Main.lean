import RealityCheck
import Theories

/-- `lake exe reality-check` runs the blank template, so it lists every target and fails. -/
def main : IO UInt32 := RealityCheck.run Theories.blank
