-- This module serves as the root of the `PcpForPpadFormalizationAndCleanup` library.
-- Import modules here that should be built as part of the library.
-- Verified lemmas from "The PCP-for-PPAD conjecture: a quasilinear reduction"
-- (see paper/latex, Section "What is machine-checked").
-- A docstring line "Paper: `lem:...`" names the LaTeX label of the statement a declaration
-- formalizes, followed by a generated link to its number and page in the PDF. Helpers are
-- `lemma`s or say "Auxiliary." and have no such line. After editing Lean or TeX, run
-- `python3 paper/latex/gen_lean_index.py` (then rebuild the PDF); `--check` verifies the
-- two-way correspondence.
import PcpForPpadFormalizationAndCleanup.Problems
import PcpForPpadFormalizationAndCleanup.Cost
import PcpForPpadFormalizationAndCleanup.Cited
import PcpForPpadFormalizationAndCleanup.Main
import PcpForPpadFormalizationAndCleanup.Totality
import PcpForPpadFormalizationAndCleanup.Macrograph
import PcpForPpadFormalizationAndCleanup.FiniteDifference
import PcpForPpadFormalizationAndCleanup.Remainder
import PcpForPpadFormalizationAndCleanup.Soundness.Clip
import PcpForPpadFormalizationAndCleanup.Soundness.Charging
import PcpForPpadFormalizationAndCleanup.Soundness.ReplicaContraction
import PcpForPpadFormalizationAndCleanup.Soundness.Concrete
import PcpForPpadFormalizationAndCleanup.Soundness.Constants
import PcpForPpadFormalizationAndCleanup.Soundness.Chain
import PcpForPpadFormalizationAndCleanup.Soundness.Charges
import PcpForPpadFormalizationAndCleanup.Soundness.Pipeline
import PcpForPpadFormalizationAndCleanup.Decoding
