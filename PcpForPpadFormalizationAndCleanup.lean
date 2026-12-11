-- This module serves as the root of the `PcpForPpadFormalizationAndCleanup` library.
-- Import modules here that should be built as part of the library.
import PcpForPpadFormalizationAndCleanup.Basic
-- Verified lemmas from "The PCP-for-PPAD conjecture: a quasilinear reduction"
-- (see paper/latex, Section "What is machine-checked").
-- A docstring line "Paper: `lem:...`" names the LaTeX label of the statement a declaration
-- formalizes; the PDF's appendix "Index of Lean declarations" lists all of them, and
-- `python3 paper/latex/gen_lean_index.py` regenerates that index after edits.
import PcpForPpadFormalizationAndCleanup.Totality
import PcpForPpadFormalizationAndCleanup.Macrograph
import PcpForPpadFormalizationAndCleanup.FiniteDifference
import PcpForPpadFormalizationAndCleanup.Remainder
import PcpForPpadFormalizationAndCleanup.Soundness.Clip
import PcpForPpadFormalizationAndCleanup.Soundness.Charging
import PcpForPpadFormalizationAndCleanup.Soundness.ReplicaContraction
import PcpForPpadFormalizationAndCleanup.Soundness.Concrete
import PcpForPpadFormalizationAndCleanup.Soundness.Constants
import PcpForPpadFormalizationAndCleanup.Decoding
