/-
Import-only build target (no `def main`): the full mathematical library plus the
verification modules. Every claimed theorem is reachable from here.
-/
import EMA
import Verification.TheoremRegistry
import Verification.StatementChecks
import Verification.AxiomAudit
