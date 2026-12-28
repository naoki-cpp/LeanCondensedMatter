import LeanCondensedMatter.Models.MassiveDirac.Model
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.PointwiseHall
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridCleanHall
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Propagator
import LeanCondensedMatter.Models.MassiveDirac.Streda
import LeanCondensedMatter.Models.MassiveDirac.Bastin
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.TMatrix
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Skew
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Vertex
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Circular
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Dilution
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Metallic
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Intrinsic
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Conductivity
import LeanCondensedMatter.Models.MassiveDirac.Disorder
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.AnomalousHallScaling

set_option linter.style.header false

/-!
# Massive-Dirac transport benchmark

Two-dimensional massive-Dirac spectral and Berry geometry, propagators, Kubo–Bastin
and Středa representations, linear Keldysh response, Born and ladder disorder approximations, longitudinal and Hall
conductivity benchmarks, and scaling relations.
-/
