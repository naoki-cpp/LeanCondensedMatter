import LeanCondensedMatter.Models.HolsteinPrimakoff.MultiSite
import LeanCondensedMatter.Models.Hopping.Scaling
import LeanCondensedMatter.Models.KronigPenney
import LeanCondensedMatter.Models.Heisenberg.SpinWaveSpectrum
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnonFourier
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnon.TransverseReplacement
import LeanCondensedMatter.Models.MassiveDirac
import LeanCondensedMatter.Models.Parabolic2DEG
import LeanCondensedMatter.Models.QWZ
import LeanCondensedMatter.Models.RashbaExchange
import LeanCondensedMatter.Models.SpinPumping
import LeanCondensedMatter.Models.Weyl
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import LeanCondensedMatter.Models.OrbitalRelaxation.Resolvent
import LeanCondensedMatter.Models.OrbitalRelaxation.KineticClosure
import LeanCondensedMatter.Models.OrbitalRelaxation.DynamicClosure
import LeanCondensedMatter.Models.OrbitalRelaxation.MicroscopicReduction
import LeanCondensedMatter.Models.OrbitalRelaxation.ModeObstruction
import LeanCondensedMatter.Models.OrbitalRelaxation.OctahedralScattering
import LeanCondensedMatter.Models.OrbitalRelaxation.ContinuousZonalScattering
import LeanCondensedMatter.Models.OrbitalRelaxation.SphereMoments
import LeanCondensedMatter.Models.OrbitalRelaxation.AngularBlocks
import LeanCondensedMatter.Models.OrbitalRelaxation.CommutatorEquation
import LeanCondensedMatter.Models.OrbitalTransport.Finite
import LeanCondensedMatter.Models.OrbitalTransport.TwoSite
import LeanCondensedMatter.Models.MagneticTriangle

set_option linter.style.header false

/-!
# Concrete physical models

Kronig–Penney, hopping Hall scaling, Holstein–Primakoff and Heisenberg spin-wave models, massive Dirac, Qi–Wu–Zhang, a Weyl node,
parabolic two-dimensional electron gas, Rashba exchange, continuum spin pumping, and finite orbital relaxation
and transport models.
-/
