import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Diagram

set_option linter.style.header false

/-!
# Connected quartic diagrams

Connectedness is inherited from the general dependent-leg vertex diagram.
-/

namespace SecondQuantization
namespace Common

/-- Connected diagrams in the constant four-leg family. -/
abbrev ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  {d : QuarticDiagram Label N S // d.IsConnected}

noncomputable instance ConnectedQuarticDiagram.instFintype {Label : Type*} [Fintype Label]
    {N : ℕ} {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite _

end Common
end SecondQuantization
