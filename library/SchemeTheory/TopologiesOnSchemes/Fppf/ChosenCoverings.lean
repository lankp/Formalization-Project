/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/ChosenCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSite
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite

/-!
# The coarser topologies on a big fppf site

Let `Sch_fppf` be a big fppf site. The big Zariski, étale, smooth and syntomic sites have the same
underlying category. Their coverings are the chosen fppf coverings which are coverings for the
topology.

## Main definitions

* `AlgebraicGeometry.BigFppfSite.zariskiCovering`, `etaleCovering`, `smoothCovering`,
  `syntomicCovering`: the chosen coverings.
* `AlgebraicGeometry.BigFppfSite.zariskiTopology`, `etaleTopology`, `smoothTopology`,
  `syntomicTopology`: the topologies they generate.

## Implementation notes

The coverings, precoverages and topologies are abbreviations: they are names for a condition on a
covering of the fppf site.

## References

* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.BigFppfSite

variable (B : BigFppfSite.{u})

/-! ### The four sub-collections of the chosen fppf covering families -/

/-- The chosen Zariski covering families of `Sch_κ` are the chosen fppf covering families which are
Zariski coverings. -/
@[stacks 03FF "Zariski coverings"]
abbrev zariskiCovering (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ IsZariskiCovering E

/-- The chosen étale covering families of `Sch_κ` are the chosen fppf covering families which are
étale coverings. -/
@[stacks 03FF "étale coverings", sga "4 VII 1.2" "Cov X: étale coverings"]
abbrev etaleCovering (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ IsEtaleCovering E

/-- The chosen smooth covering families of `Sch_κ` are the chosen fppf covering families which are
smooth coverings. -/
@[stacks 03FF "smooth coverings"]
abbrev smoothCovering (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ SmoothCovering B.cutoff E

/-- The chosen syntomic covering families of `Sch_κ` are the chosen fppf covering families which
are syntomic coverings. -/
@[stacks 03FF "syntomic coverings"]
abbrev syntomicCovering (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ SyntomicCovering B.cutoff E

/-! ### The topologies they generate -/

/-- The precoverage presented by a chosen collection `P` of covering families of `Sch_κ`: a
presieve is covering exactly when some family in `P` presents it. -/
def chosenPrecoverage (P : Covering B.Schemes → Prop) : Precoverage B.Schemes where
  coverings X := {R | ∃ E : PreZeroHypercover.{u + 1} X, R = E.presieve₀ ∧ P ⟨X, E⟩}

/-- Membership in `chosenPrecoverage` is characterized by a presenting covering family. -/
theorem mem_chosenPrecoverage_iff {P : Covering B.Schemes → Prop} {X : B.Schemes}
    {R : Presieve X} :
    R ∈ B.chosenPrecoverage P X ↔
      ∃ E : PreZeroHypercover.{u + 1} X, R = E.presieve₀ ∧ P ⟨X, E⟩ :=
  Iff.rfl

/-- The precoverage presented by the chosen Zariski covering families. -/
abbrev zariskiPrecoverage : Precoverage B.Schemes := B.chosenPrecoverage B.zariskiCovering

/-- The precoverage presented by the chosen étale covering families. -/
abbrev etalePrecoverage : Precoverage B.Schemes := B.chosenPrecoverage B.etaleCovering

/-- The precoverage presented by the chosen smooth covering families. -/
abbrev smoothPrecoverage : Precoverage B.Schemes := B.chosenPrecoverage B.smoothCovering

/-- The precoverage presented by the chosen syntomic covering families. -/
abbrev syntomicPrecoverage : Precoverage B.Schemes := B.chosenPrecoverage B.syntomicCovering

/-- The big Zariski topology carried by a chosen big fppf site. -/
@[stacks 03FF "Zariski topology"]
abbrev zariskiTopology : GrothendieckTopology B.Schemes :=
  B.zariskiPrecoverage.toGrothendieck

/-- The big étale topology carried by a chosen big fppf site. -/
@[stacks 03FF "étale topology", sga "4 VII 1.2" "étale topology on (Sch)"]
abbrev etaleTopology : GrothendieckTopology B.Schemes :=
  B.etalePrecoverage.toGrothendieck

/-- The big smooth topology carried by a chosen big fppf site. -/
@[stacks 03FF "smooth topology"]
abbrev smoothTopology : GrothendieckTopology B.Schemes :=
  B.smoothPrecoverage.toGrothendieck

/-- The big syntomic topology carried by a chosen big fppf site. -/
@[stacks 03FF "syntomic topology"]
abbrev syntomicTopology : GrothendieckTopology B.Schemes :=
  B.syntomicPrecoverage.toGrothendieck

end AlgebraicGeometry.BigFppfSite
