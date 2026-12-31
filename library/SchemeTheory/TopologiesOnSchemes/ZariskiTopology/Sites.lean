/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ZariskiTopology/Sites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.StandardCoverings

/-!
# The big Zariski site over a scheme

## Main definitions

* `AlgebraicGeometry.BigZariskiOver`: the slice of a big Zariski site over a scheme `S` in it.
* `AlgebraicGeometry.BigZariskiOver.IsCovering`, `AlgebraicGeometry.BigZariskiOver.topology`: its
  covering families and its topology.

## References

* [Stacks Project, Tag 020T](https://stacks.math.columbia.edu/tag/020T)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigZariskiSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big Zariski category over `S`: the slice of the big category.  It is an abbreviation, so
that the instances on slices apply. -/
@[stacks 020T "part (1), category", stacks 03XB "big Zariski category",
  stacks 03PI "big Zariski site (Sch/S)_Zar, category"]
abbrev BigZariskiOver := Over (⟨S, hS⟩ : B.Schemes)

namespace BigZariskiOver

/-- The forgetful functor to the big category.  It is an abbreviation, so that the lemmas on
`Over.forget` apply. -/
abbrev inclusion : BigZariskiOver B S hS ⥤ B.Schemes := Over.forget _

/-- A family over `S` is a covering if it is one in the big site.  It is an abbreviation, so that a
proof of one is a proof of the other. -/
@[stacks 020T "part (1), coverings", stacks 03XB "big Zariski coverings",
  stacks 03PI "big Zariski site (Sch/S)_Zar, coverings"]
abbrev IsCovering (E : Covering (BigZariskiOver B S hS)) : Prop :=
  B.IsCovering ⟨(inclusion B S hS).obj E.1, E.2.map (inclusion B S hS)⟩

/-- The coverings of the big Zariski category over `S`. -/
def precoverage : Precoverage (BigZariskiOver B S hS) where
  coverings X :=
    {R | ∃ E : PreZeroHypercover.{u + 1} X, R = E.presieve₀ ∧ IsCovering B S hS ⟨X, E⟩}

/-- A presieve is a covering exactly if it is given by a covering family. -/
theorem mem_precoverage_iff {X : BigZariskiOver B S hS} {R : Presieve X} :
    R ∈ precoverage B S hS X ↔
      ∃ E : PreZeroHypercover.{u + 1} X, R = E.presieve₀ ∧ IsCovering B S hS ⟨X, E⟩ :=
  Iff.rfl

/-- The topology of the big Zariski site over `S`.  It is an abbreviation, so that the lemmas on
`Precoverage.toGrothendieck` apply. -/
@[stacks 03XB "big Zariski topology", stacks 03PI "big Zariski site (Sch/S)_Zar, topology"]
abbrev topology : GrothendieckTopology (BigZariskiOver B S hS) :=
  (precoverage B S hS).toGrothendieck

end BigZariskiOver

end AlgebraicGeometry
