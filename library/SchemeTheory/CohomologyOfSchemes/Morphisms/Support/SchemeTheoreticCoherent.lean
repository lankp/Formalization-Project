/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/SchemeTheoreticCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Coherent modules on their scheme-theoretic support

A coherent module on a locally Noetherian scheme is the direct image of a coherent module on its
scheme-theoretic support.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_coherent_module_on_schemeTheoreticSupport`: this
  statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01Y5
-/

@[expose] public section

open CategoryTheory

universe u

add_to_stacks 01Y5 "closedness of the support" SheafOfModules.isClosed_supp

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) [F.IsQuasicoherent]
  [F.IsFiniteType]

/-- A quasi-coherent module on the scheme-theoretic support of a coherent module `F` with direct
image `F` is coherent. -/
theorem module_on_schemeTheoreticSupport_isCoherent
    (G : (schemeTheoreticSupport F).subscheme.Modules) [G.IsQuasicoherent]
    (e : (Scheme.Modules.pushforward (schemeTheoreticSupport F).subschemeι).obj G ≅ F) :
    G.IsCoherent :=
  have : IsLocallyNoetherian (schemeTheoreticSupport F).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (schemeTheoreticSupport F).subschemeι
  have : G.IsFiniteType := module_on_schemeTheoreticSupport_isFiniteType F G e
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType G

/-- A coherent module on a locally Noetherian scheme is the direct image of a coherent module on its
scheme-theoretic support. -/
@[stacks 01Y5 "descent to a coherent module on the scheme-theoretic support"]
theorem exists_coherent_module_on_schemeTheoreticSupport :
    ∃ G : (schemeTheoreticSupport F).subscheme.Modules,
      G.IsCoherent ∧
        Nonempty ((Scheme.Modules.pushforward
          (schemeTheoreticSupport F).subschemeι).obj G ≅ F) := by
  obtain ⟨G, _, -, ⟨e⟩⟩ := exists_module_on_schemeTheoreticSupport F
  exact ⟨G, module_on_schemeTheoreticSupport_isCoherent F G e, ⟨e⟩⟩

end AlgebraicGeometry.Scheme.Modules
