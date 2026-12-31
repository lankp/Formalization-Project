/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge

/-!
# The structure sheaf and its direct image as algebras

Let `f : Y ⟶ X` be a morphism of algebraic spaces. The structure sheaf `𝒪_Y` is an algebra over
itself, and `f_* 𝒪_Y` is an `𝒪_X`-algebra, which is used where it is quasi-coherent.

## References

* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf `𝒪_Y` as an `𝒪_Y`-algebra. -/
def unitAlgebra (Y : AlgebraicSpaces B S hS) : AlgebraSheaf.{u, u} B S hS Y.1 Y.2 :=
  AlgebraSheaf.ofHom (𝟙 (structureSheaf B S hS Y.1 Y.2))

/-- The `𝒪_Y`-algebra `𝒪_Y` is quasi-coherent. -/
theorem isQuasicoherent_unitAlgebra (Y : AlgebraicSpaces B S hS) :
    (unitAlgebra B S hS Y).IsQuasicoherent :=
  SheafOfModules.isQuasicoherentOnSite_unit _

variable {X Y : AlgebraicSpaces B S hS}

/-- The quasi-coherent `𝒪_X`-algebra `f_* 𝒪_Y` of a morphism `f : Y ⟶ X` for which it is
quasi-coherent. -/
def directImageAlgebra (f : Y ⟶ X)
    (hqc : (pushforwardAlgebra B S hS (Over.mk f)).IsQuasicoherent) :
    QuasicoherentAlgebra B S hS X :=
  ⟨pushforwardAlgebra B S hS (Over.mk f), hqc⟩

end AlgebraicGeometry.Space

end
