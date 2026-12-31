/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Composition of flatness at a geometric point

Let `X ⟶ Y ⟶ Z` be morphisms of algebraic spaces, `F` an `𝒪_X`-module and `x̄` a geometric point of
`X`. If `F` is flat over `Y` at `x̄` and `Y` is flat over `Z` at the image of `x̄`, then `F` is flat
over `Z` at `x̄`.

## References

* [Stacks Project, Tag 05VX](https://stacks.math.columbia.edu/tag/05VX)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 039V](https://stacks.math.columbia.edu/tag/039V)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `C → A → A'` be ring homomorphisms and `M` an `A'`-module. If `A` is flat over `C` and `M`
over `A`, then `M` is flat over `C`. If `M` is flat over `C` and faithfully flat over `A`, then `A`
is flat over `C`. -/
private theorem flat_comp_and_flat_of_faithfullyFlat_compHom {C A A' : Type*} (M : Type*)
    [CommRing C] [CommRing A] [CommRing A'] [AddCommGroup M] [Module A' M] {β : C →+* A}
    {α : A →+* A'} {γ : C →+* A'} (h : γ = α.comp β) :
    letI : Algebra C A := β.toAlgebra
    letI : Module A M := Module.compHom M α
    letI : Module C M := Module.compHom M γ
    (Module.Flat C A → Module.Flat A M → Module.Flat C M) ∧
      (Module.Flat C M → Module.FaithfullyFlat A M → Module.Flat C A) := by
  let : Algebra C A := β.toAlgebra
  let : Module A M := Module.compHom M α
  let : Module C M := Module.compHom M γ
  have : IsScalarTower C A M := IsScalarTower.of_algebraMap_smul fun c n ↦ by
    subst h
    exact (rfl : α (β c) • n = _)
  exact ⟨fun _ _ ↦ Module.Flat.trans C A M, fun _ _ ↦
    DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat M⟩

/-- Let `F` be flat over `Y` at the geometric point `x̄` of `X` and let `Y` be flat over `Z` at the
image of `x̄`. Then `F` is flat over `Z` at `x̄`. -/
@[stacks 05VX "part (1): flatness of a module at a point composes with flatness of the base"]
theorem isFlatOverAtGeometricPoint_comp {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : Modules.{u, m} B S hS X.1 X.2)
    (xbar : GeometricPoint B S hS X.1)
    (hF : IsFlatOverAtGeometricPoint B S hS f F xbar)
    (hg : IsFlatAt B S hS g.hom (geometricPointMap f.hom xbar).image) :
    IsFlatOverAtGeometricPoint B S hS (f ≫ g) F xbar := by
  exact (flat_comp_and_flat_of_faithfullyFlat_compHom _
    (etaleLocalRingMap_comp X.2 Y.2 f.hom g.hom xbar).symm).1
    ((isFlatAt_iff_etaleLocalRingMap_flat Y.2 Z.2 g.hom (geometricPointMap f.hom xbar)).mp hg) hF

end AlgebraicGeometry.Space

end
