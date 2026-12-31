/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of relative differentials of a morphism of schemes

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.relativeDifferentials`: the sheaf `Ω_{X/S}`.
* `AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation`: the universal derivation `d : 𝒪_X ⟶
  Ω_{X/S}`.

## References

* [Stacks Project, Tag 01US](https://stacks.math.columbia.edu/tag/01US)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of schemes `f : X ⟶ S` ([Stacks, Tag
01US]). -/
noncomputable def relativeDifferentials {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  SheafOfModules.moduleOfDifferentials (inverseImageStructureMap f)

/-- The universal derivation `d : 𝒪_X ⟶ Ω_{X/S}`. -/
@[ega "IV 16.5.3"]
noncomputable def universalRelativeDerivation {X S : Scheme.{u}} (f : X ⟶ S) :
    SheafOfModules.SheafDerivation (inverseImageStructureMap f) (relativeDifferentials f) :=
  SheafOfModules.universalDerivation (inverseImageStructureMap f)

end AlgebraicGeometry.Scheme.Hom
