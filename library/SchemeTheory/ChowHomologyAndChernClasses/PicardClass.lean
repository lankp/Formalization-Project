/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/Situation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The class of an invertible module in the Picard group

`Scheme.picardClass` takes a proof of invertibility over the ringed space; here the proof is one
over the scheme.

## Main definitions

* `DCAG.WeilCohomology.picardClassOf`: the class in `Pic(X)` of an invertible `𝒪_X`-module, at the
  spelling of invertibility in which short exact sequences of module sheaves are stated.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v v₁ w

namespace DCAG.WeilCohomology

/-- The class in `Pic(X)` of an invertible `𝒪_X`-module, at the spelling of invertibility in which
short exact sequences of module sheaves are stated. -/
def picardClassOf (X : Scheme.{u}) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L) :
    X.picardGroup :=
  X.picardClass L hL

end DCAG.WeilCohomology
