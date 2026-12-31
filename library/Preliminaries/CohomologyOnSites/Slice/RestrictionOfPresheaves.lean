/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/MorphismsOutOfASheafifiedPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The restriction of presheaves of modules to a slice site

Let `(C, O)` be a ringed site and `U` an object of `C`. The restriction `P|_U` of a presheaf `P` of
`O`-modules to `C/U`.

## Main definitions

* `AlgebraicGeometry.RingedSite.overPresheaf`, `AlgebraicGeometry.RingedSite.overPresheafMap`: the
  restriction of a presheaf of `O`-modules and of a morphism of these to `C/U`.
* `AlgebraicGeometry.RingedSite.sheafifyModules`: the sheaf of `O`-modules associated to a presheaf.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe m u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) (U : X.C)

/-- The sections of the restricted structure sheaf `O|_U` form a commutative ring. -/
noncomputable local instance ringSheafOverSectionsCommRing (V : (Over U)ᵒᵖ) :
    CommRing (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).obj.obj V) :=
  inferInstanceAs (CommRing (X.O.obj.obj (Opposite.op V.unop.left)))

/-- The restriction `P|_U` of a presheaf of `O`-modules to the site `C/U`. -/
abbrev overPresheaf (P : PresheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    PresheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).obj :=
  (PresheafOfModules.pushforward (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
    (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).obj)).obj P

/-- The restriction of a morphism of presheaves of `O`-modules to the site `C/U`. -/
abbrev overPresheafMap
    {P Q : PresheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj} (f : P ⟶ Q) :
    overPresheaf X U P ⟶ overPresheaf X U Q :=
  (PresheafOfModules.pushforward (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
    (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).obj)).map f

/-- The sheaf of `O`-modules associated to a presheaf of `O`-modules. -/
abbrev sheafifyModules [HasWeakSheafify X.J AddCommGrpCat.{m}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    (P : PresheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).obj P

end AlgebraicGeometry.RingedSite

end
