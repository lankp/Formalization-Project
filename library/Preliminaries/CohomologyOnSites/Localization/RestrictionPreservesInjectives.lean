/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionPreservesInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
import Preliminaries.Tags.StacksAttribute

/-!
# The restriction of an injective sheaf of modules to a slice is injective

Let `R` be a sheaf of rings on a site `(C, J)` and `U` an object of `C`. The restriction of sheaves
of `R`-modules to `C/U` has an exact left adjoint, the extension by zero. So the restriction `I|_U`
of an injective sheaf of `R`-modules is injective.

## Main results

* `DCAG.Cohomology.Localization.preservesInjectiveObjects_overFunctor`: restriction to `C/U`
  preserves injective objects.
* `DCAG.Cohomology.Localization.injective_over`: the statement for one sheaf of modules.

## References

* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.Localization

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of sheaves of modules to `C/U` preserves injective objects. This is [Stacks, Tag
03F3 (1)]. -/
@[stacks 03F3 "part (1)", sga "4 V 4.11" "1) injective case", sga "4 V 2.2" "special case"]
theorem preservesInjectiveObjects_overFunctor :
    (SheafOfModules.overFunctor.{u} R U).PreservesInjectiveObjects :=
  have := DCAG.Sites.ExtensionByZero.extensionByZero_preservesMonomorphisms J R U
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (SheafOfModules.pullbackPushforwardAdjunction
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)))

/-- The restriction `I|_U` of an injective sheaf of `R`-modules is an injective sheaf of
`R|_U`-modules. -/
@[stacks 03F3 "part (1), for one module", sga "4 V 4.11" "1) injective case"]
theorem injective_over (I : SheafOfModules.{u} R) [Injective I] : Injective (I.over U) :=
  have := preservesInjectiveObjects_overFunctor J R U
  Functor.injective_obj (SheafOfModules.overFunctor.{u} R U) I

end DCAG.Cohomology.Localization

end
