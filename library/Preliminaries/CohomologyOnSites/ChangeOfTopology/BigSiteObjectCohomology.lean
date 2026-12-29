/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/BigSiteObjectCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.BigSiteSheafCohomology

/-!
# Cohomology over an object does not change on a bigger site

Let `G : C ⥤ D` be a continuous and cocontinuous functor between essentially small sites which
preserves fibre products and equalizers. Restriction of abelian sheaves along `G` does not change
the cohomology over an object `U` of `C`, where cohomology over an object is Mathlib's
`Ext`-based `CategoryTheory.Sheaf.cohomologyPresheafFunctor`: the `Ext`-groups out of the free
abelian sheaf on `yoneda.obj U`.

The comparison is the objectwise counterpart of
`DCAG.Cohomology.BiggerSite.sheafCohomologyIso`, and is proved the same way: cohomology over
`U` is `Ext` out of the free abelian sheaf on `yoneda.obj U`, so the comparison is an instance of
`DCAG.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso`, `Ext` out of the image of a left
adjoint being computed on the other side of the adjunction. The left adjoint is lower shriek, the
right adjoint is restriction, and what replaces the identification of the two constant sheaves is
`freeYonedaSheafPullbackIso`: lower shriek carries the free abelian sheaf on `yoneda.obj U` to
the free abelian sheaf on `yoneda.obj (G.obj U)`, both corepresenting sections over `U`.

## Implementation notes

`DCAG.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso` needs the `Ext`-groups to live in the
morphism universe of the two sheaf categories, so `extFunctorObjFreeYonedaIso` is stated there and
`extFunctorObjIsoChgUniv` moves it to an arbitrary `Ext` universe. Unlike the global comparison,
whose two sides are `Ext`-groups in two different universes once the `Ext` universe is free, the
two sides here are `Ext`-groups out of two *different* objects in *one* universe, so the
comparison remains an isomorphism of functors and nothing has to be phrased with `AddEquiv`.

The `Ext`-universe hypotheses are named instance binders throughout:
`CategoryTheory.Abelian.HasExt` is an abbreviation, so an instance for one universe is not
reliably distinguished from an instance for another by instance search, and these declarations
are used with two of them in scope at once.

Essential smallness is what makes the hypotheses of the comparison derivable from the site data
alone: it gives the Kan extensions along `G.op` with coefficients in the morphism universe of the
sites, which the generic instances provide only for coefficients in the universe of the objects.

## References

* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' a v uA uB u u'

namespace DCAG.Cohomology.BiggerSite

/-! ### Abelian sheaves on an essentially small site -/

section EssentiallySmallSite

variable {C : Type u} [Category.{a} C] [EssentiallySmall.{a} C]

/-- **Abelian sheaves on an essentially small site form a Grothendieck abelian category**, with
coefficients in the morphism universe of the site. -/
theorem isGrothendieckAbelian_sheaf (J : GrothendieckTopology C) [HasSheafify J Ab.{a}] :
    IsGrothendieckAbelian.{a, max u a, max u (a + 1)} (Sheaf J Ab.{a}) := by
  let e := equivSmallModel.{a} C
  let : ∀ X : Cᵒᵖ, HasLimitsOfShape (StructuredArrow X e.inverse.op) Ab.{a} :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{a} _ _
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{a, a, a, a + 1, u} J Ab.{a}

end EssentiallySmallSite

end DCAG.Cohomology.BiggerSite

end
