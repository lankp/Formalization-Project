/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayForUnboundedSectionsGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSinglePostcomp
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
import Preliminaries.Tags.StacksAttribute

/-!
# Stacks 0D6H on sections over an object, for an arbitrary morphism of ringed sites

Let `f : (C, O_C) ⟶ (D, O_D)` be a morphism of ringed sites given by the continuous functor
`u : D ⥤ C`, let `V` be an object of `D` and put `U = u(V)`. This file discharges
`DCAG.Cohomology.LerayUnbounded.ComputesSecond f_* (Γ(V, -))` with no flatness hypothesis, so
that `derivedSectionsOverObjectPushforwardIso` gives

`RΓ(V, -) ∘ Rf_* ≅ RΓ(U, -)`

for every morphism of ringed sites, which is the clause of Stacks 0D6H on sections over an
object at the source's generality.

## How

`Γ(V, -)` is corepresented by `j_{V!} O_V` (Stacks 0G1V,
`DCAG.Sites.ExtensionByZero.coyonedaExtensionByZeroUnitIso`), so the complex of sections over
`V` of a complex is the Hom complex out of `(j_{V!} O_V)[0]`
(`CochainComplex.HomComplex.homComplexSingleIsoCoyonedaComplex`, natural in the complex by
`homComplexSingleIsoCoyonedaComplex_naturality`). For a K-injective `I` and a K-injective
resolution `s : f_* I ⟶ J`:

* `DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff` turns the invertibility
  of the comparison `Γ(V, f_* I) ⟶ RΓ(V, f_* I)` into `Γ(V, s)` being a quasi-isomorphism;
* `isIso_homologyMap_homComplexPostcomp` turns that, degree by degree, into bijectivity of
  postcomposition with `s⟦n⟧` on morphisms out of `(j_{V!} O_V)[0]` in `K(O_D)`;
* `bijective_postcomp_quotient_shift_of_isKInjective` is that bijectivity, and it rests on
  `bijective_qh_map_pushforward_of_isKInjective`, i.e. on Stacks 0FPI and the 07A6 derived
  adjunction.

The one geometric input is that the comparison `Lf^* ⟶ f^*` of Stacks 06YY is invertible at
`(j_{V!} O_V)[0]`, which holds because that complex is bounded above with flat terms: `j_{V!} O_V`
is flat by Stacks 03EV and the other terms are zero.

## Implementation notes

No `hmos` is carried: `AlgebraicGeometry.RingedSite.Hom` *stores* `isMorphismOfSites`, so a
morphism of ringed sites is already what the 07A6/0FPI chain asks of a morphism of ringed topoi,
and `AlgebraicGeometry.RingedSite.Hom.isMorphismOfSites_toRingedToposSiteHom` supplies it in the
spelling that chain uses. What remains in the binders is `HasSheafify` and
`WEqualsLocallyBijective` on both sites, which is what makes `f^*` exist at all, and the
`HasLeftDerivedFunctor` `Prop` class, discharged inside by
`DCAG.Cohomology.DerivedPullbackOnRingedTopoi.hasLeftDerivedFunctor_pullbackOnHomotopy`.

The global-sections clause of Stacks 0D6H is not covered here. It is
`derivedGlobalSectionsPushforwardIsoGeneral` of `LerayForUnboundedGlobalSectionsGeneral`, which
runs this same route with `Γ(D, -)` corepresented by the structure sheaf itself.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 03EV](https://stacks.math.columbia.edu/tag/03EV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open DCAG.Cohomology.Localization
open DCAG.Cohomology.DerivedPullbackOnRingedTopoi
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open CochainComplex.HomComplex

namespace DCAG.Cohomology.LerayUnbounded

universe u v w

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance] AlgebraicGeometry.RingedSite.Hom.pushforwardTopos_additive

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable [(pullbackOnHomotopy f.toRingedToposSiteHom).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (ComplexShape.up ℤ))]

/-- If `a ≫ b = c ≫ d` with `a`, `b` and `d` invertible, so is `c`. Used to read off the
invertibility of a comparison from the naturality square at a resolution. -/
theorem isIso_of_comp_sq {C : Type*} [Category C] {W Z₁ Z₂ Z₃ : C} {a : W ⟶ Z₁} {b : Z₁ ⟶ Z₃}
    {c : W ⟶ Z₂} {d : Z₂ ⟶ Z₃} (h : a ≫ b = c ≫ d) (ha : IsIso a) (hb : IsIso b)
    (hd : IsIso d) : IsIso c := by
  have := ha
  have := hb
  have := hd
  have hc : c = (a ≫ b) ≫ inv d := (IsIso.eq_comp_inv d).2 h.symm
  rw [hc]
  infer_instance

end DCAG.Cohomology.LerayUnbounded

end
