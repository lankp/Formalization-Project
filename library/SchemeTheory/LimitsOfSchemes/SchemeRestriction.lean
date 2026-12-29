/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SchemeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms

/-!
# Higher direct images of modules on schemes commute with restriction to an open

[Stacks, Tag 01E5] says that higher direct images commute with restriction to an open subspace.
It is proved in this repository over a `AlgebraicGeometry.RingedSpace`, as
`DCAG.Cohomology.HigherDirectImage.higherDirectImageRestrictIso`, and the statements that
consume it live over a `AlgebraicGeometry.Scheme` and use `AlgebraicGeometry.Scheme.Modules`,
`AlgebraicGeometry.Scheme.Modules.pushforward` and Mathlib's `f ∣_ V`. The two are the same
data, but not to instance search, and nothing connected them.

This file connects them: the scheme-level restriction functor *is* the ringed-space one, the
scheme-level restricted morphism *is* the ringed-space one, and therefore Tag 01E5 holds in the
scheme vocabulary — for the `ℕ`-indexed right derived functors as a natural isomorphism, and
objectwise for the `ℤ`-indexed `CategoryTheory.Functor.rightDerivedPlus` through
`DCAG.DerivedIndexing.rightDerivedIso`. The consequence that motivates it is that vanishing of
a higher direct image after restriction to an open `V` forces the stalk to vanish at every point
of `V`, which is how part (1) of [Stacks, Tag 0E7D] follows from part (2).

## Main results

* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction`: the
  scheme-level and ringed-space-level restriction functors are equal.
* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.toShHom_morphismRestrict`: Mathlib's
  `f ∣_ V` and the ringed-space restricted morphism are equal on sheaved spaces.
* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.higherDirectImageRestrictIso`: **[Stacks,
  Tag 01E5]** in the scheme vocabulary, for `Functor.rightDerived`, together with the two
  functor equalities `..._source` and `..._target` it is transported along.
* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.rightDerivedPlusRestrictObjIso_hom_naturality`
  and `..._inv_naturality`: **the restriction comparison is natural in the module**, in the
  objectwise spelling.
* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.isZero_stalk_of_isZero_restrict`: a module
  whose restriction to an open vanishes has vanishing stalks on that open.

## Implementation notes

The two equalities are proved as equalities of a functor and of a morphism, so no choice is
involved and no `eqToHom` survives into the statement of `higherDirectImageRestrictIso`. They
are packaged as the two functor equalities `higherDirectImageRestrictIso_source` and
`higherDirectImageRestrictIso_target`, and the isomorphism is the explicit
`CategoryTheory.eqToIso` transport of the ringed-space one along them. It used to be obtained by
`rw`ing the goal instead; that is the same isomorphism, but the resulting `Eq.mpr` made every
*statement* about it unreachable — reading the ringed-space comparison back out of it needs the
`Eq.mpr` unfolded, and the kernel times out on these terms. With the transport explicit,
`Iso.trans_hom` and `CategoryTheory.eqToHom_app` compute the components, which is what the
nested-opens cocycle of
`StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SchemeRestrictionCocycle.lean` needs.

`Mathlib.Topology.Sheaves.Abelian` is imported for `TopCat.instAbelianPresheaf`, without which
`(TopCat.Presheaf.stalkFunctor Ab y).PreservesZeroMorphisms` does not synthesize and the stalk
argument cannot be stated; the stalk comparison itself is Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`.

`DCAG.DerivedIndexing.rightDerivedIso` is the comparison of the `ℕ`- and `ℤ`-indexed right
derived functors. In a fixed degree it is itself a natural isomorphism, so whiskering it in on
either side gives the `ℤ`-indexed comparison as an isomorphism of functors
(`rightDerivedPlusRestrictIso`) and not merely objectwise; the objectwise comparison is defined
as its component so that the two cannot drift apart. Naturality in the module is then read off
the natural isomorphism. Its behaviour under shrinking `V` is not proved here: the identification
of restriction along `W ≤ V` with the ringed-space one, the comparison of the two transitivity
isomorphisms, the reading of this file's comparison as a transport of the ringed-space one, and
the resulting nested-opens cocycle for the `ℕ`-indexed comparison
(`DCAG.AlgebraicGeometry.SchemeRestrictionCocycle.higherDirectImageRestrictIso_ofLE`) are all
in `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SchemeRestrictionCocycle.lean`.

Both theorems about `rightDerivedPlus` take the degree as an integer and convert with
`Int.toNat_of_nonneg`, so that they apply at the degree in which the tag states them.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 0E7D](https://stacks.math.columbia.edu/tag/0E7D)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.AlgebraicGeometry.SchemeHigherDirectImage

attribute [local instance] HasDerivedCategory.standard

/-! ### The two spellings of the structure sheaf of rings

The scheme-level development states its sheaves of modules over
`AlgebraicGeometry.Scheme.ringCatSheaf` and the ringed-space development over
`DCAG.Cohomology.HigherDirectImage.structureSheafRing`.  The four lemmas here record that the
two spellings — and, for an open subscheme, the third one that the restriction functors of
`DCAG.SheafOfModules.restrictSheafOfRings` produce (see
`DCAG.AlgebraicGeometry.SchemeRestrictionCocycle.restrictSheafOfRings_eq_ringCatSheaf`) — are
the *same* sheaf of rings, by `rfl`, and that the `Category` instances the two generate on
sheaves of modules are therefore equal by `rfl` as well.  Nothing has to be identified; the two
spellings already are. -/

/-- Restricting a sheaf of modules on a scheme to an open subscheme is the restriction of
`DCAG.Cohomology.HigherDirectImage.moduleRestriction` on the underlying ringed space. The
structure sheaf of the open subscheme is the restriction of the structure sheaf definitionally,
so no change of rings intervenes on either side. -/
theorem restrictFunctor_eq_moduleRestriction (X : Scheme.{u}) (V : X.Opens) :
    Scheme.Modules.restrictFunctor V.ι = moduleRestriction X.toRingedSpace V := by
  change Scheme.Modules.restrictFunctor V.ι = restMod (asRingSheafedSpace X.toRingedSpace) V
  unfold Scheme.Modules.restrictFunctor restMod
  congr 1
  ext U
  simp [phiSh, Scheme.Opens.ι_appIso]
  rfl

/-- Mathlib's restriction `f ∣_ V` of a morphism of schemes over an open of the target induces
the ringed-space restricted morphism `DCAG.Cohomology.HigherDirectImage.restrictedMorphism`.
Both compose with the inclusion of `V` to the same morphism, and that inclusion is a
monomorphism of sheaved spaces because it is one of presheafed spaces. -/
theorem toShHom_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) :
    (f ∣_ V).toLRSHom.toShHom = restrictedMorphism f.toLRSHom.toShHom V := by
  have hmono : Mono (openSubspaceInclusion Y.toRingedSpace V) := by
    apply (SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).mono_of_mono_map
    change Mono ((Y.toRingedSpace.toPresheafedSpace).ofRestrict V.isOpenEmbedding)
    infer_instance
  apply (cancel_mono (openSubspaceInclusion Y.toRingedSpace V)).mp
  change ((f ∣_ V) ≫ V.ι).toLRSHom.toShHom =
    restrictedMorphism f.toLRSHom.toShHom V ≫ openSubspaceInclusion Y.toRingedSpace V
  rw [morphismRestrict_ι]
  change openSubspaceInclusion X.toRingedSpace (preimageOpen f.toLRSHom.toShHom V) ≫
      f.toLRSHom.toShHom =
    restrictedMorphism f.toLRSHom.toShHom V ≫ openSubspaceInclusion Y.toRingedSpace V
  exact restrictedMorphism_comp_openSubspaceInclusion f.toLRSHom.toShHom V

/-- **[Stacks, Tag 01E5] for schemes.** Restricting a sheaf of modules on `X` to `f⁻¹(V)` and
taking the `p`-th higher direct image along `f ∣_ V` agrees with taking the `p`-th higher direct
image along `f` and restricting to `V`, naturally in the module.

This is the ringed-space statement
`DCAG.Cohomology.HigherDirectImage.higherDirectImageRestrictIso` read through the two
equalities above. -/
noncomputable def higherDirectImageRestrictIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (p : ℕ) :
    Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⋙
        (Scheme.Modules.pushforward (f ∣_ V)).rightDerived p ≅
      (Scheme.Modules.pushforward f).rightDerived p ⋙ Scheme.Modules.restrictFunctor V.ι := by
  rw [restrictFunctor_eq_moduleRestriction X (f ⁻¹ᵁ V), restrictFunctor_eq_moduleRestriction Y V]
  change moduleRestriction X.toRingedSpace (f ⁻¹ᵁ V) ⋙
      (modulePushforward (f ∣_ V).toLRSHom.toShHom).rightDerived p ≅
    (modulePushforward f.toLRSHom.toShHom).rightDerived p ⋙ moduleRestriction Y.toRingedSpace V
  rw [toShHom_morphismRestrict f V]
  exact DCAG.Cohomology.HigherDirectImage.higherDirectImageRestrictIso
    f.toLRSHom.toShHom V p

/-- **[Stacks, Tag 01E5] for schemes, in the `ℤ`-indexed derived functors.** The restriction
comparison of `higherDirectImageRestrictIso` for `CategoryTheory.Functor.rightDerivedPlus` at a
natural-number degree, objectwise. -/
noncomputable def rightDerivedPlusRestrictObjIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (p : ℕ) (F : X.Modules) :
    ((Scheme.Modules.pushforward (f ∣_ V)).rightDerivedPlus (p : ℤ)).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj F) ≅
      (Scheme.Modules.restrictFunctor V.ι).obj
        (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj F) :=
  ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (f ∣_ V)) p).app
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj F)).symm ≪≫
    (higherDirectImageRestrictIso f V p).app F ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso
      ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) p).app F)

/-- A sheaf of modules on a scheme whose restriction to an open `V` is zero has vanishing stalk
at every point of `V`: the stalk of the restriction at a point is the stalk of the module
(`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`), and a zero object is carried to a zero
object by the additive functors to presheaves of abelian groups and to the stalk. -/
theorem isZero_stalk_of_isZero_restrict {Y : Scheme.{u}} (V : Y.Opens) (G : Y.Modules)
    (y : Y) (hy : y ∈ V) (h : IsZero ((Scheme.Modules.restrictFunctor V.ι).obj G)) :
    IsZero (G.presheaf.stalk y) := by
  set y' : V.toScheme := ⟨y, hy⟩ with hy'
  exact (Functor.map_isZero (TopCat.Presheaf.stalkFunctor Ab.{u} y')
    (Functor.map_isZero (Scheme.Modules.toPresheaf V.toScheme) h)).of_iso
    ((Scheme.Modules.restrictStalkNatIso V.ι y').app G).symm

end DCAG.AlgebraicGeometry.SchemeHigherDirectImage

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
