/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentHomDescentExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LimitHomDescent.ExtensionByZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentHomDescentIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentHomDescentTriangle
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive

/-!
# Derived morphisms out of an extension by zero

Let `j : U ⟶ X` be the inclusion of an open subspace of a ringed space.  Extension by zero `j_!` is
left adjoint to restriction, so restriction to `U` gives a bijection
`Hom(j_!j^*E, F) ⟶ Hom(E|_U, F|_U)` in the derived categories ([Stacks, Tag 08BT]).
Extension by zero commutes with derived pullback.  So in a relative descent situation
(`AlgebraicGeometry.RelativeDescentSituation`, with stages `Xᵢ` over `X₀` and limit `X`), for a
quasi-compact open `A` of `X₀`, descent of derived morphisms `j_!j^*M ⟶ L₀` on `X₀` from `X` to the
`Xᵢ` is equivalent to descent of derived morphisms `M|_A ⟶ L₀|_A` for the restriction to `A`.

## Main definitions

* `AlgebraicGeometry.derivedPullbackExtensionRestrictionObjIso`: the isomorphism
  `Lf^*(j_!j^*M) ≅ j'_!j'^*(Lf^*M)`, with `j'` the inclusion of the preimage of `U`.

## Main results

* `AlgebraicGeometry.bijective_derivedPullback_map_of_extensionRestriction`: derived pullback along
  an open immersion is bijective on morphisms out of `Lf^*(j_!j^*M)`, if the range of the immersion
  is the preimage of `U`.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_derivedExtensionRestriction_iff`: descent
  of derived morphisms out of an extension by zero.

## References

* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.PerfectComplexTriangles (mapDerivedCategoryCompIso
  mapDerivedCategoryIsoOfNatIso)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

open DCAG.ExtensionByZero (derivedExtensionRestriction derivedRestriction)

/-! ### Open immersions of schemes -/

section OpenImmersion

variable {X Y Z : Scheme.{u}}

/-- Derived pullback along the inclusion `j` of an open subscheme is bijective on morphisms out of
an object isomorphic to some `j_!j^*E'`. -/
theorem bijective_derivedPullback_opensι_map {V : Y.Opens}
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))}
    (e : E ≅ (derivedExtensionRestriction (structureSheafRing Y.toRingedSpace) V).obj E')
    (F : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))) :
    Function.Bijective (fun φ : E ⟶ F ↦ (derivedPullback V.ι.toLRSHom.toShHom).map φ) :=
  DCAG.LimitHomDescent.bijective_map_of_natIso (DCAG.LimitHomDescent.pbOpensιIso V)
    (DCAG.LimitHomDescent.bijective_restriction_map_of_iso _ V e F)

/-- **Derived pullback along an open immersion `ι` is bijective on morphisms out of an object
isomorphic to some `j_!j^*E'`**, with `j` the inclusion of the range of `ι`.  See also
[Stacks, Tag 08BT]. -/
theorem bijective_derivedPullback_map_of_isOpenImmersion (ι : Z ⟶ Y) [IsOpenImmersion ι]
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))}
    (e : E ≅ (derivedExtensionRestriction (structureSheafRing Y.toRingedSpace) ι.opensRange).obj E')
    (F : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))) :
    Function.Bijective (fun φ : E ⟶ F ↦ (derivedPullback ι.toLRSHom.toShHom).map φ) :=
  DCAG.LimitHomDescent.bijective_map_of_natIso
    (DCAG.DerivedPullback.schemeFactorIso ι.isoOpensRange.hom ι.opensRange.ι ι
      ι.isoOpensRange_hom_ι).symm
    ((DCAG.DerivedPullback.bijective_derivedPullback_map
      ι.isoOpensRange.hom.toLRSHom.toShHom ι.isoOpensRange.inv.toLRSHom.toShHom
      (congrArg (fun m ↦ m.toLRSHom.toShHom) ι.isoOpensRange.hom_inv_id)
      (congrArg (fun m ↦ m.toLRSHom.toShHom) ι.isoOpensRange.inv_hom_id)
      ((derivedPullback ι.opensRange.ι.toLRSHom.toShHom).obj E)
      ((derivedPullback ι.opensRange.ι.toLRSHom.toShHom).obj F)).comp
      (bijective_derivedPullback_opensι_map e F))

end OpenImmersion

/-! ### Base change of extension by zero -/

/-- **Extension by zero of a restriction commutes with derived pullback**: the isomorphism
`Lf^*(j_{U!}j_U^*M) ≅ j_{U'!}j_{U'}^*(Lf^*M)` with `U' = f⁻¹(U)`. -/
def derivedPullbackExtensionRestrictionObjIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (U : Opens Y.carrier) (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (derivedPullback f).obj ((derivedExtensionRestriction (structureSheafRing Y) U).obj M) ≅
      (derivedExtensionRestriction (structureSheafRing X) ((Opens.map f.hom.base).obj U)).obj
        ((derivedPullback f).obj M) :=
  (derivedPullback f).mapIso
      ((mapDerivedCategoryCompIso (jStar U (structureSheafRing Y))
        (jShriek U (structureSheafRing Y))).symm.app M) ≪≫
    (DCAG.Cohomology.ExtensionByZeroBaseChangeDerived.derivedPullbackExtensionRestrictionIso
      f U).app M ≪≫
    (mapDerivedCategoryCompIso _ _).app ((derivedPullback f).obj M)

/-- **Derived pullback along an open immersion is bijective on morphisms out of
`Lf^*(j_{U!}j_U^*M)`**, if the range of the immersion is `f⁻¹(U)`. -/
theorem bijective_derivedPullback_map_of_extensionRestriction {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (ι : Z ⟶ X) [IsOpenImmersion ι] (U : Y.Opens) (hU : ι.opensRange = f ⁻¹ᵁ U)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (F : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    Function.Bijective (fun φ : (derivedPullback f.toLRSHom.toShHom).obj
        ((derivedExtensionRestriction (structureSheafRing Y.toRingedSpace) U).obj M) ⟶ F ↦
      (derivedPullback ι.toLRSHom.toShHom).map φ) :=
  bijective_derivedPullback_map_of_isOpenImmersion ι
    (derivedPullbackExtensionRestrictionObjIso f.toLRSHom.toShHom U M ≪≫
      eqToIso (congrArg (fun V ↦ (derivedExtensionRestriction
        (structureSheafRing X.toRingedSpace) V).obj ((derivedPullback f.toLRSHom.toShHom).obj M))
        hU.symm)) F

end AlgebraicGeometry

namespace AlgebraicGeometry.RelativeDescentSituation

open DCAG.ExtensionByZero (derivedExtensionRestriction derivedRestriction)

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

section Extension

variable (A : D.X₀.left.Opens) (hA : IsCompact (A : Set D.X₀.left))
  (M L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- For a square `r ≫ g = e ≫ U.ι` with `r` an open immersion with range `g⁻¹(U)`, the induced map
from morphisms `Lg^*(j_{U!}j_U^*M) ⟶ Lg^*L` to morphisms of the derived pullbacks along `e` is
bijective. -/
private theorem bijective_schemeFactorSquareHom_derivedExtensionRestriction
    {V W Z : Scheme.{u}} (r : V ⟶ W) [IsOpenImmersion r] (g : W ⟶ Z) (U : Z.Opens)
    (e : V ⟶ (U : Scheme.{u})) (h : r ≫ g = e ≫ U.ι) (hU : r.opensRange = g ⁻¹ᵁ U)
    (M L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))) :
    Function.Bijective (DCAG.DerivedPullback.schemeFactorSquareHom r g e U.ι h
      ((derivedExtensionRestriction (structureSheafRing Z.toRingedSpace) U).obj M) L) := by
  have key : DCAG.DerivedPullback.schemeFactorSquareHom r g e U.ι h
      ((derivedExtensionRestriction (structureSheafRing Z.toRingedSpace) U).obj M) L =
      (Iso.homCongr ((DCAG.DerivedPullback.schemeFactorSquareIso r g e U.ι h).app _).symm
        ((DCAG.DerivedPullback.schemeFactorSquareIso r g e U.ι h).app L).symm) ∘
        (derivedPullback r.toLRSHom.toShHom).map := by
    funext φ
    exact DCAG.DerivedPullback.schemeFactorSquareHom_eq _ _ _ _ _ _ _ φ
  rw [key]
  exact (Equiv.bijective _).comp
    (bijective_derivedPullback_map_of_extensionRestriction g r U hU M _)

/-- **Restriction to the part of a stage over `A` is bijective on morphisms out of the derived
pullback of `j_{A!}j_A^*M`.** -/
theorem bijective_homRestrictToOpen_derivedExtensionRestriction (i : D.LaterIndex) :
    Function.Bijective (D.homRestrictToOpen
      ((derivedExtensionRestriction (structureSheafRing D.X₀.left.toRingedSpace) A).obj M)
      L₀ A hA i) :=
  bijective_schemeFactorSquareHom_derivedExtensionRestriction (D.restrictToAmbient A hA i)
    (D.toFixedStage i) A _ (D.restrictToAmbient_comp_toFixedStage A hA i)
    (D.opensRange_restrictToAmbient A hA i) M L₀

/-- **Restriction to the part of the limit over `A` is bijective on morphisms out of the derived
pullback of `j_{A!}j_A^*M`.** -/
theorem bijective_homRestrictToOpenLimit_derivedExtensionRestriction :
    Function.Bijective (D.homRestrictToOpenLimit
      ((derivedExtensionRestriction (structureSheafRing D.X₀.left.toRingedSpace) A).obj M)
      L₀ A hA) :=
  bijective_schemeFactorSquareHom_derivedExtensionRestriction (D.restrictToAmbientLimit A hA)
    D.limitToFixedStage A _ (D.restrictToAmbientLimit_comp_limitToFixedStage A hA)
    (D.opensRange_restrictToAmbientLimit A hA) M L₀

/-- **The isomorphism `(j_{A!}j_A^*M)|_A ≅ M|_A`.** -/
def derivedPullbackOpensιExtensionRestrictionIso :
    (derivedPullback A.ι.toLRSHom.toShHom).obj
        ((derivedExtensionRestriction (structureSheafRing D.X₀.left.toRingedSpace) A).obj M) ≅
      (derivedPullback A.ι.toLRSHom.toShHom).obj M :=
  (DCAG.LimitHomDescent.pbOpensιIso A).app _ ≪≫
    (DCAG.LimitHomDescent.restrictionExtensionIso
      (structureSheafRing D.X₀.left.toRingedSpace) A).app
      ((derivedRestriction (structureSheafRing D.X₀.left.toRingedSpace) A).obj M) ≪≫
    (DCAG.LimitHomDescent.pbOpensιIso A).symm.app M

/-- **Descent of derived morphisms `K ⟶ L₀`, `colim Hom(K_i, L_i) ≅ Hom(K, L)`, is equivalent to
that for the restriction to `A`** (compare [Stacks, Tag 0DI7]), if restriction to `A` is bijective
on morphisms at each stage and at the limit. -/
theorem homDescent_iff_restrictHomDescent_of_bijective (K : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace)))
    (bij : ∀ i, Function.Bijective (D.homRestrictToOpen K L₀ A hA i))
    (bijl : Function.Bijective (D.homRestrictToOpenLimit K L₀ A hA)) :
    D.HomDescent K L₀ ↔ D.RestrictHomDescent K L₀ A hA :=
  descent_iff_of_bijective (fun i j : D.LaterIndex ↦ i.1 ≤ j.1)
    (fun h ↦ D.homTransition K L₀ h) (D.homComparison K L₀)
    (fun h ↦ (D.restrict A hA).homTransition _ _ h) ((D.restrict A hA).homComparison _ _)
    (D.homRestrictToOpen K L₀ A hA) (D.homRestrictToOpenLimit K L₀ A hA) bij bijl
    (D.homTransition_homRestrictToOpen K L₀ A hA) (D.homComparison_homRestrictToOpen K L₀ A hA)

/-- **Descent of derived morphisms out of an extension by zero.** For a quasi-compact open `A` of
`X₀`, `colim Hom(K_i, L_i) ⟶ Hom(K, L)` is bijective for the pullbacks of `j_{A!}j_A^*M` and `L₀` if
and only if it is for those of `M|_A` and `L₀|_A` in the restriction to `A`. -/
theorem homDescent_derivedExtensionRestriction_iff :
    D.HomDescent
        ((derivedExtensionRestriction (structureSheafRing D.X₀.left.toRingedSpace) A).obj M) L₀ ↔
      D.RestrictHomDescent M L₀ A hA :=
  (D.homDescent_iff_restrictHomDescent_of_bijective A hA L₀ _
    (D.bijective_homRestrictToOpen_derivedExtensionRestriction A hA M L₀)
    (D.bijective_homRestrictToOpenLimit_derivedExtensionRestriction A hA M L₀)).trans
    ⟨(D.restrict A hA).homDescent_of_iso_fst _ (D.derivedPullbackOpensιExtensionRestrictionIso A M),
      (D.restrict A hA).homDescent_of_iso_fst _
        (D.derivedPullbackOpensιExtensionRestrictionIso A M).symm⟩

end Extension

end AlgebraicGeometry.RelativeDescentSituation

end
