/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.FaithfullyFlatDescent
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleInvertibleTwist
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.DualizingInvertible
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Connected
import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# The dualizing complex of a regular scheme

A dualizing complex of a regular scheme is, on a connected component, a shifted invertible module.
This applies to `g^!ω` for a proper morphism `g : Z ⟶ S` from a regular scheme and a dualizing
complex `ω` of `S`.

## Main results

* `DCAG.Duality.IsDualizingComplex.restrictFunctor`: the restriction of a dualizing complex to an
  open subscheme is one.
* `DCAG.Duality.IsDualizingComplex.exists_isInvertible_iso_shift_restrict`: a dualizing complex of
  a regular scheme is a shifted invertible module on every connected open subscheme.
* `DCAG.Duality.exists_isInvertible_iso_shift_restrict_upperShriek`: the restriction of `g^!ω` to
  a connected component is a shifted invertible module.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.10.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AA3, 0ATP, 0AWX, 0BFQ, 0DW9 and 0FPG.

## Tags

dualizing complex, regular scheme, upper shriek functor, invertible module
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

universe u w w'

namespace DCAG.Duality

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The restriction of a dualizing complex to an open subscheme is a dualizing complex
([Stacks, Tag 0E4N] for an open immersion). -/
theorem IsDualizingComplex.restrictFunctor {X : Scheme.{u}} [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) (U : X.Opens) :
    IsDualizingComplex ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K) :=
  isDualizingComplex_of_iso
    ((Scheme.Modules.derivedPullbackIsoMapDerivedCategoryRestrict U.ι).app K)
    (isDualizingComplex_derivedPullback_of_syntomic U.ι (syntomic_of_isOpenImmersion U.ι) K
      ((TwistedInverseImageDuality.qcoh_iff_isDQCoh K).1
        (TwistedInverseImageDuality.qcoh_of_isDualizingComplex hK)) hK)

/-- A dualizing complex of a connected regular scheme is an invertible module in one degree: the
scheme is Gorenstein, so the complex is an invertible object of `D(𝒪_X)`
([Stacks, Tags 0ATP, 0AWX and 0DW9]), and on a connected scheme such an object is a shifted
invertible module ([Stacks, Tag 0FPG]). -/
theorem IsDualizingComplex.exists_isInvertible_iso_singleFunctor {X : Scheme.{u}}
    [IsLocallyNoetherian X] [ConnectedSpace X] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (hX : IsRegular X) :
    ∃ (m : ℤ) (L : X.Modules),
      DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L ∧
      Nonempty (K ≅ (DerivedCategory.singleFunctor X.Modules m).obj L) :=
  have : ConnectedSpace X.toRingedSpace.carrier := inferInstanceAs (ConnectedSpace X)
  have : AlgebraicGeometry.IsGorenstein X := isGorenstein_of_isRegular X hX
  DCAG.Cohomology.InvertibleDerived.exists_isInvertibleModule_iso_singleFunctor
    (X := X.toRingedSpace) (fun x ↦ inferInstanceAs (IsLocalRing (X.presheaf.stalk x))) K
    (isInvertible_dualizingComplex_of_isGorenstein K hK)

end Standard

/-- Let `F : C ⥤ D` be an exact functor and `E` a complex in `C` such that `F(E)` is isomorphic to
`L[-m]` in one model of the derived category of `D`.  Then this holds in every model. -/
private theorem nonempty_mapDerivedCategory_obj_iso_singleFunctor {C D : Type*} [Category* C]
    [Abelian C] [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (h₁' : HasDerivedCategory C) (h₂' : HasDerivedCategory D)
    (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{w'} D)
    (E : CochainComplex C ℤ) (m : ℤ) (L : D)
    (e : (@Functor.mapDerivedCategory _ _ _ h₁' _ _ _ h₂' F _ _ _).obj
      ((@DerivedCategory.Q _ _ _ h₁').obj E) ≅ (@DerivedCategory.singleFunctor _ _ _ h₂' m).obj L) :
    Nonempty ((@Functor.mapDerivedCategory _ _ _ h₁ _ _ _ h₂ F _ _ _).obj
      ((@DerivedCategory.Q _ _ _ h₁).obj E) ≅
        (@DerivedCategory.singleFunctor _ _ _ h₂ m).obj L) := by
  let E' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  have hE (k : ℤ) : (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) k).obj E' ≅
      (@DerivedCategory.homologyFunctor _ _ _ h₂' k).obj
        ((@DerivedCategory.singleFunctor _ _ _ h₂' m).obj L) :=
    ((@DerivedCategory.homologyFunctorFactors D _ _ h₂' k).app E').symm ≪≫
      (@DerivedCategory.homologyFunctor _ _ _ h₂' k).mapIso
        (((@Functor.mapDerivedCategoryFactors _ _ _ h₁' _ _ _ h₂' F _ _ _).app E).symm ≪≫ e)
  have hz (k : ℤ) (hk : k ≠ m) : IsZero ((DerivedCategory.homologyFunctor D k).obj
      (DerivedCategory.Q.obj E')) :=
    IsZero.of_iso
      (let _ := h₂'; Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj L hk)
      ((DerivedCategory.homologyFunctorFactors D k).app E' ≪≫ hE k)
  have : (DerivedCategory.Q.obj E').IsGE m :=
    (DerivedCategory.isGE_iff _ m).2 fun k hk ↦ hz k hk.ne
  have : (DerivedCategory.Q.obj E').IsLE m :=
    (DerivedCategory.isLE_iff _ m).2 fun k hk ↦ hz k hk.ne'
  obtain ⟨Y, ⟨e'⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj E') m
  let eL := (DerivedCategory.singleFunctorCompHomologyFunctorIso D m).symm.app Y ≪≫
    (DerivedCategory.homologyFunctor D m).mapIso e'.symm ≪≫
    (DerivedCategory.homologyFunctorFactors D m).app E' ≪≫ hE m ≪≫
    (@DerivedCategory.singleFunctorCompHomologyFunctorIso D _ _ h₂' m).app L
  exact ⟨(F.mapDerivedCategoryFactors).app E ≪≫ e' ≪≫
    (DerivedCategory.singleFunctor D m).mapIso eL⟩

variable {Z : Scheme.{u}} [IsLocallyNoetherian Z]

/-- Let `K` be a dualizing complex of a regular scheme `Z`, in any model of the derived category,
and let `U` be a connected open subscheme.  Then there are an invertible `𝒪_U`-module `L` and an
integer `m` with `K|_U ≅ L[m]`. -/
theorem IsDualizingComplex.exists_isInvertible_iso_shift_restrict [HasDerivedCategory.{w} Z.Modules]
    {K : DerivedCategory Z.Modules} (hK : IsDualizingComplex K) (hZ : IsRegular Z) (U : Z.Opens)
    [ConnectedSpace U.toScheme] [HasDerivedCategory.{w'} U.toScheme.Modules] :
    ∃ (L : U.toScheme.Modules) (m : ℤ),
      DCAG.SheafOfModules.IsInvertible U.toScheme.sheaf.obj U.toScheme.ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
        ((DerivedCategory.singleFunctor U.toScheme.Modules 0).obj L)⟦m⟧) := by
  let E := DerivedCategory.Q.objPreimage K
  let eK := DerivedCategory.Q.objObjPreimageIso K
  have hE := isDualizingComplex_Q_of_isDualizingComplex_Q _ (HasDerivedCategory.standard _) E
    (isDualizingComplex_of_iso eK.symm hK)
  obtain ⟨m, L, hL, ⟨e⟩⟩ := (hE.restrictFunctor U).exists_isInvertible_iso_singleFunctor
    (hZ.restrict U)
  obtain ⟨e'⟩ := nonempty_mapDerivedCategory_obj_iso_singleFunctor _ _ _ _ _ E m L e
  exact ⟨L, -m, hL, ⟨(Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.mapIso eK.symm ≪≫ e' ≪≫
    ((DerivedCategory.singleFunctors U.toScheme.Modules).shiftIso (-m) m 0
      (neg_add_cancel m)).symm.app L⟩⟩

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Lemma 8.10** (`lem:unit-generic-dualizing`), second claim: let `S` be a Noetherian scheme with
a dualizing complex `K`, let `g : Z ⟶ S` be a proper morphism with `Z` regular, and let `Z₀` be the
connected component of `z ∈ Z`.  Then there are an invertible `𝒪_{Z₀}`-module `L` and an integer `m`
such that the restriction of `g^!K` to `Z₀` is isomorphic to `L[m]`.

Source statement: "Let $S$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_S$.
Consider a proper morphism $g\colon Z \to S$ of schemes with $Z$ regular. Then
$g^!\omega^\bullet_S$ is a dualizing complex on $Z$. Moreover, for every connected component $Z_0$
of $Z$, there exist an invertible $\mathcal{O}_{Z_0}$-module $\omega$ and an integer $m$ such that
the restriction of $g^!\omega^\bullet_S$ to $Z_0$ is isomorphic to $\omega[m]$."

The first claim is AxiomMath's `DCAG.Duality.isDualizingComplex_upperShriek_obj`
([Stacks, Tag 0AA3]).  The functor `g^!` is AxiomMath's `DCAG.Duality.schemeShriek`, formed with
any compactification `j` of `g`.  The component `Z₀` is given as the open subset whose underlying
set is the connected component of `z`; every connected component is open, as `Z` is Noetherian. -/
@[paper Lan26m "lem:unit-generic-dualizing" "(connected components)"]
theorem exists_isInvertible_iso_shift_restrict_upperShriek {S Z : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (hZ : IsRegular Z) (g : Z ⟶ S) [IsProper g]
    (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj)
    (Z₀ : Z.Opens) (z : Z) (hZ₀ : (Z₀ : Set Z) = connectedComponent z) :
    ∃ (L : Z₀.toScheme.Modules) (m : ℤ),
      DCAG.SheafOfModules.IsInvertible Z₀.toScheme.sheaf.obj Z₀.toScheme.ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.restrictFunctor Z₀.ι).mapDerivedCategory.obj
        ((schemeShriek (ftsHomToBase g) j).obj K).obj ≅
          ((DerivedCategory.singleFunctor Z₀.toScheme.Modules 0).obj L)⟦m⟧) := by
  have : IsLocallyNoetherian Z := (isGorenstein_of_isRegular Z hZ).toIsLocallyNoetherian
  have hc : _root_.IsConnected (Z₀ : Set Z) := hZ₀ ▸ isConnected_connectedComponent
  have : ConnectedSpace Z₀.toScheme := isConnected_iff_connectedSpace.1 hc
  exact IsDualizingComplex.exists_isInvertible_iso_shift_restrict (Z := Z)
    (isDualizingComplex_upperShriek_obj (ftsHomToBase g) j K hK) hZ Z₀

end DCAG.Duality
