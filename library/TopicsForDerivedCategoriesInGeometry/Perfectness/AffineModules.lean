/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import TriangulatedCategories.Generation.UnitMorphismNilpotence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors

/-!
# The derived category of an affine space and the modules over its ring

Let `X = Spec R` be the algebraic space represented by an affine object `U` of the site.  The
functor that sends an `R`-module to the associated quasi-coherent module, in degree zero, is exact,
takes values in the heart of `D(𝒪_X)`, and sends `R` to `𝒪_X`.  As the derived tensor product is
triangulated and right t-exact, the nilpotence theorem for morphisms to the unit applies to
`D(𝒪_X)`.

## Main definitions

* `DCAG.Perfectness.moduleObj`: the object of `D(𝒪_X)` given by an `R`-module.

## Main results

* `DCAG.Perfectness.exists_distinguished_moduleObj`: exactness.
* `DCAG.Perfectness.exists_unitPowMap_comp_moduleObj_eq_zero`: the nilpotence theorem
  in `D(𝒪_X)`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Theorem 1.1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] Mates.monoidalD

section Tensor

variable (X : AlgebraicSpaces B S hS)

/-- The tensor product of `D(𝒪_X)` commutes with shifts in the second variable. -/
instance instCommShiftTensorLeft (E : D B S hS X) : (tensorLeft E).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_right E

/-- The tensor product of `D(𝒪_X)` is triangulated in the second variable. -/
instance isTriangulated_tensorLeft (E : D B S hS X) : (tensorLeft E).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_right E

/-- The tensor product of `D(𝒪_X)` commutes with shifts in the first variable. -/
instance instCommShiftTensorRight (E : D B S hS X) : (tensorRight E).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_left E

/-- The tensor product of `D(𝒪_X)` is triangulated in the first variable. -/
instance isTriangulated_tensorRight (E : D B S hS X) : (tensorRight E).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_left E

/-- The tensor product of `D(𝒪_X)` is additive in each variable. -/
instance monoidalPreadditive_monoidalD : MonoidalPreadditive (D B S hS X) where
  whiskerLeft_zero {E F G} := (tensorLeft E).map_zero F G
  zero_whiskerRight {E F G} := (tensorRight E).map_zero F G
  whiskerLeft_add {E _ _} f g := (tensorLeft E).map_add (f := f) (g := g)
  add_whiskerRight {E _ _} f g := (tensorRight E).map_add (f := f) (g := g)

end Tensor

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The monoidal structure of `D(𝒪_X)` for the space `X` represented by `U`, where instance search
does not find `X` in the type `D(𝒪_X)`. -/
local instance instMonoidalCategoryDYonedaSpace :
    MonoidalCategory (D B S hS (yonedaSpace B S hS U)) :=
  Mates.monoidalD (yonedaSpace B S hS U)

/-- The tensor product of `D(𝒪_X)`, for `X` represented by `U`, is additive in each variable. -/
local instance monoidalPreadditiveDYonedaSpace :
    MonoidalPreadditive (D B S hS (yonedaSpace B S hS U)) :=
  monoidalPreadditive_monoidalD (yonedaSpace B S hS U)

/-- The object of `D(𝒪_X)`, for `X = Spec R`, given by an `R`-module in degree zero.  An
abbreviation, so that the additivity of the composite applies. -/
abbrev moduleObj : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⥤
    D B S hS (yonedaSpace B S hS U) :=
  representedAffineAssociated B S hS U ⋙ DerivedCategory.singleFunctor _ 0

/-- The functor `moduleObj` is additive. -/
instance additive_moduleObj : (moduleObj U).Additive :=
  inferInstanceAs
    (representedAffineAssociated B S hS U ⋙ DerivedCategory.singleFunctor _ 0).Additive

/-- The module `R` gives the structure sheaf. -/
def moduleObjUnitIso :
    (moduleObj U).obj (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ≅
    𝟙_ (D B S hS (yonedaSpace B S hS U)) :=
  (DerivedCategory.singleFunctor _ 0).mapIso (representedAffineAssociatedObjUnitIso B S hS U)

/-- A short exact sequence of modules gives a distinguished triangle. -/
theorem exists_distinguished_moduleObj
    (E : ShortComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    (hE : E.ShortExact) :
    ∃ δ, Triangle.mk ((moduleObj U).map E.f) ((moduleObj U).map E.g) δ ∈ distTriang _ :=
  ⟨_, (hE.map_of_exact (representedAffineAssociated B S hS U)).singleTriangle_distinguished⟩

/-- **Nilpotence of a morphism to the structure sheaf of an affine space**: the case `Y = 𝒪`, over
the closed subset `V(I)`, of [Nee92, Theorem 1.1].  Let `X = Spec R` with `R`
Noetherian, let `I` be an ideal of `R`, and let `h : M ⟶ 𝒪_X` be a morphism in `D(𝒪_X)`.  If for
every prime `p ⊇ I` some `s ∉ p` kills the morphism `M ⟶ R ⧸ p` given by `h`, then some tensor
power `M^{⊗ n} ⟶ 𝒪_X ⟶ R ⧸ I` vanishes. -/
theorem exists_unitPowMap_comp_moduleObj_eq_zero
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    {M : D B S hS (yonedaSpace B S hS U)} (h : M ⟶ 𝟙_ _)
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (hI : ∀ p : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), p.IsPrime → I ≤ p →
      ∃ s ∉ p, h ≫ (moduleObjUnitIso U).inv ≫
        (moduleObj U).map (s • ModuleCat.ofHom p.mkQ) = 0) :
    ∃ n, unitPowMap h n ≫ (moduleObjUnitIso U).inv ≫
      (moduleObj U).map (ModuleCat.ofHom I.mkQ) = 0 := by
  let (Z : D B S hS (yonedaSpace B S hS U)) := instCommShiftTensorLeft _ Z
  let (Z : D B S hS (yonedaSpace B S hS U)) := instCommShiftTensorRight _ Z
  have (Z : D B S hS (yonedaSpace B S hS U)) := isTriangulated_tensorLeft _ Z
  have (Z : D B S hS (yonedaSpace B S hS U)) := isTriangulated_tensorRight _ Z
  refine exists_unitPowMap_comp_map_mkQ_eq_zero (Q := moduleObj U) DerivedCategory.TStructure.t
    (moduleObjUnitIso U) ?_ (fun N ↦ ?_) (fun N ↦ ?_) (exists_distinguished_moduleObj U) h I hI
  · intro E F hE hF
    have : E.IsLE 0 := ⟨hE⟩
    have : F.IsLE 0 := ⟨hF⟩
    exact (isLE_tensorObj E F 0 0).le
  · exact (inferInstance : ((DerivedCategory.singleFunctor _ 0).obj
      ((representedAffineAssociated B S hS U).obj N)).IsLE 0).le
  · exact (inferInstance : ((DerivedCategory.singleFunctor _ 0).obj
      ((representedAffineAssociated B S hS U).obj N)).IsGE 0).ge

end DCAG.Perfectness
