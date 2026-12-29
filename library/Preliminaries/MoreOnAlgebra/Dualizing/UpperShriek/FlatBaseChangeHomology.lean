/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatBaseChangeHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Mathlib
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PolynomialExtension
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso

/-!
# A cohomological criterion for morphisms out of a flat base change

Let `g : R → S` be a flat homomorphism of commutative rings, `X` an object of `D(R)` and `V` an
object of `D(S)`.  A morphism `f : X ⊗_R^L S ⟶ V` is determined by its transpose
`t : X ⟶ V|_R`, and on cohomology `H^n(f)` is the `S`-linear extension of `H^n(t)`: the
cohomology of `X ⊗_R^L S` is `H^n(X) ⊗_R S`.  Consequently two such morphisms `f₁, f₂` whose
transposes differ by an automorphism `θ` of `V|_R`, `t₁ = t₂ ≫ θ`, have the same invertibility as
soon as `θ` commutes with multiplication by every element of `S`: on cohomology `θ` is then an
`S`-linear automorphism, even though `θ` itself need not be the restriction of a morphism of
`D(S)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing.FlatHomology

noncomputable section

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

section Linear

/-- The homology functor on cochain complexes of `R`-modules is `R`-linear. -/
private theorem homologicalHomologyFunctor_linear {R : Type u} [CommRing R] (i : ℤ) :
    Functor.Linear R
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) i) where
  map_smul f r := by
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) i).map
        (r • f)) = _
    rw [show (HomologicalComplex.shortComplexFunctor (ModuleCat.{w} R)
      (ComplexShape.up ℤ) i).map (r • f) = r •
        (HomologicalComplex.shortComplexFunctor (ModuleCat.{w} R)
          (ComplexShape.up ℤ) i).map f by rfl]
    apply ShortComplex.homologyMap_smul

attribute [local instance] homologicalHomologyFunctor_linear

section ScalarAction

universe uA uB

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)

/-- Coextension of scalars is additive. -/
local instance coextendScalarsAdditive {S : Type uA} {T : Type uB} [CommRing S] [CommRing T]
    (f : S →+* T) : (ModuleCat.coextendScalars.{uA, uB, max v uA uB} f).Additive where
  map_add := by intros; ext; rfl

end ScalarAction

end Linear

section Flat

variable {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)

/-- Extension of scalars along `g`. -/
abbrev E : ModuleCat.{max v u} R ⥤ ModuleCat.{max v u} S :=
  ModuleCat.extendScalars.{u, u, max v u} g

/-- Extension of scalars is a left adjoint. -/
instance : (E.{u, v} g).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} g).isLeftAdjoint

/-- Extension of scalars is additive. -/
instance : (E.{u, v} g).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} g).left_adjoint_additive

variable [PreservesFiniteLimits (E.{u, v} g)]

/-- `(E g).mapDerivedCategory` is a left derived functor of extension of scalars along `g`. -/
instance : (E.{u, v} g).mapDerivedCategory.IsLeftDerivedFunctor
    (E.{u, v} g).mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ (E g).mapDerivedCategoryFactors

end Flat

end

end Dualizing.FlatHomology
