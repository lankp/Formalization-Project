/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SingleDegreeOpen.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree

/-!
# Restriction to an open on which a derived module is concentrated in one degree

Let `E` be an object of `D(𝒪_X)` for a scheme `X` and let `f : U ⟶ X` be an open immersion. If the
cohomology sheaves of `E` vanish on `U` in every degree other than `i`, the restriction of `E` to
`U` is its degree-`i` cohomology sheaf placed in degree `i`. This is a part of [Stacks, Tag 0BDK].

## Main results

* `AlgebraicGeometry.Scheme.Modules.homologyFunctorMapDerivedCategoryRestrictFunctorIso`: the
  cohomology sheaves of the restriction of `E` to `U` are the restrictions of the cohomology
  sheaves of `E`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_singleFunctor_homologyFunctor_restrict`: on such
  an open, the restriction of `E` is its degree-`i` cohomology sheaf placed in degree `i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- The cohomology sheaves of the restriction of a derived module to an open subscheme are the
restrictions of its cohomology sheaves. -/
def homologyFunctorMapDerivedCategoryRestrictFunctorIso (j : ℤ) :
    (restrictFunctor f).mapDerivedCategory ⋙ DerivedCategory.homologyFunctor X.Modules j ≅
      DerivedCategory.homologyFunctor Y.Modules j ⋙ restrictFunctor f :=
  (restrictFunctor f).mapDerivedCategoryHomologyFunctorIso j

/-- Let `E` be an object of the derived category of sheaves of modules on a scheme `Y`, let
`f : X ⟶ Y` be an open immersion and let `i` be an integer. If every cohomology sheaf of `E` in a
degree other than `i` restricts to zero on `X`, then the restriction of `E` to `X` is isomorphic to
its degree-`i` cohomology sheaf placed in degree `i`. -/
theorem nonempty_iso_singleFunctor_homologyFunctor_restrict
    (E : DerivedCategory Y.Modules) (i : ℤ)
    (hE : ∀ j : ℤ, j ≠ i →
      IsZero ((restrictFunctor f).obj ((DerivedCategory.homologyFunctor Y.Modules j).obj E))) :
    Nonempty ((restrictFunctor f).mapDerivedCategory.obj E ≅
      (DerivedCategory.singleFunctor X.Modules i).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj
          ((restrictFunctor f).mapDerivedCategory.obj E))) :=
  DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ i fun j hj ↦
    IsZero.of_iso (hE j hj) ((homologyFunctorMapDerivedCategoryRestrictFunctorIso f j).app E)

end AlgebraicGeometry.Scheme.Modules
