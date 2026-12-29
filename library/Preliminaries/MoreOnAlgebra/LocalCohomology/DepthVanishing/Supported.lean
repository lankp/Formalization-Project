/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/DepthVanishing/Supported.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Preliminaries.MoreOnAlgebra.Matlis
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.Categories.Subobject.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.LinearAlgebra.Basis.Prod
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Local cohomology modules are `A`-linear in the coefficients and supported in `T`

Three structural facts about the local cohomology modules `H^i_T(M)` of an `A`-module `M`, all of
which the computations with the long exact sequence need and none of which is in the library:

* `H^i_T(-)` is `A`-linear, so that the map induced by multiplication by `r ∈ A` on `M` is
  multiplication by `r` on `H^i_T(M)`;
* `H^i_T(M) = 0` for `i < 0`;
* `H^i_T(K)` is supported in `T` for every object `K` of the derived category.

The first is proved by reducing, through the canonical comparison
`derivedSectionsWithSupportInUnit`, to the `A`-linearity of sections with support on a K-injective
complex, where the comparison is invertible. The other two are read off the same K-injective
presentation: for `M` a module one may take the K-injective complex to be a bounded-below complex
of injectives, which has no terms in negative degrees, and the complex of `T`-supported sections of
any complex has `T`-supported terms, so its homology, a subquotient, is `T`-supported because the
modules supported in `T` form a Serre subcategory.

## Main results

* `DCAG.LocalCohomology.sectionsWithSupportInFunctor_linear`,
  `DCAG.LocalCohomology.derivedSectionsWithSupportIn_linear`,
  `DCAG.LocalCohomology.derivedHomologyFunctor_linear` — the three `A`-linearity statements.

## Implementation notes

`Functor.Linear` for a functor out of the derived category is checked on the scalar multiples of
the identities (`Functor.linear_iff`), and transported along an isomorphism of objects by
`DCAG.LocalCohomology.map_smul_id_of_iso`; this is the argument of Mathlib's
`CategoryTheory.Localization.functor_linear_iff`, which does not apply directly to
`derivedSectionsWithSupportIn` because its composition with `Qh` is not known to be linear — only
the canonical comparison to it from the linear functor on complexes is available, and that
comparison is invertible exactly on the K-injective complexes.

No Stacks attribute is placed: none of these statements is a tagged statement of the Stacks
project.

## References

* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)
* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.LocalCohomology

/-! ### `A`-linearity -/

section Linear

variable (A : Type u) [CommRing A]

/-- Taking homology of a cochain complex is `A`-linear. -/
lemma homologyMap_smul {K L : CochainComplex (ModuleCat.{max u v} A) ℤ} (φ : K ⟶ L) (n : ℤ)
    (r : A) :
    HomologicalComplex.homologyMap (r • φ) n = r • HomologicalComplex.homologyMap φ n := by
  rw [HomologicalComplex.homologyMap, HomologicalComplex.homologyMap,
    show (HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} A)
        (ComplexShape.up ℤ) n).map (r • φ) =
      r • (HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} A)
        (ComplexShape.up ℤ) n).map φ from rfl,
    ShortComplex.homologyMap_smul]
  rfl

/-- The homology functor on the derived category of `A`-modules is `A`-linear. -/
instance derivedHomologyFunctor_linear (n : ℤ) :
    Functor.Linear A (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) n) := by
  have hcx : Functor.Linear A (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} A)
      (ComplexShape.up ℤ) n) := ⟨fun {_ _} φ r ↦ homologyMap_smul A φ n r⟩
  let hlift : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{max u v} A))
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} A) (ComplexShape.up ℤ) n)
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) n) :=
    ⟨DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} A) n⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ)) A _ _).mp hcx

/-- Sections with support in `T` is an `A`-linear functor. -/
instance sectionsWithSupportInFunctor_linear (T : Set (PrimeSpectrum A)) :
    Functor.Linear A (sectionsWithSupportInFunctor.{u, v} A T) where
  map_smul {M N} f r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

end Linear

end DCAG.LocalCohomology

end
