/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CoextendRestrictComparison/HomologyExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext

/-!
# The cohomology of derived Hom is Ext

Let `f : A →+* B` be a homomorphism of commutative rings and let `RF : D(A) ⥤ D(B)` be a right
derived functor of coextension of scalars `Hom_A(B, -)`, presented by its structural
transformation `α`.  This file proves the second half of Tag 0A71: for every object `K` of `D(A)`
and every `q`, restricting scalars along `f` identifies `H^q(RF(K))` with `Ext^q_A(B, K)`,
naturally in `K` and normalized by the derived unit.  Together with
`Dualizing.derivedCoextendScalarsCompDerivedRestrictScalarsIso` this is Tag 0A71.

The identification is produced by the derived adjunction rather than by a choice of K-injective
resolution.  Three ingredients combine.  First, the derived restriction/coextension adjunction
`Dualizing.derivedAdjunctionData`: any right derived functor of coextension of scalars is right
adjoint to the functor induced by restriction of scalars — it is isomorphic to the canonical one
of Tag 0A70 — and the derived adjunction may therefore be produced by Mathlib's
`CategoryTheory.Adjunction.derived`, which normalizes its unit by the Kan-extension property.
Second, the free rank one `B`-module `ULift B` is projective, so `B[q]` corepresents `H^q` on the
whole of `D(B)` (`DerivedCategory.homologyFromSingle`).  Composing the two gives a bijection
`Hom_{D(A)}(B[q], K) ≅ Hom_B(ULift B, H^q(RF(K))) ≅ H^q(RF(K))`, and shifting turns the source
into `Ext^q_A(B, K)` (`Dualizing.extFromSingleEquiv`).  Third, the comparison so obtained is the
one normalized by `Dualizing.coextendSingleUnit`: this is
`Dualizing.homologyFromSingle_derivedUnit_eq`, proved from the Kan-extension normalization of the
derived unit and the degreewise description of the unit on a single complex.

Everything is stated for arbitrary models of the two derived categories, with independent
morphism universes, and for an arbitrary right derived functor presented by its universal
property, exactly as in `StacksFrontier/RingTheory/Dualizing/CoextendRestrictComparison.lean`.

## Main definitions

* `Dualizing.extFromSingleEquiv` — morphisms `M[q] ⟶ K` are the degree `q` extension classes of
  `K` by `M[0]`.

## References

* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe u v wA wB

namespace Dualizing

noncomputable section

/-! ### Shifting morphisms out of a single complex into `Ext` -/

section ExtFromSingle

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{wA} C]
  (R : Type*) [Ring R] [Linear R C] (q : ℤ) (M : C) (K : DerivedCategory C)

/-- Morphisms `M[q] ⟶ K` in the derived category are the degree-`q` extension classes of `K` by
`M[0]`: shift by `q` and use the structural identification `M[q]⟦q⟧ ≅ M[0]`.  It is `R`-linear
when the category is `R`-linear. -/
def extFromSingleEquiv :
    ((DerivedCategory.singleFunctor C q).obj M ⟶ K) ≃ₗ[R]
      DerivedCategory.Ext ((DerivedCategory.singleFunctor C 0).obj M) K q :=
  LinearEquiv.ofBijective
    { toFun := fun g => ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor (DerivedCategory C) q).map g
      map_add' := fun g h => by
        simp only [CategoryTheory.Functor.map_add, Preadditive.comp_add]
      map_smul' := fun r g => by
        simp only [Functor.map_smul, Linear.comp_smul, RingHom.id_apply] }
    (Function.Bijective.comp
      (f := fun g => (shiftFunctor (DerivedCategory C) q).map g)
      (g := fun h => ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫ h)
      (Iso.homFromEquiv
        (((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).app M)).bijective
      ⟨Functor.map_injective _, Functor.map_surjective _⟩)

/-- `extFromSingleEquiv` sends `g` to the inverse of the shift isomorphism `M[q]⟦q⟧ ≅ M[0]`
followed by the shift of `g`. -/
@[simp]
lemma extFromSingleEquiv_apply (g : (DerivedCategory.singleFunctor C q).obj M ⟶ K) :
    extFromSingleEquiv R q M K g =
      ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor (DerivedCategory C) q).map g :=
  rfl

end ExtFromSingle

end

end Dualizing
