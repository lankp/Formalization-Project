/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/AcyclicQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.CohomologyOfSheaves.Leray.AbelianSheafSpectralSequence

/-!
# Quasi-isomorphisms of complexes of acyclic objects

Let `T : D ⥤ E` be an additive functor of abelian categories, where `D` has enough injectives. Then
`T` maps a quasi-isomorphism of complexes of right `T`-acyclic objects in degrees `≥ 0` to a
quasi-isomorphism.

## Main results

* `DCAG.AcyclicQuasiIso.quasiIso_map`: the statement for complexes indexed by `ℕ`.

## References

* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DCAG.AcyclicQuasiIso

universe v v' u u'

-- Without the priority the search for `HasRightDerivedFunctor` tries termwise injectivity of an
-- unknown complex first.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {D : Type u} {E : Type u'} [Category.{v} D] [Category.{v'} E] [Abelian D] [Abelian E]
  [HasDerivedCategory.{max u v} D] [HasDerivedCategory.{max u' v'} E] [EnoughInjectives D]
  (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T]

/-- An object `A` is right acyclic for a left exact functor `T` if and only if `Rⁱ T(A) = 0` for
all `i > 0` ([Stacks, Tag 015C, (2)]). -/
theorem rightAcyclic_iff_isZero (A : D) :
    T.rightAcyclic A ↔ ∀ i > 0, IsZero ((T.rightDerivedPlus i).obj A) :=
  (Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus T A).2 inferInstance

omit [PreservesFiniteLimits T] in
/-- If the terms of a complex `K` indexed by `ℕ` are right acyclic, then so are those of its
extension by zero to `ℤ`. -/
theorem rightAcyclic_extend_X (K : CochainComplex D ℕ)
    (hK : ∀ n, T.rightAcyclic (K.X n)) (m : ℤ) :
    T.rightAcyclic ((K.extend ComplexShape.embeddingUpNat).X m) := by
  by_cases! hm : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = m
  · obtain ⟨k, hk⟩ := hm
    exact T.rightAcyclic.prop_of_iso (K.extendXIso ComplexShape.embeddingUpNat hk).symm (hK k)
  · have := (K.isZero_extend_X ComplexShape.embeddingUpNat m hm).injective
    exact T.rightAcyclic_of_injective _

omit [PreservesFiniteLimits T] in
/-- An additive functor `T` maps a quasi-isomorphism of complexes of right `T`-acyclic objects,
indexed by `ℕ`, to a quasi-isomorphism. -/
theorem quasiIso_map {K L : CochainComplex D ℕ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : ∀ n, T.rightAcyclic (K.X n)) (hL : ∀ n, T.rightAcyclic (L.X n)) :
    QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  let e := ComplexShape.embeddingUpNat
  have h : QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap φ e)) :=
    T.quasiIso_mapHomologicalComplex_of_rightAcyclic (extendMap φ e)
      ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩
      ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (L.extend ComplexShape.embeddingUpNat) 0)⟩
      (rightAcyclic_extend_X T K hK) (rightAcyclic_extend_X T L hL)
  rw [← quasiIso_extendMap_iff _ e]
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (((Functor.mapArrowFunctor _ _).mapIso
    (DCAG.DerivedIndexing.mapExtendNatIso T (c' := ComplexShape.up ℤ) e)).app (Arrow.mk φ))).2 h

omit [PreservesFiniteLimits T] in
/-- An additive functor `T` maps a quasi-isomorphism of complexes of right `T`-acyclic objects,
indexed by `ℕ`, to a morphism that is an isomorphism on cohomology. -/
theorem isIso_homologyMap_map {K L : CochainComplex D ℕ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : ∀ n, T.rightAcyclic (K.X n)) (hL : ∀ n, T.rightAcyclic (L.X n)) (n : ℕ) :
    IsIso (homologyMap ((T.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n) := by
  have := quasiIso_map T φ hK hL
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

end DCAG.AcyclicQuasiIso

end
