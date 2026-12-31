/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/NestedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.Tags.StacksAttribute

/-!
# Complexes on an open subspace of an open subspace

Let `X` be a ringed space, `U` an open subspace and `V` an open subspace of `U` with image `W` in
`X`. The categories of modules on `(X|_U)|_V` and on `X|_W` are equivalent.

## Main definitions

* `AlgebraicGeometry.RingedSpace.nestedComplex`: the complex on `X|_W` that corresponds to a complex
  on `(X|_U)|_V`.

## Main results

* `restrictModules_preservesHomology`: the restriction to an open
  subspace preserves homology.
* `AlgebraicGeometry.RingedSpace.isStrictlyPerfect_nestedComplex`: the equivalence preserves
  strictly perfect complexes.
* `AlgebraicGeometry.RingedSpace.exists_quasiIso_nestedComplex`: it is compatible with
  quasi-isomorphisms to restrictions of a complex on `X`.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u

variable {X : RingedSpace.{u, u}}

/-- Restriction to an open subspace preserves homology. -/
theorem restrictModules_preservesHomology (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    (restrictModules.{u, u, u} X U).PreservesHomology :=
  inferInstance

/-- The complex of modules on the image of `V` in `X` that corresponds to a complex on
`(X|_U)|_V`. -/
def nestedComplex (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier)
    (Q : CochainComplex
      (OXMod.{u, u, u} ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding)) ℤ) :
    CochainComplex
      (OXMod.{u, u, u} (X.restrict (U.isOpenEmbedding.functor.obj V).isOpenEmbedding)) ℤ :=
  ((CorrespondingOpens.ofSub U V).compare.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q

/-- If `Q` is strictly perfect, then so is `nestedComplex U V Q`. -/
theorem isStrictlyPerfect_nestedComplex (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier)
    {Q : CochainComplex
      (OXMod.{u, u, u} ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding)) ℤ}
    (hQ : IsStrictlyPerfect Q) : IsStrictlyPerfect (nestedComplex U V Q) :=
  (CorrespondingOpens.ofSub U V).isStrictlyPerfect_compare hQ

/-- For corresponding opens, a quasi-isomorphism into the twofold restriction of `C` becomes a
quasi-isomorphism into the restriction of `C`. -/
theorem CorrespondingOpens.exists_quasiIso_compare {U : Opens X.carrier}
    (D : CorrespondingOpens X U) (C : CochainComplex (OXMod.{u, u, u} X) ℤ)
    {Q : CochainComplex (OXMod.{u, u, u} D.subspace) ℤ}
    (β : Q ⟶ restrictComplex (restrictComplex C U) D.sub) (hβ : QuasiIso β) :
    ∃ f : (D.compare.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶
      restrictComplex C D.base, QuasiIso f :=
  ⟨(D.compare.mapHomologicalComplex (ComplexShape.up ℤ)).map β ≫
    (D.restrictComplexCompareIso C).hom, inferInstance⟩

/-- A quasi-isomorphism from `Q` to `(C|_U)|_V` gives one from `nestedComplex U V Q` to the
restriction of `C` to the image of `V`. -/
theorem exists_quasiIso_nestedComplex (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier)
    (C : CochainComplex (OXMod.{u, u, u} X) ℤ)
    {Q : CochainComplex
      (OXMod.{u, u, u} ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding)) ℤ}
    (β : Q ⟶ restrictComplex (restrictComplex C U) V) (hβ : QuasiIso β) :
    ∃ f : nestedComplex U V Q ⟶ restrictComplex C (U.isOpenEmbedding.functor.obj V),
      QuasiIso f :=
  (CorrespondingOpens.ofSub U V).exists_quasiIso_compare C β hβ

/-- A quasi-isomorphism from `P` to `C|_U` gives one from `nestedComplex U V (P|_V)` to the
restriction of `C` to the image of `V`. -/
theorem exists_quasiIso_nestedComplex_restrictComplex (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier)
    (C : CochainComplex (OXMod.{u, u, u} X) ℤ)
    {P : CochainComplex (OXMod.{u, u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (g : P ⟶ restrictComplex C U) (hg : QuasiIso g) :
    ∃ f : nestedComplex U V (restrictComplex P V) ⟶
        restrictComplex C (U.isOpenEmbedding.functor.obj V), QuasiIso f := by
  have hPH : (restrictModules (X.restrict U.isOpenEmbedding) V).PreservesHomology :=
    restrictModules_preservesHomology _ V
  have h₁ : QuasiIso (((restrictModules (X.restrict U.isOpenEmbedding) V).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) := inferInstance
  exact exists_quasiIso_nestedComplex U V C
    (((restrictModules (X.restrict U.isOpenEmbedding) V).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) h₁

end AlgebraicGeometry.RingedSpace

end
