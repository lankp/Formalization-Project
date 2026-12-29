/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/Inclusion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic

/-!
# The inclusion of `D(QCoh(𝒪_X))` into `D(𝒪_X)` lands in `D_QCoh(𝒪_X)`

Stacks 06Z0 asserts, for `X = Spec A`, that the functor `(06VT)` of that lemma — the functor
`D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` induced by the inclusion of the quasi-coherent modules, which is
`DCAG.DerivedQCoh.derivedQCohι` — is an equivalence onto the objects satisfying
`DCAG.DerivedQCoh.IsDQCoh`.
`Scheme/DerivedCategoriesOfSchemes/AlgebraicGeometry/DerivedQCoh/Basic.lean` records that
assertion as the remaining content of the tag beyond the `~` edge
`DCAG.DerivedQCoh.derivedTildeEquiv`.

This file does two things. It proves the half of that assertion which needs no cohomology — that
the essential image of `derivedQCohι` is *contained* in the objects satisfying `IsDQCoh`, so that
"equivalence onto the `IsDQCoh` objects" is a statement about a functor already known to land
there. And it isolates the remaining half as a single named condition,
`DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh`, from which the identification that the proof of
Stacks 09VF consumes — every object of `D_QCoh(𝒪_{Spec A})` is the complex of quasi-coherent
sheaves associated to an object of `D(A)` — is derived here.

## Main definitions

* `DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh A` is the remaining content of Stacks 06Z0 for the
  functor `(06VT)`: `DCAG.DerivedQCoh.derivedQCohι` is full, is faithful, and has essential
  image exactly the objects satisfying `DCAG.DerivedQCoh.IsDQCoh`.

## Main results

* `DCAG.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh`: granted the essential-surjectivity
  half, every object of `D_QCoh(𝒪_{Spec A})` is isomorphic to the image under `derivedQCohι` of
  the object of `D(QCoh(𝒪_{Spec A}))` attached by `derivedTildeEquiv` to an object of `D(A)`.

## Implementation notes

**What is proved and what is not.** `IsEquivalenceOntoDQCoh` carries no `stacks` attribute and is
not proved. The source proves it from Serre vanishing on an affine scheme (Stacks 01XB) through
the finite-cohomological-dimension criterion of Stacks 08D4; Stacks 01XB is not formalized in this
library in any cohomology model, and the Čech input to it that *is* formalized —
`AlgebraicGeometry.isZero_cechCohomology_of_isStandardOpenCover` (Stacks 01X9) together with the
cofinality results of
`SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality` — is separated from it by
Stacks 01EW, which is not formalized either. So the condition is stated, the half of it that is
formal is discharged, and the consumer step is proved from the rest.

It is worth recording why the general theorem
`CategoryTheory.ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory` (Stacks 0FCL) does
not discharge this condition, since its conclusion is of exactly this shape. Besides asking for a
Serre class — closure of the quasi-coherent modules under extensions, which is not available here
— it asks that every epimorphism with quasi-coherent target be hit by a quasi-coherent object.
On `Spec A` every quasi-coherent module is `M^~` for an `A`-module `M`, and `(-)^~` is left
adjoint to global sections, so a morphism `N^~ ⟶ ℱ` is an `A`-linear map `N ⟶ Γ(X, ℱ)` and the
composite `N^~ ⟶ ℱ ⟶ M^~` is epi exactly when `N ⟶ Γ(X, ℱ) ⟶ M` is surjective. The hypothesis is
therefore *equivalent* to surjectivity of global sections on epimorphisms onto quasi-coherent
modules, which is Serre vanishing in degree one. The general theorem is not a cheaper route; it
needs the same input.

**The comparison of homology.** The containment is proved by comparing the cohomology objects of
`derivedQCohι` with those of its argument. The isomorphism `Hⁿ ∘ D(F) ≅ F ∘ Hⁿ` for an exact
functor `F` is derived inline rather than cited: the repository has it in a dozen places, each
either specialised to module categories or `private` to its file —
`library/Preliminaries/MoreOnAlgebra/PseudoCoherent/Basic.lean`'s `mapDerivedCategoryHomologyIso`
and
`library/Preliminaries/DerivedCategories/DerivedCategory/SerreSubcategory.lean`'s
`mapDerivedCategoryCompHomologyFunctorIso` among them — and no public general form exists. Making
one of those public would be the right fix; importing either file here is not, since both carry
import closures far larger than this module's. A repository-tier deduplication pass should lift
one general copy out and delete the rest.

**Universes.** The derived categories are hypotheses, with `D(A)` and `D(𝒪_{Spec A})` sharing one
universe parameter and `D(QCoh(𝒪_{Spec A}))` carrying its own, exactly as in
`Scheme/DerivedCategoriesOfSchemes/AlgebraicGeometry/DerivedQCoh/Basic.lean`, so that the statements
here compose with
the ones there without transport.

## References

* [The Stacks Project, Lemma 36.3.5 (06Z0)](https://stacks.math.columbia.edu/tag/06Z0)
* [The Stacks Project, Section 36.3 (06VT)](https://stacks.math.columbia.edu/tag/06VT)
* [The Stacks Project, Lemma 30.2.2 (01XB)](https://stacks.math.columbia.edu/tag/01XB)
* [The Stacks Project, Lemma 36.61.8 (09VF)](https://stacks.math.columbia.edu/tag/09VF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry

universe w w' u₁ v₁ u₂ v₂ u

namespace DCAG.DerivedQCoh

section Affine

variable (A : CommRingCat.{u})
  [HasDerivedCategory.{w'}
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).FullSubcategory]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (Spec A).ringCatSheaf)]

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **The affine identification of Stacks 06Z0, granted its essential-surjectivity half.** Let
`E` be an object of `D(𝒪_{Spec A})` all of whose cohomology sheaves are quasi-coherent. If the
functor `DCAG.DerivedQCoh.derivedQCohι` hits every such object, then `E` is isomorphic to the
complex of quasi-coherent sheaves attached to an object `M` of `D(A)`.

This is the identification the proof of Stacks 09VF uses on an affine open: there `M` is
`RΓ(U, E)`, and identifying it as such is a further part of Stacks 06Z0 — the one that needs the
derived sections functor — which is not supplied here. The hypothesis is the essential
surjectivity clause of `DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh`, taken alone: neither fullness
nor faithfulness is used. -/
theorem exists_iso_derivedTilde_of_isDQCoh
    (hess : ∀ E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf),
      IsDQCoh (R := (Spec A).ringCatSheaf) E → (derivedQCohι A).essImage E)
    {E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf)}
    (hE : IsDQCoh (R := (Spec A).ringCatSheaf) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} A),
      Nonempty ((derivedQCohι A).obj ((derivedTildeEquiv A).functor.obj M) ≅ E) := by
  obtain ⟨F, ⟨e⟩⟩ := hess E hE
  exact ⟨(derivedTildeEquiv A).inverse.obj F,
    ⟨(derivedQCohι A).mapIso ((derivedTildeEquiv A).counitIso.app F) ≪≫ e⟩⟩

end Affine

end DCAG.DerivedQCoh

end
