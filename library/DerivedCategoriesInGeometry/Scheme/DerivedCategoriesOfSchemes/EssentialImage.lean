/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/EssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeCounit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Inclusion

/-!
# The essential image of `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` on an affine scheme

Stacks 06Z0 asserts that for `X = Spec A` the functor `(06VT)`, which is
`DCAG.DerivedQCoh.derivedQCohι`, is an equivalence of `D(QCoh(𝒪_X))` onto
`D_QCoh(𝒪_X)`.
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/Inclusion.lean` packages the
three
clauses of that assertion — fullness, faithfulness, and "the essential image is exactly the
objects satisfying `DCAG.DerivedQCoh.IsDQCoh`" — as
`DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh`, proves the easy half of the third
(`DCAG.DerivedQCoh.isDQCoh_of_essImage_derivedQCohι`) and takes the other half as a hypothesis.

This file discharges that hypothesis. The content is the counit clause of Stacks 06Z0,
`AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction_counit_isIso`: the counit of the derived
sheafification–sections adjunction `derivedTilde A ⋙ ι ⊣ RΓ(Spec A, -)` is invertible at every
object of `D_QCoh(𝒪_{Spec A})`. An object `E` with quasi-coherent cohomology is therefore
`(derivedTilde A ⋙ ι)(RΓ(Spec A, E))`, and derived sheafification followed by the inclusion is
`derivedQCohι` precomposed with the `~` edge
`DCAG.DerivedQCoh.derivedTildeEquiv`, because degreewise sheafification `M ↦ M̃` *is* the
equivalence `AlgebraicGeometry.tildeEquiv` onto the quasi-coherent modules followed by their
inclusion. So `E` is in the essential image of `derivedQCohι`.

Carrying that argument out means crossing between the two spellings
`AlgebraicGeometry.SheafOfModules X.ringCatSheaf` and `AlgebraicGeometry.Scheme.Modules X`, and
the first section of this file supplies the crossing.

## Main results

* `DCAG.DerivedQCoh.essImage_derivedQCohι_of_isDQCoh` — **Stacks 06Z0**, the
  essential-surjectivity clause of `DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh`: every object of
  `D(𝒪_{Spec A})` with quasi-coherent cohomology lies in the essential image of
  `DCAG.DerivedQCoh.derivedQCohι`. This is the clause that
  `DCAG.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh` assumes.
* `DCAG.DerivedQCoh.exists_iso_derivedTildeEquiv_obj_of_isDQCoh` and
  `DCAG.DerivedQCoh.isDQCoh_iff_exists_iso_derivedTildeEquiv_obj` — the hypothesis-free forms
  of `DCAG.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh` and
  `DCAG.DerivedQCoh.isDQCoh_iff_exists_iso_derivedTilde`: an object of `D(𝒪_{Spec A})` has
  quasi-coherent cohomology exactly when it is the complex of quasi-coherent sheaves attached to
  an object of `D(A)`. This is the identification the proof of Stacks 09VF uses on an affine
  open.
* `DCAG.DerivedQCoh.hasDerivedCategorySchemeModules`,
  `DCAG.DerivedQCoh.hasDerivedCategoryRingCatSheaf`,
  `DCAG.DerivedQCoh.derivedCategoryB_isQuasicoherent_eq_isDQCoh` and their companions — the
  crossing between the two spellings of the category of `𝒪_X`-modules.

## Implementation notes

**The two spellings.** `AlgebraicGeometry.Scheme.Modules X` is a plain `def` for
`AlgebraicGeometry.SheafOfModules X.ringCatSheaf` with *separately declared* `Category`,
`Abelian`, `HasLimits`, `HasColimits` and `IsGrothendieckAbelian` instances. The two are the same
type and those instances are definitionally equal, but a `def` is semireducible and instance
search unfolds only at reducible transparency, so an instance found for one spelling is not found
for the other. The symptom is a missing `(tilde.functor A).Additive`, or a missing
`Mono`.

A lemma cannot repair this, since instance search cannot consult a lemma. What does is to move
the instance across as a *term*, where the ascription is checked at default transparency:
`hasDerivedCategorySchemeModules` and `hasDerivedCategoryRingCatSheaf` are that move for
`HasDerivedCategory`, in the idiom of `DCAG.DerivedQCoh.hasDerivedCategoryOxMod` of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/StructureSheafSpelling.lean`,
which does the same for
the third spelling `DCAG.StrictlyPerfect.OXMod`. The remaining lemmas record that nothing is
lost in the crossing: the derived categories are the same type, the cohomology functors are the
same functor, and `DCAG.DerivedQCoh.IsDQCoh` and
`DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent _)` are the same object
property — each by `rfl`. `modulesEquivSheafOfModules` is the identity equivalence; it is the
reading of the crossing as an equivalence of categories, and it is weaker than the `rfl` lemmas
beside it, which is why those are what the proofs below use.

**The model of the derived category.** `CategoryTheory.HasDerivedCategory` carries the localized
category as data, so the statements here are tied to the model their input is proved at. The
counit clause of Stacks 06Z0 is stated at `CategoryTheory.HasDerivedCategory.standard` for the
`𝒪_{Spec A}`-modules — forced there by the upper half of Stacks 08D4, whose input Stacks 08D3 is
available at that model alone — so the results below are too, and they write that instance into
their statements through a `let`, exactly as
`AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction_counit_isIso` does. The derived category
of quasi-coherent modules is left at a free `[HasDerivedCategory.{w'} _]` binder, and so is
`D(A)`, whose morphism universe is forced to agree with the `𝒪_{Spec A}` side by the binders of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/Inclusion.lean`. Re-binding
the whole 06Z0 cluster at
a free model, which is what would let these results compose with the locally small model that
`DCAG.DerivedQCoh.derivedTildeEquivCompComparisonIso` is baked at, is a library-wide change
and is not made here.

**`mapDerivedCategoryObjCompIso`.** Only the object-level isomorphism
`D(G)(D(F) K) ≅ D(F ⋙ G)(K)` is needed, not the natural one, so it is derived inline from the
localisation property: both sides agree on `Q(P)` for a complex `P`, and every object of the
derived category is such a `Q(P)` up to isomorphism. The repository holds the natural version in
`private` copies in
`StacksFrontier/Homology/DerivedComplete/CompleteRestrictScalarsEquivalence.lean` and
`library/Preliminaries/MoreOnAlgebra/PseudoCoherent/Relative/Tower.lean`, and the natural iso
`DCAG.DerivedQCoh.derivedTildeEquivCompComparisonIso` of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/TildeFactorization.lean` is
exactly this
comparison, but baked at the locally small model and so unusable here. Lifting one general public
copy out and deleting the rest is the right repository-tier fix.

## References

* [The Stacks Project, Lemma 36.3.5 (06Z0)](https://stacks.math.columbia.edu/tag/06Z0)
* [The Stacks Project, Section 36.3 (06VT)](https://stacks.math.columbia.edu/tag/06VT)
* [The Stacks Project, Lemma 36.61.8 (09VF)](https://stacks.math.columbia.edu/tag/09VF)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry

universe w w' w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

namespace DCAG.DerivedQCoh

/-! ### The two spellings of the category of modules on a scheme -/

section Spelling

variable (X : Scheme.{u})

/-- A chosen derived category for `AlgebraicGeometry.Scheme.Modules X` is one for
`AlgebraicGeometry.SheafOfModules X.ringCatSheaf`; the converse crossing to
`DCAG.DerivedQCoh.hasDerivedCategorySchemeModules`, and the one that makes the standard model
of `D(𝒪_{Spec A})` used by Stacks 06Z0 available at the second spelling. -/
@[instance_reducible]
def hasDerivedCategoryRingCatSheaf (h : HasDerivedCategory.{w} X.Modules) :
    HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf) := h

end Spelling

/-! ### Composing derived functors of exact functors -/

section Exact

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] [HasDerivedCategory.{w₃} C₃]

/-- For exact functors `F : C₁ ⥤ C₂` and `G : C₂ ⥤ C₃`, the derived functor of `F ⋙ G` agrees
with the composite of the derived functors on each object: `D(G)(D(F) K) ≅ D(F ⋙ G)(K)`.

Both sides are computed from a complex `P` with `Q(P) ≅ K`, which exists because
`CategoryTheory.DerivedCategory.Q` is essentially surjective, and there they agree by
`CategoryTheory.Functor.mapHomologicalComplexCompIso`. Only the object-level statement is needed
below; see the implementation notes of this file for the `private` natural versions the
repository already holds. -/
private def mapDerivedCategoryObjCompIso (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : DerivedCategory C₁) :
    G.mapDerivedCategory.obj (F.mapDerivedCategory.obj K) ≅
      (F ⋙ G).mapDerivedCategory.obj K :=
  let P := DerivedCategory.Q.objPreimage K
  let eK : DerivedCategory.Q.obj P ≅ K := DerivedCategory.Q.objObjPreimageIso K
  G.mapDerivedCategory.mapIso (F.mapDerivedCategory.mapIso eK.symm) ≪≫
    G.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app P) ≪≫
    G.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).app P) ≪≫
    ((F ⋙ G).mapDerivedCategoryFactors.app P).symm ≪≫
    (F ⋙ G).mapDerivedCategory.mapIso eK

end Exact

/-! ### The essential image of the functor (06VT) on an affine scheme -/

section Affine

variable (A : CommRingCat.{u})
  [HasDerivedCategory.{w'}
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).FullSubcategory]

/-- The standard derived category of `𝒪_{Spec A}`-modules, read at the
`AlgebraicGeometry.SheafOfModules` spelling by
`DCAG.DerivedQCoh.hasDerivedCategoryRingCatSheaf`.

This is the model the counit clause of Stacks 06Z0,
`AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction_counit_isIso`, is stated at, and
therefore the one the results below are stated at; see the implementation notes of this file. -/
@[instance_reducible]
def standardHasDerivedCategorySpecModules :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
  hasDerivedCategoryRingCatSheaf (Spec A) (HasDerivedCategory.standard _)

/-- **Stacks 06Z0: the functor (06VT) hits every object of `D_QCoh(𝒪_X)`.** For `X = Spec A`, an
object of `D(𝒪_X)` all of whose cohomology sheaves are quasi-coherent lies in the essential image
of `DCAG.DerivedQCoh.derivedQCohι`.

This is the essential-surjectivity clause of `DCAG.DerivedQCoh.IsEquivalenceOntoDQCoh`, and the
hypothesis of `DCAG.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh`. The proof is the counit
clause of Stacks 06Z0, `AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction_counit_isIso`:
the counit at `E` exhibits `E` as `(derivedTilde A ⋙ ι)(RΓ(X, E))`, and derived sheafification
followed by the inclusion is `DCAG.DerivedQCoh.derivedQCohι` after the `~` edge
`DCAG.DerivedQCoh.derivedTildeEquiv`, because `M ↦ M̃` is `AlgebraicGeometry.tildeEquiv`
followed by the inclusion of the quasi-coherent modules. Neither fullness nor faithfulness of
`derivedQCohι` is used. -/
theorem essImage_derivedQCohι_of_isDQCoh :
    let _inst : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
      standardHasDerivedCategorySpecModules A
    ∀ E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf),
      IsDQCoh (R := (Spec A).ringCatSheaf) E → (derivedQCohι A).essImage E := by
  intro _inst E hE
  let _instSpec : HasDerivedCategory.{u + 1} (Spec A).Modules := HasDerivedCategory.standard _
  have hiso : IsIso ((derivedTildeGlobalSectionsAdjunction A).val.counit.app E) :=
    AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction_counit_isIso A ⟨E, hE⟩
  refine ⟨(derivedTildeEquiv A).functor.obj
    ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E), ⟨?_⟩⟩
  exact mapDerivedCategoryObjCompIso (tildeEquiv (R := A)).functor
      (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf))
      ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E) ≪≫
    ((AlgebraicGeometry.derivedTildeCompι A).app
      ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E)).symm ≪≫
    @asIso _ _ _ _ _ hiso

variable [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]

/-- **Stacks 06Z0: every object of `D_QCoh(𝒪_{Spec A})` comes from `D(A)`.** An object of
`D(𝒪_{Spec A})` all of whose cohomology sheaves are quasi-coherent is isomorphic to the complex
of quasi-coherent sheaves attached to an object `M` of `D(A)` by the `~` edge
`DCAG.DerivedQCoh.derivedTildeEquiv`.

This is `DCAG.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh` with its hypothesis discharged by
`DCAG.DerivedQCoh.essImage_derivedQCohι_of_isDQCoh`, and it is the identification the proof of
Stacks 09VF uses on an affine open. That `M` may be taken to be `RΓ(Spec A, E)` is a further
clause of Stacks 06Z0 and is not asserted here. -/
theorem exists_iso_derivedTildeEquiv_obj_of_isDQCoh :
    let _inst : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
      standardHasDerivedCategorySpecModules A
    ∀ E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf),
      IsDQCoh (R := (Spec A).ringCatSheaf) E →
        ∃ M : DerivedCategory (ModuleCat.{u} A),
          Nonempty ((derivedQCohι A).obj ((derivedTildeEquiv A).functor.obj M) ≅ E) := by
  intro _inst E hE
  exact exists_iso_derivedTilde_of_isDQCoh A (essImage_derivedQCohι_of_isDQCoh A) hE

end Affine

end DCAG.DerivedQCoh

end
