/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopSingleProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The canonical projection of a bounded-above complex onto its top cohomology

A cochain complex `K` with no terms above degree `d` has a canonical map to the complex with
`Hᵈ(K)` in degree `d` and zero elsewhere: in degree `d` it is the projection
`K.X d ⟶ Hᵈ(K)`, which exists because the differential out of degree `d` is zero, and it
annihilates the differential into degree `d`. This file constructs that map, computes its
effect on `Hᵈ`, and transports both facts along an additive functor and into the derived
category.

Mathlib has the two ingredients and not the map: `HomologicalComplex.mkHomToSingle` builds a
morphism into a single complex out of one component, and
`CochainComplex.exists_iso_single` produces an isomorphism with a single complex — but only for
a complex concentrated in **one** degree, and only as an **existential**. For a complex that is
merely bounded above, the canonical map onto the top cohomology is not named.

## Main results

* `DCAG.TopSingleProjection.singleFunctorIsoCompQh_hom_app` and
  `DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app`: the two
  identifications of the single functor on the derived category, unfolded. Mathlib defines both
  through the `SingleFunctors` bundle and states neither on components, and they are what lets a
  statement written with `DerivedCategory.singleFunctor` meet one written with
  `DerivedCategory.Q` or `DerivedCategory.Qh`.

## Implementation notes

*Every identity here mixes two `rfl`-equal spellings, and that is what dictates the proofs.*
`DerivedCategory.singleFunctor C d` and `CochainComplex.singleFunctor C d ⋙ Q` are definitionally
equal but not interchangeable while a rewrite motive is being formed, so `rw`, `simp only` and
even `Category.assoc` refuse goals that contain both — `Category.assoc` reporting that it *"did
not find an occurrence of the pattern `(?f ≫ ?g) ≫ ?h`"* on a goal which visibly contains one.
Two cures are used throughout and no transparency option is:

* a **declared return type** (`QToSingle`, and the `have`s inside the proofs) fixes the spelling
  of a term before it is composed with anything, which is what makes the composite's implicit
  arguments agree;
* **term mode forms no motive**, so the associativity and unit steps that `rw` refuses go
  through as `Category.assoc`, `Category.comp_id` and `congrArg` applied as terms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category HomologicalComplex

namespace DCAG.TopSingleProjection

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]

section Derived

open DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- **Mathlib's `DerivedCategory.singleFunctorCompHomologyFunctorIso` on components.** It is the
factorization of `Hᵈ` through the derived category at the single complex, followed by
`HomologicalComplex.singleObjHomologySelfIso`. Mathlib builds it by whiskering and states no
component formula; without one, nothing about `Hᵈ` of a single object of the derived category
can be connected to the complex-level statements. -/
theorem singleFunctorCompHomologyFunctorIso_hom_app (M : C) (d : ℤ) :
    (singleFunctorCompHomologyFunctorIso C d).hom.app M =
      (homologyFunctorFactors C d).hom.app ((CochainComplex.singleFunctor C d).obj M) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom := by
  have hα : ((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
      (singleFunctorsPostcompQIso C)).hom.app M = 𝟙 ((singleFunctor C d).obj M) := rfl
  have hA : (homologyFunctor C d).map
        (((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
          (singleFunctorsPostcompQIso C)).hom.app M) =
      𝟙 ((singleFunctor C d ⋙ homologyFunctor C d).obj M) := by
    rw [hα]; exact (homologyFunctor C d).map_id _
  have h1 : (singleFunctorCompHomologyFunctorIso C d).hom.app M =
      (homologyFunctor C d).map
          (((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
            (singleFunctorsPostcompQIso C)).hom.app M) ≫
        𝟙 ((((CochainComplex.singleFunctors C).functor d ⋙ Q) ⋙ homologyFunctor C d).obj M) ≫
          ((homologyFunctorFactors C d).hom.app ((CochainComplex.singleFunctor C d).obj M) ≫
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom) := rfl
  rw [h1, hA]
  exact (id_comp _).trans (id_comp _)

end Derived

end DCAG.TopSingleProjection

end
