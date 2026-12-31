/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DerivedComparison

/-!
# The bounded derived category of coherent modules and `DbCoh`

For a Noetherian algebraic space `X`, the canonical functor from the bounded derived category
`Dᵇ(coh(X))` of the coherent `𝒪_X`-modules to `DbCoh X`, the bounded pseudo-coherent objects of
`D_qc(X)`, is an equivalence.  This is [Lan26g, Lemma 4.7] in the form of `DbCoh`.

## Main definitions

* `DCAG.AlgebraicSpace.cohDerivedBoundedToDbCoh`: the functor `Dᵇ(coh(X)) ⥤ DbCoh X`.

## Main results

* `DCAG.AlgebraicSpace.isEquivalence_cohDerivedBoundedToDbCoh`: it is an equivalence.

## References

* [Lan26g]
* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)

/-- The canonical functor `Dᵇ(coh(X)) ⥤ DbCoh X` for a Noetherian algebraic space `X`: the
functor `cohDerivedBounded X`, with target read through Stacks 08IK
(`dbCoh_iff_of_isNoetherian`). -/
def cohDerivedBoundedToDbCoh :
    DerivedCategory.Bounded (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      (DbCoh X).FullSubcategory :=
  (DbCoh X).lift (cohDerivedBounded X ⋙ ObjectProperty.ι _) fun K ↦
    (dbCoh_iff_of_isNoetherian hX _).2 ((cohDerivedBounded X).obj K).property

/-- For a Noetherian algebraic space `X`, the canonical functor `Dᵇ(coh(X)) ⥤ DbCoh X` is an
equivalence: [Lan26g, Lemma 4.7] (`isEquivalence_cohDerivedBounded`) and Stacks 08IK
(`dbCoh_iff_of_isNoetherian`). -/
theorem isEquivalence_cohDerivedBoundedToDbCoh :
    (cohDerivedBoundedToDbCoh hX).IsEquivalence :=
  have := isEquivalence_cohDerivedBounded hX
  { full.map_surjective f :=
      (cohDerivedBounded X ⋙ ObjectProperty.ι _).map_surjective f.hom |>.imp
        fun _ hg ↦ ObjectProperty.hom_ext _ hg
    faithful.map_injective h :=
      (cohDerivedBounded X ⋙ ObjectProperty.ι _).map_injective (congrArg (fun q ↦ q.hom) h)
    essSurj.mem_essImage K :=
      have ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := cohDerivedBounded X)
        ⟨K.obj, (dbCoh_iff_of_isNoetherian hX _).1 K.property⟩
      ⟨Y, ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso e)⟩⟩ }

end DCAG.AlgebraicSpace
