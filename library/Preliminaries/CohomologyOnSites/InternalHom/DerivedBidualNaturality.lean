/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedBidualNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedBidual

/-!
# Naturality of the map to the double derived dual

Let `(C, O)` be a ringed site. The map `K ⟶ (K^∨)^∨` is natural in `K ∈ D(O)`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedBidual_naturality`: this statement.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X)

/-- For `f : K ⟶ K'`, the composition of `f` and `K' ⟶ (K'^∨)^∨` is the composition of `K ⟶ (K^∨)^∨`
and `(f^∨)^∨`. -/
theorem derivedBidual_naturality
    {K K' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (f : K ⟶ K') :
    f ≫ derivedBidual X T K' =
      derivedBidual X T K ≫ ((derivedSheafHomBifunctor X).map
        (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)).op).app
          (derivedStructureSheaf X) := by
  have hl := DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso_naturality X
    T.toRingedSiteDerivedTensorProduct f
  have hl' : f ≫ (DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso X
        T.toRingedSiteDerivedTensorProduct K').inv =
      (DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso X
        T.toRingedSiteDerivedTensorProduct K).inv ≫
        (T.toRingedSiteDerivedTensorProduct.tensor.obj
          (DCAG.DerivedTensor.RingedSite.unitObject X)).map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hs : (T.toRingedSiteDerivedTensorProduct.tensor.obj
        (DCAG.DerivedTensor.RingedSite.unitObject X)).map f ≫
        (T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).app K' =
      (T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).app K ≫
        (T.tensor.obj (((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).obj
          (derivedStructureSheaf X))).map f :=
    (T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).naturality f
  have hev := derivedSheafHomEvaluation_natural X T (derivedInternalHomOfBifunctor X) f
    (𝟙 (derivedStructureSheaf X)) (𝟙 (derivedStructureSheaf X))
  simp only [derivedTensorMap, derivedSheafHomMap,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id,
    op_id] at hev
  exact (CommSq.vert_comp ⟨hl'⟩ (CommSq.vert_comp ⟨hs⟩ ⟨hev⟩)).w

end AlgebraicGeometry.RingedSite
