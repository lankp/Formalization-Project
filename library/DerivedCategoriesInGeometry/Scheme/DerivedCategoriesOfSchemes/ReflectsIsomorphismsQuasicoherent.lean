/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/ReflectsIsomorphismsQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image along an affine morphism reflects isomorphisms

Let `f : W ⟶ Y` be an affine morphism of schemes.  A morphism of complexes with quasi-coherent
cohomology is invertible in `D(𝒪_W)` if its derived direct image is invertible in `D(𝒪_Y)`
([Stacks, Tag 08I8]).  The derived categories are the standard models.

## Main results

* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isIso_of_isIso_derivedPushforward`: the
  statement above.

## References

* [Stacks Project, Tag 08I8](https://stacks.math.columbia.edu/tag/08I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforwardTExactness

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward_isTriangulated

variable {W Y : Scheme.{u}}

/-- **[Stacks, Tag 08I8].**  Let `f : W ⟶ Y` be an affine morphism of schemes and let
`α : E ⟶ F` be a morphism of `D(𝒪_W)` between complexes whose cohomology sheaves are
quasi-coherent.  If the derived direct image `Rf_*α` is invertible in `D(𝒪_Y)`, then `α` is
invertible. -/
@[stacks 08I8]
theorem isIso_of_isIso_derivedPushforward (f : W ⟶ Y) [IsAffineHom f]
    {E F : DerivedCategory W.Modules}
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor W.Modules i).obj E).IsQuasicoherent)
    (hF : ∀ i : ℤ, ((DerivedCategory.homologyFunctor W.Modules i).obj F).IsQuasicoherent)
    (α : E ⟶ F)
    (h : IsIso ((derivedPushforward f.toLRSHom.toShHom).map α)) : IsIso α := by
  have : (DerivedCategoryB.derivedCategoryB (A := W.Modules)
      (SheafOfModules.isQuasicoherent W.ringCatSheaf)).IsTriangulated :=
    DerivedCategoryB.derivedCategoryB_isTriangulated _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre W)
  obtain ⟨C, hC, b, c, hT⟩ := ObjectProperty.distinguished_cocone_triangle
    (P := DerivedCategoryB.derivedCategoryB (A := W.Modules)
      (SheafOfModules.isQuasicoherent W.ringCatSheaf)) α hE hF
  have hTd := (derivedPushforward f.toLRSHom.toShHom).map_distinguished _ hT
  have hz : IsZero ((derivedPushforward f.toLRSHom.toShHom).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ hTd).2 h
  have hzC : IsZero C := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro n
    refine (isZero_homology_derivedPushforward_iff f C (fun i ↦ hC i) n).1 ?_
    exact Functor.map_isZero (DerivedCategory.homologyFunctor Y.Modules n) hz
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hzC

end DCAG.AlgebraicGeometry.AffinePushforwardTExactness

end
