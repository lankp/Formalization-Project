/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardTensorQCoh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
import Preliminaries.Tags.StacksAttribute

/-!
# [Stacks, Tag 08I9]: `Rf_*Lf^*E` is `E ⊗^𝐋 f_*𝒪_X` for an affine morphism

Let `f : X ⟶ S` be an affine morphism of schemes and let `E` be an object of `D_QCoh(𝒪_S)`.
[Stacks, Tag 08I9] identifies

`Rf_*Lf^*E ≅ E ⊗^𝐋_{𝒪_S} f_*𝒪_X`.

## Main results

* `isDQCoh_singleUnit`: the structure sheaf of a scheme placed in degree zero lies in
  `D_QCoh(𝒪_X)`.
* `isIso_projectionFormulaMap_singleUnit`: the projection-formula morphism of
  [Stacks, Tag 0B53] is invertible at the source complex `𝒪_X[0]`, for a quasi-compact and
  quasi-separated morphism of schemes and every `K` in `D_QCoh(𝒪_S)`.

## How the tag is obtained

`DCAG.Cohomology.DerivedProjectionFormula.derivedPushforwardDerivedPullbackIsoOfIsIso`
already builds the isomorphism from one input: invertibility of the projection-formula morphism
of [Stacks, Tag 0B53] at the source complex `𝒪_X[0]` and an arbitrary target complex.  That is
[Stacks, Tag 08EU] at `E = 𝒪_X[0]`, and [Stacks, Tag 08EU] is proved unconditionally as
`DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh`.  So the two
restrictions that
`Scheme/DerivedCategoriesOfSchemes/PullbackPushforwardTensor.lean` carries —
the ordinary tensor product in place of `⊗^𝐋`, and `E` concentrated in degree zero — are both
lifted here, and no hypothesis beyond the source's is used.

The passage from the derived direct image `Rf_*(𝒪_X[0])` to the ordinary one `(f_*𝒪_X)[0]` is
[Stacks, Tag 01XC] for an affine morphism, available as
`DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso`.

*The order of the tensor factors.*  The source writes `E ⊗^𝐋_{𝒪_S} f_*𝒪_X`; the
projection-formula morphism of [Stacks, Tag 0B53] produces the direct image as the left factor,
so the statements below read `f_*𝒪_X ⊗^𝐋_{𝒪_S} E`.  The derived tensor product of a ringed
space is symmetric, so this is the same statement.

*The model of the derived category.*  `CategoryTheory.HasDerivedCategory.standard`, at priority
`10000`, which is the model of both inputs; the category of modules is spelled
`SheafOfModules (structureSheafRing X.toRingedSpace)` for the same reason.

## References

* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

namespace DCAG.AlgebraicGeometry.AffinePullbackPushforwardTensor

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- **The structure sheaf in degree zero lies in `D_QCoh`.**  Every term of the complex
`𝒪_X[0]` is quasi-coherent — the term in degree `0` is `𝒪_X` and the others vanish — so its
cohomology sheaves are. -/
theorem isDQCoh_singleUnit (Z : Scheme.{u}) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      (singleUnit Z.toRingedSpace) := by
  have : (_root_.SheafOfModules.isQuasicoherent
      (structureSheafRing Z.toRingedSpace)).IsClosedUnderKernels :=
    AlgebraicGeometry.isClosedUnderKernels_isQuasicoherent Z
  have : (_root_.SheafOfModules.isQuasicoherent
      (structureSheafRing Z.toRingedSpace)).IsClosedUnderCokernels :=
    AlgebraicGeometry.isClosedUnderCokernels_isQuasicoherent Z
  have hunit : (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Z
  have hQ : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor
        (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).obj
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)))) :=
    DCAG.DerivedQCoh.isDQCoh_Q_obj (R := structureSheafRing Z.toRingedSpace)
      ((CochainComplex.singleFunctor
        (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).obj
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)))
      (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_singleFunctor_obj_X
        (W := Z) 0 _ hunit)
  exact DCAG.DerivedQCoh.isDQCoh_of_iso (R := structureSheafRing Z.toRingedSpace)
    (((DerivedCategory.singleFunctorIsoCompQ
      (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).app
        (_root_.SheafOfModules.unit
          (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf))).symm) hQ

/-- **[Stacks, Tag 08EU] at the source complex `𝒪_X[0]`.**  For a quasi-compact and
quasi-separated morphism of schemes `f : X ⟶ S` and every `K` in `D_QCoh(𝒪_S)`, the
projection-formula morphism of [Stacks, Tag 0B53]

`Rf_*𝒪_X ⊗^𝐋_{𝒪_S} K ⟶ Rf_*(𝒪_X ⊗^𝐋_{𝒪_X} Lf^*K)`

is an isomorphism.  This is the one input that [Stacks, Tag 08I9] needs. -/
theorem isIso_projectionFormulaMap_singleUnit (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing S.toRingedSpace)))
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing S.toRingedSpace) K) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom (singleUnit X.toRingedSpace) K) :=
  DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh f
    (singleUnit X.toRingedSpace) K (isDQCoh_singleUnit X) hK

end DCAG.AlgebraicGeometry.AffinePullbackPushforwardTensor

end
