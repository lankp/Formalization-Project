/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveBundleProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.FiniteTypeConditions
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.DegreeOneGeneration
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.ProjectiveBundleProperFiniteType.Basic

/-!
# Finiteness of the symmetric algebra of a module of finite type

Let `E` be a quasi-coherent module on a scheme. The part of degree `0` of its symmetric algebra is
the structure sheaf. If `E` is of finite type, then the symmetric algebra is of finite type over its
part of degree `0` on every affine open.

## Main results

* `DCAG.RelativeProj.isDegreeZeroFiniteType_symmetricSituationOfQuasicoherent`: the part of degree
  `0` is of finite type.
* `DCAG.RelativeProj.isFiniteTypeOverDegreeZero_symmetricSituationOfQuasicoherent`: the symmetric
  algebra is of finite type over it.

## References

* [Stacks Project, Tag 084I](https://stacks.math.columbia.edu/tag/084I)
* [Stacks Project, Tag 0ERT](https://stacks.math.columbia.edu/tag/0ERT)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable (X : Scheme.{u}) (E : X.Modules) [E.IsQuasicoherent]

/-- The part of degree `0` of the symmetric algebra of a quasi-coherent module is of finite type
over the structure sheaf. -/
theorem isDegreeZeroFiniteType_symmetricSituationOfQuasicoherent :
    (symmetricSituationOfQuasicoherent X E).IsDegreeZeroFiniteType := fun U _ ↦ by
  have := isIso_sectionRingZeroMap_symmetricSituationOfQuasicoherent X E U
  exact RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso
      (Situation.sectionRingZeroMap (symmetricSituationOfQuasicoherent X E) U)).2

/-- The symmetric algebra of a quasi-coherent module of finite type is of finite type over its part
of degree `0`. -/
theorem isFiniteTypeOverDegreeZero_symmetricSituationOfQuasicoherent [E.IsFiniteType] :
    (symmetricSituationOfQuasicoherent X E).IsFiniteTypeOverDegreeZero := fun U hU ↦ by
  obtain ⟨g, hg⟩ := exists_finset_span_sectionPieces_one X E U
    (AlgebraicGeometry.SheafOfModules.exists_finset_span_of_isFiniteType E U hU)
  exact (symmetricSituationOfQuasicoherent X E).finiteType_sectionRing_of_adjoin_eq_top U
    (adjoin_sectionRingGrading_one_eq_top_symmetricSituationOfQuasicoherent X E U hU) g hg

end DCAG.RelativeProj

end
