/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/QuasiProjectiveOverAmpleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import SchemeTheory.CohomologyOfSchemes.BundleTwistVanishing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.NonnegTruncation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.PieceZero
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeChart
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.TensorLargePowers
public import SchemeTheory.MorphismsOfSchemes.Projective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProjectiveBundleProperFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.PropertiesOfSchemes.QcqsLocalization
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence

/-!
# Quasi-projective morphisms over a base with an ample module

## Main results

* `AlgebraicGeometry.isHQuasiProjective_of_exists_isAmple`: a morphism `X ⟶ S` of finite type is
  H-quasi-projective if `X` has an ample invertible module.
* `AlgebraicGeometry.isHQuasiProjective_of_isQuasiProjective`: if `S` has an ample invertible
  module, then a quasi-projective morphism `X ⟶ S` is H-quasi-projective.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DCAG.VeryAmpleTwist

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- Let `f : X ⟶ S` be quasi-projective. If `S` has an ample invertible module, then so does `X`. -/
theorem exists_isAmple_of_isQuasiProjective (f : X ⟶ S) (M : S.Modules)
    [DCAG.Ample.IsInvertibleModule S M] (hM : DCAG.Ample.IsAmple S M)
    (hf : IsQuasiProjective f) :
    ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
      letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.Ample.IsAmple X L := by
  obtain ⟨-, L, hL, hample⟩ := hf
  have : DCAG.Ample.IsInvertibleModule X L := hL
  obtain ⟨n, hn⟩ := DCAG.AmplePullbackDatum.exists_threshold_isAmple f L M
    hample hM
  exact ⟨DCAG.AmplePullbackPart1.tensorPullbackPowModule f L M n, inferInstance, hn n le_rfl⟩

/-- A morphism `X ⟶ S` of finite type is H-quasi-projective if `X` has an ample invertible module.
-/
theorem isHQuasiProjective_of_exists_isAmple (f : X ⟶ S) (hft : LocallyOfFiniteType f)
    (hqc : QuasiCompact f)
    (h : ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
      letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.Ample.IsAmple X L) :
    IsHQuasiProjective f := by
  obtain ⟨L, hL, hample⟩ := h
  have : DCAG.Ample.IsInvertibleModule X L := hL
  have := hft
  exact DCAG.QuasiProjectiveCompactification.isHQuasiProjective_of_isAmple f L hample hqc

/-- A projective morphism is quasi-projective and proper. -/
theorem IsProjective.isQuasiProjective_and_isProper {f : X ⟶ S} (hf : IsProjective f) :
    IsQuasiProjective f ∧ IsProper f :=
  ⟨hf.isQuasiProjective, hf.isProper⟩

/-- Let `f : X ⟶ S` be quasi-projective. If `S` has an ample invertible module, then `f` is
H-quasi-projective ([Stacks, Tag 087S]). -/
@[stacks 087S "part (2)"]
theorem isHQuasiProjective_of_isQuasiProjective (f : X ⟶ S) (M : S.Modules)
    [DCAG.Ample.IsInvertibleModule S M] (hM : DCAG.Ample.IsAmple S M)
    (hf : IsQuasiProjective f) : IsHQuasiProjective f :=
  isHQuasiProjective_of_exists_isAmple f hf.1.1 hf.1.2
    (exists_isAmple_of_isQuasiProjective f M hM hf)

/-- **Stacks Project, Tag 087S, part (1). Over a base carrying an ample invertible module, a
projective morphism is H-projective.**

`AlgebraicGeometry.IsProjective.isQuasiProjective_and_isProper` makes `f` quasi-projective and
proper, from [Stacks, Tag 07RL] and [Stacks, Tag 01WC]; part (2) makes it H-quasi-projective; and
clause (2) of [Stacks, Tag 0BCL] turns H-quasi-projective and proper into H-projective. Nothing is
assumed beyond the source's hypothesis that `M` is an ample invertible module on `S`. -/
@[stacks 087S "part (1)"]
theorem isProjectiveMorphism_of_isProjective
    (f : X ⟶ S) (M : S.Modules) [DCAG.Ample.IsInvertibleModule S M]
    (hM : DCAG.Ample.IsAmple S M) (hf : IsProjective f) : IsProjectiveMorphism f := by
  obtain ⟨hqp, hproper⟩ := hf.isQuasiProjective_and_isProper
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨isHQuasiProjective_of_isQuasiProjective f M hM hqp, hproper⟩

end AlgebraicGeometry
