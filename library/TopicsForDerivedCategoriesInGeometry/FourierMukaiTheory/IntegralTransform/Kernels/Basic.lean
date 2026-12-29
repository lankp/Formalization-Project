/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality
public import Preliminaries.DerivedCategories.SingleHomology
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# Kernels over algebraic spaces: the common ingredients of GL26 Lemmas 2.25 and 2.26

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.5,
`sec:funct_on_kernel`: the ingredients of Lemma 2.25 (`lem:funct_on_kernel`,
`FourierMukaiTheory/IntegralTransform/Kernels/Diagonal.lean`) and of Lemma 2.26 (`lem:convolution`,
`FourierMukaiTheory/IntegralTransform/Kernels/Convolution.lean`). Among them are

* the projection map natural in the pulled-back variable (`projNatRight`): for fixed `E ∈ D(X)`, the
  maps `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of Stacks 08IN (AxiomMath's
  `smallEtaleProjectionFormulaMap`) form a natural transformation in `K`
  (`smallEtaleProjectionFormulaMap_naturality_right`);
* the triple fibre product `Y₁ ×_S Y₂ ×_S Y₃`, modelled as `(Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S Y₃)`, and the
  cartesian square exhibiting its projection to `Y₁ ×_S Y₃` as a base change of `Y₂ ⟶ S`
  (`isPullback_triple`).

## Main results

* `DCAG.IntegralTransform.structureObj_eq_structureDerived`: `structureObj X`, the
  structure sheaf over the small étale site of `X`, is AxiomMath's `structureDerived X`, the
  structure sheaf over the small étale ringed topos.

## Implementation notes

The proofs use AxiomMath's `isQuasiCompact_of_isClosedImmersion'` (Stacks 04CG),
`IsQuasiCompact.of_isPullback`, `isQuasiSeparated_of_isPullback` (Stacks 03HF),
`isFlat_isStableUnderBaseChange` (Stacks 03MO), `SheafOfModules.isQuasicoherentOnSite_unit`
(Stacks 03DL (6) for the structure sheaf), `AlgebraicSpaces.isPullback_hom` (Stacks 02X2) and
`DerivedTensorProduct.unitNatIso` (Stacks 0FPT).

## References

* [GL26] Lemmas 2.25 and 2.26.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 03DL, 03HF, 03MO, 03XF, 04CG,
  08IN, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped CategoryTheory.Prod

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The structure sheaf -/

section Structure

variable (X : AlgebraicSpaces B S hS)

/-- `structureObj X`, the structure sheaf over the small étale site of `X`, is AxiomMath's
`structureDerived X`, the structure sheaf over the small étale ringed topos. -/
theorem structureObj_eq_structureDerived : structureObj X = structureDerived X := rfl

/-- The right unit law of `⊗^L` is AxiomMath's `DerivedTensorProduct.unitNatIso`. -/
theorem tensorRightUnitor_eq :
    tensorRightUnitor X = (smallEtaleDerivedTensorProduct B S hS X).unitNatIso :=
  rfl

/-- The left unitor is the braiding followed by the right unitor. -/
theorem tensorLeftUnitor_eq : tensorLeftUnitor X =
    (tensorBraiding X).app (structureObj X) ≪≫ tensorRightUnitor X :=
  rfl

end Structure

/-! ### Permanence of properties of morphisms -/

section Morphisms

variable {X Y : AlgebraicSpaces B S hS}

variable {P X' Y' Z' : AlgebraicSpaces B S hS} {fst : P ⟶ X'} {snd : P ⟶ Y'} {a : X' ⟶ Z'}
  {b : Y' ⟶ Z'}

/-- Flatness is stable under base change (Stacks 03MO, AxiomMath's
`isFlat_isStableUnderBaseChange`). -/
theorem isFlatHom_of_isPullback (sq : IsPullback fst snd a b) (ha : IsFlatHom a) :
    IsFlatHom snd :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq ha

end Morphisms

/-! ### The projection map, natural in the pulled-back variable -/

section Projection

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- **The projection map as a natural transformation in the pulled-back variable**: for fixed
`E ∈ D(X)`, `K ↦ (Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K))` (Stacks 08IN). -/
def projNatRight (E : D B S hS X) :
    (tensor Y).obj ((push f).obj E) ⟶ pull f ⋙ (tensor X).obj E ⋙ push f where
  app K := smallEtaleProjectionFormulaMap B S hS f E K
  naturality _ _ k := smallEtaleProjectionFormulaMap_naturality_right f E k

/-- The transformation `projNatRight f E` at `K` is the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` of the
projection formula. -/
@[simp] lemma projNatRight_app (E : D B S hS X) (K : D B S hS Y) :
    (projNatRight f E).app K = smallEtaleProjectionFormulaMap B S hS f E K := rfl

/-- The projection map of `tensorPullPushData` (natural in the pushed-forward variable) is
invertible at `E ∈ D_qc(X)`, `K ∈ D_qc(Y)` for `f` quasi-compact and quasi-separated
(Stacks 08IN, `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`). -/
theorem isIso_projMap_app (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) {K : D B S hS Y} (hK : Dqc Y K) {E : D B S hS X}
    (hE : Dqc X E) : IsIso (((tensorPullPushData B S hS).projMap f K).app E) :=
  (congrArg IsIso (projMap_app_eq f K E)).mpr
    (isIso_smallEtaleProjectionFormulaMap B S hS f hqc hqs E hE K hK)

end Projection

/-! ### The triple fibre product -/

section Triple

-- Stated in `AlgebraicSpaces B S hS` (not in a general category with pullbacks) so that every
-- `pullback` carries AxiomMath's instance `AlgebraicSpaces.hasPullback`, as in the rest of
-- `DerivedCategoriesAndAlgebraicGeometrySpaces`: two instance paths inside `D(…)` make the kernel
-- unfold derived categories.
variable {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (f₃ : Y₃ ⟶ S')

/-- The two composites from the triple fibre product `(Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S Y₃)` to `S`,
through `Y₁` and through `Y₃`, agree. -/
lemma triple_w :
    (p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂) ≫ f₁ = (p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃) ≫ f₃ := by
  simp only [Category.assoc, pullback.condition]
  rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition]

/-- The projection `p₁₃` of the triple fibre product to `Y₁ ×_S Y₃`, followed by the projection to
`Y₁`, is `p₁₂` followed by the projection to `Y₁`. -/
@[reassoc] lemma p₁₃_fst :
    p₁₃ f₁ f₂ f₃ ≫ pullback.fst f₁ f₃ = p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂ :=
  pullback.lift_fst _ _ _

/-- The projection `p₁₃` of the triple fibre product to `Y₁ ×_S Y₃`, followed by the projection to
`Y₃`, is `p₂₃` followed by the projection to `Y₃`. -/
@[reassoc] lemma p₁₃_snd :
    p₁₃ f₁ f₂ f₃ ≫ pullback.snd f₁ f₃ = p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃ :=
  pullback.lift_snd _ _ _

/-- The defining cartesian square of the triple product: `p₂₃` is the base change of
`Y₁ ×_S Y₂ ⟶ Y₂` along `Y₂ ×_S Y₃ ⟶ Y₂`. -/
lemma isPullback_triple₁ :
    IsPullback (p₁₂ f₁ f₂ f₃) (p₂₃ f₁ f₂ f₃) (pullback.snd f₁ f₂) (pullback.fst f₂ f₃) :=
  IsPullback.of_hasPullback _ _

/-- **`p₁₃` is a base change of `f₂`**: the square with sides `p₁₃`, `Y₁₂₃ ⟶ Y₂`, `f₂` and
`Y₁ ×_S Y₃ ⟶ S` is cartesian, i.e. `Y₁ ×_S Y₂ ×_S Y₃ ≅ Y₂ ×_S (Y₁ ×_S Y₃)`. -/
lemma isPullback_triple :
    IsPullback (p₁₂ f₁ f₂ f₃ ≫ pullback.snd f₁ f₂) (p₁₃ f₁ f₂ f₃) f₂
      (pullback.fst f₁ f₃ ≫ f₁) := by
  refine IsPullback.of_isLimit' ⟨by simp [← pullback.condition]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift
      (pullback.lift (s.snd ≫ pullback.fst f₁ f₃) s.fst (by
        rw [Category.assoc]; exact s.condition.symm))
      (pullback.lift s.fst (s.snd ≫ pullback.snd f₁ f₃) (by
        rw [s.condition, Category.assoc]; exact s.snd ≫= pullback.condition))
      (by simp))
    (fun s ↦ by simp) (fun s ↦ by apply pullback.hom_ext <;> simp) ?_
  intro s m h₁ h₂
  have h₁' : m ≫ p₁₂ f₁ f₂ f₃ ≫ pullback.snd f₁ f₂ = s.fst := by simpa using h₁
  have e₁ : m ≫ p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂ = s.snd ≫ pullback.fst f₁ f₃ := by
    rw [← h₂]; simp
  have e₂ : m ≫ p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃ = s.snd ≫ pullback.snd f₁ f₃ := by
    rw [← h₂]; simp
  have e₃ : m ≫ p₂₃ f₁ f₂ f₃ ≫ pullback.fst f₂ f₃ = s.fst := by
    rw [← h₁', ← pullback.condition]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa using e₁
    · simpa using h₁'
  · apply pullback.hom_ext
    · simpa using e₃
    · simpa using e₂

end Triple

end DCAG.IntegralTransform
