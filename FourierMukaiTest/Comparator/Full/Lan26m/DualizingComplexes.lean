/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Defs
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.Coherent.Supported.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
import FourierMukai.AlgebraicSpace.FieldSpaceRingHom.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.AlgebraicSpace.ZariskiSite.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.DirectImageLocalization.AcyclicChain.Defs
import FourierMukai.DirectImageLocalization.BaseIdeal.Defs
import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.DirectImageLocalization.Koszul.Defs
import FourierMukai.DirectImageLocalization.Limits.Defs
import FourierMukai.DirectImageLocalization.Linear.Defs
import FourierMukai.DirectImageLocalization.LocalReduction.Defs
import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense.Defs
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyBig.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.KummerCover.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LogResolution.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.Toric.Space.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingSheafProductFactor
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.ShriekComposition
import StacksFrontier.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.FiniteTwistedInverseImage
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekEtale
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupPropernessAndStrictTransformImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealOrderIso
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageFiltration
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.FormalFunctionsGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackCompositionPullbackData
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSingleCounit
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import StacksFrontier.CategoryTheory.Triangulated.Quotient
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.RingTheory.Dualizing.Complex
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import StacksFrontier.RingTheory.Regular.RegularRingHom
import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.DualizingComplexStalk
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.RingTheory.Dualizing.RegularLocal

/-!
# The solution of the third-tier comparator for [Lan26m]: dualizing complexes

The statements of `Preprints/Full/Lan26m.lean` on dualizing complexes (Reminder 9.7),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: dualizing complexes -/

section DualizingComplexes

open Stacks.Duality

section

attribute [local instance] HasDerivedCategory.standard

/-- **Reminder 9.7 (1)**, by
`Stacks.Duality.exists_isInvertibleModule_tensor_iso_of_isDualizingComplex`. -/
theorem remind_vanishing_dualizing_complexes_uniqueness {W : Scheme.{u}} [IsLocallyNoetherian W]
    [ConnectedSpace W] (K K' : DerivedCategory W.Modules)
    (hK : Stacks.Duality.IsDualizingComplex K) (hK' : Stacks.Duality.IsDualizingComplex K') :
    letI := Scheme.Modules.derivedMonoidal W
    ∃ (m : ℤ) (ℒ : W.Modules), Stacks.SheafOfModules.Tensor.IsInvertibleModule W.sheaf ℒ ∧
      Nonempty (K' ≅ MonoidalCategory.tensorObj K
        ((DerivedCategory.singleFunctor W.Modules m).obj ℒ)) :=
  exists_isInvertibleModule_tensor_iso_of_isDualizingComplex K K' hK hK'

/-- **Reminder 9.7 (1)**, by `Stacks.Duality.IsDualizingComplex.stalk`. -/
theorem remind_vanishing_dualizing_complexes_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : Stacks.Duality.IsDualizingComplex K) (x : X) :
    Dualizing.IsDualizingComplex ((modulesStalkFunctor x).mapDerivedCategory.obj K) :=
  hK.stalk x

/-- **Reminder 9.7 (1)**, by
`Dualizing.IsDualizingComplex.exists_iso_single_of_isRegularLocalRing`. -/
theorem remind_vanishing_dualizing_complexes_regular_local_rings {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : Dualizing.IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj
      (ModuleCat.of A A)) :=
  hK.exists_iso_single_of_isRegularLocalRing

end

section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]

/-- **Reminder 9.7 (1)**, by `Stacks.Duality.isDualizingComplex_upperShriek_ftsHomToBase`. -/
theorem remind_vanishing_dualizing_complexes_shriek (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] (j : CompactificationOf (Over.mk g))
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((upperShriek (ftsHomToBase g) j).obj K).obj :=
  isDualizingComplex_upperShriek_ftsHomToBase g j K hK

/-- **Reminder 9.7 (1)**, by `Stacks.Duality.isDualizingComplex_properShriek`. -/
theorem remind_vanishing_dualizing_complexes_shriek_proper [AlgebraicGeometry.IsNoetherian Y]
    (g : Y ⟶ W) [IsProper g] (K : quasiCoherentDerivedCategory W)
    (hK : IsDualizingComplex K.obj) : IsDualizingComplex ((properShriek g).obj K).obj :=
  isDualizingComplex_properShriek g K hK

/-- **Reminder 9.7 (1)**, by `Stacks.Duality.nonempty_upperShriek_iso_pullback_of_etale`. -/
theorem remind_vanishing_dualizing_complexes_etale (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] [Etale g] (j : CompactificationOf (Over.mk g)) :
    Nonempty ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        upperShriek (ftsHomToBase g) j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        quasiCoherentDerivedPullback' g) :=
  nonempty_upperShriek_iso_pullback_of_etale g j

/-- **Reminder 9.7 (1)**, by `Stacks.Duality.nonempty_upperShriek_comp_iso`. -/
theorem remind_vanishing_dualizing_complexes_composition {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y' Y Z : FTS S} (f : Y' ⟶ Y) (g : Y ⟶ Z)
    (k : CompactificationOf (Over.mk (f ≫ g).left)) (j : CompactificationOf (Over.mk f.left))
    (i : CompactificationOf (Over.mk g.left)) :
    Nonempty (compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j) :=
  nonempty_upperShriek_comp_iso f g k j i

end

end DualizingComplexes

end

end Lan26m
