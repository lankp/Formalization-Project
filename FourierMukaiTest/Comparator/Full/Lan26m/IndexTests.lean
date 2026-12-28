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
import FourierMukai.AlgebraicSpace.Coherent.NilpotentFiltration
import FourierMukai.AlgebraicSpace.EulerCharacteristic.IndexOne
import FourierMukai.DirectImageLocalization.FibreIndex
import FourierMukai.DirectImageLocalization.IndexTests

/-!
# The solution of the third-tier comparator for [Lan26m]: fibres of index one

The statements of `Preprints/Full/Lan26m.lean` on coherent modules supported on a closed subspace
and on fibres of index one (Lemmas A.9 and A.10, Proposition A.11), proved from the library's tagged
theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory IsLocalRing
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.DirectImageLocalization
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform
open FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open AlgebraicGeometry.BigFppfOver

variable {V W X Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}

/-- **Lemma A.9**, by
`FourierMukai.AlgebraicSpace.exists_filtration_of_supportOfSheaf_subset`. -/
theorem lem_appendix_generation_nilpotent (hV : IsNoetherianSpace V) (ι : W ⟶ V)
    (hι : IsClosedImmersion B S hS ι.hom) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : IsCoherent B S hS V.1 V.2 F)
    (hs : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj F) ⊆ Set.range (ptsMap ι)) :
    ∃ n : ℕ, 1 ≤ n ∧ idealPowSubmodule (kernelIdealSheaf B S hS ι) n F = ⊥ ∧
      ∃ (Fil : ℕ → F.Submodule) (hFil : ∀ j, Fil (j + 1) ≤ Fil j), Fil 0 = ⊤ ∧ Fil n = ⊥ ∧
        ∀ j, IsCoherent B S hS V.1 V.2 (Fil j).toSheafOfModules ∧
          ∃ G : Space.Modules.{u, u} B S hS W.1 W.2, IsCoherent B S hS W.1 W.2 G ∧
            Nonempty (cokernel (Stacks.SheafOfModules.Submodule.homOfLE (hFil j)) ≅
              (modulePushforward B S hS ι).obj G) :=
  exists_filtration_of_supportOfSheaf_subset hV ι hι hF hs

/-- **Lemma A.10**, by
`FourierMukai.DirectImageLocalization.hasFibreIndexOne_of_iso_residueField`. -/
theorem lem_length [IsAffine ((toScheme B S hS).obj U)]
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] (g : V ⟶ Affine.space U)
    (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g) {x : Pts (Affine.space U)}
    (hx : IsClosedPt x)
    (h : ∃ E : D B S hS V, DbCohSupported V (ptsMap g ⁻¹' {x}) E ∧
      Nonempty ((Affine.derivedGlobalSections U g).obj E ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
          (IsLocalRing.ResidueField Γ((toScheme B S hS).obj U, ⊤))))) :
    HasFibreIndexOne g x :=
  hasFibreIndexOne_of_iso_residueField g hU hg hx h

/-- **Proposition A.11 (a)**, by
`FourierMukai.DirectImageLocalization.hasFibreIndexOne_of_isAlgClosed`. -/
theorem prop_index_tests_closed {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {x : Pts X} {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom]
    [IsAlgClosed r.carrier] : HasFibreIndexOne f x :=
  hasFibreIndexOne_of_isAlgClosed h hf hr

/-- **Proposition A.11 (a)**, by
`FourierMukai.AlgebraicSpace.isAlgClosed_carrier_of_isClosedPt`. -/
theorem prop_index_tests_closed_example {k : Type u} [Field k] [IsAlgClosed k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} (hX : IsNoetherianSpace X)
    {g : X ⟶ fieldSpace hS hk σ} (hg : IsLocallyOfFiniteType B S hS g.hom) {x : Pts X}
    (hx : IsClosedPt x) {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] :
    IsAlgClosed r.carrier :=
  isAlgClosed_carrier_of_isClosedPt hX hg hx hr

/-- **Proposition A.11 (b)**, by
`FourierMukai.DirectImageLocalization.hasFibreIndexOne_of_dimension_le_two`. -/
theorem prop_index_tests_dim {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} {r : Representative X} (hr : r.Represents x)
    (h2 : dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 ≤ 2) :
    HasFibreIndexOne f x :=
  hasFibreIndexOne_of_dimension_le_two hX hf h hr h2

/-- **Proposition A.11 (c)**, by
`FourierMukai.DirectImageLocalization.hasFibreIndexOne_of_isRegularAt`. -/
theorem prop_index_tests_regular {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} (hx : IsRegularAt B S hS X.1 x) :
    HasFibreIndexOne f x :=
  hasFibreIndexOne_of_isRegularAt hX hf h hx

end

end Lan26m
