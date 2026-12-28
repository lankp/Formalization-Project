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
import FourierMukai.DirectImageLocalization.CompletedHenselization
import FourierMukai.DirectImageLocalization.Completion
import FourierMukai.DirectImageLocalization.HenselianBase
import FourierMukai.DirectImageLocalization.LocalReduction.Basic
import FourierMukai.DirectImageLocalization.UnitTensor

/-!
# The solution of the third-tier comparator for [Lan26m]: completion and henselizations

The statements of `Preprints/Full/Lan26m.lean` on the passage to the completion and to the strict
henselization (Section 5), proved from the library's tagged theorems.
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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

variable {Y' : AlgebraicSpaces B S hS} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {T T' : BigFppfOver B S hS} {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')} {c : T' ⟶ T}
  {f : Y ⟶ Space.yonedaSpace B S hS T} {x : Pts (Space.yonedaSpace B S hS T)}
  {x' : Pts (Space.yonedaSpace B S hS T')}

/-- **Lemma 5.1**, by
`FourierMukai.DirectImageLocalization.exists_iso_unit_app_eq`. -/
theorem lem_completion_unit_tensor (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ σ : tensorObj ((push g).obj (structureObj Y')) E ≅ (push g).obj ((pull g).obj E),
      (pullPushAdj g).unit.app E = (tensorLeftUnitor Y).inv.app E ≫
        ((tensor Y).map (structureUnit g)).app E ≫ σ.hom :=
  exists_iso_unit_app_eq g hqc hqs hE

/-- **Lemma 5.1**, by
`FourierMukai.DirectImageLocalization.exists_distinguished_unit_app_tensorObj`. -/
theorem lem_completion_unit_tensor_cones (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {K : D B S hS Y}
    {k : (push g).obj (structureObj Y') ⟶ K} {d : K ⟶ (structureObj Y)⟦(1 : ℤ)⟧}
    (hK : Triangle.mk (structureUnit g) k d ∈ distTriang _) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ (b : (push g).obj ((pull g).obj E) ⟶ tensorObj K E) (c : tensorObj K E ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((pullPushAdj g).unit.app E) b c ∈ distTriang _ :=
  exists_distinguished_unit_app_tensorObj g hqc hqs hK hE

/-- **Lemma 5.1**, by
`FourierMukai.DirectImageLocalization.isSplitMono_unit_app`. -/
theorem lem_completion_unit_tensor_left_inverses (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) (h : IsSplitMono (structureUnit g)) {E : D B S hS Y}
    (hE : Dqc Y E) : IsSplitMono ((pullPushAdj g).unit.app E) :=
  isSplitMono_unit_app g hqc hqs h hE

/-- **Lemma 5.2 (1)**, by
`FourierMukai.DirectImageLocalization.isProperHom_snd_and_preimage_eq`. -/
theorem lem_completion_flat_local_proper [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'} =
        ptsMap (pullback.fst f (representedSpaceMap B S hS c)) ⁻¹' (ptsMap f ⁻¹' {x}) :=
  isProperHom_snd_and_preimage_eq hc hR hf hx hx'

/-- **Lemma 5.2 (1)**, by
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.pullback_snd_of_flat`. -/
theorem lem_completion_flat_local_proper_unit [Module.Flat R R'] (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) :=
  h.pullback_snd_of_flat hc hf

/-- **Lemma 5.2 (2)**, by
`FourierMukai.DirectImageLocalization.dbCohSupported_le_inverseImage_pull_fst`. -/
theorem lem_completion_flat_local_pullback_supports [IsLocalRing R] [IsLocalRing R']
    [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    DbCohSupported Y (ptsMap f ⁻¹' {x}) ≤
      (DbCohSupported (pullback f (representedSpaceMap B S hS c))
        (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})).inverseImage
          (pull (pullback.fst f (representedSpaceMap B S hS c))) :=
  dbCohSupported_le_inverseImage_pull_fst hc hR hf hx hx'

/-- **Lemma 5.2 (2)**, by
`FourierMukai.DirectImageLocalization.exists_push_comp_pull_iso`. -/
theorem lem_completion_flat_local_pullback [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    ∃ φ : (Dqc Y).ι ⋙ push f ⋙ pull (representedSpaceMap B S hS c) ≅
        (Dqc Y).ι ⋙ pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
          push (pullback.snd f (representedSpaceMap B S hS c)),
      ∀ E, φ.hom.app E = smallEtaleDerivedModuleBaseChangeMap B S hS f
        (representedSpaceMap B S hS c) _ _ pullback.condition E.obj :=
  exists_push_comp_pull_iso hc hf

/-- **Lemma 5.2 (2)**, by
`FourierMukai.DirectImageLocalization.isZero_push_pull_and_map_eq_zero`. -/
theorem lem_completion_flat_local_pullback_kernel [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    (∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) →
      IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj E))) ∧
    ∀ (E F : D B S hS Y) (α : E ⟶ F), Dqc Y E → Dqc Y F → (push f).map α = 0 →
      (push (pullback.snd f (representedSpaceMap B S hS c))).map
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).map α) = 0 :=
  isZero_push_pull_and_map_eq_zero hc hf

/-- **Lemma 5.2 (3)**, by
`FourierMukai.DirectImageLocalization.supp_subset_and_isZero_push_of_pull`. -/
theorem lem_completion_flat_local_descent [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') {C : D B S hS Y} (hC : Dqc Y C)
    (hs : supp _ ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C) ⊆
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})
    (h : IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
      ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C))) :
    supp Y C ⊆ ptsMap f ⁻¹' {x} ∧ IsZero ((push f).obj C) :=
  supp_subset_and_isZero_push_of_pull hc hR hf hx hx' hC hs h

/-- **Reminder 5.3**, by
`AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq`. -/
theorem remind_completion_completion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) ∧
      Module.Flat R (AdicCompletion (maximalIdeal R) R) ∧
      (maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      Function.Bijective (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
  AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq R

/-- **Proposition 5.4 (1)**, by
`FourierMukai.DirectImageLocalization.isEquivalenceOn_pull_adicCompletion`. -/
theorem prop_completion_equivalence [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsEquivalenceOn (DbCohSupported Y (ptsMap f ⁻¹' {x}))
        (DbCohSupported (pullback f (representedSpaceMap B S hS c))
          (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'}))
        (pull (pullback.fst f (representedSpaceMap B S hS c))) ∧
      IsEquivalenceOn (DbCohSupported (Space.yonedaSpace B S hS T) {x})
        (DbCohSupported (Space.yonedaSpace B S hS T') {x'})
        (pull (representedSpaceMap B S hS c)) ∧
      Nonempty ((DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙ push f ⋙
          pull (representedSpaceMap B S hS c) ≅
        (DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙
          pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
            push (pullback.snd f (representedSpaceMap B S hS c))) :=
  isEquivalenceOn_pull_adicCompletion hc hf hx hx'

/-- **Proposition 5.4 (2)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_iff_adicCompletion`. -/
theorem prop_completion_ff [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      ((quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful ↔
        (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :=
  full_and_faithful_quotientPush_iff_adicCompletion h hc hf hT hT' hp hx hx'

/-- **Lemma 5.5**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_isHenselization`. -/
theorem lem_completion_henselian {A H : Type u} [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [CommRing H] [IsLocalRing H] [Algebra A H]
    (K : Type u) [Field K] [Algebra (ResidueField A) K] [IsSepClosure (ResidueField A) K]
    [IsHenselization A K H] {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)}
    {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of H)}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A H)))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful :=
  full_and_faithful_quotientPush_of_isHenselization K hc hf h hT hT' hp hx hx' hΦ

/-- **Theorem 5.6 (1)**, by
`isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization`. -/
theorem thm_residue_proper [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianSpace (Space.yonedaSpace B S hS T') ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      (IsRegularSpace Y → IsRegularSpace (pullback f (representedSpaceMap B S hS c))) :=
  isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization K hc hf h

/-- **Theorem 5.6 (2)**, by
`full_and_faithful_quotientPush_of_completion_strictHenselization`. -/
theorem thm_residue_ff [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful :=
  full_and_faithful_quotientPush_of_completion_strictHenselization K hc hf h hT hT' hp hx hx' hΦ

/-- **Remark 5.8**, by
`FourierMukai.DirectImageLocalization.HasFullyFaithfulDirectImages.of_ringEquiv`. -/
theorem rem_ff_supported_isomorphism_ff {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasFullyFaithfulDirectImages B S hS A) :
    HasFullyFaithfulDirectImages B S hS A' :=
  h.of_ringEquiv E

/-- **Remark 5.8**, by
`FourierMukai.DirectImageLocalization.HasEquivalenceDirectImages.of_ringEquiv`. -/
theorem rem_ff_supported_isomorphism_eq {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasEquivalenceDirectImages B S hS A) :
    HasEquivalenceDirectImages B S hS A' :=
  h.of_ringEquiv E

/-- **Proposition 5.9 (1)**, by
`FourierMukai.DirectImageLocalization.hasEquivalenceDirectImages_of_isRegularLocalRing`. -/
theorem prop_local_reduction_regular (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    HasEquivalenceDirectImages B S hS A :=
  hasEquivalenceDirectImages_of_isRegularLocalRing A

/-- **Proposition 5.9 (2)**, by
`HasFullyFaithfulDirectImages.of_completion_strictHenselization`. -/
theorem prop_local_reduction_complete [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    (h : HasFullyFaithfulDirectImages B S hS (AdicCompletion (maximalIdeal A) A)) :
    HasFullyFaithfulDirectImages B S hS R :=
  .of_completion_strictHenselization K h

end

end Lan26m
