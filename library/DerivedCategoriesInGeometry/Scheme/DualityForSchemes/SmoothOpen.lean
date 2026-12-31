/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Different.TheDifferent.SmoothFormula
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedTensorShiftedInverse
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FundamentalClassDeterminantDual
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint.Immersion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonPerfectProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Rigidity
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.DefiningIdealConormalBridge
public import SchemeTheory.MorphismsOfSchemes.ConormalSequenceSplit.ShortExact
public import SchemeTheory.MorphismsOfSchemes.Differentials.EtaleNaturalIso
public import SchemeTheory.Schemes.GraphSection

/-!
# The relative dualizing complex on a smooth open subset

Let `S` be a Noetherian scheme and `f : Z ⟶ S` a proper flat morphism, and let `h : V ⟶ Z` be an
open immersion such that `h ≫ f` is smooth of relative dimension `d`.  The restriction to `V` of the
relative dualizing complex `a(𝒪_S)` is `∧^d Ω_{Z/S}[d]`.  For `V = Z` this is
[Stacks, Tag 0BRT].

The proof is that of the case `V = Z`, with the diagonal replaced by the graph `γ : V ⟶ V ×_S Z` of
`h`.  It is a section of the first projection, and a Koszul-regular immersion since the second
projection is smooth.  With `c` the right adjoint of `Rγ_*`, flat base change gives
`c(Lpr₂^* a(𝒪_S)) ≅ 𝒪_V` ([Stacks, Tag 0AAB]), and one has `c(K) ≅ Lγ^*K ⊗ᴸ c(𝒪)`
([Stacks, Tag 0A9U]) and `c(𝒪) ≅ ∧^d 𝒩_γ[-d]` ([Stacks, Tag 0BR0]).  The conormal sheaf of the
section `γ` is `γ^* Ω_{(V ×_S Z)/V} ≅ h^* Ω_{Z/S}` ([Stacks, Tag 0474]).

## Main definitions

* `DCAG.Duality.conormalSheafGraphIso`: the conormal sheaf of the graph of `h` is `h^* Ω_{Z/S}`.
* `DCAG.Duality.derivedPullbackRelativeDualizingComplexIso`: the restriction of `a(𝒪_S)` to `V`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0474, 0A9U, 0AAB, 0BR0, 0BRT.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom DCAG.AlgebraicGeometry.RegularIdealSheaf

-- The files of AxiomMath on the twisted inverse image use this locally small derived category.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace DCAG.Duality

section Cancellation

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsImmersion i] (d : ℕ)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf)
    (DCAG.Conormal.conormalSheaf i) d]

/-- The determinant pairing `∧^d 𝒩 ⊗ ∧^d 𝒞 ≅ 𝒪_X` of the normal and the conormal sheaf of an
immersion whose conormal sheaf `𝒞` is locally free of rank `d`. -/
def exteriorPowerNormalTensorConormalIso :
    Scheme.Modules.tensorObjRingedSpace X
        (Scheme.Modules.exteriorPower (DCAG.Divisors.normalSheaf i) d)
        (Scheme.Modules.exteriorPower (DCAG.Conormal.conormalSheaf i) d) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf)
      (DCAG.Conormal.conormalSheaf i) d := ‹_›
  @asIso _ _ _ _ (detDualPairing (X := X) (Osharp := X.sheaf)
    (_root_.SheafOfModules.algebras _ (DCAG.Duality.dualMod (X := X) (Osharp := X.sheaf)
      (DCAG.Conormal.conormalSheaf i)))
    (_root_.SheafOfModules.algebras _ (DCAG.Conormal.conormalSheaf i)) d)
    (isIso_detDualPairing _ _ d)

/-- If the conormal sheaf `𝒞` of an immersion is locally free of rank `d`, with dual `𝒩`, then an
object `ω` with `ω ⊗ᴸ ∧^d 𝒩[-d] ≅ 𝒪_X` is `∧^d 𝒞[d]`. -/
def isoSingleFunctorExteriorPowerConormalOfDerivedTensorIso (ω : DerivedCategory X.Modules)
    (h : ((derivedTensor X).obj ω).obj ((DerivedCategory.singleFunctor X.Modules d).obj
        (Scheme.Modules.exteriorPower (DCAG.Divisors.normalSheaf i) d)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :
    ω ≅ (DerivedCategory.singleFunctor X.Modules (-d)).obj
      (Scheme.Modules.exteriorPower (DCAG.Conormal.conormalSheaf i) d) :=
  have hrank : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Modules.exteriorPower (DCAG.Conormal.conormalSheaf i) d) 1 := by
    simpa only [Nat.choose_self] using
      Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower _ d d
  isoSingleFunctorOfDerivedTensorIso ω _ _
    ⟨(AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
      (hM := hrank)).exists_isFiniteLocallyFreeData⟩
    (exteriorPowerNormalTensorConormalIso i d) d h

end Cancellation

variable {V Z S : Scheme.{u}} (h : V ⟶ Z) (f : Z ⟶ S)

instance isImmersion_graphSection : IsImmersion (h.graphSection f rfl) :=
  DCAG.ConormalSequenceSplit.isImmersion_of_section _ _ (h.graphSection_fst f rfl)

/-- The conormal sheaf of the graph of `h : V ⟶ Z` over `S` is `h^* Ω_{Z/S}`
([Stacks, Tag 0474] and base change of differentials, [Stacks, Tag 01V0]). -/
def conormalSheafGraphIso :
    (DCAG.Conormal.conormalSheaf (h.graphSection f rfl) : V.Modules) ≅
      (Scheme.Modules.pullback h).obj (relativeDifferentials f) :=
  haveI := DCAG.ConormalSequenceSplit.isIso_conormalDifferential_of_section
    (pullback.fst (h ≫ f) f) (h.graphSection f rfl) (h.graphSection_fst f rfl)
  haveI := isIso_relativeDifferentialsMap_of_isPullback (pullback.snd (h ≫ f) f)
    (pullback.fst (h ≫ f) f) f (h ≫ f) (IsPullback.of_hasPullback (h ≫ f) f).flip
  (DCAG.Conormal.DefiningIdealBridge.conormalSheafBridge (h.graphSection f rfl)).symm ≪≫
    asIso (DCAG.ConormalSequenceRight.conormalDifferential (h.graphSection f rfl)
      (pullback.fst (h ≫ f) f)) ≪≫
    (Scheme.Modules.pullback (h.graphSection f rfl)).mapIso
      (asIso (relativeDifferentialsMap (pullback.snd (h ≫ f) f) f (pullback.fst (h ≫ f) f) (h ≫ f)
        (IsPullback.of_hasPullback (h ≫ f) f).flip.w)).symm ≪≫
    (Scheme.Modules.pullbackComp (h.graphSection f rfl) (pullback.snd (h ≫ f) f)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (h.graphSection_snd f rfl)).app _

/-- If `h` is an open immersion and `h ≫ f` is smooth of relative dimension `d`, then the conormal
sheaf of the graph of `h` is locally free of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_conormalSheaf_graphSection [IsOpenImmersion h] (d : ℕ)
    [SmoothOfRelativeDimension d (h ≫ f)] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := V.ringCatSheaf)
      (DCAG.Conormal.conormalSheaf (h.graphSection f rfl)) d :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (conormalSheafGraphIso h f ≪≫ etaleRelativeDifferentialsIso h f (h ≫ f) rfl).symm
    (DCAG.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials (h ≫ f) d)

/-- The graph of `h : V ⟶ Z` over `S` is proper if `f : Z ⟶ S` is proper. -/
theorem isProper_graphSection [IsProper f] : IsProper (h.graphSection f rfl) :=
  haveI : IsProper (h.graphSection f rfl ≫ pullback.fst (h ≫ f) f) := by
    rw [Scheme.Hom.graphSection_fst]; infer_instance
  IsProper.of_comp _ (pullback.fst (h ≫ f) f)

/-- `Lγ^* Lpr₂^* ≅ Lh^*` for the graph `γ` of `h` and the second projection of `V ×_S Z`. -/
def derivedPullbackGraphSectionIso :
    derivedPullback (pullback.snd (h ≫ f) f) ⋙ derivedPullback (h.graphSection f rfl) ≅
      derivedPullback h :=
  derivedPullbackCompIso (h.graphSection f rfl) (pullback.snd (h ≫ f) f) ≪≫
    eqToIso (congrArg derivedPullback (h.graphSection_snd f rfl))

/-- The twisted inverse image along the graph of `h` of the pullback of the relative dualizing
complex is the structure sheaf of `V`. -/
def twistedInverseImageGraphIso [IsNoetherian S] [IsNoetherian Z] [IsNoetherian V] [IsProper f]
    [Flat f] [IsProper (h.graphSection f rfl)] :
    (twistedInverseImage (h.graphSection f rfl)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
      ((quasiCoherentDerivedPullback' (pullback.snd (h ≫ f) f)).obj
        ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
          (DerivedPushforward.derivedStructureSheaf S))) ≅
      DerivedPushforward.derivedStructureSheaf V :=
  let p := pullback.fst (h ≫ f) f
  let γ := h.graphSection f rfl
  (twistedInverseImage γ (isQuasicoherent_homology_derivedPushforward_of_qcqs γ)).mapIso
      (pullbackTwistedInverseImageIsoOfFlat (IsPullback.of_hasPullback (h ≫ f) f).flip
          (DerivedPushforward.derivedStructureSheaf S) ≪≫
        (twistedInverseImage p _).mapIso
          (ObjectProperty.isoMk _ (derivedPullbackStructureSheafIso (h ≫ f)) :
            (quasiCoherentDerivedPullback' (h ≫ f)).obj
                (DerivedPushforward.derivedStructureSheaf S) ≅
              DerivedPushforward.derivedStructureSheaf V)) ≪≫
    (twistedInverseImageCompIsoOfCompEqId γ p (h.graphSection_fst f rfl)).app _

/-- **The relative dualizing complex on a smooth open subset.**  Let `S` be a Noetherian scheme,
`f : Z ⟶ S` a proper flat morphism and `h : V ⟶ Z` an open immersion such that `h ≫ f` is smooth of
relative dimension `d`.  Then the restriction to `V` of the relative dualizing complex `a(𝒪_S)` is
`∧^d Ω_{Z/S}[d]`. -/
def derivedPullbackRelativeDualizingComplexIso [IsNoetherian S] [IsProper f] [Flat f]
    [IsOpenImmersion h] (d : ℕ) [SmoothOfRelativeDimension d (h ≫ f)] :
    haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated f
    (derivedPullback h).obj
        ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
          (DerivedPushforward.derivedStructureSheaf S)).obj ≅
      (DerivedCategory.singleFunctor V.Modules (-d)).obj
        ((Scheme.Modules.pullback h).obj
          (Scheme.Modules.exteriorPower (relativeDifferentials f) d)) :=
  haveI : IsNoetherian Z := isNoetherian_of_isProper f
  haveI : IsNoetherian V := isNoetherian_of_isOpenImmersion h
  let p := pullback.fst (h ≫ f) f
  let q := pullback.snd (h ≫ f) f
  let γ := h.graphSection f rfl
  haveI : IsNoetherian (pullback (h ≫ f) f : Scheme.{u}) := isNoetherian_of_isProper p
  haveI : Smooth (h ≫ f) := SmoothOfRelativeDimension.smooth d (h ≫ f)
  haveI : IsProper γ := isProper_graphSection h f
  haveI : Smooth (γ ≫ q) := by rw [Scheme.Hom.graphSection_snd]; infer_instance
  have hK : IsKoszulRegularImmersion γ := isKoszulRegularImmersion_of_isRegularImmersion _
    (DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth γ q)
  haveI : Perfect γ := perfect_of_isKoszulRegularImmersion _ hK
  haveI := isFiniteLocallyFreeOfRank_conormalSheaf_graphSection h f d
  let hγ := isQuasicoherent_homology_derivedPushforward_of_qcqs γ
  let ω := (twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
    (DerivedPushforward.derivedStructureSheaf S)
  let ω' := (quasiCoherentDerivedPullback' q).obj ω
  haveI := isIso_twistedInverseImageCompareWithPullback_of_perfect_of_isProper γ ω'
  let eR := twistedInverseImageGraphIso h f
  let eU := asIso (twistedInverseImageCompareWithPullback γ hγ
    (quasiCoherentDerivedPullbackTensorIso γ).hom
    (quasiCoherentDerivedTensorRightUnitor (pullback (h ≫ f) f)) ω')
  let eK := KoszulRegular.twistedInverseImageIsoOfIsKoszulRegularImmersion γ hγ hK d
  isoSingleFunctorExteriorPowerConormalOfDerivedTensorIso γ d _
      (((derivedTensor V).mapIso ((derivedPullbackGraphSectionIso h f).app ω.obj).symm).app _ ≪≫
        ((derivedTensor V).obj _).mapIso eK ≪≫
        (ObjectProperty.ι _).mapIso eU ≪≫ (ObjectProperty.ι _).mapIso eR) ≪≫
    (DerivedCategory.singleFunctor V.Modules (-d)).mapIso
      ((Scheme.Modules.exteriorPowerFunctor V d).mapIso (conormalSheafGraphIso h f) ≪≫
        (Scheme.Modules.exteriorPowerPullbackIso h _ d).symm)

end DCAG.Duality
