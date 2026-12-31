/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/Assembled.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Leray.GrothendieckSequenceAbuts
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses

/-!
# The Leray spectral sequence of a morphism of ringed spaces

Let `f : X ⟶ Y` be a morphism of ringed spaces. The Leray spectral sequence is a functor from the
bounded below derived category of `𝒪_X`-modules to spectral sequences of `Γ(Y, 𝒪_Y)`-modules

`E₂^{p,q} = H^p(Y, R^q f_* K) ⇒ H^{p+q}(X, K)`.

## Main definitions

* `DCAG.Cohomology.LerayCard.LeraySpectralSequenceData`: a functor to spectral sequences with this
  second page and abutment, and the sequence in low degrees ([Stacks, Tag 01F2]).
* `DCAG.Cohomology.LerayCard.pageTwoNatIsoDerived`: the second page of the spectral sequence of the
  truncations of an object, after a triangulated functor.
* `DCAG.Cohomology.LerayCard.leraySequence`: the spectral sequence of a morphism of ringed spaces.
* `DCAG.Cohomology.LerayCard.leraySpectralSequencePageTwoIso`: its second page.
* `DCAG.Cohomology.LerayCard.leraySpectralSequence`: the Leray spectral sequence with these data.

## Main results

* `DCAG.Cohomology.LerayCard.abutsTo_leraySequence`: the spectral sequence abuts to the
  hypercohomology of `X`.

## Implementation notes

The spectral sequence comes from the canonical truncations of `Rf_* K`, not from a Cartan–Eilenberg
resolution, since it is then a functor in `K`. The abelian sheaves of `abelianLowDegree` have
coefficients in the universe of the space, where Mathlib has the exactness of the inverse image.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.LerayTruncation

universe u u' v v' w w'

namespace DCAG.Cohomology.LerayCard

attribute [local instance] HasDerivedCategory.standard

-- Otherwise instance search tries to prove that the terms of an unknown complex are injective.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  LerayModules.evaluationAdditive
  RingedSpaceModuleAdjunction.modulePushforward_additive
  LerayTruncation.commShiftRightDerivedFunctorPlus
  LerayTruncation.isTriangulatedRightDerivedFunctorPlus

section Generic

variable {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} B] [HasDerivedCategory.{w'} C]

/-- The entry `(p, q)` of the second page of the spectral sequence given by the truncations of `K`
and a triangulated functor `Φ` is `H^{p+q}(Φ(τ^{≥q} τ^{<q+1} K))`, naturally in `K`. -/
def pageTwoNatIso (Φ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus C)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (p q : ℤ) :
    cohomologySpectralObjectFunctor Φ ⋙ Abelian.SpectralObject.E₂SpectralSequenceFunctor C ⋙
        SpectralSequence.pageFunctor _ _ 2 2 ⋙ HomologicalComplex.eval _ _ (p, q) ≅
      DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1) ⋙ Φ ⋙
        DerivedCategory.Plus.homologyFunctor C (p + q) :=
  Functor.isoWhiskerLeft _
    (Abelian.SpectralObject.spectralSequenceFirstPageXNatIso
      Abelian.SpectralObject.coreE₂Cohomological (p, q) (q : EInt) ((q + 1 : ℤ) : EInt)
      rfl rfl (p + q) rfl)

/-- The entry `(p, q)` of the second page of the spectral sequence given by the truncations of `K`
and a triangulated functor `Φ` is `H^p(Φ(H^q(K)))`, naturally in `K`. See also
[SGA 4, Expose XVII, 5.1.8.1]. -/
def pageTwoNatIsoDerived (Φ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus C)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (p q : ℤ) :
    cohomologySpectralObjectFunctor Φ ⋙ Abelian.SpectralObject.E₂SpectralSequenceFunctor C ⋙
        SpectralSequence.pageFunctor _ _ 2 2 ⋙ HomologicalComplex.eval _ _ (p, q) ≅
      DerivedCategory.Plus.homologyFunctor B q ⋙ DerivedCategory.Plus.singleFunctor B 0 ⋙ Φ ⋙
        DerivedCategory.Plus.homologyFunctor C p :=
  pageTwoNatIso Φ p q ≪≫
    Functor.isoWhiskerRight
        (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q)
        (Φ ⋙ DerivedCategory.Plus.homologyFunctor C (p + q)) ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor B q)
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso Φ p q)

end Generic

section Leray

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The Leray spectral sequence of a morphism of ringed spaces, as a functor on the bounded below
derived category of `𝒪_X`-modules. -/
def leraySequence :
    DerivedCategory.Plus (ModuleSheaves X) ⥤
      E₂CohomologicalSpectralSequence
        (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op (⊤ : Opens Y.carrier)))) :=
  lerayCohomologySpectralObject f ⋙ Abelian.SpectralObject.E₂SpectralSequenceFunctor _

/-- The entry `(p, q)` of the second page of the Leray spectral sequence is `H^p(Y, R^q f_* K)`,
naturally in `K`. -/
def leraySpectralSequencePageTwoIso (p q : ℤ) :
    leraySequence f ⋙ SpectralSequence.pageFunctor _ _ 2 2 ⋙
        HomologicalComplex.eval _ _ (p, q) ≅
      (modulePushforward f).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleSheaves Y) q ⋙
        (SheafOfModules.evaluation (structureSheafRing Y)
          (op (⊤ : Opens Y.carrier))).rightDerivedPlus p :=
  Functor.isoWhiskerLeft (modulePushforward f).rightDerivedFunctorPlus
    (pageTwoNatIsoDerived
      (SheafOfModules.evaluation (structureSheafRing Y)
        (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus p q)

/-- The Leray spectral sequence at `K` abuts to the hypercohomology `H^n(X, K)`, with scalars
restricted along `f`. -/
theorem abutsTo_leraySequence (K : DerivedCategory.Plus (ModuleSheaves X)) :
    SpectralSequence.AbutsTo ((leraySequence f).obj K) (fun n ↦
      (DerivedCategory.Plus.homologyFunctor _ n).obj
        (((SheafOfModules.evaluation (structureSheafRing X)
            (op ((opensMap f).obj (⊤ : Opens Y.carrier)))).rightDerivedFunctorPlus ⋙
          (ModuleCat.restrictScalars
            ((structureSheafHom f).hom.app
              (op (⊤ : Opens Y.carrier))).hom).rightDerivedFunctorPlus).obj K)) :=
  (LerayModules.abutsTo_lerayCohomologySpectralObject f K).of_iso fun n ↦
    (DerivedCategory.Plus.homologyFunctor _ n).mapIso
      ((DerivedPushforwardSections.rightDerivedSectionsRestrictionIso f
        (⊤ : Opens Y.carrier)).symm.app K)

end Leray

/-- The Leray spectral sequence of a morphism of ringed spaces `f : X ⟶ Y`, as data: a functor to
spectral sequences of `Γ(Y, 𝒪_Y)`-modules with second page `H^p(Y, R^q f_* K)` and abutment the
hypercohomology of `X`, and the sequence in low degrees for sheaves of abelian groups
([Stacks, Tag 01F2]). -/
structure LeraySpectralSequenceData {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) where
  /-- The canonical low-degree sequence for abelian sheaves on the underlying spaces. -/
  abelianLowDegree : LerayLowDegree.AbelianLerayLowDegreeData.{u, v} f.hom.base
  /-- The spectral sequence, as a functor on the bounded below derived category. -/
  sequence : DerivedCategory.Plus (ModuleSheaves X) ⥤
    E₂CohomologicalSpectralSequence
      (ModuleCat ((structureSheafRing Y).obj.obj (op (⊤ : Opens Y.carrier))))
  /-- The second page is `H^p(Y, R^q f_* -)`, naturally in the complex. -/
  pageTwoIso (p q : ℤ) :
    sequence ⋙ SpectralSequence.pageFunctor _ _ 2 2 ⋙
        HomologicalComplex.eval _ _ (p, q) ≅
      (modulePushforward f).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleSheaves Y) q ⋙
        (SheafOfModules.evaluation (structureSheafRing Y)
          (op (⊤ : Opens Y.carrier))).rightDerivedPlus p
  /-- The spectral sequence abuts to the hypercohomology of `X`, with scalars restricted
  along `f`. -/
  abuts (K : DerivedCategory.Plus (ModuleSheaves X)) :
    SpectralSequence.AbutsTo (sequence.obj K) (fun n ↦
      (DerivedCategory.Plus.homologyFunctor _ n).obj
        (((SheafOfModules.evaluation (structureSheafRing X)
            (op ((opensMap f).obj (⊤ : Opens Y.carrier)))).rightDerivedFunctorPlus ⋙
          (ModuleCat.restrictScalars
            ((structureSheafHom f).hom.app
              (op (⊤ : Opens Y.carrier))).hom).rightDerivedFunctorPlus).obj K))

/-- The Leray spectral sequence `H^p(Y, R^q f_* K) ⇒ H^{p+q}(X, K)` of a morphism of ringed spaces
`f : X ⟶ Y`, functorial in `K`, with the sequence in low degrees for sheaves of abelian groups
([Stacks, Tag 01F2]). The latter have coefficients in the universe of the space. -/
@[stacks 01F2]
def leraySpectralSequence {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    LeraySpectralSequenceData.{u, u} f where
  abelianLowDegree := LerayLowDegree.abelianLerayLowDegreeData.{u, u} f.hom.base
  sequence := leraySequence f
  pageTwoIso := leraySpectralSequencePageTwoIso f
  abuts := abutsTo_leraySequence f

end DCAG.Cohomology.LerayCard

end
