/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGradedAlgebraPullbackComp
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackCompEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackIsCommutative
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge

/-!
# The restriction of a graded algebra on an algebraic space to a scheme point

For a graded algebra `𝒜` on an algebraic space `X` and a scheme point `f : T ⟶ X`, the graded
algebra `f^*𝒜` on the scheme `T` is the pullback of `𝒜` to the small étale site of `T`, restricted
to the Zariski opens.

## Main definitions

* `AlgebraicGeometry.Space.zariskiReading`: the restriction of a graded algebra to the Zariski
  opens.
* `AlgebraicGeometry.Space.etalePointAlgebra`: the pullback of a graded algebra to the small étale
  site of a scheme point.
* `AlgebraicGeometry.Space.RelativeProjSituation.pointAlgebra`: the graded algebra `f^*𝒜` on the
  scheme `T`.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry (yonedaSpace)
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull)

universe u

namespace AlgebraicGeometry.Space

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The restriction of a graded algebra on the small étale site of the scheme `T` to its Zariski
opens. -/
abbrev zariskiReading (T : BigFppfOver B S hS)
    (E : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS (yonedaSpace B S hS T))) :
    SheafOfModules.GradedAlgebra.{u, u} (chartScheme (idEtaleChart B S hS T)).ringCatSheaf :=
  haveI := isContinuous_selfOpensFunctor B S hS T
  SheafOfModules.GradedAlgebra.pushforward (selfOpensStructureMap B S hS T) E

variable {X : AlgebraicSpaces B S hS}

/-- A scheme point of an algebraic space, as a morphism of algebraic spaces. -/
abbrev pointHom {T : BigFppfOver B S hS} (f : yoneda.obj T ⟶ X.1) : yonedaSpace B S hS T ⟶ X :=
  ObjectProperty.homMk f

/-- The pullback of a graded algebra on `X` to the small étale site of a scheme point. -/
abbrev etalePointAlgebra (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS (yonedaSpace B S hS T)) :=
  (gradedPull (X := smallEtaleRingedTopos B S hS (yonedaSpace B S hS T))
    (Y := smallEtaleRingedTopos B S hS X)
    (smallEtaleRingedToposHom B S hS (pointHom f))).obj A

/-- The pullback of a commutative graded algebra to a scheme point is commutative. -/
theorem etalePointAlgebra_mul_comm
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    (hA : ∀ (i j : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (A.piece i).val.obj U)
      (b : (A.piece j).val.obj U), HEq ((A.mul i j).app U a b) ((A.mul j i).app U b a))
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1) (i j : ℤ)
    (U : (SmallEtale B S hS (yoneda.obj T))ᵒᵖ)
    (a : ((etalePointAlgebra A T f).piece i).val.obj U)
    (b : ((etalePointAlgebra A T f).piece j).val.obj U) :
    HEq (((etalePointAlgebra A T f).mul i j).app U a b)
      (((etalePointAlgebra A T f).mul j i).app U b a) :=
  (DCAG.Sheaves.GradedAlgebraPullback.isCommutative_toposPullbackGradedAlgebra
    (X := smallEtaleRingedTopos B S hS (yonedaSpace B S hS T)) (Y := smallEtaleRingedTopos B S hS X)
    (smallEtaleRingedToposModulesHom B S hS (pointHom f)) A (hB := ⟨hA⟩)).mul_comm i j U a b

/-- If a piece of `A` is zero, then so is this piece of its pullback. -/
theorem etalePointAlgebra_eq_zero
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X)) (n : ℤ)
    (hn : Limits.IsZero (A.piece n))
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1)
    (U : (SmallEtale B S hS (yoneda.obj T))ᵒᵖ)
    (x : ((etalePointAlgebra A T f).piece n).val.obj U) : x = 0 :=
  have := (modulePullbackAdjunction B S hS (pointHom f)).isLeftAdjoint
  SheafOfModules.eq_zero_of_isZero ((modulePullback B S hS (pointHom f)).map_isZero hn) U x

/-- The restriction of a quasi-coherent module on the small étale site of `T` to the Zariski opens
is quasi-coherent. -/
theorem isQuasicoherent_zariskiReading_piece (T : BigFppfOver B S hS)
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hN : N.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      ((SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)).obj N :
        (chartScheme (idEtaleChart B S hS T)).Modules) :=
  ObjectProperty.prop_of_iso
    (SheafOfModules.isQuasicoherent (chartScheme (idEtaleChart B S hS T)).ringCatSheaf)
    (restrictToChartSchemeIdEtaleChartIso B S hS T N ≪≫ selfOpensPushforwardIso B S hS T N)
    (isQuasicoherent_restrictToChartScheme_idEtaleChart B S hS T N hN)

end

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, u})

/-- The restriction `f^*𝒜` of the graded algebra to a scheme point `f : T ⟶ X`, on the scheme `T`.
-/
def pointAlgebra (T : BigFppfOver s.site s.base s.containsBase) (f : yoneda.obj T ⟶ s.space.1) :
    DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra
      ((BigFppfOver.toScheme s.site s.base s.containsBase).obj T) :=
  DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra
    (zariskiReading T (etalePointAlgebra s.algebra T f))
    (fun i j _ a b ↦ etalePointAlgebra_mul_comm s.algebra s.mul_comm T f i j _ a b)
    (fun n hn _ x ↦ etalePointAlgebra_eq_zero s.algebra n (s.negative_isZero n hn) T f _ x)
    (fun n ↦ isQuasicoherent_zariskiReading_piece T _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite s.site s.base s.containsBase
        (pointHom f) _ (s.isQuasicoherent n)))

/-- The graded algebra `f^*𝒜` is the pullback of `𝒜` to the small étale site of `T`, restricted to
the Zariski opens. -/
theorem pointAlgebra_def (T : BigFppfOver s.site s.base s.containsBase)
    (f : yoneda.obj T ⟶ s.space.1) :
    s.pointAlgebra T f =
      DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra
        (zariskiReading T (etalePointAlgebra s.algebra T f))
        (fun i j _ a b ↦ etalePointAlgebra_mul_comm s.algebra s.mul_comm T f i j _ a b)
        (fun n hn _ x ↦ etalePointAlgebra_eq_zero s.algebra n (s.negative_isZero n hn) T f _ x)
        (fun n ↦ isQuasicoherent_zariskiReading_piece T _
          (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite s.site s.base
            s.containsBase (pointHom f) _ (s.isQuasicoherent n))) :=
  rfl

end RelativeProjSituation

end AlgebraicGeometry.Space
