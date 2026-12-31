/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.BaseChangePushforwardTensorIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyTensorBaseChartComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatBaseChangePushforwardCollapse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine

/-!
# Flat base change of cohomology over affine bases

Let `X' = X ×_Y Y'` be a cartesian square with affine bases `Y = Spec A` and `Y' = Spec B`, `g : Y'
⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated, and `𝓕'` the inverse image on `X'` of a
quasi-coherent module `𝓕`. Then `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')`. Since `B` is flat, the left side is
`H^i(X, 𝓕 ⊗_A B)`; the module `𝓕 ⊗_A B` is `g'_* 𝓕'`, and `g' : X' ⟶ X` is affine.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe v w u

namespace DCAG.FlatDevissage

variable {A : Type u} [CommRing A]

/-- The isomorphism `P ⊗ M ≅ P' ⊗ M` of an isomorphism `P ≅ P'`. -/
def tensorLeftObjIso {P P' : ModuleCat.{w} A} (e : P ≅ P') (M : ModuleCat.{v} A) :
    (tensorLeftFunctor.{u, w, v} P).obj M ≅ (tensorLeftFunctor.{u, w, v} P').obj M :=
  (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A M)).toModuleIso

end DCAG.FlatDevissage

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A chart `V` with `V ≅ X` is terminal in the small étale site. -/
def isTerminalOfIsIsoChart (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1)
    [IsIso V.obj.hom] : IsTerminal V :=
  isTerminalEtaleChartOfIso B S hS (asIso V.obj.hom).symm

/-- An algebraic space with an affine chart `V ≅ X` is affine. -/
theorem isAffineSpace_of_isIso_chart (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1)
    [IsIso V.obj.hom] [IsAffine (chartScheme V)] : IsAffineSpace B S hS X.1 :=
  ⟨(SmallEtale.toOver B S hS X.1).obj V, ‹IsAffine (chartScheme V)›, ⟨(asIso V.obj.hom).symm⟩⟩

variable {B S hS}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

/-! ### `B` is flat over `A` -/

/-- If `g` is flat, then the homomorphism `A ⟶ B` is flat. -/
theorem flat_appTop_baseChartHom (hg : IsFlat B S hS D.g.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] :
    ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS D.g V₀ V₀')).appTop.hom.Flat := by
  have : Flat ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS D.g V₀ V₀')) :=
    hg ((SmallEtale.toOver B S hS D.Y'.1).obj V₀') ((SmallEtale.toOver B S hS D.Y.1).obj V₀)
      V₀'.obj.hom V₀.obj.hom (baseChartHom B S hS D.g V₀ V₀') V₀'.property V₀.property
      (yoneda_map_baseChartHom_comp B S hS D.g V₀ V₀')
  exact Scheme.Hom.flat_appTop _

/-- If `g` is flat, then `B` is a flat `A`-module. -/
theorem flat_baseModule (hg : IsFlat B S hS D.g.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] :
    Module.Flat (baseChartRing B S hS D.Y V₀) (D.baseModule V₀ V₀') :=
  D.flat_appTop_baseChartHom hg V₀ V₀'

/-! ### The two sides over the ring of the base -/

/-- The cohomology `H^i(X, 𝓕)` as an `A`-module. -/
abbrev affineCohomologyOverBaseChart (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    ModuleCat.{u + 1} (baseChartRing B S hS D.Y V₀) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  (cohomologyFunctorOverBaseChart B S hS D.f
    (isTerminalOfIsIsoChart B S hS D.Y V₀) i).obj D.F

/-- The cohomology `H^i(X', 𝓕')` as an `A`-module. -/
abbrev affineCohomologyTargetOverBaseChart (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
    (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    ModuleCat.{u + 1} (baseChartRing B S hS D.Y V₀) :=
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  (baseChartRestrictScalars B S hS D.Y (isTerminalOfIsIsoChart B S hS D.Y V₀)).obj
    ((globalSectionsRestrictScalars B S hS D.g).obj (D.affineCohomologyTarget i))

/-! ### The isomorphism -/

/-- The isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` of `A`-modules, for affine bases, a flat `g` and
a quasi-compact and quasi-separated `f`. -/
def affineCohomologyBaseChangeIso
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')]
    (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (tensorLeftFunctor.{u, u + 1, u} (D.affineCohomologyOverBaseChart V₀ i)).obj
        (D.baseModule V₀ V₀') ≅
      D.affineCohomologyTargetOverBaseChart V₀ i := by
  have h1 := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have h2 := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have h3 := enoughInjectives_modules B S hS D.X.1 D.X.2
  letI hV₀ : IsTerminal V₀ := isTerminalOfIsIsoChart B S hS D.Y V₀
  have hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  have hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  have hg' : yoneda.relativelyRepresentable D.g'.hom := D.relativelyRepresentable_g' hY hY'
  have hXqc : IsQuasiCompactSpace B S hS D.X.1 :=
    isQuasiCompactSpace_of_isQuasiCompact_of_isAffineSpace B S hS D.f.hom hY hqc
  have hXqs : IsAbsolutelyQuasiSeparated B S hS D.X.1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated_of_isAffineSpace B S hS D.f.hom
      D.X.property hY hqs
  haveI := D.flat_baseModule hg V₀ V₀'
  haveI : IsIso ((cohomologyTensorComparison B S hS D.f hV₀ hXqc hXqs D.F i).app
      (D.baseModule V₀ V₀')) :=
    isIso_cohomologyTensorComparison_app_of_flat B S hS D.f hV₀ hXqc hXqs D.F i
      (D.baseModule V₀ V₀')
  exact
    tensorLeftObjIso (cohomologyTensorFunctorUnitIso B S hS D.f hV₀ D.F i).symm
        (D.baseModule V₀ V₀') ≪≫
      asIso ((cohomologyTensorComparison B S hS D.f hV₀ hXqc hXqs D.F i).app
        (D.baseModule V₀ V₀')) ≪≫
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).mapIso
        (D.pushforwardTensorChartIso hg' V₀ V₀' hV₀) ≪≫
      (cohomologyFunctorOverBaseChart B S hS D.f hV₀ i).mapIso
        ((modulePushforwardChartIso B S hS D.g' hg').app D.pulledBack).symm ≪≫
      ((globalSectionsRestrictScalars B S hS D.f ⋙
          baseChartRestrictScalars B S hS D.Y hV₀).mapIso
        (D.cohomologyPushforwardIso hg hY hY' i)).symm ≪≫
      (baseChartRestrictScalars B S hS D.Y hV₀).mapIso
        (D.restrictScalarsSquareIso.app
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived
              i).obj D.pulledBack))

end BaseChangeDiagram

end AlgebraicGeometry.Space
