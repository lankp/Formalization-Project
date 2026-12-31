/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePushforwardChartRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelSheafData
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent

/-!
# The rings of the base changes of étale charts along a representable morphism

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces. An étale chart `A` of `Y` has the
base change `A ×_Y X`, an étale chart of `X`, and `Γ(A ×_Y X)` is an algebra over `Γ(A)`. The
algebra is finite when `f` is finite and `A` is affine, and for a morphism `Z ⟶ A` of affine charts
and `f` affine one has `Γ(Z ×_Y X) = Γ(A ×_Y X) ⊗_{Γ(A)} Γ(Z)`.

## Main definitions

* `AlgebraicGeometry.Space.baseChangeChartAlgebra`: the algebra `Γ(A ×_Y X)` over `Γ(A)`.

## Main results

* `AlgebraicGeometry.Space.moduleFinite_chartRing_smallBaseChange`: it is finite.
* `AlgebraicGeometry.Space.algebra_isPushout_appTop_smallBaseChange`: the tensor product.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### The base-change square of schemes -/

/-- For a morphism `Z ⟶ A` of étale charts of `Y`, the square of schemes with corners `Z ×_Y X`, `A
×_Y X`, `Z` and `A` is cartesian. -/
theorem isPullback_toScheme_smallBaseChange_snd (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {A Z : SmallEtale B S hS Y.1} (k : Z ⟶ A) :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map ((smallBaseChange B S hS f hf).map k).hom.left)
      ((BigFppfOver.toScheme B S hS).map (hf.snd Z.1.hom))
      ((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom))
      ((BigFppfOver.toScheme B S hS).map k.hom.left) := by
  have hfst : yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫ hf.fst A.1.hom =
      hf.fst Z.1.hom := hf.lift_fst _ _ _
  have hs : IsPullback
      (yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫ hf.fst A.1.hom)
      (yoneda.map (hf.snd Z.1.hom)) f.hom (yoneda.map k.hom.left ≫ A.1.hom) := by
    rw [hfst, CostructuredArrow.w k.hom]
    exact hf.isPullback Z.1.hom
  have hp : yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫
      yoneda.map (hf.snd A.1.hom) =
      yoneda.map (hf.snd Z.1.hom) ≫ yoneda.map k.hom.left :=
    (yoneda.map_comp _ _).symm.trans
      ((congrArg (fun q ↦ yoneda.map q) (smallBaseChange_map_snd B S hS f hf k)).trans
        (yoneda.map_comp _ _))
  have hpre : IsPullback (yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left)
      (yoneda.map (hf.snd Z.1.hom))
      (yoneda.map (hf.snd A.1.hom)) (yoneda.map k.hom.left) :=
    IsPullback.of_right hs hp (hf.isPullback A.1.hom)
  exact (IsPullback.of_map_of_faithful yoneda hpre).map (BigFppfOver.toScheme B S hS)

/-! ### Finiteness of the base-changed chart -/

/-- If `f : X ⟶ Y` is finite, then `A ×_Y X ⟶ A` is a finite morphism of schemes for every étale
chart `A` of `Y`. -/
theorem isFinite_toScheme_smallBaseChange_snd (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (hfin : IsFinite B S hS f.hom)
    (A : SmallEtale B S hS Y.1) :
    _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom)) :=
  ((isFinite_iff_representable B S hS f.hom X.2 Y.2).1 hfin).2.2 A.1.hom
    (hf.fst A.1.hom) (hf.snd A.1.hom) (hf.isPullback A.1.hom)

/-! ### The algebra of a base-changed chart -/

/-- The algebra structure of `Γ(A ×_Y X)` over `Γ(A)` given by the projection `A ×_Y X ⟶ A`. -/
@[instance_reducible]
noncomputable def baseChangeChartAlgebra (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1) :
    Algebra (chartRing B S hS Y.1 Y.2 A)
      (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A)) :=
  (((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom)).appTop).hom.toAlgebra

/-- If `f : X ⟶ Y` is finite and `A` is an affine étale chart of `Y`, then `Γ(A ×_Y X)` is a finite
`Γ(A)`-module. -/
theorem moduleFinite_chartRing_smallBaseChange (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (hfin : IsFinite B S hS f.hom)
    (A : SmallEtale B S hS Y.1) (hA : IsAffine (chartScheme A)) :
    letI := baseChangeChartAlgebra B S hS f hf A
    Module.Finite (chartRing B S hS Y.1 Y.2 A)
      (chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hf).obj A)) := by
  let := baseChangeChartAlgebra B S hS f hf A
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  have : _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom)) :=
    isFinite_toScheme_smallBaseChange_snd B S hS f hf hfin A
  exact Scheme.Hom.finite_appTop ((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom))

/-! ### The base-change square of rings -/

/-- For a morphism `Z ⟶ A` of étale charts of `Y`, the two ring maps `Γ(A) ⟶ Γ(Z ×_Y X)` agree. -/
theorem appTop_smallBaseChange_square (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {A Z : SmallEtale B S hS Y.1} (k : Z ⟶ A) :
    (((BigFppfOver.toScheme B S hS).map
          ((smallBaseChange B S hS f hf).map k).hom.left).appTop).hom.comp
        (((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom)).appTop).hom =
      (((BigFppfOver.toScheme B S hS).map (hf.snd Z.1.hom)).appTop).hom.comp
        (((BigFppfOver.toScheme B S hS).map k.hom.left).appTop).hom :=
  congrArg
    (fun g : (BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left ⟶
        (BigFppfOver.toScheme B S hS).obj A.1.left ↦ (Scheme.Hom.appTop g).hom)
    (isPullback_toScheme_smallBaseChange_snd B S hS f hf k).w

/-- Let `f : X ⟶ Y` be affine and `Z ⟶ A` a morphism of affine étale charts of `Y`.  Then
`Γ(Z ×_Y X) = Γ(A ×_Y X) ⊗_{Γ(A)} Γ(Z)`, for algebra structures given by the maps of the square. -/
theorem algebra_isPushout_appTop_smallBaseChange (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (haff : IsAffineHom B S hS f.hom)
    {A Z : SmallEtale B S hS Y.1} (k : Z ⟶ A)
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left))
    (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z.1.left))
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤)]
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤)]
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤)]
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤)]
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤)]
    [IsScalarTower Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤)]
    [IsScalarTower Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤)]
    (hfA : algebraMap Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤) =
      (((BigFppfOver.toScheme B S hS).map (hf.snd A.1.hom)).appTop).hom)
    (hk : algebraMap Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤) =
      (((BigFppfOver.toScheme B S hS).map k.hom.left).appTop).hom)
    (hbc : algebraMap
        Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤) =
      (((BigFppfOver.toScheme B S hS).map
        ((smallBaseChange B S hS f hf).map k).hom.left).appTop).hom)
    (hfZ : algebraMap Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤) =
      (((BigFppfOver.toScheme B S hS).map (hf.snd Z.1.hom)).appTop).hom) :
    Algebra.IsPushout Γ((BigFppfOver.toScheme B S hS).obj A.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj A).1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj Z.1.left, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((smallBaseChange B S hS f hf).obj Z).1.left, ⊤) :=
  have := hA
  have := hZ
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((smallBaseChange B S hS f hf).obj A).1.left) :=
    isAffine_smallBaseChange_obj B S hS f hf haff A hA
  algebra_isPushout_appTop_of_isPullback
    (isPullback_toScheme_smallBaseChange_snd B S hS f hf k) hfA hk hbc hfZ

end AlgebraicGeometry.Space
