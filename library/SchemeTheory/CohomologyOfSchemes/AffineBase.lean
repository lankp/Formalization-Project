/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.GuitartExact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.GuitartExact.Opposite
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.SitesAndSheaves.Continuous
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Subterminal
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology over an affine base

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with `S` affine. For
a quasi-coherent `𝒪_X`-module `F` the cohomology of `F` and the global sections of its higher
direct images agree,
$$ H^q(X, F) \;=\; H^0(S, R^qf_*F), $$
and the identification is natural in `F`.

Both sides are modules over `Γ(S, 𝒪_S)`: the left one by restriction of scalars along
`f^\#  : Γ(S, 𝒪_S) ⟶ Γ(X, 𝒪_X)`, the right one because `R^qf_*F` is a sheaf on `S`. The
identification is an isomorphism of the two functors on the category of quasi-coherent modules.

## Main definitions

* `DCAG.Cohomology.AffineBase.pushforwardSectionsIso`: sections of a direct image over the
  whole of `S` are the global sections of the source, as `Γ(S, 𝒪_S)`-modules.
* `DCAG.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso`: the comparison in a
  natural-number degree.
* `DCAG.Cohomology.AffineBase.cohomologyIsoSectionsRightDerivedPushforward`: the comparison in
  every integer degree, which is [Stacks, Tag 01XK].

## Main results

* `DCAG.Cohomology.AffineBase.rightAcyclic_sectionsFunctor_of_isQuasicoherent`: on an affine
  scheme a quasi-coherent module is right acyclic for global sections (Serre vanishing,
  [Stacks, Tag 01XB]).
* `DCAG.Cohomology.AffineBase.preservesLeftHomologyOf_pushforward_injectiveResolution`:
  global sections on `S` preserve the homology of the direct image of an injective resolution of
  a quasi-coherent module.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.AffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}}

/-- **The quasi-coherent modules of a scheme**, as a full subcategory of `X.Modules`. -/
abbrev quasicoherentInclusion (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤ X.Modules :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-! ### Global sections over an affine base -/

/-- **Sections of a direct image over the whole base are the global sections of the source.**
For `f : X ⟶ S`, the `Γ(S, 𝒪_S)`-module `Γ(S, f_*F)` is `Γ(X, F)` with its scalars restricted
along `f^\# : Γ(S, 𝒪_S) ⟶ Γ(X, 𝒪_X)`, and the identification is the identity on sections. -/
def pushforwardSectionsIso (f : X ⟶ S) :
    Scheme.Modules.pushforward f ⋙ sectionsFunctor S ⊤ ≅
      sectionsFunctor X ⊤ ⋙ ModuleCat.restrictScalars f.appTop.hom :=
  Iso.refl _

/-- **Serre vanishing as right acyclicity.** A quasi-coherent module on an affine scheme is
right acyclic for global sections. -/
theorem rightAcyclic_sectionsFunctor_of_isQuasicoherent (S : Scheme.{u}) [IsAffine S]
    (F : S.Modules) [F.IsQuasicoherent] : (sectionsFunctor S ⊤).rightAcyclic F := by
  refine (rightAcyclic_iff_isZero_rightDerived (sectionsFunctor S ⊤) F).2 fun p hp ↦ ?_
  have hAb : IsZero (((sectionsFunctor S ⊤ ⋙
      forget₂ (ModuleCat.{u} Γ(S, ⊤)) AddCommGrpCat.{u}).rightDerived p).obj F) :=
    DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen S F ⊤ (isAffineOpen_top S) p hp
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
    (hAb.of_iso (((sectionsFunctor S ⊤).rightDerivedCompIso
      (forget₂ (ModuleCat.{u} Γ(S, ⊤)) AddCommGrpCat.{u}) p).app F).symm))

/-! ### Exactness of global sections on a pushed-forward injective resolution -/

section Comparison

variable (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [IsAffine S]

/-- **Global sections on an affine base are exact on the direct image of an injective
resolution of a quasi-coherent module.** For `f : X ⟶ S` quasi-compact and quasi-separated
with `S` affine and `A` a quasi-coherent `𝒪_X`-module, global sections on `S` preserve the left
homology of the short complex in degree `n` of the direct image of the injective resolution of
`A`. -/
theorem preservesLeftHomologyOf_pushforward_injectiveResolution (n : ℕ)
    (A : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) :
    (sectionsFunctor S ⊤).PreservesLeftHomologyOf
      ((((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution ((quasicoherentInclusion X).obj A)).cocomplex).sc n) := by
  have hqc : ((quasicoherentInclusion X).obj A).IsQuasicoherent := A.property
  set I := injectiveResolution ((quasicoherentInclusion X).obj A)
  refine ((sectionsFunctor S ⊤).rightAcyclic_cycles_and_preservesLeftHomologyOf_sc _
    (fun i ↦ ?_) (fun i ↦ ?_) n).2
  · exact DCAG.SchemeCohomology.rightAcyclic_schemePushforward_obj f ⊤ _ (I.injective i)
  · have := DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived f
      ((quasicoherentInclusion X).obj A) i
    exact (sectionsFunctor S ⊤).rightAcyclic.prop_of_iso
      (I.isoRightDerivedObj (Scheme.Modules.pushforward f) i)
      (rightAcyclic_sectionsFunctor_of_isQuasicoherent S
        (((Scheme.Modules.pushforward f).rightDerived i).obj
          ((quasicoherentInclusion X).obj A)))

/-- **The comparison in a natural-number degree.** `H^n(X, -)`, as a module over
`Γ(S, 𝒪_S)`, is the global sections of `R^nf_*(-)` on the quasi-coherent modules. -/
def sectionsRightDerivedPushforwardIso (n : ℕ) :
    quasicoherentInclusion X ⋙
        (sectionsFunctor X ⊤).rightDerived n ⋙ ModuleCat.restrictScalars f.appTop.hom ≅
      quasicoherentInclusion X ⋙
        (Scheme.Modules.pushforward f).rightDerived n ⋙ sectionsFunctor S ⊤ :=
  have : (ModuleCat.restrictScalars f.appTop.hom).PreservesHomology :=
    DCAG.Cohomology.CechAcyclic.preservesHomology_restrictScalars f.appTop.hom
  Functor.isoWhiskerLeft (quasicoherentInclusion X)
      (((sectionsFunctor X ⊤).rightDerivedCompIso
        (ModuleCat.restrictScalars f.appTop.hom) n).symm ≪≫
      Functor.rightDerivedIsoOfNatIso (pushforwardSectionsIso f).symm n) ≪≫
    (Functor.rightDerivedCompIsoOfPreservesLeftHomology (quasicoherentInclusion X)
      (Scheme.Modules.pushforward f) (sectionsFunctor S ⊤) n
      (preservesLeftHomologyOf_pushforward_injectiveResolution f n)).symm

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of
schemes with `S` affine. For every `q : ℤ` the cohomology `H^q(X, F)` of a quasi-coherent
`𝒪_X`-module `F`, regarded as a `Γ(S, 𝒪_S)`-module by restriction of scalars along
`f^\# : Γ(S, 𝒪_S) ⟶ Γ(X, 𝒪_X)`, is the module of global sections of the higher direct image
`R^qf_*F`, naturally in `F`. -/
@[stacks 01XK, ega "III 1.4.14" "affine base, Z=point"]
def cohomologyIsoSectionsRightDerivedPushforward (q : ℤ) :
    quasicoherentInclusion X ⋙
        (sectionsFunctor X ⊤).rightDerivedPlus q ⋙ ModuleCat.restrictScalars f.appTop.hom ≅
      quasicoherentInclusion X ⋙
        (Scheme.Modules.pushforward f).rightDerivedPlus q ⋙ sectionsFunctor S ⊤ := by
  by_cases hq : 0 ≤ q
  · rw [show q = (q.toNat : ℤ) from (Int.toNat_of_nonneg hq).symm]
    exact Functor.isoWhiskerLeft (quasicoherentInclusion X)
        (Functor.isoWhiskerRight
          (DCAG.DerivedIndexing.rightDerivedIso (sectionsFunctor X ⊤) q.toNat).symm
          (ModuleCat.restrictScalars f.appTop.hom)) ≪≫
      sectionsRightDerivedPushforwardIso f q.toNat ≪≫
      Functor.isoWhiskerLeft (quasicoherentInclusion X)
        (Functor.isoWhiskerRight
          (DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q.toNat)
          (sectionsFunctor S ⊤))
  · refine NatIso.ofComponents (fun A ↦ IsZero.iso
      ((ModuleCat.restrictScalars f.appTop.hom).map_isZero
        (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj (sectionsFunctor X ⊤) q
          (by omega) _))
      ((sectionsFunctor S ⊤).map_isZero
        (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj
          (Scheme.Modules.pushforward f) q (by omega) _))) (fun {A B} g ↦ ?_)
    exact ((sectionsFunctor S ⊤).map_isZero
      (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj
        (Scheme.Modules.pushforward f) q (by omega) _)).eq_of_tgt _ _

end Comparison

end DCAG.Cohomology.AffineBase

end
