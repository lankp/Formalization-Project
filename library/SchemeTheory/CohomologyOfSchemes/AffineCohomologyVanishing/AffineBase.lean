/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/AffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.Schemes.ModuleGlobalSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology over an affine base

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with `S` affine, and `F`
a quasi-coherent module on `X`.

* `DCAG.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso`,
  `DCAG.Cohomology.AffineBase.cohomologyIsoGlobalSectionsRightDerivedPushforward`: `H^q(X, F) ≅
  H⁰(S, R^q f_* F)` as modules over `Γ(S, 𝒪_S)`, naturally in `F`, for the right derived functors
  indexed by `ℕ` and by `ℤ`.

## References

* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.AffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}}

/-! ### Global sections over an affine base -/

/-- A morphism of schemes as a morphism of ringed spaces. -/
abbrev asRingedSpaceHom (f : X ⟶ S) :
    X.toLocallyRingedSpace.toRingedSpace ⟶ S.toLocallyRingedSpace.toRingedSpace :=
  { hom := { base := f.base, c := f.c } }

/-- The global sections of `F`, as a module over `Γ(S, 𝒪_S)`, are those of `f_* F`. -/
def sectionsRestrictionIsoTop (f : X ⟶ S) :
    moduleGlobalSections X ⋙ ModuleCat.restrictScalars f.appTop.hom ≅
      Scheme.Modules.pushforward f ⋙ moduleGlobalSections S :=
  Iso.refl _

/-- A quasi-coherent module on an affine scheme is right acyclic for global sections. -/
theorem rightAcyclic_moduleGlobalSections (S : Scheme.{u}) [IsAffine S]
    (F : S.Modules) [F.IsQuasicoherent] : (moduleGlobalSections S).rightAcyclic F := by
  refine (rightAcyclic_iff_isZero_rightDerived (moduleGlobalSections S) F).2 fun p hp ↦ ?_
  have hAb : IsZero (((moduleGlobalSections S ⋙
      forget₂ (ModuleCat.{u} Γ(S, ⊤)) AddCommGrpCat.{u}).rightDerived p).obj F) :=
    DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen S F ⊤ (isAffineOpen_top S) p hp
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
    (hAb.of_iso (((moduleGlobalSections S).rightDerivedCompIso
      (forget₂ (ModuleCat.{u} Γ(S, ⊤)) AddCommGrpCat.{u}) p).app F).symm))

/-! ### Exactness of global sections on a pushed-forward injective resolution -/

section Comparison

variable (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [IsAffine S]

/-- Let `S` be affine and `F` a quasi-coherent module on `X`. Global sections on `S` preserve the
homology of the direct image of the injective resolution of `F`. -/
theorem preservesLeftHomology_pushforward_injectiveResolution (n : ℕ)
    (F : X.Modules) [F.IsQuasicoherent] :
    (moduleGlobalSections S).PreservesLeftHomologyOf
      ((((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution F).cocomplex).sc n) := by
  set I := injectiveResolution F
  refine ((moduleGlobalSections S).rightAcyclic_cycles_and_preservesLeftHomologyOf_sc _
    (fun i ↦ ?_) (fun i ↦ ?_) n).2
  · exact DCAG.SchemeCohomology.rightAcyclic_schemePushforward_obj f ⊤ _ (I.injective i)
  · have := DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived f F i
    have e := I.isoRightDerivedObj (Scheme.Modules.pushforward f) i
    exact (moduleGlobalSections S).rightAcyclic.prop_of_iso e
      (rightAcyclic_moduleGlobalSections S (((Scheme.Modules.pushforward f).rightDerived i).obj F))

/-- For `n : ℕ`, `H^n(X, F) ≅ H⁰(S, R^n f_* F)` as `Γ(S, 𝒪_S)`-modules, naturally in the
quasi-coherent module `F`. -/
def sectionsRightDerivedPushforwardIso (n : ℕ) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙
        (moduleGlobalSections X).rightDerived n ⋙ ModuleCat.restrictScalars f.appTop.hom ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙
        (Scheme.Modules.pushforward f).rightDerived n ⋙ moduleGlobalSections S :=
  let Q : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤ X.Modules :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
  let T : S.Modules ⥤ ModuleCat.{u} Γ(S, ⊤) := moduleGlobalSections S
  have : T.Additive := moduleGlobalSections_additive S
  Functor.isoWhiskerLeft Q
      (((moduleGlobalSections X).rightDerivedCompIso
        (ModuleCat.restrictScalars f.appTop.hom) n).symm ≪≫
      Functor.rightDerivedIsoOfNatIso (sectionsRestrictionIsoTop f) n) ≪≫
    (Functor.rightDerivedCompIsoOfPreservesLeftHomology Q (Scheme.Modules.pushforward f) T n
      fun A ↦ have : A.obj.IsQuasicoherent := A.property
        preservesLeftHomology_pushforward_injectiveResolution f n A.obj).symm

/-- **Stacks 01XK.** Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with
`S` affine. For every `q`, `H^q(X, F) ≅ H⁰(S, R^q f_* F)` as `Γ(S, 𝒪_S)`-modules, naturally in the
quasi-coherent module `F`. -/
@[stacks 01XK, ega "III 1.4.14" "affine base, Z=point"]
def cohomologyIsoGlobalSectionsRightDerivedPushforward (q : ℤ) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙
        (moduleGlobalSections X).rightDerivedPlus q ⋙ ModuleCat.restrictScalars f.appTop.hom ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙
        (Scheme.Modules.pushforward f).rightDerivedPlus q ⋙ moduleGlobalSections S := by
  by_cases hq : 0 ≤ q
  · rw [show q = (q.toNat : ℤ) from (Int.toNat_of_nonneg hq).symm]
    exact Functor.isoWhiskerLeft (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
        (Functor.isoWhiskerRight
          (DCAG.DerivedIndexing.rightDerivedIso (moduleGlobalSections X) q.toNat).symm
          (ModuleCat.restrictScalars f.appTop.hom)) ≪≫
      sectionsRightDerivedPushforwardIso f q.toNat ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
        (Functor.isoWhiskerRight
          (DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q.toNat)
          (moduleGlobalSections S))
  · refine NatIso.ofComponents (fun A ↦ IsZero.iso
      ((ModuleCat.restrictScalars f.appTop.hom).map_isZero
        (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj (moduleGlobalSections X) q
          (by lia) _))
      ((moduleGlobalSections S).map_isZero
        (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj
          (Scheme.Modules.pushforward f) q (by lia) _))) (fun {A B} g ↦ ?_)
    exact ((moduleGlobalSections S).map_isZero
      (DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj
        (Scheme.Modules.pushforward f) q (by lia) _)).eq_of_tgt _ _

end Comparison

end DCAG.Cohomology.AffineBase

end
