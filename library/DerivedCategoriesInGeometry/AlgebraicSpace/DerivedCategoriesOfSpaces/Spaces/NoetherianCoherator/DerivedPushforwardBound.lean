/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/DerivedPushforwardBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveChartCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianCoherator.HigherDirectImageBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.FilteredColimits.EquivalentSites
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.VanishingOfDerivedSections
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# The derived direct image raises upper bounds by a bounded amount

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces. The higher direct
images of quasi-coherent modules vanish from some degree `N` on. Then so do the derived functors of
the sections of `f_*` over affine étale charts, which bounds the derived direct image of unbounded
complexes.

## Main results

* `AlgebraicGeometry.Space.isZero_homology_of_forall_isAffineChart`: a complex of modules is exact
  in degree `q` if its sections over the affine étale charts are.
* `AlgebraicGeometry.Space.exists_isLE_rightDerivedFunctor_obj_modulePushforward`: the bound.

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 08F7](https://stacks.math.columbia.edu/tag/08F7)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard hasInjectiveResolutions_modules
  isGrothendieckAbelian_modules enoughInjectives_modules

attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor of sections over an étale chart, with values in abelian groups. -/
abbrev chartSectionsAb (Y : AlgebraicSpaces B S hS) (V : SmallEtale B S hS Y.1) :
    Modules.{u, u} B S hS Y.1 Y.2 ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O) (op V) ⋙
    forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}

/-- Every étale chart is covered by affine étale charts. -/
theorem isCoveringFamily_isAffineChart (Y : AlgebraicSpaces B S hS) :
    (SmallEtale.topology B S hS Y.1).IsCoveringFamily (IsAffineChart B S hS Y.1) := by
  have := (AffineEtale.inclusion_isSpecialCocontinuous B S hS Y.1 Y.2).2
  have hc : (AffineEtale.inclusion B S hS Y.1).IsCoverDense (SmallEtale.topology B S hS Y.1) :=
    Functor.IsDenseSubsite.isCoverDense (AffineEtale.topology B S hS Y.1) _ _
  intro U
  refine ⟨fun Z _ => IsAffineChart B S hS Y.1 Z, ?_, fun Z _ hZ => hZ⟩
  refine (SmallEtale.topology B S hS Y.1).superset_covering ?_
    ((AffineEtale.inclusion B S hS Y.1).is_cover_of_isCoverDense _ U)
  rintro Z g ⟨⟨W, k, h, rfl⟩⟩
  exact ⟨_, k, h, W.2, rfl⟩

/-- If the sections of a complex of modules over every affine étale chart are exact in degree `q`,
then the complex is exact in degree `q`. -/
theorem isZero_homology_of_forall_isAffineChart (Y : AlgebraicSpaces B S hS)
    (C : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) (q : ℤ)
    (h : ∀ V : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 V →
      IsZero ((((chartSectionsAb B S hS Y V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C).homology q)) :
    IsZero (C.homology q) := by
  let R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O
  have hφ : (SheafOfModules.toSheaf R).map (C.homologyπ q) = 0 :=
    Sheaf.hom_eq_zero_of_isCoveringFamily _ (isCoveringFamily_isAffineChart B S hS Y) fun V hV =>
      DCAG.Cohomology.DerivedSectionsVanishing.map_homologyπ_eq_zero
        (chartSectionsAb B S hS Y V) C q (h V hV)
  have h0 : C.homologyπ q = 0 :=
    (SheafOfModules.toSheaf R).map_injective (hφ.trans (Functor.map_zero _ _ _).symm)
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (C.homologyπ q)).1 (by rw [h0, zero_comp, comp_zero])

section Bound

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Let `f` be quasi-compact and quasi-separated, `F` a quasi-coherent module and `V` an affine
étale chart of the target. If `R^n f_* F = 0`, then the `n`-th right derived functor of the sections
of `f_*` over `V` vanishes at `F`. -/
theorem isZero_rightDerived_modulePushforward_comp_evaluation
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) (n : ℕ)
    (hn : IsZero (((modulePushforward B S hS f).rightDerived n).obj M)) :
    IsZero (((modulePushforward B S hS f ⋙ SheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
        (op V)).rightDerived n).obj M) := by
  let T := SheafOfModules.evaluation
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) (op V)
  refine IsZero.of_iso (T.map_isZero hn) ((injectiveResolution M).isoRightDerivedObj
      (modulePushforward B S hS f ⋙ T) n ≪≫
    DCAG.Cohomology.RightDerivedCoEdge.homologyIsoMapHomologyOfAcyclic T
      (DCAG.RightDerivedComp.mapCocomplex (modulePushforward B S hS f)
        (injectiveResolution M))
      (fun q k hk => isZero_rightDerived_evaluation_modulePushforward_of_injective B S hS f _
        ((injectiveResolution M).injective q) V k hk)
      (fun q => DCAG.Cohomology.RightDerivedCoEdge.acyclic_of_iso T
        ((injectiveResolution M).isoRightDerivedObj (modulePushforward B S hS f) q)
        (fun k hk => isZero_rightDerived_evaluation_of_isAffineChart B S hS Y.1 Y.2
          _ (isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS f hfqc hfqs M q) V hV
          k hk))
      n ≪≫
    T.mapIso ((injectiveResolution M).isoRightDerivedObj (modulePushforward B S hS f) n).symm)

/-- The functor of sections of `f_*` over a chart commutes with countable products. -/
theorem preservesLimitsOfShape_modulePushforward_comp_chartSectionsAb (V : SmallEtale B S hS Y.1) :
    PreservesLimitsOfShape (Discrete ℕ)
      (modulePushforward B S hS f ⋙ chartSectionsAb B S hS Y V) := by
  have : PreservesLimitsOfSize.{0, 0} (modulePushforward B S hS f) :=
    (modulePullbackAdjunction B S hS f).rightAdjoint_preservesLimits
  infer_instance

/-- Let `f` be quasi-compact and quasi-separated, `M` quasi-coherent on `X` and `V` an affine étale
chart of `Y`. If `R^k f_* M = 0`, then the `k`-th right derived functor of `N ↦ (f_* N)(V)` vanishes
at `M`. -/
theorem isZero_rightDerivedPlus_modulePushforward_comp_chartSectionsAb
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) (k : ℕ)
    (hk : IsZero (((modulePushforward B S hS f).rightDerived k).obj M)) :
    IsZero (((modulePushforward B S hS f ⋙ chartSectionsAb B S hS Y V).rightDerivedPlus
      (k : ℤ)).obj M) := by
  refine (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff _ rfl M).2 ?_
  refine IsZero.of_iso ?_ ((CategoryTheory.Functor.rightDerivedCompIso
    (modulePushforward B S hS f ⋙ SheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) (op V))
    (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}) k).app M)
  exact (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}).map_isZero
    (isZero_rightDerived_modulePushforward_comp_evaluation B S hS f hfqc hfqs V hV M hM k hk)

/-- Let `RF` be a right derived functor of `F` with unit `α`. If `α` is an isomorphism at a complex
`I`, then `RF` of `I` is isomorphic to `F I`. -/
def _root_.CategoryTheory.Functor.rightDerivedObjIsoOfIsIso {A C : Type*} [Category* A]
    [Category* C] [Abelian A] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory C]
    (F : A ⥤ C) [F.Additive] (RF : DerivedCategory A ⥤ DerivedCategory C)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) (I : CochainComplex A ℤ)
    [IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))] :
    RF.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  RF.mapIso ((DerivedCategory.quotientCompQhIso A).app I).symm ≪≫
    (asIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))).symm ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I).symm ≪≫
    (DerivedCategory.quotientCompQhIso C).app _

/-- Let `RF` be a right derived functor of `F` whose unit is an isomorphism at `I`, and `E`
isomorphic to `I` in the derived category. The cohomology of `RF E` in a degree vanishes if and only
if that of `F I` does. -/
private theorem isZero_homologyFunctor_obj_iff_of_isIso {A C : Type*} [Category* A]
    [Category* C] [Abelian A] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory C]
    (F : A ⥤ C) [F.Additive] (RF : DerivedCategory A ⥤ DerivedCategory C)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) (I : CochainComplex A ℤ)
    [IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))]
    {E : DerivedCategory A} (eE : DerivedCategory.Q.obj I ≅ E) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (RF.obj E)) ↔
      IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i) :=
  Iso.isZero_iff ((DerivedCategory.homologyFunctor C i).mapIso
      (RF.mapIso eE.symm ≪≫ F.rightDerivedObjIsoOfIsIso RF α I) ≪≫
    (DerivedCategory.homologyFunctorFactors C i).app _)

/-- Suppose that `R^p f_*` vanishes on quasi-coherent modules for `p ≥ N`. Let `I` be a K-injective
complex isomorphic in the derived category to an object `E` with quasi-coherent cohomology in
degrees `≤ d`. Then the sections of `f_* I` over an affine étale chart are exact in every degree
`i > d + N - 1`. -/
private theorem isZero_homology_modulePushforward_comp_chartSectionsAb_of_isLE
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) {N : ℕ}
    (hN : ∀ M : Modules.{u, u} B S hS X.1 X.2, M.IsQuasicoherentOnSite → ∀ p : ℕ, N ≤ p →
      IsZero (((modulePushforward B S hS f).rightDerived p).obj M))
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (hI : I.IsKInjective)
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (eE : DerivedCategory.Q.obj I ≅ E)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
      E).IsQuasicoherentOnSite) (d : ℤ) (hE : E.IsLE d) (i : ℤ) (hi : d + N - 1 < i) :
    IsZero ((((modulePushforward B S hS f ⋙ chartSectionsAb B S hS Y V).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology i) := by
  let FV := modulePushforward B S hS f ⋙ chartSectionsAb B S hS Y V
  let W := HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)
  let G := FV.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  obtain ⟨_, hiso⟩ :=
    Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective G
      (exists_quasiIso_isKInjective_modules B S hS X.1 X.2)
  have : G.HasRightDerivedFunctor W :=
    Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _
  let RFV := G.totalRightDerived DerivedCategory.Qh W
  let αV := G.totalRightDerivedUnit DerivedCategory.Qh W
  have := preservesLimitsOfShape_modulePushforward_comp_chartSectionsAb B S hS f V
  have := isLE_rightDerived_obj_of_isLE B S hS X.1 X.2 FV RFV αV N
    (fun M hM p hp => by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k := ⟨p.toNat, by clear * - hp; lia⟩
      exact isZero_rightDerivedPlus_modulePushforward_comp_chartSectionsAb B S hS f hfqc hfqs V
        hV M hM k (hN M hM k (by clear * - hp; lia)))
    E hqc d hE
  have : IsIso (αV.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    hiso DerivedCategory.Qh RFV αV I hI
  exact (isZero_homologyFunctor_obj_iff_of_isIso FV RFV αV I eE i).1
    ((RFV.obj E).isZero_of_isLE (d + N - 1) i hi)

/-- Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces. There is an
integer `N` such that every right derived functor of the direct image maps complexes with
quasi-coherent cohomology in degrees `≤ d` to complexes in degrees `≤ d + N - 1`. -/
theorem exists_isLE_rightDerivedFunctor_obj_modulePushforward
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) :
    ∃ N : ℕ, ∀ (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
      (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf),
      Rf.IsRightDerivedFunctor α
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) →
      ∀ E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2),
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
          E).IsQuasicoherentOnSite) →
        ∀ d : ℤ, E.IsLE d → (Rf.obj E).IsLE (d + N - 1) := by
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom
  obtain ⟨N, hN⟩ := exists_isZero_rightDerived_modulePushforward_of_qcqs B S hS f hXqc hXqs
    hYqc hYqs
  refine ⟨N, fun Rf α hRf E hqc d hE => ?_⟩
  obtain ⟨I, q, hI, hq⟩ := exists_quasiIso_isKInjective_modules B S hS X.1 X.2
    (DerivedCategory.Q.objPreimage E)
  have eE : DerivedCategory.Q.obj I ≅ E :=
    (asIso (DerivedCategory.Q.map q)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have : IsIso (α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh Rf α I hI
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine (isZero_homologyFunctor_obj_iff_of_isIso (modulePushforward B S hS f) Rf α I eE i).2 ?_
  exact isZero_homology_of_forall_isAffineChart B S hS Y _ i fun V hV =>
    isZero_homology_modulePushforward_comp_chartSectionsAb_of_isLE B S hS f hfqc hfqs hN V hV I hI
      eE hqc d hE i (by clear * - hi; lia)

end Bound

end AlgebraicGeometry.Space

end
