/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
import Preliminaries.DerivedCategories.DistinguishedOfIso
import Preliminaries.DerivedCategories.MapTotalComplex
import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedUniqueIso
import Preliminaries.MoreOnAlgebra.KFlat.Iso
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse

/-!
# Stalks of the derived pullback of sheaves of modules on a scheme

Let $f : X \to Y$ be a morphism of schemes and $x \in X$.  The stalk functor at $x$ is exact, and
$$(Lf^*K)_x \cong \mathcal{O}_{X,x} \otimes^L_{\mathcal{O}_{Y,f(x)}} K_{f(x)},$$
naturally in $K$.  The isomorphism is determined by its compatibility with the comparisons of both
derived functors.

## Main definitions

* `AlgebraicGeometry.derivedStalkFunctor`: the stalk functor on unbounded derived categories.
* `AlgebraicGeometry.pullbackComparisonOnComplex`: the map $Lf^*P \to f^*P$ for a complex $P$.
* `AlgebraicGeometry.derivedPullbackStalkIso`: the isomorphism above.

## Main results

* `AlgebraicGeometry.kFlat_modulesStalkFunctor`: the stalks of a K-flat complex are K-flat.
* `AlgebraicGeometry.isIso_pullbackComparisonOnComplex_of_kFlat`: $Lf^*P \to f^*P$ is an isomorphism
  for a K-flat complex $P$.
* `AlgebraicGeometry.exists_unique_derivedPullbackStalkIso`: existence and uniqueness of the
  isomorphism.

## Implementation notes

The derived categories are arbitrary models: the locally small one and the standard one are both
used. `SheafOfModules.stalkFunctor` has values in modules over the `RingCat`-valued stalk,
`DCAG.ModuleSkyscraper.modulesStalkFunctor` in modules over $\mathcal{O}_{X,x}$.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction DCAG.ModuleSkyscraper
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.Cohomology.KFlatDerivedPullback
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u w

namespace AlgebraicGeometry

/-- A derived category of `X.Modules` is one of the modules over the sheaf of rings of the ringed
space underlying `X`, the category on which the derived pullback is defined. -/
local instance instHasDerivedCategoryRingedSpaceModules {Z : Scheme.{u}}
    [h : HasDerivedCategory.{w} Z.Modules] :
    HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Z.toSheafedSpace)) := h

section StalkFunctor

variable {X : Scheme.{u}} (x : X)

/-- The `RingCat`-valued stalk of the structure sheaf is the local ring $\mathcal{O}_{X,x}$.  It is
reducible so that the lemmas on `SemilinearStalk.commStalkRingEquiv` apply. -/
abbrev ringCatStalkRingEquiv :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x) ≃+* ToType (X.presheaf.stalk x) :=
  SemilinearStalk.commStalkRingEquiv X.presheaf x

/-- The stalk of a sheaf of modules over $\mathcal{O}_{X,x}$ is the stalk over the `RingCat`-valued
stalk of the structure sheaf, with scalars restricted along `ringCatStalkRingEquiv`. -/
def restrictScalarsStalkObjIso (M : X.Modules) :
    (ModuleCat.restrictScalars (ringCatStalkRingEquiv x).symm.toRingHom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj M) ≅
      (modulesStalkFunctor X x).obj M where
  hom := ConcreteCategory.ofHom (C := ModuleCat.{u} (ToType (X.presheaf.stalk x)))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        have h := SemilinearStalk.comm_smul_eq X.presheaf x M.val
          ((ringCatStalkRingEquiv x).symm r) m
        rw [RingEquiv.apply_symm_apply] at h
        exact h.symm }
  inv := ConcreteCategory.ofHom (C := ModuleCat.{u} (ToType (X.presheaf.stalk x)))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        have h := SemilinearStalk.comm_smul_eq X.presheaf x M.val
          ((ringCatStalkRingEquiv x).symm r) m
        rw [RingEquiv.apply_symm_apply] at h
        exact h }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism `restrictScalarsStalkObjIso` in every degree of a complex. -/
def stalkComplexIso (P : CochainComplex X.Modules ℤ) :
    ((ModuleCat.restrictScalars (ringCatStalkRingEquiv x).symm.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) ≅
      ((modulesStalkFunctor X x).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ restrictScalarsStalkObjIso x (P.X i))
    (fun _ _ _ ↦ rfl)

/-- The stalk functor preserves finite limits. -/
instance modulesStalkFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (modulesStalkFunctor X x) := by
  have h : PreservesFiniteLimits (modulesStalkFunctor X x ⋙
      forget₂ (ModuleCat.{u} (ToType (X.presheaf.stalk x))) AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (modulesStalkFunctor X x)
    (forget₂ (ModuleCat.{u} (ToType (X.presheaf.stalk x))) AddCommGrpCat.{u})

/-- The stalk functor preserves colimits. -/
instance modulesStalkFunctor_preservesColimits :
    PreservesColimits (modulesStalkFunctor X x) :=
  (modulesStalkSkyAdjunction X x).leftAdjoint_preservesColimits

/-- The stalk functor is additive. -/
instance modulesStalkFunctor_additive :
    (modulesStalkFunctor X x).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (modulesStalkFunctor X x)
  Functor.additive_of_preservesBinaryBiproducts _

/-- The complex of stalks at $x$ of a K-flat complex of $\mathcal{O}_X$-modules is K-flat over
$\mathcal{O}_{X,x}$. -/
theorem kFlat_modulesStalkFunctor (P : CochainComplex X.Modules ℤ)
    (hP : KFlatComplex X.toSheafedSpace P) :
    CochainComplex.KFlat
      (((modulesStalkFunctor X x).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  CochainComplex.KFlat.of_iso (stalkComplexIso x P)
    (CochainComplex.DerivedTensor.isKFlat_restrictScalars_of_ringEquiv.{u, u}
      (ringCatStalkRingEquiv x).symm _
      ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise X.sheaf P).1 hP x))

/-- The stalk functor on unbounded derived categories. -/
def derivedStalkFunctor [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w} (ModuleCat.{u} (X.presheaf.stalk x))] :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x)) :=
  (modulesStalkFunctor X x).mapDerivedCategory

end StalkFunctor

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Comparison

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The map $Lf^*P \to f^*P$ for a complex $P$ of $\mathcal{O}_Y$-modules. -/
def pullbackComparisonOnComplex (P : CochainComplex Y.Modules ℤ) :
    (derivedPullback
        f.toLRSHom.toShHom).obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj
        (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  ((derivedPullback
        f.toLRSHom.toShHom).mapIso
      ((DerivedCategory.quotientCompQhIso Y.Modules).app P).symm).hom ≫
    (derivedPullbackComparison
        f.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P) ≫
    (DerivedCategory.Qh.mapIso
      (((modulePullback f.toLRSHom.toShHom).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app P)).hom ≫
    ((DerivedCategory.quotientCompQhIso X.Modules).app _).hom

/-- The maps $Lf^*P \to f^*P$ as a natural transformation in $P$. -/
private def pullbackComparisonNatTrans :
    DerivedCategory.Q ⋙ derivedPullback f.toLRSHom.toShHom ⟶
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso Y.Modules).inv _ ≫
    Functor.whiskerLeft (HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ))
      (derivedPullbackComparison f.toLRSHom.toShHom) ≫
    Functor.whiskerRight
      ((modulePullback f.toLRSHom.toShHom).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
      DerivedCategory.Qh ≫
    Functor.whiskerLeft ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso X.Modules).hom

/-- For a K-flat complex $P$ the map $Lf^*P \to f^*P$ is an isomorphism. -/
theorem isIso_pullbackComparisonOnComplex_of_kFlat (P : CochainComplex Y.Modules ℤ)
    (hP : KFlatComplex Y.toSheafedSpace P) :
    IsIso (pullbackComparisonOnComplex f P) := by
  have hcmp := LeftDerivedByResolutions.isIso_app_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y.toSheafedSpace))
      (ComplexShape.up ℤ))
    (IsKFlat Y.toSheafedSpace)
    (hasResolutions_isKFlat Y.toSheafedSpace)
    (pullbackOnHomotopy f.toLRSHom.toShHom)
    (pullbackInvertsQuasiIso_isKFlat
      f.toLRSHom.toShHom)
    DerivedCategory.Qh
    (derivedPullback f.toLRSHom.toShHom)
    (derivedPullbackComparison
      f.toLRSHom.toShHom) _ hP
  have h1 : IsIso (((derivedPullback
      f.toLRSHom.toShHom).mapIso
      ((DerivedCategory.quotientCompQhIso Y.Modules).app P).symm).hom) := inferInstance
  have h3 : IsIso ((DerivedCategory.Qh.mapIso
      (((modulePullback f.toLRSHom.toShHom).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app P)).hom) := inferInstance
  have h4 : IsIso (((DerivedCategory.quotientCompQhIso X.Modules).app
      (((modulePullback f.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)).hom) := inferInstance
  unfold pullbackComparisonOnComplex
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' hcmp (IsIso.comp_isIso' h3 h4))

end Comparison

variable (x : X) [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
  [HasDerivedCategory.{w} (ModuleCat.{u} (X.presheaf.stalk x))]

/-- The map $(Lf^*P)_x \to \mathcal{O}_{X,x} \otimes P_{f(x)}$, natural in the complex $P$. -/
private def stalkPullbackComparison :
    DerivedCategory.Q ⋙ derivedPullback f.toLRSHom.toShHom ⋙ derivedStalkFunctor x ⟶
      (modulesStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q :=
  Functor.whiskerRight (pullbackComparisonNatTrans f) (derivedStalkFunctor x) ≫
    Functor.whiskerLeft ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
      (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight
      (NatIso.mapHomologicalComplex (pullbackStalkIso f x).symm (ComplexShape.up ℤ)).hom
      DerivedCategory.Q

/-- For a K-flat complex $P$ the map $(Lf^*P)_x \to \mathcal{O}_{X,x} \otimes P_{f(x)}$ is an
isomorphism. -/
private lemma isIso_stalkPullbackComparison_app (P : CochainComplex Y.Modules ℤ)
    (hP : KFlatComplex Y.toSheafedSpace P) : IsIso ((stalkPullbackComparison f x).app P) := by
  have hc := isIso_pullbackComparisonOnComplex_of_kFlat f P hP
  have g1 : IsIso ((derivedStalkFunctor x).map (pullbackComparisonOnComplex f P)) :=
    ((derivedStalkFunctor x).mapIso (@asIso _ _ _ _ _ hc)).isIso_hom
  have g2 : IsIso (((modulesStalkFunctor X x).mapDerivedCategoryFactors.app
      (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).hom) :=
    inferInstance
  have g3 : IsIso (DerivedCategory.Q.map (((NatIso.mapHomologicalComplex
      (pullbackStalkIso f x).symm (ComplexShape.up ℤ)).app P).hom)) :=
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (pullbackStalkIso f x).symm (ComplexShape.up ℤ)).app P)).isIso_hom
  exact IsIso.comp_isIso' g1 (IsIso.comp_isIso' g2 g3)

variable [HasDerivedCategory.{w} (ModuleCat.{u} (Y.presheaf.stalk (f x)))]

/-- The map $\mathcal{O}_{X,x} \otimes^L P_{f(x)} \to \mathcal{O}_{X,x} \otimes P_{f(x)}$, natural
in the complex $P$. -/
private def stalkExtendScalarsComparison :
    DerivedCategory.Q ⋙ derivedStalkFunctor (f x) ⋙
        (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor ⟶
      (modulesStalkFunctor Y (f x) ⋙
        ModuleCat.extendScalars (f.stalkMap x).hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q :=
  Functor.whiskerRight (modulesStalkFunctor Y (f x)).mapDerivedCategoryFactors.hom _ ≫
    Functor.whiskerLeft ((modulesStalkFunctor Y (f x)).mapHomologicalComplex (ComplexShape.up ℤ))
      (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).comparison

omit [HasDerivedCategory.{w} X.Modules] in
/-- For a K-flat complex $P$ the map
$\mathcal{O}_{X,x} \otimes^L P_{f(x)} \to \mathcal{O}_{X,x} \otimes P_{f(x)}$ is an isomorphism. -/
private lemma isIso_stalkExtendScalarsComparison_app (P : CochainComplex Y.Modules ℤ)
    (hP : KFlatComplex Y.toSheafedSpace P) :
    IsIso ((stalkExtendScalarsComparison f x).app P) := by
  let T := totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom
  have := T.comparison_isIso_of_kFlat _ (kFlat_modulesStalkFunctor (f x) P hP)
  change IsIso (T.functor.map ((modulesStalkFunctor Y (f x)).mapDerivedCategoryFactors.hom.app P) ≫
    T.comparison.app _)
  infer_instance

/-- There is exactly one natural isomorphism
$(Lf^*K)_x \cong \mathcal{O}_{X,x} \otimes^L_{\mathcal{O}_{Y,f(x)}} K_{f(x)}$ that for every complex
$P$ is compatible with the maps $Lf^*P \to f^*P$ and
$\mathcal{O}_{X,x} \otimes^L P_{f(x)} \to \mathcal{O}_{X,x} \otimes P_{f(x)}$ and with the
isomorphism $(f^*P)_x \cong \mathcal{O}_{X,x} \otimes P_{f(x)}$. -/
theorem exists_unique_derivedPullbackStalkIso :
    let T := totalDerivedExtensionScalars.{u, u, u}
      (f.stalkMap x).hom
    ∃! e : derivedPullback
        f.toLRSHom.toShHom ⋙ derivedStalkFunctor x ≅ derivedStalkFunctor (f x) ⋙ T.functor,
      ∀ P : CochainComplex Y.Modules ℤ,
        e.hom.app (DerivedCategory.Q.obj P) ≫
            T.functor.map ((modulesStalkFunctor Y
              (f x)).mapDerivedCategoryFactors.hom.app P) ≫
            T.comparison.app (((modulesStalkFunctor Y
              (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
          (derivedStalkFunctor x).map (pullbackComparisonOnComplex f P) ≫
            (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
              (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
            DerivedCategory.Q.map
              ((NatIso.mapHomologicalComplex
                (pullbackStalkIso f x).symm
                (ComplexShape.up ℤ)).hom.app P) := by
  let E := modulesStalkFunctor Y (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom
  have : (ModuleCat.extendScalars.{u, u, u} (f.stalkMap x).hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).isLeftAdjoint
  have : (ModuleCat.extendScalars.{u, u, u} (f.stalkMap x).hom).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (ModuleCat.extendScalars.{u, u, u} (f.stalkMap x).hom)
    Functor.additive_of_preservesBinaryBiproducts _
  have hP (K : CochainComplex Y.Modules ℤ) :
      ∃ P, KFlatComplex Y.toSheafedSpace P ∧ ∃ s : P ⟶ K, QuasiIso s := by
    obtain ⟨P, s, hP, -, hs, -⟩ := exists_kFlatResolution Y.toSheafedSpace K
    exact ⟨P, hP, s, hs⟩
  obtain ⟨e, he, hu⟩ :=
    CategoryTheory.LeftDerivedByResolutions.existsUnique_iso_of_cochainComplex_resolutions
      (Uh := E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (Functor.isoWhiskerRight (E.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
          DerivedCategory.Qh ≪≫
        Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso _))
      (fun P ↦ KFlatComplex Y.toSheafedSpace P) hP _ _
      (stalkPullbackComparison f x) (stalkExtendScalarsComparison f x)
      (isIso_stalkPullbackComparison_app f x) (isIso_stalkExtendScalarsComparison_app f x)
  exact ⟨e, fun P ↦ he P, fun e' he' ↦ hu e' fun P ↦ he' P⟩

/-- The natural isomorphism
$(Lf^*K)_x \cong \mathcal{O}_{X,x} \otimes^L_{\mathcal{O}_{Y,f(x)}} K_{f(x)}$. -/
def derivedPullbackStalkIso :
    derivedPullback f.toLRSHom.toShHom ⋙
        derivedStalkFunctor x ≅
      derivedStalkFunctor (f x) ⋙
        (totalDerivedExtensionScalars.{u, u, u}
          (f.stalkMap x).hom).functor :=
  Classical.choose (exists_unique_derivedPullbackStalkIso f x).exists

/-- The isomorphism `derivedPullbackStalkIso` is compatible with the comparisons of both derived
functors and with the isomorphism $(f^*P)_x \cong \mathcal{O}_{X,x} \otimes P_{f(x)}$. -/
theorem derivedPullbackStalkIso_comp_comparison (P : CochainComplex Y.Modules ℤ) :
    let T := totalDerivedExtensionScalars.{u, u, u}
      (f.stalkMap x).hom
    (derivedPullbackStalkIso f x).hom.app (DerivedCategory.Q.obj P) ≫
        T.functor.map ((modulesStalkFunctor Y
          (f x)).mapDerivedCategoryFactors.hom.app P) ≫
        T.comparison.app (((modulesStalkFunctor Y
          (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
      (derivedStalkFunctor x).map (pullbackComparisonOnComplex f P) ≫
        (modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
          (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (pullbackStalkIso f x).symm
            (ComplexShape.up ℤ)).hom.app P) :=
  (Classical.choose_spec (exists_unique_derivedPullbackStalkIso f x).exists) P

end AlgebraicGeometry

end
