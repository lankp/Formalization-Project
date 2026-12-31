/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardUpperBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismHigherDirectImageVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedFunctorUpperBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# An upper bound for the derived direct image along an affine morphism of algebraic spaces

Let $f \colon X \to Y$ be an affine morphism of algebraic spaces. If $E$ in $D_{QCoh}(X)$ lives in
degrees $\le b$, so does $Rf_*E$.

## Main results

* `AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`: this bound.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
attribute [local instance] enoughInjectives_modules_ringUniverse
attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
attribute [local instance 5000] modulePushforward_additive
attribute [local instance] additive_smallBaseChangeModulePushforward
attribute [local instance] additive_smallBaseChangeModulePushforward_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Functors with vanishing higher derived functors -/

/-- Let $G$ be an additive functor from the modules on an algebraic space $X$ to an abelian category
with exact countable products, which preserves countable products and whose higher derived functors
vanish on quasi-coherent modules. Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, and let $I$ be a
K-injective complex representing $E$. Then $H^i(G(I)) = 0$ for $i > b$. -/
private theorem isZero_homology_mapHomologicalComplex_obj_of_isKInjective
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    [HasProductsOfShape ℕ T] [HasExactLimitsOfShape (Discrete ℕ) T]
    (G : Modules.{u, u} B S hS F hF ⥤ T) [G.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) G]
    (hvan : ∀ M : Modules.{u, u} B S hS F hF, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (1 : ℤ) ≤ p → IsZero ((G.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS F hF) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E) (i : ℤ) (hi : b < i) :
    IsZero (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i) := by
  have hinj := DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
    (C := Modules.{u, u} B S hS F hF)
  let L := G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
    _, _, 0, _, _, 0} L hinj).1
  have : L.HasRightDerivedFunctor W :=
    Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _
  let RG := L.totalRightDerived DerivedCategory.Qh W
  let α := L.totalRightDerivedUnit DerivedCategory.Qh W
  have hle := isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus B S hS F hF G RG α 1 hvan
    E hcoh b hE
  have : IsIso (α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective G RG α hinj I hI
  refine IsZero.of_iso
    (DerivedCategory.isZero_of_isLE (RG.obj E) (b + ((1 : ℕ) : ℤ) - 1) i (by lia))
    (((DerivedCategory.homologyFunctorFactors T i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor T i).mapIso ?_)
  exact ((DerivedCategory.quotientCompQhIso T).app
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).symm ≪≫
    asIso (α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≪≫
    RG.mapIso ((DerivedCategory.quotientCompQhIso (Modules.{u, u} B S hS F hF)).app I ≪≫ eQ)

/-- Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, let $I$ be a K-injective complex representing
$E$, and let $W$ be an affine étale chart. Then $H^i(I(W)) = 0$ for $i > b$. -/
private theorem isZero_homology_evaluationComplex_of_isAffineChart
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS F hF) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E)
    (W : SmallEtale B S hS F) (hW : IsAffineChart B S hS F W)
    (i : ℤ) (hi : b < i) :
    IsZero ((((SheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
      (op W)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i) := by
  have : PreservesLimitsOfShape (Discrete ℕ)
      (SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)
        (op W)) := SheafOfModules.evaluationPreservesLimitsOfShape _ _ _
  refine isZero_homology_mapHomologicalComplex_obj_of_isKInjective B S hS F hF _
    (fun M hM p hp ↦ ?_) E hcoh b hE I hI eQ i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg (by lia)).symm⟩
  refine (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff _
    (rfl : ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ)) M).2 ?_
  exact isZero_rightDerived_evaluation_of_isAffineChart B S hS F hF M hM W hW n (by lia)

/-! ### The sections of the direct image over an étale chart -/

section Pushforward

variable {X Y : AlgebraicSpaces B S hS}

/-- The sections of $f_*I$ over an étale chart $W$ of $Y$ are the sections of $I$ over $W \times_Y
X$. -/
private theorem evaluation_mapHomologicalComplex_smallBaseChangeModulePushforward (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom)
    (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (W : SmallEtale B S hS Y.1) :
    ((PresheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj
      (op W)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((smallBaseChangeModulePushforward.{u, u} B S hS f hrep).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) =
      ((ModuleCat.restrictScalars.{u}
        ((smallBaseChangeSharp B S hS f hrep).hom.app (op W)).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((SheafOfModules.evaluation
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
          (op ((smallBaseChange B S hS f hrep).obj W))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I) := rfl

/-- For an exact functor $E$, $H^i(E(K)) = 0$ if and only if $E(H^i(K)) = 0$. -/
private theorem isZero_homology_map_iff {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {K : CochainComplex C ℤ} (i : ℤ) :
    IsZero (((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i) ↔
      IsZero (E.obj (K.homology i)) :=
  ((DCAG.Homology.exactHomologyIso E i).app K).isZero_iff

/-- Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, and let $I$ be a K-injective complex
representing $E$. For $i > b$ the $i$-th cohomology presheaf of $f_*I$ vanishes on the affine étale
charts of $Y$, for the direct image along the base change of charts. -/
private theorem isZero_evaluation_homology_smallBaseChangeModulePushforward (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (hf : IsAffineHom B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E)
    (W : SmallEtale B S hS Y.1) (hW : IsAffineChart B S hS Y.1 W)
    (i : ℤ) (hi : b < i) :
    IsZero ((PresheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj (op W)).obj
      ((((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((smallBaseChangeModulePushforward.{u, u} B S hS f hrep).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).homology i)) := by
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u}
      ((smallBaseChangeSharp B S hS f hrep).hom.app (op W)).hom) :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{u}
      ((smallBaseChangeSharp B S hS f hrep).hom.app (op W)).hom) :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  have hvan := isZero_homology_evaluationComplex_of_isAffineChart B S hS X.1 X.2 E hcoh b hE
    I hI eQ ((smallBaseChange B S hS f hrep).obj W)
    (isAffine_smallBaseChange_obj B S hS f hrep hf W hW) i hi
  refine (isZero_homology_map_iff _ i).1 ?_
  rw [evaluation_mapHomologicalComplex_smallBaseChangeModulePushforward B S hS f hrep I W]
  exact (isZero_homology_map_iff (ModuleCat.restrictScalars.{u}
    ((smallBaseChangeSharp B S hS f hrep).hom.app (op W)).hom) i).2 (Functor.map_isZero _ hvan)

/-- Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, and let $I$ be a K-injective complex
representing $E$. For $i > b$ the $i$-th cohomology presheaf of $f_*I$ vanishes on the affine étale
charts of $Y$. -/
private theorem isZero_evaluation_homology_modulePushforward (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E)
    (W : SmallEtale B S hS Y.1) (hW : IsAffineChart B S hS Y.1 W)
    (i : ℤ) (hi : b < i) :
    IsZero ((PresheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj (op W)).obj
      ((((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((modulePushforward B S hS f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).homology i)) := by
  have hrep := relativelyRepresentable_of_isAffineHom B S hS f hf
  have : (modulePushforward B S hS f).PreservesZeroMorphisms := inferInstance
  have : (smallBaseChangeModulePushforward.{u, u} B S hS f hrep).PreservesZeroMorphisms :=
    inferInstance
  have ecx : ((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ≅
      ((smallBaseChangeModulePushforward.{u, u} B S hS f hrep).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (modulePushforwardChartIso B S hS f hrep).app (I.X n))
      (fun n m _ ↦ ((modulePushforwardChartIso B S hS f hrep).hom.naturality (I.d n m)).symm)
  exact IsZero.of_iso (isZero_evaluation_homology_smallBaseChangeModulePushforward B S hS f hrep
      hf E hcoh b hE I hI eQ W hW i hi)
    ((PresheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj (op W)).mapIso
      ((HomologicalComplex.homologyFunctor
        (PresheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)
        (ComplexShape.up ℤ) i).mapIso
        (((SheafOfModules.forget
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).mapIso ecx)))

/-! ### Sheafifying the presheaf-level cohomology -/

/-- Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, and let $I$ be a K-injective complex
representing $E$. For $i > b$ the sheafification of the $i$-th cohomology presheaf of $f_*I$
vanishes. -/
private theorem isZero_sheafification_homology_modulePushforward (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E) (i : ℤ) (hi : b < i) :
    IsZero ((PresheafOfModules.sheafification
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)).obj
      ((((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((modulePushforward B S hS f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).homology i)) := by
  refine DCAG.Cohomology.ModuleDirectImageOnACover.isZero_moduleSheafification_of_locallyZero
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O) _ (fun V x ↦ ?_)
  have hsub : ∀ W' : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 W' →
      Subsingleton (ToType (((((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((modulePushforward B S hS f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).homology i).presheaf.obj (op W'))) :=
    fun W' hW' ↦ ModuleCat.isZero_iff_subsingleton.mp
      (isZero_evaluation_homology_modulePushforward B S hS f hf E hcoh b hE I hI eQ W' hW' i hi)
  obtain ⟨ι, Ui, gi, hcov, haffchart⟩ := hasEnoughObjects_isAffineChart B S hS Y.1 V
  refine (SmallEtale.topology B S hS Y.1).superset_covering
    ((Sieve.generate_le_iff (Presieve.ofArrows Ui gi) _).mpr ?_) hcov
  rintro W k ⟨idx⟩
  have := hsub (Ui idx) (haffchart idx)
  exact Subsingleton.elim _ _

/-- Let $E$ in $D_{QCoh}(X)$ live in degrees $\le b$, and let $I$ be a K-injective complex
representing $E$. Then $H^i(f_*I) = 0$ for $i > b$. -/
private theorem isZero_homology_mapHomologicalComplex_modulePushforward (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) j).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hI : I.IsKInjective) (eQ : DerivedCategory.Q.obj I ≅ E) (i : ℤ) (hi : b < i) :
    IsZero ((((modulePushforward B S hS f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology i) := by
  refine IsZero.of_iso ?_ ((HomotopyCategory.homologyFunctorFactors
    (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ) i).app
    (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).symm
  refine IsZero.of_iso ?_
    ((DCAG.Cohomology.SiteCohomologyPresheaf.homotopySheafificationHomologyIso
      (smallEtaleRingedSite B S hS Y.1 Y.2) i).app
      ((HomotopyCategory.quotient (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ)).obj
        (((modulePushforward B S hS f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I))).symm
  refine IsZero.of_iso (isZero_sheafification_homology_modulePushforward B S hS f hf E hcoh b hE
    I hI eQ i hi) ((PresheafOfModules.sheafification
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)).mapIso ?_)
  exact (DerivedCategory.homologyFunctorFactorsh
      (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj) i).app _ ≪≫
    (HomotopyCategory.homologyFunctorFactors
      (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)
      (ComplexShape.up ℤ) i).app
      (((SheafOfModules.forget
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))

/-! ### The bound on the derived direct image -/

/-- Let $f \colon X \to Y$ be an affine morphism of algebraic spaces. If $E$ in $D_{QCoh}(X)$ lives
in degrees $\le b$, so does $Rf_*E$ ([Stacks, Tag 08D5] (2) for an affine morphism). -/
theorem isLE_derivedModulePushforward_obj_of_isAffineHom (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom)
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) : (Rf.obj E).IsLE b := by
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_modules B S hS X.1 X.2
    (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map s) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact hs
  have eQ : DerivedCategory.Q.obj I ≅ E :=
    (asIso (DerivedCategory.Q.map s)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have hiso := isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh Rf α I hI
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hz := IsZero.of_iso (isZero_homology_mapHomologicalComplex_modulePushforward B S hS f hf E
      hcoh b hE I hI eQ i hi)
    ((DerivedCategory.homologyFunctorFactors (Modules.{u, u} B S hS Y.1 Y.2) i).app
      (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
  refine IsZero.of_iso hz ((DerivedCategory.homologyFunctor
    (Modules.{u, u} B S hS Y.1 Y.2) i).mapIso ?_)
  refine (Rf.mapIso eQ).symm ≪≫ ?_
  refine (Rf.mapIso ((DerivedCategory.quotientCompQhIso
    (Modules.{u, u} B S hS X.1 X.2)).app I)).symm ≪≫ ?_
  exact (@asIso _ _ _ _ _ hiso).symm ≪≫
    (DerivedCategory.quotientCompQhIso (Modules.{u, u} B S hS Y.1 Y.2)).app
      (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

end Pushforward

end AlgebraicGeometry.Space
