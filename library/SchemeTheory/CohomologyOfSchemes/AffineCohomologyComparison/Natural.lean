/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyComparison/Natural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear

/-!
# Naturality of the cohomology along an affine morphism

Let `f : X ⟶ S` be affine.  The isomorphism `H^n(X, F) ≅ H^n(S, f_* F)` for quasi-coherent `F` is
natural in `F`, and commutes with the action of a base ring.

## Main definitions

* `singleRightDerivedUnit`: the natural transformation `F(−)[0] ⟶ RF((−)[0])`.

## Main results

* `rightDerivedCollapseIso_naturality`: `R^n(G ∘ F)(X) ≅ R^n G (F X)` is natural in `F`-acyclic `X`.
* `cohomologyIsoPushforward_naturality`: the isomorphism above is natural.
* `cohomologyIsoPushforward_baseSmul`: it commutes with the multiplication by a scalar.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 015M, 089W
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.AffineBase
open AlgebraicGeometry (moduleGlobalSections)
open scoped AlgebraicGeometry ModuleCat.Algebra

namespace DCAG.Cohomology.AffineComparison

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Collapse

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

/-- The unit `F(-)[0] ⟶ RF((-)[0])`, as a natural transformation. -/
def singleRightDerivedUnit :
    F ⋙ DerivedCategory.Plus.singleFunctor B 0 ⟶
      DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus :=
  (Functor.mapSingleFunctorCompQhIso F).inv ≫
    Functor.whiskerLeft (HomotopyCategory.Plus.singleFunctor A 0)
      F.rightDerivedFunctorPlusUnith ≫
    Functor.whiskerRight (Functor.singleFunctorPlusIsoCompQh (A := A) 0).inv
      F.rightDerivedFunctorPlus

omit [EnoughInjectives B] in
/-- The component of `singleRightDerivedUnit` at an `F`-acyclic object is the inverse of
`rightDerivedFunctorPlusObjSingleIso`. -/
theorem singleRightDerivedUnit_app (X : A) (hX : F.rightAcyclic X) :
    (singleRightDerivedUnit F).app X = (rightDerivedFunctorPlusObjSingleIso F X hX).inv := by
  have := isIso_rightDerivedFunctorPlusUnith_app_of_rightAcyclic F X hX
  simp [singleRightDerivedUnit, rightDerivedFunctorPlusObjSingleIso, asIso]

omit [EnoughInjectives B] in
/-- `rightDerivedFunctorPlusObjSingleIso` is natural for morphisms of `F`-acyclic objects. -/
theorem rightDerivedFunctorPlusObjSingleIso_naturality {X Y : A} (φ : X ⟶ Y)
    (hX : F.rightAcyclic X) (hY : F.rightAcyclic Y) :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map φ) ≫
        (rightDerivedFunctorPlusObjSingleIso F Y hY).hom =
      (rightDerivedFunctorPlusObjSingleIso F X hX).hom ≫
        (DerivedCategory.Plus.singleFunctor B 0).map (F.map φ) := by
  have h := (singleRightDerivedUnit F).naturality φ
  rw [singleRightDerivedUnit_app F X hX, singleRightDerivedUnit_app F Y hY] at h
  have h' : (DerivedCategory.Plus.singleFunctor B 0).map (F.map φ) ≫
      (rightDerivedFunctorPlusObjSingleIso F Y hY).inv =
    (rightDerivedFunctorPlusObjSingleIso F X hX).inv ≫
      F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map φ) := h
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h', Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `rightDerivedPlusCollapseIso` is natural for morphisms of `F`-acyclic objects. -/
theorem rightDerivedPlusCollapseIso_naturality
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I))
    {X Y : A} (φ : X ⟶ Y) (hX : F.rightAcyclic X) (hY : F.rightAcyclic Y) (n : ℤ) :
    ((F ⋙ G).rightDerivedPlus n).map φ ≫ (rightDerivedPlusCollapseIso F G hFG Y hY n).hom =
      (rightDerivedPlusCollapseIso F G hFG X hX n).hom ≫
        (G.rightDerivedPlus n).map (F.map φ) := by
  dsimp only [rightDerivedPlusCollapseIso, Functor.rightDerivedPlus, Functor.comp_map,
    Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (DerivedCategory.Plus.homologyFunctor C n).map ?_
  rw [Iso.app_hom, Iso.app_hom, ← Category.assoc,
    (CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F G hFG).hom.naturality
      ((DerivedCategory.Plus.singleFunctor A 0).map φ)]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    rightDerivedFunctorPlusObjSingleIso_naturality F φ hX hY]

/-- `rightDerivedCollapseIso` is natural for morphisms of `F`-acyclic objects. -/
theorem rightDerivedCollapseIso_naturality
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I))
    {X Y : A} (φ : X ⟶ Y) (hX : F.rightAcyclic X) (hY : F.rightAcyclic Y) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map φ ≫ (rightDerivedCollapseIso F G hFG Y hY n).hom =
      (rightDerivedCollapseIso F G hFG X hX n).hom ≫ (G.rightDerived n).map (F.map φ) := by
  dsimp only [rightDerivedCollapseIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc]
  rw [reassoc_of% ((DCAG.DerivedIndexing.rightDerivedIso (F ⋙ G) n).hom.naturality φ),
    reassoc_of% (rightDerivedPlusCollapseIso_naturality F G hFG φ hX hY (n : ℤ)),
    (DCAG.DerivedIndexing.rightDerivedIso G n).inv.naturality (F.map φ)]

end Collapse

section Comparison

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/-- `restrictScalarsRightDerivedIso` is natural in the module. -/
theorem restrictScalarsRightDerivedIso_naturality {F F' : X.Modules} (φ : F ⟶ F')
    (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).map
          (((moduleGlobalSections X).rightDerived n).map φ) ≫
        (restrictScalarsRightDerivedIso f F' n).hom =
      (restrictScalarsRightDerivedIso f F n).hom ≫
        ((AlgebraicGeometry.Scheme.Modules.pushforward f ⋙
          moduleGlobalSections S).rightDerived n).map φ := by
  dsimp only [restrictScalarsRightDerivedIso, Iso.app_hom]
  exact (DCAG.Cohomology.ModuleComparison.rightDerivedCompIso (moduleGlobalSections X)
    (ModuleCat.restrictScalars.{u} f.appTop.hom)
    (AlgebraicGeometry.Scheme.Modules.pushforward f ⋙ moduleGlobalSections S)
    (sectionsRestrictionIsoTop f) n).hom.naturality φ

/-- `cohomologyIsoPushforward` is natural in the module. -/
theorem cohomologyIsoPushforward_naturality [AlgebraicGeometry.IsAffineHom f]
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent] (φ : F ⟶ F') (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).map
          (((moduleGlobalSections X).rightDerived n).map φ) ≫
        (cohomologyIsoPushforward f F' n).hom =
      (cohomologyIsoPushforward f F n).hom ≫
        ((moduleGlobalSections S).rightDerived n).map
          ((AlgebraicGeometry.Scheme.Modules.pushforward f).map φ) := by
  dsimp only [cohomologyIsoPushforward, Iso.trans_hom]
  simp only [Category.assoc]
  rw [reassoc_of% (restrictScalarsRightDerivedIso_naturality f φ n),
    rightDerivedCollapseIso_naturality (AlgebraicGeometry.Scheme.Modules.pushforward f)
      (moduleGlobalSections S) (rightAcyclic_moduleGlobalSections_pushforward_obj f) φ
      (rightAcyclic_pushforward_of_isAffineHom f F)
      (rightAcyclic_pushforward_of_isAffineHom f F') n]

end Comparison

section Scalars

variable {R : Type u} [CommRing R] (Y : Over (AlgebraicGeometry.Spec (.of R)))

/-- For a scheme over `Spec R`, `r ∈ R` acts on `H^n(X, F)` as `H^n(X, −)` of the multiplication by
`r`. -/
theorem rightDerived_map_baseSmul_hom (F : Y.left.Modules) (n : ℕ) (r : R)
    (z : ((((moduleGlobalSections Y.left).rightDerived n).obj F) : Type u)) :
    letI := AlgebraicGeometry.modulesLinear R Y
    (((moduleGlobalSections Y.left).rightDerived n).map (r • 𝟙 F)).hom z =
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv ≫ Y.hom.appTop).hom r • z := by
  let := AlgebraicGeometry.modulesLinear R Y
  let := baseSectionsAlgebra R Y
  have := linear_rightDerived_moduleGlobalSections R Y n
  have halg : (algebraMap R Γ(Y.left, ⊤)) r =
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv ≫ Y.hom.appTop).hom r := by
    have hres : ∀ s : Γ(Y.left, ⊤),
        (Y.left.ringCatSheaf.obj.map
          (TopologicalSpace.Opens.leTop (⊤ : Y.left.Opens)).op).hom s = s := by
      exact fun s ↦ congr(($(Y.left.ringCatSheaf.obj.map_id (op ⊤))).hom s)
    change AlgebraicGeometry.baseRingToSections R Y (op ⊤) r = _
    exact hres _
  let H := (moduleGlobalSections Y.left).rightDerived n
  exact (congrArg (fun φ : H.obj F ⟶ H.obj F ↦ φ.hom z) ((H.map_smul r (𝟙 F)).trans
    (congrArg (r • ·) (H.map_id F)))).trans (congrArg (· • z) halg)

/-- For a scheme `Y` over `Spec R` and an affine `f : Y ⟶ S`, `cohomologyIsoPushforward` takes the
action of `r ∈ R` on `H^n(Y, F)` to `H^n(S, f_*(r • 𝟙))`. -/
theorem cohomologyIsoPushforward_baseSmul {S : AlgebraicGeometry.Scheme.{u}}
    (f : Y.left ⟶ S) [AlgebraicGeometry.IsAffineHom f]
    (F : Y.left.Modules) [F.IsQuasicoherent] (n : ℕ) (r : R)
    (z : ((((moduleGlobalSections Y.left).rightDerived n).obj F) : Type u)) :
    letI := AlgebraicGeometry.modulesLinear R Y
    (cohomologyIsoPushforward f F n).hom.hom
        (((AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv ≫ Y.hom.appTop).hom r • z) =
      (((moduleGlobalSections S).rightDerived n).map
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).map (r • 𝟙 F))).hom
          ((cohomologyIsoPushforward f F n).hom.hom z) := by
  let := AlgebraicGeometry.modulesLinear R Y
  rw [← rightDerived_map_baseSmul_hom Y F n r z]
  exact congrArg (fun φ : (ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections Y.left).rightDerived n).obj F) ⟶
      ((moduleGlobalSections S).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) ↦ φ.hom z)
    (cohomologyIsoPushforward_naturality f (r • 𝟙 F) n)

end Scalars

end DCAG.Cohomology.AffineComparison
