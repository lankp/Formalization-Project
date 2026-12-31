/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleAtlasCriterion
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.FormalFunctionsAdicLimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChangeIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleRingedSiteEssentiallySmall
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupSecondCentreChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicRepresentableComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubschemeOfIdeal
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DiagonalLocallyOfFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOfMonomorphism
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.InfinitesimalNeighbourhood
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SpectrumOfCountableRing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SymmetricAlgebraHomExt
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecUniversalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.StructureModuleMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineOpenSubspaceOfRepr
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteSchemeClosedInFiniteFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.AdicSectionsAffineDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperMorphismSupport
public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import Preliminaries.CommutativeAlgebra.Etale.DirectedColimitPresentation
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Preliminaries.SheavesOfModules.Topologies.CoherentInternalHomOnSite
public import SchemeTheory.AlgebraicAndFormalGeometry.FormalCurve.SpaceTower
public import SchemeTheory.Descent.Scheme.DescentTransport
public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponent
public import SchemeTheory.GroupoidSchemes.OverField.Multiplication
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.LimitsOfSchemes.AffineFromSurjectiveUniversallyClosed
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.FinitePresentationFromDenseOpen
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityAscent
public import SchemeTheory.MorphismsOfSchemes.Open.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.ClosedImmersion
public import SchemeTheory.Varieties.Geometrically.ReducedProduct

/-!
# Morphisms to the spectrum of a symmetric algebra

Let `𝒢` be a quasi-coherent module on an algebraic space `X` and `𝐀(𝒢)` the relative spectrum of its
symmetric algebra.  For `x : Y ⟶ X`, the morphisms `Y ⟶ 𝐀(𝒢)` over `X` are the linear forms
`x^*𝒢 ⟶ 𝒪_Y`, compatibly with inverse images.

## Main definitions

* `AlgebraicGeometry.Space.symmetricSpec`: the space `𝐀(𝒢)`.
* `AlgebraicGeometry.Space.symmetricAlgebraHomEquiv`: homomorphisms of algebras from `Sym(𝒢)` are
  linear maps from `𝒢`.
* `AlgebraicGeometry.Space.linearFormEquiv`: morphisms to `𝐀(𝒢)` are linear forms.
* `AlgebraicGeometry.Space.linearFormPullback`: the inverse image of a linear form.

## Main results

* `AlgebraicGeometry.Space.linearFormEquiv_homMk_comp`: the bijection is compatible with inverse
  images.

## Implementation notes

The size condition of `AlgebraicGeometry.Space.boundedRelativeSpec`, that the sections of `Sym(𝒢)`
over a chart are fewer than the cutoff of the site, is an argument; it holds for `𝒢` of finite
presentation.

## References

* [Stacks, Tags 01LQ and 081V]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y Z : AlgebraicSpaces B S hS}

/-- The generators of the symmetric algebra, as a linear map. -/
def symmetricAlgebraGenHom (G : Modules.{u, u} B S hS X.1 X.2) :
    G ⟶ AlgebraSheaf.underlyingModule (symmetricAlgebraSheaf B S hS X G) where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun s : G.val.obj V ↦
        ((symmetricAlgebra B S hS X G).ungradedIncl 1
          ((symmetricAlgebraGen B S hS X G).val.app V s) :
          (AlgebraSheaf.underlyingModule (symmetricAlgebraSheaf B S hS X G)).val.obj V))
        fun s t ↦ (congrArg _ (map_add ((symmetricAlgebraGen B S hS X G).val.app V).hom s t)).trans
          (SheafOfModules.GradedAlgebra.ungradedIncl_add _ _ _ _ _))
      naturality V W f := by
        ext s
        exact (congrArg _ (PresheafOfModules.naturality_apply
          (symmetricAlgebraGen B S hS X G).val f s)).trans
          ((symmetricAlgebra B S hS X G).toPresheafGradedAlgebra.totalSheafRestrict_inclSheaf
            _ f 1 _).symm }
    fun V r s ↦ by
      have : HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J RingCat.{u} :=
        inferInstanceAs (HasSheafify (SmallEtale.topology B S hS X.1) RingCat.{u})
      exact (congrArg _ (((symmetricAlgebraGen B S hS X G).val.app V).hom.map_smul r s)).trans
        (SheafOfModules.GradedAlgebra.ungradedIncl_smul _ _ _ _ _)

/-- Homomorphisms of algebras from `Sym(𝒢)` are linear maps from `𝒢`. -/
@[simps]
def symmetricAlgebraHomEquiv {G : Modules.{u, u} B S hS X.1 X.2} (hG : G.IsQuasicoherentOnSite)
    (𝒜 : AlgebraSheaf.{u, u} B S hS X.1 X.2) :
    (symmetricAlgebraSheaf B S hS X G ⟶ 𝒜) ≃ (G ⟶ AlgebraSheaf.underlyingModule 𝒜) where
  toFun ψ := symmetricAlgebraGenHom G ≫ AlgebraSheaf.underlyingModuleMap ψ
  invFun φ := SymAlgSheaf.algebraLift B S hS X 𝒜 G φ
  left_inv _ := SymAlgSheaf.hom_ext_of_gen B S hS hG fun V m ↦
    SymAlgSheaf.algebraLift_ungradedIncl_gen B S hS X 𝒜 G _ V m
  right_inv φ := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext <| LinearMap.ext fun m ↦
      SymAlgSheaf.algebraLift_ungradedIncl_gen B S hS X 𝒜 G φ V m

/-- The module underlying the direct-image algebra of `x : Y ⟶ X` is `x_*𝒪_Y`. -/
theorem underlyingModule_pushforwardAlgebra_eq (x : Y ⟶ X) :
    AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk x)) =
      (modulePushforward B S hS x).obj (structureModule Y) :=
  underlyingModule_pushforwardAlgebra B S hS x

/-- The isomorphism from the module underlying the direct-image algebra of `x : Y ⟶ X` to `x_*𝒪_Y`;
it is the identity on sections. -/
def underlyingModulePushforwardAlgebraIso (x : Y ⟶ X) :
    AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk x)) ≅
      (modulePushforward B S hS x).obj (structureModule Y) :=
  SheafOfModules.isoOfEq (underlyingModule_pushforwardAlgebra_eq x) (𝟙 _) fun _ _ ↦ HEq.rfl

/-- This identification is the identity on sections. -/
theorem underlyingModulePushforwardAlgebraIso_hom_val_app (x : Y ⟶ X)
    (V : (SmallEtale B S hS X.1)ᵒᵖ)
    (z : (AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk x))).val.obj V) :
    (underlyingModulePushforwardAlgebraIso x).hom.val.app V z = z := rfl

/-- On sections, the homomorphism of the direct-image algebras given by `f` is the direct image of
the structure map of `f`. -/
theorem underlyingModuleMap_pushforwardAlgebraMap_homMk_val_app (f : Z ⟶ Y) (x : Y ⟶ X)
    (V : (SmallEtale B S hS X.1)ᵒᵖ)
    (z : (AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk x))).val.obj V) :
    (underlyingModulePushforwardAlgebraIso (f ≫ x)).hom.val.app V
        ((AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap B S hS
          (Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x))).val.app V z) =
      ((modulePushforwardCompIso B S hS f x).hom.app (structureModule Z)).val.app V
        (((modulePushforward B S hS x).map (structureModuleMap f)).val.app V
          ((underlyingModulePushforwardAlgebraIso x).hom.val.app V z)) := by
  refine (underlyingModulePushforwardAlgebraIso_hom_val_app (f ≫ x) V _).trans ?_
  refine (AlgebraSheaf.underlyingModuleMap_app_apply _ V z).trans ?_
  refine (modulePushforward_map_structureModuleMap_comp_val_app f x V z).symm.trans ?_
  rw [underlyingModulePushforwardAlgebraIso_hom_val_app]

/-- The homomorphism of the direct-image algebras given by `f` is the direct image of the structure
map of `f`. -/
theorem underlyingModuleMap_pushforwardAlgebraMap_homMk (f : Z ⟶ Y) (x : Y ⟶ X) :
    AlgebraSheaf.underlyingModuleMap (pushforwardAlgebraMap B S hS
        (Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x)) ≫
        (underlyingModulePushforwardAlgebraIso (f ≫ x)).hom =
      (underlyingModulePushforwardAlgebraIso x).hom ≫
        (modulePushforward B S hS x).map (structureModuleMap f) ≫
          (modulePushforwardCompIso B S hS f x).hom.app (structureModule Z) :=
  SheafOfModules.comp_eq_comp_comp_of_val_app _ _ _ _ _
    (underlyingModuleMap_pushforwardAlgebraMap_homMk_val_app f x)

/-- The bijection is natural in the algebra. -/
theorem symmetricAlgebraHomEquiv_comp {G : Modules.{u, u} B S hS X.1 X.2}
    (hG : G.IsQuasicoherentOnSite) {𝒜 ℬ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (ψ : symmetricAlgebraSheaf B S hS X G ⟶ 𝒜) (β : 𝒜 ⟶ ℬ) :
    symmetricAlgebraHomEquiv hG ℬ (ψ ≫ β) =
      symmetricAlgebraHomEquiv hG 𝒜 ψ ≫ AlgebraSheaf.underlyingModuleMap β :=
  rfl

/-- The value of a bijection onto a set of morphisms followed by isomorphisms of the source and of
the target. -/
private theorem homCongr_trans_apply {T : Type*} {C D : Type*} [Category* C]
    [Category* D] {P P' Q : C} {G U U' : D} (E₁ : T ≃ (P ⟶ Q)) (i : P ≅ P')
    (E₂ : (P' ⟶ Q) ≃ (G ⟶ U)) (j : U ≅ U') (a : T) :
    (E₁.trans ((i.homCongr (Iso.refl Q)).trans (E₂.trans ((Iso.refl G).homCongr j)))) a =
      E₂ (i.inv ≫ E₁ a) ≫ j.hom := by
  simp

/-! ### Morphisms to the spectrum of the symmetric algebra -/

variable (G : Modules.{u, u} B S hS X.1 X.2) (hG : G.IsQuasicoherentOnSite)
  (hA : AlgebraSheaf.SectionsBelowCutoff B S hS (symmetricAlgebraSheaf B S hS X G))

/-- The spectrum `𝐀(𝒢)` of the symmetric algebra. -/
def symmetricSpec : AffineOver B S hS X :=
  boundedRelativeSpec B S hS
    ⟨symmetricAlgebraSheaf B S hS X G, isQuasicoherent_symmetricAlgebraSheaf B S hS X G hG⟩ hA

/-- The direct image of the structure sheaf of `𝐀(𝒢)` is `Sym(𝒢)`. -/
def pushforwardAlgebraSymmetricSpecIso :
    pushforwardAlgebra B S hS (symmetricSpec G hG hA).obj ≅ symmetricAlgebraSheaf B S hS X G :=
  pushforwardAlgebraBoundedRelativeSpecIso B S hS _ hA

/-- **Morphisms to `𝐀(𝒢)` are linear maps from `𝒢` to the direct image of the structure sheaf.** -/
def linearMapEquiv (x : Y ⟶ X) :
    (Over.mk x ⟶ (symmetricSpec G hG hA).obj) ≃
      (G ⟶ (modulePushforward B S hS x).obj (structureModule Y)) :=
  (overHomEquivPushforwardAlgebraHom B S hS (Over.mk x) (symmetricSpec G hG hA)).trans
    (((pushforwardAlgebraSymmetricSpecIso G hG hA).homCongr (Iso.refl _)).trans
      ((symmetricAlgebraHomEquiv hG _).trans
        ((Iso.refl G).homCongr (underlyingModulePushforwardAlgebraIso x))))

/-- The linear map of a morphism `a : Y ⟶ 𝐀(𝒢)` over `X` is the homomorphism of algebras of `a` on
the generators. -/
theorem linearMapEquiv_apply (x : Y ⟶ X) (a : Over.mk x ⟶ (symmetricSpec G hG hA).obj) :
    linearMapEquiv G hG hA x a =
      symmetricAlgebraHomEquiv hG (pushforwardAlgebra B S hS (Over.mk x))
        ((pushforwardAlgebraSymmetricSpecIso G hG hA).inv ≫
          pushforwardAlgebraMap B S hS a) ≫ (underlyingModulePushforwardAlgebraIso x).hom :=
  homCongr_trans_apply
    (overHomEquivPushforwardAlgebraHom B S hS (Over.mk x) (symmetricSpec G hG hA))
    (pushforwardAlgebraSymmetricSpecIso G hG hA)
    (symmetricAlgebraHomEquiv hG (pushforwardAlgebra B S hS (Over.mk x)))
    (underlyingModulePushforwardAlgebraIso x) a

/-- **Morphisms to `𝐀(𝒢)` are linear forms**: for `x : Y ⟶ X`, the morphisms `Y ⟶ 𝐀(𝒢)` over `X` are
the linear maps `x^*𝒢 ⟶ 𝒪_Y`. -/
def linearFormEquiv (x : Y ⟶ X) :
    (Over.mk x ⟶ (symmetricSpec G hG hA).obj) ≃
      ((modulePullback B S hS x).obj G ⟶ structureModule Y) :=
  (linearMapEquiv G hG hA x).trans ((modulePullbackAdjunction B S hS x).homEquiv _ _).symm

/-- The linear form is adjoint to the linear map. -/
theorem homEquiv_linearFormEquiv (x : Y ⟶ X) (a : Over.mk x ⟶ (symmetricSpec G hG hA).obj) :
    (modulePullbackAdjunction B S hS x).homEquiv _ _ (linearFormEquiv G hG hA x a) =
      linearMapEquiv G hG hA x a :=
  Equiv.apply_symm_apply _ _

/-- The linear map of a composite `Z ⟶ Y ⟶ 𝐀(𝒢)`. -/
theorem linearMapEquiv_homMk_comp (f : Z ⟶ Y) (x : Y ⟶ X)
    (a : Over.mk x ⟶ (symmetricSpec G hG hA).obj) :
    linearMapEquiv G hG hA (f ≫ x) ((Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x) ≫ a) =
      linearMapEquiv G hG hA x a ≫
        (modulePushforward B S hS x).map (structureModuleMap f) ≫
          (modulePushforwardCompIso B S hS f x).hom.app (structureModule Z) := by
  rw [linearMapEquiv_apply, linearMapEquiv_apply, pushforwardAlgebraMap_comp,
    ← Category.assoc, symmetricAlgebraHomEquiv_comp, Category.assoc, Category.assoc,
    underlyingModuleMap_pushforwardAlgebraMap_homMk]

/-- The inverse image of a linear form `ℓ` on `x^*𝒢` along `f`, as a linear form on `(f ≫ x)^*𝒢`. -/
def linearFormPullback {G : Modules.{u, u} B S hS X.1 X.2} (f : Z ⟶ Y) (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    (modulePullback B S hS (f ≫ x)).obj G ⟶ structureModule Z :=
  modulePullbackCompInv B S hS f x G ≫ (modulePullback B S hS f).map l ≫
    (pullbackStructureModuleIso f).hom

/-- **The linear form of a composite** `Z ⟶ Y ⟶ 𝐀(𝒢)` is the inverse image of the linear form of
`Y ⟶ 𝐀(𝒢)`. -/
theorem linearFormEquiv_homMk_comp (f : Z ⟶ Y) (x : Y ⟶ X)
    (a : Over.mk x ⟶ (symmetricSpec G hG hA).obj) :
    linearFormEquiv G hG hA (f ≫ x) ((Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x) ≫ a) =
      linearFormPullback f x (linearFormEquiv G hG hA x a) := by
  apply ((modulePullbackAdjunction B S hS (f ≫ x)).homEquiv _ _).injective
  rw [linearFormPullback, homEquiv_modulePullbackCompInv_comp,
    homEquiv_pullbackStructureModuleIso_hom]
  refine (homEquiv_linearFormEquiv _ _ _ _ _).trans ?_
  refine (linearMapEquiv_homMk_comp _ _ _ _ _ _).trans ?_
  exact congrArg (· ≫ (modulePushforward B S hS x).map (structureModuleMap f) ≫
    (modulePushforwardCompIso B S hS f x).hom.app (structureModule Z))
      (homEquiv_linearFormEquiv G hG hA x a).symm

end AlgebraicGeometry.Space
