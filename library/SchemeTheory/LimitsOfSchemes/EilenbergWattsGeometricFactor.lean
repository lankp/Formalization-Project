/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsGeometricFactor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.EilenbergWattsPhi

/-!
# The functor `M ↦ F ⊗ f^* M~`

For `f : W ⟶ Spec R` and a quasi-coherent module `F` on `W`, the functor `M ↦ F ⊗ f^* M~` from
`R`-modules to quasi-coherent modules is `R`-linear and preserves colimits. So
`M ↦ H^d(W, F ⊗ f^* M~)` is a tensor product if `H^{d+1}` vanishes.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.geometricFactor`: the functor.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeTensorIso`: the isomorphism with a
  tensor product.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.linear_tildeFunctor`: the functor `M ↦ M~` is
  `R`-linear.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

noncomputable section

/-- The tilde functor preserves small colimits. -/
theorem preservesColimitsOfSize_tildeFunctor (A : CommRingCat.{u}) :
    PreservesColimitsOfSize.{u, u} (AlgebraicGeometry.tilde.functor A) :=
  (AlgebraicGeometry.tilde.adjunction (R := A)).leftAdjoint_preservesColimits

variable (R : Type u) [CommRing R]

/-- `Spec R` as a scheme over itself. -/
abbrev specBase : Over (Spec (CommRingCat.of R)) := Over.mk (𝟙 (Spec (CommRingCat.of R)))

/-- Taking global sections of a module on `Spec R` is `R`-linear. -/
theorem linear_moduleSpecΓFunctor :
    letI : Linear R (Spec (CommRingCat.of R)).Modules := modulesLinear R (specBase R)
    (moduleSpecΓFunctor (R := CommRingCat.of R)).Linear R := by
  let : Linear R (Spec (CommRingCat.of R)).Modules := modulesLinear R (specBase R)
  rw [Functor.linear_iff]
  intro M r
  apply ModuleCat.hom_ext
  ext x
  have h : baseRingToSections R (specBase R) (Opposite.op ⊤) r =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv r := by
    simp only [baseRingToSections, Over.mk_hom, Scheme.Hom.id_appTop, Category.comp_id]
    exact congr($((Spec (CommRingCat.of R)).ringCatSheaf.obj.map_id _).hom _)
  let y : M.val.obj (Opposite.op ⊤) := x
  exact congrArg (· • y) h

/-- The tilde functor is `R`-linear. -/
theorem linear_tildeFunctor :
    letI : Linear R (Spec (CommRingCat.of R)).Modules := modulesLinear R (specBase R)
    (AlgebraicGeometry.tilde.functor (CommRingCat.of R)).Linear R := by
  let : Linear R (Spec (CommRingCat.of R)).Modules := modulesLinear R (specBase R)
  let : (moduleSpecΓFunctor (R := CommRingCat.of R)).Linear R := linear_moduleSpecΓFunctor R
  exact leftAdjoint_linear_of_rightAdjoint_linear R
    (AlgebraicGeometry.tilde.adjunction (R := CommRingCat.of R))

variable (W : Over (Spec (CommRingCat.of R)))

/-- The structure morphism of `W`, as a morphism of schemes over `Spec R`. -/
abbrev toSpecBase : W ⟶ specBase R := Over.homMk W.hom (by simp)

/-- The functor `M ↦ M~` from `R`-modules to modules on `Spec R`. -/
def tildeFactor : ModuleCat.{u} R ⥤ (Spec (CommRingCat.of R)).Modules :=
  AlgebraicGeometry.tilde.functor (CommRingCat.of R)

/-- The pullback functor to `W` of modules on `Spec R`. -/
def pullbackFactor : (Spec (CommRingCat.of R)).Modules ⥤ W.left.Modules :=
  Scheme.Modules.pullback (toSpecBase R W).left

/-- The endofunctor `F ⊗ -` of the modules on `W`. -/
def tensorFactor (F : SheafOfModules.{u} W.left.ringCatSheaf) :
    W.left.Modules ⥤ W.left.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
    ⟨W.left.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ (W.left.presheaf)
      (forget₂ CommRingCat RingCat) ((ringSheafCond W.left))⟩).obj (F))

/-- The tilde functor `M ↦ M~` is additive. -/
instance additive_tildeFactor : (tildeFactor R).Additive :=
  have (A : CommRingCat.{u}) : (AlgebraicGeometry.tilde.functor A).Additive := inferInstance
  this (CommRingCat.of R)

/-- The tilde functor `M ↦ M~` preserves colimits. -/
instance preservesColimitsOfSize_tildeFactor : PreservesColimitsOfSize.{u, u} (tildeFactor R) :=
  preservesColimitsOfSize_tildeFunctor (CommRingCat.of R)

/-- The pullback functor `(f')^*` is additive. -/
instance additive_pullbackFactor : (pullbackFactor R W).Additive :=
  inferInstanceAs (Scheme.Modules.pullback (toSpecBase R W).left).Additive

/-- The pullback functor `(f')^*` preserves colimits. -/
instance preservesColimitsOfSize_pullbackFactor :
    PreservesColimitsOfSize.{u, u} (pullbackFactor R W) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u}
    (Scheme.Modules.pullback (toSpecBase R W).left))

/-- The tensor functor `F ⊗ -` preserves colimits. -/
instance preservesColimitsOfSize_tensorFactor (F : SheafOfModules.{u} W.left.ringCatSheaf) :
    PreservesColimitsOfSize.{u, u} (tensorFactor R W F) :=
  DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits
    (Opens.grothendieckTopology W.left.carrier) ⟨W.left.presheaf, W.left.IsSheaf⟩ F

/-- The tensor functor `F ⊗ -` is additive. -/
instance additive_tensorFactor (F : SheafOfModules.{u} W.left.ringCatSheaf) :
    (tensorFactor R W F).Additive := by
  let : PreservesColimit (Functor.empty.{0} _) (tensorFactor R W F) := by infer_instance
  let : Functor.PreservesZeroMorphisms (tensorFactor R W F) :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object (F := tensorFactor R W F)
  let : PreservesBinaryBiproducts (tensorFactor R W F) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorFactor R W F)
  exact Functor.additive_of_preservesBinaryBiproducts (tensorFactor R W F)

/-- The functor `M ↦ F ⊗ (f')^* M~` to sheaves of modules. -/
def geometricFactorFormula (F : SheafOfModules.{u} W.left.ringCatSheaf) :
    ModuleCat.{u} R ⥤ W.left.Modules :=
  tildeFactor R ⋙ pullbackFactor R W ⋙ tensorFactor R W F

section

variable (F : SheafOfModules.{u} W.left.ringCatSheaf)

/-- The functor `M ↦ F ⊗ (f')^* M~` is additive. -/
instance additive_geometricFactorFormula : (geometricFactorFormula R W F).Additive :=
  inferInstanceAs ((tildeFactor R ⋙ pullbackFactor R W ⋙ tensorFactor R W F).Additive)

/-- The functor `M ↦ F ⊗ (f')^* M~` preserves colimits. -/
instance preservesColimitsOfSize_geometricFactorFormula :
    PreservesColimitsOfSize.{u, u} (geometricFactorFormula R W F) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u}
    (tildeFactor R ⋙ pullbackFactor R W ⋙ tensorFactor R W F))

/-- The functor `M ↦ F ⊗ (f')^* M~` preserves finite colimits. -/
instance preservesFiniteColimits_geometricFactorFormula :
    PreservesFiniteColimits (geometricFactorFormula R W F) := inferInstance

/-- The functor `M ↦ F ⊗ (f')^* M~` is `R`-linear. -/
theorem linear_geometricFactorFormula :
    letI : Linear R W.left.Modules := modulesLinear R W
    (geometricFactorFormula R W F).Linear R := by
  let : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
  let : Linear R W.left.Modules := modulesLinear R W
  let : Linear R (Spec (CommRingCat.of R)).Modules := modulesLinear R (specBase R)
  let : (tildeFactor R).Linear R := linear_tildeFunctor R
  let : (pullbackFactor R W).Linear R := over_pullback_linear R (toSpecBase R W)
  let : (tensorFactor R W F).Linear R := tensorLeft_linear R W F
  exact inferInstanceAs
    ((tildeFactor R ⋙ pullbackFactor R W ⋙ tensorFactor R W F).Linear R)

end

section Lift

variable (F : (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory)

/-- The values of `M ↦ F ⊗ (f')^* M~` are quasi-coherent for `F` quasi-coherent. -/
theorem isQuasicoherent_geometricFactorFormula (M : ModuleCat.{u} R) :
    ((geometricFactorFormula R W F.obj).obj M).IsQuasicoherent := by
  have h1 : ((tildeFactor R).obj M).IsQuasicoherent :=
    inferInstanceAs (((AlgebraicGeometry.tilde.functor (CommRingCat.of R)).obj M).IsQuasicoherent)
  have h2 : ((pullbackFactor R W).obj ((tildeFactor R).obj M)).IsQuasicoherent :=
    @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent _ _
      (toSpecBase R W).left.toLRSHom.toShHom _ h1
  change ((((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨((W.left.toRingedSpace)).presheaf, ((W.left.toRingedSpace)).IsSheaf⟩).obj (F.obj)).obj
    (((pullbackFactor R W).obj ((tildeFactor R).obj M))))).IsQuasicoherent
  exact @AlgebraicGeometry.tensorSheaf_isQuasicoherent _ _ _ F.property h2

/-- The functor `M ↦ F ⊗ (f')^* M~` from `R`-modules to quasi-coherent modules. -/
def geometricFactor : ModuleCat.{u} R ⥤
    (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (geometricFactorFormula R W F.obj)
    (isQuasicoherent_geometricFactorFormula R W F)

/-- `geometricFactor` followed by the inclusion of the quasi-coherent modules is
`geometricFactorFormula`. -/
def geometricFactorCompιIso :
    geometricFactor R W F ⋙
      ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf) ≅
    geometricFactorFormula R W F.obj :=
  ObjectProperty.liftCompιIso _ _ _

/-- `geometricFactor` is additive. -/
instance additive_geometricFactor : (geometricFactor R W F).Additive :=
  @Functor.additive_of_comp_faithful _ _ _ _ _ _ _ _ _
    (geometricFactor R W F)
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf))
    ⟨by intros; rfl⟩
    (@Functor.additive_of_iso _ _ _ _ _ _ _ (additive_geometricFactorFormula R W F.obj) _
      (geometricFactorCompιIso R W F).symm)
    inferInstance

/-- `geometricFactor` is `R`-linear. -/
theorem linear_geometricFactor :
    letI : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
    (geometricFactor R W F).Linear R := by
  let : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
  let : Linear R W.left.Modules := modulesLinear R W
  let : (geometricFactor R W F ⋙
      ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)).Linear R :=
    @Functor.linear_of_iso R _ _ _ _ _ _ _ _ _ _ _
      (geometricFactorCompιIso R W F).symm (linear_geometricFactorFormula R W F.obj)
  exact linear_of_faithful_comp R (geometricFactor R W F)
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf))

/-- `geometricFactor` is right exact. -/
instance preservesFiniteColimits_geometricFactor :
    PreservesFiniteColimits (geometricFactor R W F) := by
  constructor
  intro J _ _
  let : (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).IsClosedUnderColimitsOfShape J :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape (K := J) W.left
  let : PreservesColimitsOfShape J (geometricFactor R W F ⋙
      ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)) :=
    inferInstanceAs (PreservesColimitsOfShape J (geometricFactorFormula R W F.obj))
  exact preservesColimitsOfShape_of_reflects_of_preserves (geometricFactor R W F)
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf))

/-- `geometricFactor` commutes with direct sums. -/
theorem preservesColimitsOfShape_discrete_geometricFactor (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (geometricFactor R W F) := by
  let : (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).IsClosedUnderColimitsOfShape
      (Discrete J) :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape
      (K := Discrete J) W.left
  let : PreservesColimitsOfShape (Discrete J) (geometricFactor R W F ⋙
      ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (geometricFactorFormula R W F.obj))
  exact preservesColimitsOfShape_of_reflects_of_preserves (geometricFactor R W F)
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf))

section Capstone

open DCAG.Cohomology.AffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- The endofunctor `M ↦ H^d(X', F ⊗ (f')^* M~)` of `R`-modules is the tensor product with
`H^d(X', F ⊗ (f')^* R~)`. -/
def affineTopDegreeTensorIso (d : ℕ)
    [QuasiCompact W.hom] [QuasiSeparated W.hom]
    (hvan : ∀ G : W.left.Modules, G.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj G)) :
    MonoidalCategory.tensorLeft
        ((affineTopDegreeFunctor R W d (geometricFactor R W F)).obj (ModuleCat.of R R)) ≅
      affineTopDegreeFunctor R W d (geometricFactor R W F) :=
  haveI : CompactSpace (W.left : Type u) :=
    QuasiCompact.compactSpace_of_compactSpace W.hom
  haveI : QuasiSeparatedSpace (W.left : Type u) :=
    quasiSeparatedSpace_of_quasiSeparated W.hom
  affineTopDegreeFunctorIso R W d (geometricFactor R W F)
    (preservesColimitsOfShape_discrete_geometricFactor R W F)
    (linear_geometricFactor R W F) hvan

end Capstone

end Lift

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
