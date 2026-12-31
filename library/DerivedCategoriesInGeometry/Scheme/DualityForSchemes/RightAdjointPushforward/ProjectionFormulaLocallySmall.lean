/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/ProjectionFormulaLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.InternalHom.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.CohomologyOnSites.DerivedTensor.ModelComparison

/-!
# The projection formula in the locally small model

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes.  The projection formula
`Rf_*c ⊗ᴸ K ≅ Rf_*(c ⊗ᴸ Lf^*K)`, for `c` and `K` with quasi-coherent cohomology, is known for the
derived categories of the model `HasDerivedCategory.standard`.  This file transports it to the
locally small models by the equivalences of the two models.

## Main definitions

* `DCAG.Duality.ProjectionFormulaLocallySmall.natTrans`: the map `Rf_*c ⊗ᴸ K ⟶ Rf_*(c ⊗ᴸ Lf^*K)`,
  natural in `K`.
* `DCAG.Duality.ProjectionFormulaLocallySmall.tensorSwapIso`: the symmetry `A ⊗ᴸ - ≅ - ⊗ᴸ A`.
* `DCAG.Duality.ProjectionFormulaLocallySmall.derivedTensorRightIso`: the functor `- ⊗ᴸ P` is the
  left adjoint of `R𝓗om(P, -)`.

## Main results

* `DCAG.Duality.ProjectionFormulaLocallySmall.isIso_natTrans_app`: the projection formula.
* `DCAG.Duality.ProjectionFormulaLocallySmall.isIso_derivedRestrict_tensor_pullback_map`: if `u` is
  invertible on an open of `Y`, then `c ⊗ᴸ Lf^*u` is invertible on its inverse image.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality.ProjectionFormulaLocallySmall

/-! ### Natural transformations and equivalences -/

section Transport

variable {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) {Fs Gs : C₁ ⥤ C₂} {Fl Gl : D₁ ⥤ D₂}
  (eF : Fs ⋙ E₂.functor ≅ E₁.functor ⋙ Fl) (eG : Gs ⋙ E₂.functor ≅ E₁.functor ⋙ Gl)

/-- An isomorphism `F ⋙ E₂ ≅ E₁ ⋙ F'` for equivalences `E₁` and `E₂`, as an isomorphism
`E₁⁻¹ ⋙ F ⋙ E₂ ≅ F'`. -/
def conjugateIso {F : C₁ ⥤ C₂} {F' : D₁ ⥤ D₂} (e : F ⋙ E₂.functor ≅ E₁.functor ⋙ F') :
    E₁.inverse ⋙ F ⋙ E₂.functor ≅ F' :=
  Functor.isoWhiskerLeft E₁.inverse e ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight E₁.counitIso F' ≪≫ F'.leftUnitor

/-- The natural transformation `Fl ⟶ Gl` given by a natural transformation `Fs ⟶ Gs`, equivalences
`E₁` and `E₂`, and isomorphisms `Fs ⋙ E₂ ≅ E₁ ⋙ Fl` and `Gs ⋙ E₂ ≅ E₁ ⋙ Gl`. -/
def transportNatTrans (π : Fs ⟶ Gs) : Fl ⟶ Gl :=
  (conjugateIso E₁ E₂ eF).inv ≫ Functor.whiskerLeft E₁.inverse (Functor.whiskerRight π E₂.functor) ≫
    (conjugateIso E₁ E₂ eG).hom

/-- The component of `transportNatTrans E₁ E₂ eF eG π` at `K` is invertible if and only if that of
`π` at `E₁⁻¹(K)` is. -/
theorem isIso_transportNatTrans_app_iff (π : Fs ⟶ Gs) (K : D₁) :
    IsIso ((transportNatTrans E₁ E₂ eF eG π).app K) ↔ IsIso (π.app (E₁.inverse.obj K)) := by
  have e : (transportNatTrans E₁ E₂ eF eG π).app K = ((conjugateIso E₁ E₂ eF).app K).inv ≫
      E₂.functor.map (π.app (E₁.inverse.obj K)) ≫ ((conjugateIso E₁ E₂ eG).app K).hom := rfl
  rw [e, isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun _ ↦ isIso_of_reflects_iso _ E₂.functor, fun _ ↦ inferInstance⟩

/-- If `F ⋙ E₂ ≅ E₁ ⋙ F'` for equivalences `E₁` and `E₂`, then `F'(k)` is invertible if and only if
`F(E₁⁻¹(k))` is. -/
theorem isIso_map_iff_of_iso {F : C₁ ⥤ C₂} {F' : D₁ ⥤ D₂} (e : F ⋙ E₂.functor ≅ E₁.functor ⋙ F')
    {K K' : D₁} (k : K ⟶ K') :
    IsIso (F'.map k) ↔ IsIso (F.map (E₁.inverse.map k)) := by
  rw [← NatIso.isIso_map_iff (conjugateIso E₁ E₂ e) k]
  exact ⟨fun (_ : IsIso (E₂.functor.map (F.map (E₁.inverse.map k)))) ↦
      isIso_of_reflects_iso _ E₂.functor,
    fun _ ↦ Functor.map_isIso E₂.functor (F.map (E₁.inverse.map k))⟩

end Transport

/-! ### The standard models -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] DCAG.AssociatedSheaf.abelianModulesRingSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The functor `Rf_*` on the standard models. -/
abbrev standardPushforward :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom

/-- The functor `Rf_*c ⊗ᴸ -` on the standard model. -/
abbrev standardSource
    (c : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :=
  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
    ((standardPushforward f).obj c)

/-- The functor `Rf_*(c ⊗ᴸ Lf^*-)` on the standard models. -/
abbrev standardTarget
    (c : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj c ⋙
      standardPushforward f

/-- The functor `Lg^*(c ⊗ᴸ Lf^*-)` on the standard models. -/
abbrev standardPullbackTensorPullback {Z : Scheme.{u}} (g : Z ⟶ X)
    (c : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj c ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g.toLRSHom.toShHom

/-- On the standard model, the derived tensor product of the ringed site of opens is
`DCAG.Duality.InternalHom.standardTensor`. -/
def standardTensorIso (Z : Scheme.{u}) :
    DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf ≅
      DCAG.Duality.InternalHom.standardTensor Z :=
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorIsoSheafOfModules
    (DCAG.SheafOfModules.ringedSite Z.sheaf)

/-- The functor `- ⊗ᴸ B` on the standard model. -/
abbrev standardTensorRight (Z : Scheme.{u})
    (B : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))) :=
  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).flip.obj B

/-- The projection formula map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` on the standard models, as a natural
transformation of functors of `K`. -/
def standardNatTrans
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          f.toLRSHom.toShHom).obj E) ⟶
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom ⋙
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E ⋙
          DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
            f.toLRSHom.toShHom where
  app K := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f.toLRSHom.toShHom E K
  naturality _ _ k :=
    DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_right
      f.toLRSHom.toShHom E k

/-- **The projection formula on the standard models**: the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` is
invertible for `f` quasi-compact and quasi-separated and `E`, `K` with quasi-coherent cohomology. -/
theorem isIso_standardNatTrans_app [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K) :
    IsIso ((standardNatTrans f E).app K) :=
  DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh f E K hE hK

attribute [local implicit_reducible] DCAG.KFlat.modulePullback
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf

/-- For a commutative square `j' ≫ f = f' ≫ j` of ringed spaces and a map `v` with `Lj^*v`
invertible, the map `Lj'^*(c ⊗ᴸ Lf^*v)` is invertible, on the standard models. -/
theorem isIso_standard_pullback_tensor_pullback_map {U V X₀ Y₀ : RingedSpace.{u, u}}
    (j' : U ⟶ X₀) (f' : U ⟶ V) (f₀ : X₀ ⟶ Y₀) (j : V ⟶ Y₀) (sq : j' ≫ f₀ = f' ≫ j)
    (c : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules X₀.sheaf))
    {J I : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules Y₀.sheaf)} (v : J ⟶ I)
    (hv : IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j).map v)) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j').map
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X₀.sheaf).obj c).map
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f₀).map v))) := by
  let Lj := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j
  let Lj' := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j'
  let Lf := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f₀
  let Lf' := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f'
  have h₁ : IsIso (Lj'.map (Lf.map v)) :=
    (NatIso.isIso_map_iff
      (DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackSquareIso j' f' f₀ j sq) v).1
      (Functor.map_isIso Lf' (Lj.map v))
  let m : ((c, Lf.obj J) : _ × _) ⟶ (c, Lf.obj I) := 𝟙 c ×ₘ Lf.map v
  have h₂ : IsIso ((DCAG.Cohomology.DerivedPullbackTensor.tensorOfPullbacks j').map m) := by
    change IsIso ((Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor U.sheaf)).map
        ((Lj'.prod Lj').map m))
    have e : Lj'.map (𝟙 c) = 𝟙 (Lj'.obj c) := Lj'.map_id c
    have h₀ : IsIso (Lj'.map (𝟙 c)) := by
      rw [e]
      exact IsIso.id _
    have : IsIso ((Lj'.prod Lj').map m) := (isIso_prod_iff _ _).2 ⟨h₀, h₁⟩
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ this
  have h₃ := (NatIso.isIso_map_iff
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso j') m).2 h₂
  change IsIso (Lj'.map ((Functor.uncurry.obj
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X₀.sheaf)).map m)) at h₃
  exact DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_left
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X₀.sheaf) c (Lf.map v) ▸ h₃

end Standard

/-! ### The locally small models -/

section LocallySmall

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The functors `Rf_*c ⊗ᴸ -` on the two models agree. -/
def sourceModelIso (c : DerivedCategory X.Modules) :
    (standardSource f c) ⋙
        (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)).functor ≅
      (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)).functor ⋙
        (derivedTensor Y).obj ((derivedPushforward f).obj c) :=
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Y.sheaf).app
      ((standardPushforward f).obj c)).symm ≪≫
    Functor.isoWhiskerLeft _ ((derivedTensor Y).mapIso
      ((DCAG.DerivedModel.derivedPushforwardModelIso f.toLRSHom.toShHom).app c))

/-- The functors `Rf_*(c ⊗ᴸ Lf^*-)` on the two models agree. -/
def targetModelIso (c : DerivedCategory X.Modules) :
    (standardTarget f c) ⋙
        (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)).functor ≅
      (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)).functor ⋙
        (derivedPullback f ⋙ (derivedTensor X).obj c ⋙ derivedPushforward f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DCAG.DerivedModel.derivedPushforwardModelIso
        f.toLRSHom.toShHom) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso
        X.sheaf).app c).symm (derivedPushforward f) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom)
      _ ≪≫ Functor.associator _ _ _

/-- **The projection formula map `Rf_*c ⊗ᴸ K ⟶ Rf_*(c ⊗ᴸ Lf^*K)`** on the locally small models, as a
natural transformation of functors of `K`.  See also [Stacks, Tag 0B53]. -/
def natTrans (c : DerivedCategory X.Modules) :
    (derivedTensor Y).obj ((derivedPushforward f).obj c) ⟶
      derivedPullback f ⋙ (derivedTensor X).obj c ⋙ derivedPushforward f :=
  transportNatTrans _ _ (sourceModelIso f c) (targetModelIso f c) (standardNatTrans f c)

/-- **The projection formula**: the map `Rf_*c ⊗ᴸ K ⟶ Rf_*(c ⊗ᴸ Lf^*K)` is invertible for `f`
quasi-compact and quasi-separated and `c`, `K` with quasi-coherent cohomology.  See also
[Stacks, Tag 08EU]. -/
theorem isIso_natTrans_app [QuasiCompact f] [QuasiSeparated f] (c : DerivedCategory X.Modules)
    (K : DerivedCategory Y.Modules)
    (hc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj c).IsQuasicoherent)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsQuasicoherent) :
    IsIso ((natTrans f c).app K) :=
  (isIso_transportNatTrans_app_iff _ _ (sourceModelIso f c) (targetModelIso f c)
    (standardNatTrans f c) K).2 <| isIso_standardNatTrans_app f c K
    (fun i ↦ (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
      ((homologyFunctorModelIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).app c)
      (hc i))
    (fun i ↦ (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)).prop_of_iso
      ((homologyFunctorModelIso (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).app K)
      (hK i))

/-- The functors `Lg^*(c ⊗ᴸ Lf^*-)` on the two models agree. -/
def pullbackTensorPullbackModelIso {Z : Scheme.{u}} (g : Z ⟶ X) (c : DerivedCategory X.Modules) :
    standardPullbackTensorPullback f g c ⋙
        (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)).functor ≅
      (DCAG.Injectives.grothendieckModelEquiv.{u}
          (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)).functor ⋙
        (derivedPullback f ⋙ (derivedTensor X).obj c ⋙ derivedPullback g) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DCAG.DerivedModel.derivedPullbackModelIso
        g.toLRSHom.toShHom) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso
        X.sheaf).app c).symm (derivedPullback g) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom)
      _ ≪≫ Functor.associator _ _ _

/-- **If `u` is invertible on an open, then `c ⊗ᴸ Lf^*u` is invertible on its inverse image**: for a
cartesian square with `j' ≫ f = f' ≫ j` and `j` an open immersion, the restriction of `c ⊗ᴸ Lf^*u`
along `j'` is invertible if that of `u` along `j` is. -/
theorem isIso_derivedRestrict_tensor_pullback_map {U V : Scheme.{u}} {j' : U ⟶ X} {f' : U ⟶ V}
    {j : V ⟶ Y} (sq : IsPullback j' f' f j) [IsOpenImmersion j] (c : DerivedCategory X.Modules)
    {J I : DerivedCategory Y.Modules} (u : J ⟶ I)
    (hu : IsIso ((OpenImmersion.derivedRestrict j).map u)) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    IsIso ((OpenImmersion.derivedRestrict j').map
      (((derivedTensor X).obj c).map ((derivedPullback f).map u))) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have hs : j'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ j.toLRSHom.toShHom := by
    simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom] using
      congrArg (fun k : U ⟶ Y ↦ k.toLRSHom.toShHom) sq.w
  rw [NatIso.isIso_map_iff (derivedRestrictIsoDerivedPullback j')]
  have hj : IsIso ((derivedPullback j).map u) :=
    (NatIso.isIso_map_iff (derivedRestrictIsoDerivedPullback j) u).1 hu
  have hj' := (isIso_map_iff_of_iso _ _
    (DCAG.DerivedModel.derivedPullbackModelIso j.toLRSHom.toShHom) u).1 hj
  exact (isIso_map_iff_of_iso _ _ (pullbackTensorPullbackModelIso f j' c) u).2
    (isIso_standard_pullback_tensor_pullback_map _ f'.toLRSHom.toShHom _ _ hs c _ hj')

/-- **The symmetry `A ⊗ᴸ - ≅ - ⊗ᴸ A`** of the derived tensor product.  See also
[Stacks, Tag 0FPT]. -/
def tensorSwapIso (Z : Scheme.{u}) (A : DerivedCategory Z.Modules) :
    (derivedTensor Z).obj A ≅ (derivedTensor Z).flip.obj A :=
  letI := Scheme.Modules.canonicalDerivedMonoidal Z
  letI : SymmetricCategory (DerivedCategory Z.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric Z.sheaf
  (derivedTensorIsoCurriedTensor Z).app A ≪≫ BraidedCategory.tensorLeftIsoTensorRight A ≪≫
    ((flipFunctor _ _ _).mapIso (derivedTensorIsoCurriedTensor Z)).symm.app A

/-- **The functor `- ⊗ᴸ P` is the left adjoint `DCAG.Duality.InternalHom.derivedTensorRight P` of
`R𝓗om(P, -)`.** -/
def derivedTensorRightIso (Z : Scheme.{u}) (P : DerivedCategory Z.Modules) :
    (derivedTensor Z).flip.obj P ≅ DCAG.Duality.InternalHom.derivedTensorRight P :=
  let e := DCAG.DerivedModel.schemeModulesComparison Z
  let i : standardTensorRight Z (e.inverse.obj P) ⋙ e.functor ≅
      e.functor ⋙ (derivedTensor Z).flip.obj P :=
    (((flipFunctor _ _ _).mapIso
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Z.sheaf)).app
        (e.inverse.obj P)).symm
  (conjugateIso e e i).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (((flipFunctor _ _ _).mapIso (standardTensorIso Z)).app (e.inverse.obj P)) _)

end LocallySmall

end DCAG.Duality.ProjectionFormulaLocallySmall

end
