/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherentRelative/TildeOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of `M^~` along an affine open immersion

Let `φ : R ⟶ S` be a map of commutative rings such that `Spec φ` is an open immersion, for instance
the localization `R ⟶ R_g`.  The restriction of `M^~` to `Spec S` is `(S ⊗_R M)^~`, naturally in the
`R`-module `M` and in complexes of `R`-modules.

## Main definitions

* `DCAG.AffineTilde.pushforwardGammaIso`: the global sections of `(Spec φ)_* N` are those of `N`,
  with scalars restricted along `φ`; here `φ` is any map of rings.
* `DCAG.AffineTilde.tildeRestrictIso`, `DCAG.AffineTilde.restrictTildeComplexIso`: the isomorphism
  `(M^~)|_{Spec S} ≅ (S ⊗_R M)^~` for modules and for complexes.
* `AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor`,
  `AlgebraicGeometry.RingedSpace.restrictComplexIsoRestrictFunctor`: the restriction to an open
  subspace `U` of a scheme agrees with the one along the open immersion of `U`, for modules and for
  complexes.

## References

* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 066D](https://stacks.math.columbia.edu/tag/066D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

/-- The restriction of `𝒪_Y`-modules along an open immersion is additive. -/
public instance AlgebraicGeometry.Scheme.Modules.additive_restrictFunctor {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] : (Scheme.Modules.restrictFunctor f).Additive :=
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (Scheme.Modules.restrictFunctor f)
  Functor.additive_of_preservesBinaryBiproducts _

namespace DCAG.AffineTilde

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- On the global sections of an `𝒪_{Spec S}`-module, `R` acts through `Γ(Spec R, ⊤)` as it does
through `S`. -/
theorem appTop_ΓSpecIso_inv_smul (N : (Spec S).Modules) (r : R) (x : Γ(N, ⊤)) :
    ((Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r)) • x =
      ((Scheme.ΓSpecIso S).inv (φ r)) • x := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

/-- The global sections of `(Spec φ)_* N` are those of `N` with scalars restricted along `φ`; the
map is the identity. -/
def pushforwardGammaIsoApp (N : (Spec S).Modules) :
    (Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor).obj N ≅
      (moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom).obj N :=
  (AddEquiv.toLinearEquiv
    (M := ↑((Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor).obj N))
    (M₂ := ↑((moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom).obj N))
    (by rfl) (appTop_ΓSpecIso_inv_smul φ N)).toModuleIso

/-- Global sections of a pushforward along `Spec φ` are global sections with scalars restricted
along `φ`. -/
def pushforwardGammaIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (pushforwardGammaIsoApp φ) fun _ ↦ rfl

variable [IsOpenImmersion (Spec.map φ)]

/-- If `Spec φ` is an open immersion, then the restriction of `M^~` along it is `(S ⊗_R M)^~`. -/
def tildeRestrictIso :
    tilde.functor R ⋙ Scheme.Modules.restrictFunctor (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  (tilde.adjunction.comp (Scheme.Modules.restrictAdjunction _)).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj φ.hom).comp
      tilde.adjunction).ofNatIsoRight (pushforwardGammaIso φ).symm)

/-- If `Spec φ` is an open immersion, then the restriction of the complex `(M^•)^~` along it is
`(S ⊗_R M^•)^~`, naturally in `M^•`. -/
def tildeRestrictComplexIso :
    (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.restrictFunctor (Spec.map φ)).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      (ModuleCat.extendScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (tildeRestrictIso φ) (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl
      (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S)) (ComplexShape.up ℤ)).symm

/-- `DCAG.AffineTilde.tildeRestrictComplexIso` at a complex `M^•`. -/
def restrictTildeComplexIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((Scheme.Modules.restrictFunctor (Spec.map φ)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≅
      ((tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) :=
  (tildeRestrictComplexIso φ).app M

end DCAG.AffineTilde

namespace AlgebraicGeometry.RingedSpace

/-- The restriction of modules to an open subspace `U` of a scheme is the restriction along the open
immersion `U.ι`. -/
public def restrictModulesIsoRestrictFunctor (X : Scheme.{u}) (U : X.Opens) :
    restrictModules X.toRingedSpace U ≅ Scheme.Modules.restrictFunctor U.ι :=
  letI : (U.isOpenEmbedding.functor).IsContinuous
      (Opens.grothendieckTopology (X.toRingedSpace.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.toRingedSpace.carrier) :=
    U.isOpenEmbedding.functor_isContinuous
  SheafOfModules.pushforwardCongr (by
    ext V x
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl)

/-- The restriction to an open subspace `U` followed by the one along `f : Y ⟶ U` is the restriction
along `f ≫ U.ι`. -/
public def restrictModulesIsoRestrictFunctorComp {X Y : Scheme.{u}} (U : X.Opens)
    (f : Y ⟶ U.toScheme) [IsOpenImmersion f] :
    restrictModules X.toRingedSpace U ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor (f ≫ U.ι) :=
  Functor.isoWhiskerRight (restrictModulesIsoRestrictFunctor X U)
      (Scheme.Modules.restrictFunctor f) ≪≫
    (Scheme.Modules.restrictFunctorComp f U.ι).symm

/-- `AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctorComp` for a complex of modules.
-/
public def restrictComplexIsoRestrictFunctor {X Y : Scheme.{u}} (U : X.Opens)
    (f : Y ⟶ U.toScheme) [IsOpenImmersion f]
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) ℤ) :
    ((Scheme.Modules.restrictFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictComplex E U) ≅
      ((Scheme.Modules.restrictFunctor (f ≫ U.ι)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E :=
  letI : (restrictModules X.toRingedSpace U ⋙
      Scheme.Modules.restrictFunctor f).PreservesZeroMorphisms := ⟨fun _ _ ↦ by ext _ _; rfl⟩
  letI : (show StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤ Y.Modules from
      Scheme.Modules.restrictFunctor (f ≫ U.ι)).PreservesZeroMorphisms :=
    ⟨fun _ _ ↦ by ext _ _; rfl⟩
  (NatIso.mapHomologicalComplex (restrictModulesIsoRestrictFunctorComp U f)
    (ComplexShape.up ℤ)).app E

end AlgebraicGeometry.RingedSpace

end
