/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Algebra
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Subobject
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Generated
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.AffineCover
public import SchemeTheory.PropertiesOfSchemes.SectionEpiAffine.AlgebraSheaf

/-!
# The image of a morphism of quasi-coherent sheaves of algebras

## Main definitions

* `DCAG.AlgebraImageSurjective.underlyingModuleImageIso`: the module of the image of a morphism of
  sheaves of algebras is the image of the morphism of modules.

## Main results

* `DCAG.AlgebraImageSurjective.isQuasicoherent_image`: the image of a morphism of quasi-coherent
  sheaves of algebras is quasi-coherent.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraImageSurjective

/-- A monomorphism of sheaves of rings is injective on sections. -/
theorem injective_app_of_mono_sheaf {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    {F G : Sheaf J CommRingCat.{u}} (f : F ⟶ G) (hf : Mono f) (U : Cᵒᵖ) :
    Function.Injective (f.hom.app U) := by
  have := hf
  have h1 : Mono f.hom := inferInstance
  have h2 : Mono (f.hom.app U) := (NatTrans.mono_iff_mono_app f.hom).mp h1 U
  exact (ConcreteCategory.injective_eq_monomorphisms (C := CommRingCat.{u})).ge
    (X := F.obj.obj U) (Y := G.obj.obj U) (f.hom.app U) h2

variable {X : Scheme.{u}}

/-- A monomorphism of sheaves of algebras is injective on sections. -/
theorem injective_ringSheafMap_app_of_mono {A B : AlgebraSheaf X} (i : A ⟶ B) (hi : Mono i)
    (U : (X.Opens)ᵒᵖ) : Function.Injective ((AlgebraSheaf.ringSheafMap i).hom.app U) :=
  injective_app_of_mono_sheaf (_root_.Opens.grothendieckTopology X) i.right
    (have := hi; Under.mono_right_of_mono i) U

/-- The morphism of modules of a monomorphism of sheaves of algebras is a monomorphism. -/
theorem mono_underlyingModuleMap_of_mono {A B : AlgebraSheaf X} (i : A ⟶ B) (hi : Mono i) :
    Mono (AlgebraSheaf.underlyingModuleMap i) :=
  have hinj : ∀ ⦃U : (X.Opens)ᵒᵖ⦄,
      Function.Injective ((AlgebraSheaf.underlyingModuleValMap i).app U) :=
    fun U ↦ injective_ringSheafMap_app_of_mono i hi U
  (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    (PresheafOfModules.mono_of_injective hinj)

/-- The module of the image of a morphism of sheaves of algebras is isomorphic to the image of the
morphism of modules. -/
noncomputable def underlyingModuleImageIso {A B : AlgebraSheaf X} (φ : A ⟶ B) :
    image (AlgebraSheaf.underlyingModuleMap φ) ≅ AlgebraSheaf.underlyingModule (image φ) :=
  have hfac : AlgebraSheaf.underlyingModuleMap (factorThruImage φ)
      ≫ AlgebraSheaf.underlyingModuleMap (image.ι φ)
      = AlgebraSheaf.underlyingModuleMap φ :=
    ((AlgebraSheaf.underlyingModuleFunctor X).map_comp (factorThruImage φ) (image.ι φ)).symm.trans
      (congrArg (AlgebraSheaf.underlyingModuleFunctor X).map (image.fac φ))
  have hp : Epi (AlgebraSheaf.underlyingModuleMap (factorThruImage φ)) :=
    DCAG.SectionEpiAffine.epi_underlyingModuleMap_of_isLocallySurjective (factorThruImage φ)
      (isLocallySurjective_factorThruImage_algebraSheaf φ)
  have hm : Mono (AlgebraSheaf.underlyingModuleMap (image.ι φ)) :=
    mono_underlyingModuleMap_of_mono (image.ι φ) inferInstance
  let F' : MonoFactorisation (AlgebraSheaf.underlyingModuleMap φ) :=
    { I := AlgebraSheaf.underlyingModule (image φ)
      m := AlgebraSheaf.underlyingModuleMap (image.ι φ)
      m_mono := hm
      e := AlgebraSheaf.underlyingModuleMap (factorThruImage φ)
      fac := hfac }
  have hu1 : image.lift F' ≫ AlgebraSheaf.underlyingModuleMap (image.ι φ)
      = image.ι (AlgebraSheaf.underlyingModuleMap φ) := image.lift_fac F'
  have hu2 : factorThruImage (AlgebraSheaf.underlyingModuleMap φ) ≫ image.lift F'
      = AlgebraSheaf.underlyingModuleMap (factorThruImage φ) := image.fac_lift F'
  have hmu : Mono (image.lift F') := mono_of_mono_fac hu1
  have heu : Epi (image.lift F') :=
    have := hp
    epi_of_epi_fac hu2
  have := hmu
  have := heu
  have : IsIso (image.lift F') := isIso_of_mono_of_epi _
  asIso (image.lift F')

/-- The image of a morphism of quasi-coherent sheaves of algebras is quasi-coherent. -/
theorem isQuasicoherent_image {A B : AlgebraSheaf X} (φ : A ⟶ B)
    (hA : AlgebraSheaf.IsQuasicoherent A) (hB : AlgebraSheaf.IsQuasicoherent B) :
    AlgebraSheaf.IsQuasicoherent (image φ) :=
  have := hA
  have := hB
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (underlyingModuleImageIso φ)
    (_root_.AlgebraicGeometry.isQuasicoherent_image (AlgebraSheaf.underlyingModuleMap φ))

end DCAG.AlgebraImageSurjective
