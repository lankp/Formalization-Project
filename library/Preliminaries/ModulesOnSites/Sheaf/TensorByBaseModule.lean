/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.BaseChangeUnitor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product of a sheaf of modules with a module over a base ring
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct
open DCAG.PresheafOfModules.ChangeOfRings

universe v u w

namespace DCAG.TensorByBaseModule

variable {C : Type u} [Category.{v} C]

/-- The constant presheaf of rings `R`. -/
@[sga "4 IV 13.8"]
def constantRingPresheaf (R : Type w) [CommRing R] : Cᵒᵖ ⥤ CommRingCat.{w} :=
  (Functor.const Cᵒᵖ).obj (CommRingCat.of R)

variable (R : Type w) [CommRing R]

/-- The sections of the constant presheaf `R` are `R`. -/
@[simp]
theorem constantRingPresheaf_obj (X : Cᵒᵖ) :
    (constantRingPresheaf (C := C) R).obj X = CommRingCat.of R :=
  rfl

/-- The restrictions of the constant presheaf `R` are the identity. -/
@[simp]
theorem constantRingPresheaf_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (constantRingPresheaf (C := C) R).map f = 𝟙 (CommRingCat.of R) :=
  rfl

/-- The constant presheaf of modules `M`. -/
def constantModulePresheafObj (M : ModuleCat.{w} R) :
    PMod (constantRingPresheaf (C := C) R) where
  obj _ := M
  map _ := 𝟙 _

/-- The functor that takes a module to its constant presheaf. -/
def constantModulePresheaf : ModuleCat.{w} R ⥤ PMod (constantRingPresheaf (C := C) R) where
  obj M := constantModulePresheafObj R M
  map φ := { app _ := φ }

/-- The sections of the constant presheaf `M` are `M`. -/
@[simp]
theorem constantModulePresheaf_obj_obj (M : ModuleCat.{w} R) (X : Cᵒᵖ) :
    ((constantModulePresheaf (C := C) R).obj M).obj X = M :=
  rfl

/-- The morphism of constant presheaves of `φ` is `φ` on sections. -/
@[simp]
theorem constantModulePresheaf_map_app {M N : ModuleCat.{w} R} (φ : M ⟶ N) (X : Cᵒᵖ) :
    ((constantModulePresheaf (C := C) R).map φ).app X = φ :=
  rfl

/-- The constant presheaf functor preserves colimits. -/
instance constantModulePresheaf_preservesColimitsOfSize :
    PreservesColimitsOfSize.{w, w} (constantModulePresheaf (C := C) R) :=
  ⟨⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun _ ↦ hc⟩⟩⟩⟩

section Terminal

variable {U₀ : C} (hU₀ : IsTerminal U₀)

section Site

variable (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})

/-- The sheaf of rings `O`, not necessarily commutative. -/
abbrev ringSheaf : Sheaf J RingCat.{w} :=
  ⟨ringPresheaf O.obj, (DCAG.SheafOfModules.Tensor.ringSheaf O).property⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The sheafification of presheaves of `O`-modules. -/
def sheafify : PMod O.obj ⥤ SheafOfModules.{w} (ringSheaf J O) :=
  PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)

/-- The constant presheaf functor is additive. -/
instance constantModulePresheaf_additive :
    (constantModulePresheaf (C := C) R).Additive where
  map_add := PresheafOfModules.hom_ext fun _ ↦ rfl

/-- The tensor product with a presheaf of modules is additive. -/
instance tensorLeft_additive (F : PMod O.obj) : (tensorLeft F).Additive where
  map_add {_ _ f g} := PresheafOfModules.hom_ext fun X ↦
    letI : CommRing ((ringPresheaf O.obj).obj X) := inferInstanceAs (CommRing (O.obj.obj X))
    MonoidalPreadditive.whiskerLeft_add (X := F.obj X) (f.app X) (g.app X)

/-- The sheafification of presheaves of modules is additive. -/
instance sheafify_additive : (sheafify J O).Additive :=
  have : (SheafOfModules.forget (ringSheaf J O) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).Additive :=
    { map_add := PresheafOfModules.hom_ext fun _ ↦ rfl }
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).left_adjoint_additive

variable (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (α : R →+* O.obj.obj (op U₀))

/-- The constant presheaf of the module `R` is the unit. -/
def constantModuleUnitIso :
    (constantModulePresheaf (C := C) R).obj (ModuleCat.of R R) ≅
      𝟙_ (PMod (constantRingPresheaf (C := C) R)) :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _)
    (fun {_ _} _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- Extension of scalars takes the unit to the unit. -/
def changeOfRingsUnitIso (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    (changeOfRings θ).obj (𝟙_ (PMod (constantRingPresheaf (C := C) R))) ≅ 𝟙_ (PMod O.obj) :=
  baseChangeUnitor _ (changeOfRingsAdjunction θ)

end Site

end Terminal

section OfHom

variable (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})

/-- The ring homomorphism `R →+* O(X)` of a morphism from the constant presheaf `R` to `O`. -/
def coefficientRingHomOfHom (θ : constantRingPresheaf (C := C) R ⟶ O.obj) (X : Cᵒᵖ) :
    R →+* O.obj.obj X :=
  (θ.app X).hom

/-- The ring `O(X)` as an `R`-algebra. -/
@[instance_reducible]
def coefficientAlgebraOfHom (θ : constantRingPresheaf (C := C) R ⟶ O.obj) (X : Cᵒᵖ) :
    Algebra R (O.obj.obj X) :=
  (coefficientRingHomOfHom R J O θ X).toAlgebra

/-- The functor `M ↦ (U ↦ F(U) ⊗_{O(U)} (O(U) ⊗_R M))`. -/
def tensorByBaseModulePresheafOfHom (𝓕 : SheafOfModules.{w} (ringSheaf J O))
    (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    ModuleCat.{w} R ⥤ PMod O.obj :=
  constantModulePresheaf (C := C) R ⋙ changeOfRings θ ⋙ tensorLeft 𝓕.val

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The functor `M ↦ F ⊗_R M` from `R`-modules to sheaves of `O`-modules. -/
def tensorByBaseModuleOfHom (𝓕 : SheafOfModules.{w} (ringSheaf J O))
    (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    ModuleCat.{w} R ⥤ SheafOfModules.{w} (ringSheaf J O) :=
  tensorByBaseModulePresheafOfHom R J O 𝓕 θ ⋙ sheafify J O

variable (𝓕 : SheafOfModules.{w} (ringSheaf J O))
  (θ : constantRingPresheaf (C := C) R ⟶ O.obj)

/-- The functor `tensorByBaseModulePresheafOfHom` is additive. -/
instance tensorByBaseModulePresheafOfHom_additive :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).Additive := by
  have h₁ : (restrictScalars θ).Additive :=
    { map_add := PresheafOfModules.hom_ext fun _ ↦ rfl }
  have h₂ : (changeOfRings θ).Additive := (changeOfRingsAdjunction θ).left_adjoint_additive
  dsimp only [tensorByBaseModulePresheafOfHom]
  infer_instance

/-- The functor `M ↦ F ⊗_R M` is additive. -/
instance tensorByBaseModuleOfHom_additive :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).Additive := by
  dsimp only [tensorByBaseModuleOfHom]
  infer_instance

/-- The functor `tensorByBaseModulePresheafOfHom` preserves colimits. -/
instance preservesColimitsOfSize_tensorByBaseModulePresheafOfHom :
    PreservesColimitsOfSize.{w, w} (tensorByBaseModulePresheafOfHom R J O 𝓕 θ) := by
  have h : PreservesColimitsOfSize.{w, w} (changeOfRings θ) :=
    (changeOfRingsAdjunction θ).leftAdjoint_preservesColimits
  dsimp only [tensorByBaseModulePresheafOfHom]
  infer_instance

/-- The functor `M ↦ F ⊗_R M` preserves colimits. -/
instance preservesColimitsOfSize_tensorByBaseModuleOfHom :
    PreservesColimitsOfSize.{w, w} (tensorByBaseModuleOfHom R J O 𝓕 θ) := by
  have h : PreservesColimitsOfSize.{w, w} (sheafify J O) :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J O).obj)).leftAdjoint_preservesColimits
  dsimp only [tensorByBaseModuleOfHom]
  infer_instance

/-- The presheaf `F ⊗_R R` is `F`. -/
def tensorByBaseModulePresheafOfHomUnitIso :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj (ModuleCat.of R R) ≅ 𝓕.val :=
  (tensorLeft 𝓕.val).mapIso
      ((changeOfRings θ).mapIso (constantModuleUnitIso R) ≪≫
        changeOfRingsUnitIso R J O θ) ≪≫
    ρ_ 𝓕.val

/-- The sheaf `F ⊗_R R` is `F`. -/
def tensorByBaseModuleOfHomUnitIso :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).obj (ModuleCat.of R R) ≅ 𝓕 :=
  (sheafify J O).mapIso (tensorByBaseModulePresheafOfHomUnitIso R J O 𝓕 θ) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).counit).app 𝓕

end OfHom

end DCAG.TensorByBaseModule
