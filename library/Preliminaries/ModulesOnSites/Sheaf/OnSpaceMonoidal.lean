/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/OnSpaceMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The monoidal structure on sheaves of modules over a ringed space

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory TopologicalSpace MonoidalCategory Opposite TensorProduct
open scoped CategoryTheory.Prod

universe u

namespace DCAG.SheafOfModules.OnSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

attribute [local instance_reducible] TensorSheafification.structureSheaf
  CategoryTheory.Localization.Monoidal.toMonoidalCategory CategoryTheory.LocalizedMonoidal

attribute [local implicit_reducible] TensorSheafification.sheafify _root_.SheafOfModules.forget
  _root_.PresheafOfModules.restrictScalars

/-! ### The localized monoidal structure -/

/-- The presheaves of `O_X`-modules. -/
abbrev presheafModuleCategory := PresheafOfModules.{u} (structureSheafRing X).obj

/-- The monoidal structure on presheaves of `O_X`-modules. -/
@[instance_reducible]
noncomputable def presheafModuleMonoidalCategory :
    MonoidalCategory (presheafModuleCategory X) :=
  inferInstanceAs (MonoidalCategory
    (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})))

attribute [local instance] presheafModuleMonoidalCategory

/-- The sheafification of presheaves of `O_X`-modules. -/
noncomputable abbrev sheafModuleSheafification :=
  PresheafOfModules.sheafification (R := structureSheafRing X) (𝟙 (structureSheafRing X).obj)

/-- The locally bijective morphisms of presheaves of `O_X`-modules. -/
abbrev sheafModuleLocalEquivalences :=
  (JX X).W.inverseImage (PresheafOfModules.toPresheaf (structureSheafRing X).obj)

/-- The sheafification of `f` is an isomorphism if and only if `f` is locally bijective. -/
theorem isIso_sheafification_map_iff {A B : presheafModuleCategory X} (f : A ⟶ B) :
    IsIso ((sheafModuleSheafification X).map f) ↔ sheafModuleLocalEquivalences X f := by
  rw [show IsIso ((sheafModuleSheafification X).map f) ↔
      MorphismProperty.isomorphisms (SheafOfModules.{u} (structureSheafRing X))
        ((sheafModuleSheafification X).map f) from (MorphismProperty.isomorphisms.iff _).symm,
    ← MorphismProperty.inverseImage_iff
      (MorphismProperty.isomorphisms (SheafOfModules.{u} (structureSheafRing X)))
      (sheafModuleSheafification X) f,
    ← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (𝟙 (structureSheafRing X).obj),
    MorphismProperty.inverseImage_iff]
  rfl

/-- The locally bijective morphisms are compatible with tensor products. -/
theorem sheafModuleLocalEquivalences_isMonoidal :
    (sheafModuleLocalEquivalences X).IsMonoidal := by
  have hO : Presheaf.IsSheaf (JX X)
      (ringPresheaf X.presheaf) :=
    (Presheaf.isSheaf_iff_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)).mp X.IsSheaf
  have hLeft : ∀ {A B : presheafModuleCategory X} (f : A ⟶ B),
      sheafModuleLocalEquivalences X f →
      ∀ Y : presheafModuleCategory X, sheafModuleLocalEquivalences X (Y ◁ f) := by
    intro A B f hf Y
    exact (isIso_sheafification_map_iff X (Y ◁ f)).mp
      (TensorSheafification.isIso_sheafify_map_whiskerLeft X.presheaf hO Y f
        ((isIso_sheafification_map_iff X f).mpr hf))
  exact MorphismProperty.IsMonoidal.mk' _ (by
    intro A A' B B' f g hf hg
    rw [MonoidalCategory.tensorHom_def]
    exact MorphismProperty.comp_mem _ _ _
      (TensorSheafification.W_whiskerRight X.presheaf f B hf) (hLeft g hg A'))

attribute [local instance] sheafModuleLocalEquivalences_isMonoidal

/-- The sheafification of the unit presheaf is `O_X`. -/
noncomputable def sheafModuleUnitIso :
    (sheafModuleSheafification X).obj (𝟙_ (presheafModuleCategory X)) ≅
      SheafOfModules.unit (structureSheafRing X) :=
  ((sheafModuleSheafification X).mapIso (eqToIso
      (show (SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
            (SheafOfModules.unit (structureSheafRing X)) =
        𝟙_ (presheafModuleCategory X) from rfl))).symm ≪≫
    asIso ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (structureSheafRing X).obj)).counit.app (SheafOfModules.unit (structureSheafRing X)))

/-- The localized monoidal category of sheaves of `O_X`-modules. -/
abbrev localizedSheafModules :=
  LocalizedMonoidal (sheafModuleSheafification X) (sheafModuleLocalEquivalences X)
    (sheafModuleUnitIso X)

/-- The monoidal structure on sheaves of modules from the localization of presheaves. -/
@[instance_reducible]
noncomputable def sheafModuleLocalizedMonoidal :
    MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  inferInstanceAs (MonoidalCategory (localizedSheafModules X))

/-- The functor from sheaves to presheaves of `O_X`-modules. -/
noncomputable abbrev sheafModuleForget :=
  SheafOfModules.forget (structureSheafRing X) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)

/-- A copy of the category of sheaves of `O_X`-modules. -/
abbrev sheafModuleTransportCategory :=
  ULift.{u} (SheafOfModules.{u} (structureSheafRing X))

/-- The category structure on the copy. -/
@[instance_reducible]
noncomputable def sheafModuleULiftCategory :
    Category.{u, u + 1} (sheafModuleTransportCategory X) :=
  CategoryTheory.uliftCategory (SheafOfModules.{u} (structureSheafRing X))

attribute [local instance] sheafModuleULiftCategory

/-- A morphism of sheaves of modules in the copy. -/
def sheafModuleLiftHom {A B : SheafOfModules.{u} (structureSheafRing X)} (f : A ⟶ B) :
    ULift.up.{u, u + 1} A ⟶ ULift.up.{u, u + 1} B := f

/-- The morphism of sheaves of modules of one in the copy. -/
def sheafModuleUnliftHom {A B : sheafModuleTransportCategory X} (f : A ⟶ B) :
    A.down ⟶ B.down := f

/-- An isomorphism of sheaves of modules in the copy. -/
def sheafModuleLiftIso {A B : SheafOfModules.{u} (structureSheafRing X)} (e : A ≅ B) :
    ULift.up.{u, u + 1} A ≅ ULift.up.{u, u + 1} B where
  hom := sheafModuleLiftHom X e.hom
  inv := sheafModuleLiftHom X e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-! ### The localized tensor product as a sheafification -/

section Localized

attribute [local instance] sheafModuleLocalizedMonoidal

/-- The localized tensor product is the sheafification of that of presheaves. -/
noncomputable def sheafModuleLocalizedTensorIso
    (A B : SheafOfModules.{u} (structureSheafRing X)) :
    A ⊗ B ≅ (sheafModuleSheafification X).obj (A.val ⊗ B.val) :=
  ((asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (structureSheafRing X).obj)).counit.app A)).symm ⊗ᵢ
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (structureSheafRing X).obj)).counit.app B)).symm) ≪≫
    Localization.Monoidal.μ (sheafModuleSheafification X) (sheafModuleLocalEquivalences X)
      (sheafModuleUnitIso X) A.val B.val

/-- The localized tensor product is the tensor product of sheaves of modules. -/
noncomputable def sheafModuleTensorCompareIso
    (A B : SheafOfModules.{u} (structureSheafRing X)) : A ⊗ B ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A)).obj (B)) :=
  sheafModuleLocalizedTensorIso X A B ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) A B).symm

/-- The tensor product, unit, associator and unitors on the copy. -/
@[instance_reducible]
noncomputable def sheafModuleTensorStruct :
    MonoidalCategoryStruct (sheafModuleTransportCategory X) where
  tensorObj A B := ULift.up ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A.down)).obj (B.down)))
  whiskerLeft A {B C} f := sheafModuleLiftHom X ((sheafModuleTensorCompareIso X A.down B.down).inv ≫
      A.down ◁ sheafModuleUnliftHom X f ≫ (sheafModuleTensorCompareIso X A.down C.down).hom)
  whiskerRight {A B} f C :=
    sheafModuleLiftHom X ((sheafModuleTensorCompareIso X A.down C.down).inv ≫
      sheafModuleUnliftHom X f ▷ C.down ≫ (sheafModuleTensorCompareIso X B.down C.down).hom)
  tensorHom {A A' B B'} f g :=
    sheafModuleLiftHom X ((sheafModuleTensorCompareIso X A.down B.down).inv ≫
      (sheafModuleUnliftHom X f ⊗ₘ sheafModuleUnliftHom X g) ≫
      (sheafModuleTensorCompareIso X A'.down B'.down).hom)
  tensorUnit := ULift.up (𝟙_ (SheafOfModules.{u} (structureSheafRing X)))
  associator A B C := sheafModuleLiftIso X <| ((sheafModuleTensorCompareIso X
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A.down)).obj
            (B.down))) C.down).symm ≪≫
        ((sheafModuleTensorCompareIso X A.down B.down).symm ⊗ᵢ Iso.refl C.down)) ≪≫
      α_ A.down B.down C.down ≪≫
      ((Iso.refl A.down ⊗ᵢ sheafModuleTensorCompareIso X B.down C.down) ≪≫
        sheafModuleTensorCompareIso X A.down
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (B.down)).obj (C.down))))
  leftUnitor A := sheafModuleLiftIso X <|
    ((sheafModuleTensorCompareIso X (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) A.down).symm ≪≫
        ((Iso.refl (𝟙_ (SheafOfModules.{u} (structureSheafRing X)))).symm ⊗ᵢ
          Iso.refl A.down)) ≪≫ λ_ A.down
  rightUnitor A := sheafModuleLiftIso X <| ((sheafModuleTensorCompareIso X A.down
          (𝟙_ (SheafOfModules.{u} (structureSheafRing X)))).symm ≪≫
        (Iso.refl A.down ⊗ᵢ
          (Iso.refl (𝟙_ (SheafOfModules.{u} (structureSheafRing X)))).symm)) ≪≫ ρ_ A.down

attribute [local instance] sheafModuleTensorStruct

/-- The functor from the copy to sheaves of modules. -/
noncomputable def sheafModuleDown :
    sheafModuleTransportCategory X ⥤ SheafOfModules.{u} (structureSheafRing X) :=
  CategoryTheory.ULift.downFunctor

/-- The functor from the copy is faithful. -/
theorem sheafModuleDown_faithful : (sheafModuleDown X).Faithful := ⟨fun h ↦ h⟩

attribute [local instance] sheafModuleDown_faithful

/-- The structure on the copy is induced from the localized one. -/
noncomputable def sheafModuleInducingData :
    Monoidal.InducingFunctorData (sheafModuleDown X) where
  μIso A B := sheafModuleTensorCompareIso X A.down B.down
  εIso := Iso.refl (𝟙_ (SheafOfModules.{u} (structureSheafRing X)))
  whiskerLeft_eq := by intros; rfl
  whiskerRight_eq := by intros; rfl
  tensorHom_eq := by intros; rfl
  associator_eq := by intros; rfl
  leftUnitor_eq := by intros; rfl
  rightUnitor_eq := by intros; rfl

/-- The monoidal structure on the copy. -/
@[instance_reducible]
noncomputable def sheafModuleLiftedMonoidal :
    MonoidalCategory (sheafModuleTransportCategory X) :=
  Monoidal.induced (sheafModuleDown X) (sheafModuleInducingData X)

attribute [local instance] sheafModuleLiftedMonoidal

/-- The functor from the copy to the localized monoidal category. -/
noncomputable def sheafModuleDownToLocalized :
    sheafModuleTransportCategory X ⥤ localizedSheafModules X :=
  sheafModuleDown X

/-- The functor from the copy to the localized monoidal category is monoidal. -/
@[instance_reducible]
noncomputable def sheafModuleDownToLocalizedMonoidal :
    (sheafModuleDownToLocalized X).Monoidal :=
  Monoidal.fromInducedMonoidal (sheafModuleDown X) (sheafModuleInducingData X)

end Localized

attribute [local instance] sheafModuleDown_faithful sheafModuleLiftedMonoidal
  sheafModuleDownToLocalizedMonoidal

/-- The monoidal structure on sheaves of `O_X`-modules: the tensor product and the unit `O_X`. -/
@[instance_reducible]
noncomputable def monoidal : MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  Monoidal.transport
    (CategoryTheory.ULift.equivalence (C := SheafOfModules.{u} (structureSheafRing X))).symm

attribute [local instance] monoidal

/-- The tensor product of `monoidal` is that of sheaves of modules. -/
theorem monoidal_tensorObj (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (A ⊗ B) = (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A)).obj (B)) := rfl

/-- A section of `O_X` as one of the unit object. -/
noncomputable abbrev unitSection (U : (Opens X.carrier)ᵒᵖ) (r : X.presheaf.obj U) :
    (𝟙_ (SheafOfModules.{u} (structureSheafRing X))).val.obj U := r

/-- The map `A(U) ⊗ B(U) → (A ⊗ B)(U)`. -/
noncomputable abbrev tensorObjSection (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ)
    (t : TensorProduct (X.presheaf.obj U) (A.val.obj U) (B.val.obj U)) :
    (A ⊗ B).val.obj U :=
  toTensorSheafSection X A B U t

/-- The section `a ⊗ b` of `A ⊗ B`. -/
noncomputable abbrev tensorObjTmul (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) : (A ⊗ B).val.obj U :=
  tensorObjSection X A B U (a ⊗ₜ[X.presheaf.obj U] b)

/-! ### The forgetful functor is lax monoidal -/

/-- The identity, as a functor to the localized monoidal category. -/
noncomputable def sheafModuleToLocalized :
    SheafOfModules.{u} (structureSheafRing X) ⥤ localizedSheafModules X := 𝟭 _

/-- The identity is a monoidal functor to the localized category. -/
@[instance_reducible]
noncomputable def sheafModuleToLocalizedMonoidal : (sheafModuleToLocalized X).Monoidal :=
  inferInstanceAs ((Monoidal.equivalenceTransported
      (CategoryTheory.ULift.equivalence
        (C := SheafOfModules.{u} (structureSheafRing X))).symm).inverse ⋙
    sheafModuleDownToLocalized X).Monoidal

attribute [local instance] sheafModuleToLocalizedMonoidal

/-- The functor from the localized monoidal category to presheaves. -/
noncomputable def localizedSheafModuleForget :
    localizedSheafModules X ⥤ presheafModuleCategory X := sheafModuleForget X

/-- The functor from the localized category to presheaves is lax monoidal. -/
@[instance_reducible]
noncomputable def localizedSheafModuleForgetLax :
    (localizedSheafModuleForget X).LaxMonoidal :=
  Adjunction.rightAdjointLaxMonoidal
    (F := Localization.Monoidal.toMonoidalCategory (sheafModuleSheafification X)
      (sheafModuleLocalEquivalences X) (sheafModuleUnitIso X))
    (G := localizedSheafModuleForget X)
    (PresheafOfModules.sheafificationAdjunction (𝟙 (structureSheafRing X).obj))

attribute [local instance] localizedSheafModuleForgetLax

/-- The functor from sheaves to presheaves of modules is lax monoidal. -/
@[instance_reducible]
noncomputable def sheafModuleForgetLax : (sheafModuleForget X).LaxMonoidal :=
  inferInstanceAs (sheafModuleToLocalized X ⋙ localizedSheafModuleForget X).LaxMonoidal

attribute [local instance] sheafModuleForgetLax

/-- The structure morphism `A ⊗ B` of presheaves to that of sheaves, by the localized one. -/
private theorem forgetLax_mu_factor (A B : SheafOfModules.{u} (structureSheafRing X)) :
    Functor.LaxMonoidal.μ (sheafModuleForget X) A B =
      sheafifyUnit X (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val) ≫
        ((sheafModuleForget X).map (sheafModuleLocalizedTensorIso X A B).inv ≫
          (sheafModuleForget X).map ((sheafModuleLocalizedTensorIso X A B).hom ≫
            (DCAG.SheafOfModules.Tensor.sheafTensorObjIso
              (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) A B).inv)) := rfl

/-- The structure morphism from the presheaf `A ⊗ B` to the sheaf is the unit of sheafification. -/
theorem monoidal_forget_mu (A B : SheafOfModules.{u} (structureSheafRing X)) :
    Functor.LaxMonoidal.μ (sheafModuleForget X) A B =
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.app
          (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val) :=
  (forgetLax_mu_factor X A B).trans <|
    (congrArg (_ ≫ ·) (((sheafModuleForget X).map_comp _ _).symm.trans
      (congrArg (sheafModuleForget X).map (Iso.inv_hom_id_assoc _ _)))).trans
    (DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app _ _)

/-- The structure morphism of the unit is a composition. -/
private theorem forgetLax_epsilon_comp :
    Functor.LaxMonoidal.ε (sheafModuleForget X) =
      Functor.LaxMonoidal.ε (localizedSheafModuleForget X) ≫
        (sheafModuleForget X).map
          (Functor.LaxMonoidal.ε (sheafModuleToLocalized X)) := rfl

/-- The structure morphism of the unit of `sheafModuleToLocalized` is the identity. -/
private theorem toLocalized_epsilon_map :
    (sheafModuleForget X).map (Functor.LaxMonoidal.ε (sheafModuleToLocalized X)) =
      𝟙 ((SheafOfModules.unit (structureSheafRing X)).val) := rfl

/-- The structure morphism of the unit from the localized category. -/
private theorem localizedForget_epsilon :
    Functor.LaxMonoidal.ε (localizedSheafModuleForget X) =
      (PresheafOfModules.sheafificationAdjunction
          (𝟙 (structureSheafRing X).obj)).unit.app (𝟙_ (presheafModuleCategory X)) ≫
        (sheafModuleUnitIso X).hom.val := rfl

/-- `sheafModuleUnitIso` is the counit of sheafification. -/
private theorem sheafModuleUnitIso_hom :
    (sheafModuleUnitIso X).hom =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (structureSheafRing X).obj)).counit.app
          (SheafOfModules.unit (structureSheafRing X)) := by
  change (sheafModuleSheafification X).map
      (𝟙 ((sheafModuleForget X).obj (SheafOfModules.unit (structureSheafRing X)))) ≫
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (structureSheafRing X).obj)).counit.app
          (SheafOfModules.unit (structureSheafRing X)))).hom = _
  rw [CategoryTheory.Functor.map_id]
  simp [Category.id_comp]

/-- The structure morphism of the unit from the localized category is the identity. -/
private theorem localizedForget_epsilon_id :
    Functor.LaxMonoidal.ε (localizedSheafModuleForget X) =
      𝟙 (𝟙_ (presheafModuleCategory X)) := by
  rw [localizedForget_epsilon, sheafModuleUnitIso_hom]
  exact (PresheafOfModules.sheafificationAdjunction
    (𝟙 (structureSheafRing X).obj)).right_triangle_components
      (SheafOfModules.unit (structureSheafRing X))

/-- The structure morphism of the unit is the identity. -/
theorem monoidal_forget_epsilon :
    Functor.LaxMonoidal.ε (sheafModuleForget X) =
      𝟙 (𝟙_ (presheafModuleCategory X)) := by
  refine (forgetLax_epsilon_comp X).trans ?_
  rw [toLocalized_epsilon_map]
  exact (Category.comp_id _).trans (localizedForget_epsilon_id X)

/-! ### Extensionality -/

/-- Two morphisms from `A ⊗ B` that agree on the `a ⊗ b` are equal. -/
theorem tensor_hom_ext {A B C : SheafOfModules.{u} (structureSheafRing X)}
    {f g : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A)).obj (B)) ⟶ C}
    (h : ∀ (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U),
      (f.val.app U).hom (toTensorSheafSection X A B U (a ⊗ₜ[X.presheaf.obj U] b)) =
      (g.val.app U).hom (toTensorSheafSection X A B U (a ⊗ₜ[X.presheaf.obj U] b))) :
    f = g := by
  apply ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).homEquiv _ C).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b ↦ ?_
  exact h U a b

/-- Two morphisms of sheaves of modules that agree near each point are equal. -/
theorem hom_ext_of_locally {A B : SheafOfModules.{u} (structureSheafRing X)} (f g : A ⟶ B)
    (h : ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧
      ∀ (V : Opens X.carrier) (_ : V ⟶ W),
        f.val.app (op V) = g.val.app (op V)) : f = g := by
  ext U s
  have hS : Presheaf.equalizerSieve (F := B.val.presheaf)
      ((f.val.app U).hom s) ((g.val.app U).hom s) ∈ JX X U.unop := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨W, hxW, hW⟩ := h x
    refine ⟨W ⊓ U.unop, homOfLE inf_le_right, ?_, hxW, hx⟩
    change (B.val.map (homOfLE (inf_le_right : W ⊓ U.unop ≤ _)).op).hom ((f.val.app U).hom s) =
      (B.val.map (homOfLE (inf_le_right : W ⊓ U.unop ≤ _)).op).hom ((g.val.app U).hom s)
    rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
      hW (W ⊓ U.unop) (homOfLE inf_le_left)]
  exact B.isSheaf.isSeparated _ _ hS _ _ (fun _ _ hf ↦ hf)

/-! ### Bridging the lax monoidal structure to local sections -/

/-- The value of `f ≫ g` on a section. -/
theorem sheaf_comp_app_apply {A B C : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ B) (g : B ⟶ C) (U : (Opens X.carrier)ᵒᵖ) (s : A.val.obj U) :
    ((f ≫ g).val.app U).hom s = (g.val.app U).hom ((f.val.app U).hom s) := rfl

/-- If `e` sends `x` to `y`, then its inverse sends `y` to `x`. -/
private theorem inv_app_apply_of_hom_app_apply {A B : SheafOfModules.{u} (structureSheafRing X)}
    (e : A ≅ B) (U : (Opens X.carrier)ᵒᵖ) {x : A.val.obj U} {y : B.val.obj U}
    (h : (e.hom.val.app U).hom x = y) : (e.inv.val.app U).hom y = x := by
  subst h
  refine (sheaf_comp_app_apply X e.hom e.inv U x).symm.trans ?_
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.val.app _) e.hom_inv_id) _

/-- The value of a composition of three morphisms on a section. -/
theorem sheaf_comp3_app_apply_of {A B C D : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D) (U : (Opens X.carrier)ᵒᵖ) (s : A.val.obj U)
    {b : B.val.obj U} (hb : (f.val.app U).hom s = b)
    {c : C.val.obj U} (hc : (g.val.app U).hom b = c)
    {d : D.val.obj U} (hd : (k.val.app U).hom c = d) :
    ((f ≫ g ≫ k).val.app U).hom s = d := by
  subst hb hc hd
  rfl

/-- A morphism of sheaves and that of presheaves have the same values. -/
private theorem forgetMap_app_apply {A B : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ B) (U : (Opens X.carrier)ᵒᵖ) (s : A.val.obj U) :
    (((sheafModuleForget X).map f).app U).hom s = (f.val.app U).hom s := rfl

/-- The structure morphism sends `a ⊗ b` to `a ⊗ b`. -/
private theorem mu_app_tmul (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    ((Functor.LaxMonoidal.μ (sheafModuleForget X) A B).app U).hom
        (a ⊗ₜ[X.presheaf.obj U] b) =
      tensorObjTmul X A B U a b := by
  have h := monoidal_forget_mu X A B
  exact congrArg (fun φ ↦ (φ.app U).hom (a ⊗ₜ[X.presheaf.obj U] b)) h

/-- The associativity of a lax monoidal functor on `(a ⊗ b) ⊗ c`. -/
private theorem laxAssoc_tmul_of (PA PB PC : PresheafOfModules.{u} (O X))
    {QAB QABC QBC QT : PresheafOfModules.{u} (O X)}
    (m₁ : PA ⊗ PB ⟶ QAB) (m₂ : QAB ⊗ PC ⟶ QABC) (t : QABC ⟶ QT)
    (m₃ : PB ⊗ PC ⟶ QBC) (m₄ : PA ⊗ QBC ⟶ QT)
    (hyp : m₁ ▷ PC ≫ m₂ ≫ t = (α_ PA PB PC).hom ≫ PA ◁ m₃ ≫ m₄)
    (U : (Opens X.carrier)ᵒᵖ) (p : PA.obj U) (q : PB.obj U) (r : PC.obj U)
    {sab : QAB.obj U} (hab : (m₁.app U).hom (p ⊗ₜ[X.presheaf.obj U] q) = sab)
    {sabc : QABC.obj U} (habc : (m₂.app U).hom (sab ⊗ₜ[X.presheaf.obj U] r) = sabc)
    {lhs : QT.obj U} (hlhs : (t.app U).hom sabc = lhs)
    {sbc : QBC.obj U} (hbc : (m₃.app U).hom (q ⊗ₜ[X.presheaf.obj U] r) = sbc)
    {rhs : QT.obj U} (hrhs : (m₄.app U).hom (p ⊗ₜ[X.presheaf.obj U] sbc) = rhs) :
    lhs = rhs := by
  subst hab habc hlhs hbc hrhs
  exact congrArg (fun w ↦ (w.app U).hom
    ((p ⊗ₜ[X.presheaf.obj U] q) ⊗ₜ[X.presheaf.obj U] r)) hyp

/-! ### The structural morphisms on local pure tensors -/

/-- `f ⊗ g` sends `a ⊗ b` to `f(a) ⊗ g(b)`. -/
theorem tensorHom_tmul {A A' B B' : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ A') (g : B ⟶ B')
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    ((f ⊗ₘ g).val.app U).hom (tensorObjTmul X A B U a b) =
    tensorObjTmul X A' B' U ((f.val.app U).hom a) ((g.val.app U).hom b) := by
  have h := Functor.LaxMonoidal.μ_natural (sheafModuleForget X) f g
  rw [monoidal_forget_mu, monoidal_forget_mu] at h
  exact congrArg (fun q ↦ (q.app U).hom (a ⊗ₜ[X.presheaf.obj U] b)) h.symm

/-- The tensor product of morphisms of `monoidal` is that of sheaves of modules. -/
theorem monoidal_tensorHom {A A' B B' : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ A') (g : B ⟶ B') :
    eqToHom (monoidal_tensorObj X A B).symm ≫ (f ⊗ₘ g) ≫
      eqToHom (monoidal_tensorObj X A' B') =
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
          ((f, g) : (_, _) ⟶ (_, _))) := by
  have key : (f ⊗ₘ g) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((f, g) : (_, _) ⟶ (_, _))) :=
    tensor_hom_ext X fun U a b ↦
      (tensorHom_tmul X f g U a b).trans
        (tensorSheafMap_app_toTensorSheafSection X A B A' B' f g U.unop a b).symm
  refine Eq.trans ?_ key
  change (𝟙 _ ≫ (f ⊗ₘ g) ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]

/-- `f ⊗ B` sends `a ⊗ b` to `f(a) ⊗ b`. -/
theorem whiskerRight_tmul {A A' : SheafOfModules.{u} (structureSheafRing X)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    ((f ▷ B).val.app U).hom (tensorObjTmul X A B U a b) =
      tensorObjTmul X A' B U ((f.val.app U).hom a) b := by
  rw [← tensorHom_id]
  exact tensorHom_tmul X f (𝟙 B) U a b

/-- `A ⊗ g` sends `a ⊗ b` to `a ⊗ g(b)`. -/
theorem whiskerLeft_tmul (A : SheafOfModules.{u} (structureSheafRing X))
    {B B' : SheafOfModules.{u} (structureSheafRing X)} (g : B ⟶ B')
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    ((A ◁ g).val.app U).hom (tensorObjTmul X A B U a b) =
      tensorObjTmul X A B' U a ((g.val.app U).hom b) := by
  rw [← id_tensorHom]
  exact tensorHom_tmul X (𝟙 A) g U a b

/-- The associator sends `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
theorem associator_tmul (A B C : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) (c : C.val.obj U) :
    (((α_ A B C).hom).val.app U).hom
      (tensorObjTmul X (A ⊗ B) C U (tensorObjTmul X A B U a b) c) =
    tensorObjTmul X A (B ⊗ C) U a (tensorObjTmul X B C U b c) := by
  have h := Functor.LaxMonoidal.associativity (sheafModuleForget X) A B C
  exact laxAssoc_tmul_of X ((sheafModuleForget X).obj A) ((sheafModuleForget X).obj B)
    ((sheafModuleForget X).obj C) _ _ _ _ _ h U a b c
    (mu_app_tmul X A B U a b)
    (mu_app_tmul X (A ⊗ B) C U _ c)
    (forgetMap_app_apply X (α_ A B C).hom U _)
    (mu_app_tmul X B C U b c)
    (mu_app_tmul X A (B ⊗ C) U a _)

/-- The left unitor sends `r ⊗ a` to `r • a`. -/
theorem leftUnitor_tmul (A : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (r : X.presheaf.obj U) (a : A.val.obj U) :
    (((λ_ A).hom).val.app U).hom
      (tensorObjTmul X (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) A U
        (unitSection X U r) a) = r • a := by
  have h := Functor.LaxMonoidal.left_unitality (sheafModuleForget X) A
  rw [monoidal_forget_epsilon, monoidal_forget_mu] at h
  exact congrArg (fun q ↦ (q.app U).hom (r ⊗ₜ[X.presheaf.obj U] a)) h.symm

/-- The right unitor sends `a ⊗ r` to `r • a`. -/
theorem rightUnitor_tmul (A : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (r : X.presheaf.obj U) :
    (((ρ_ A).hom).val.app U).hom
      (tensorObjTmul X A (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) U a
        (unitSection X U r)) = r • a := by
  have h := Functor.LaxMonoidal.right_unitality (sheafModuleForget X) A
  rw [monoidal_forget_epsilon, monoidal_forget_mu] at h
  exact congrArg (fun q ↦ (q.app U).hom (a ⊗ₜ[X.presheaf.obj U] r)) h.symm

/-- The inverse associator sends `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
theorem associator_inv_tmul (A B C : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) (c : C.val.obj U) :
    (((α_ A B C).inv).val.app U).hom
      (tensorObjTmul X A (B ⊗ C) U a (tensorObjTmul X B C U b c)) =
    tensorObjTmul X (A ⊗ B) C U (tensorObjTmul X A B U a b) c := by
  exact inv_app_apply_of_hom_app_apply X (α_ A B C) U (associator_tmul X A B C U a b c)

/-- The inverse left unitor sends `a` to `1 ⊗ a`. -/
theorem leftUnitor_inv_apply (A : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) :
    (((λ_ A).inv).val.app U).hom a =
    tensorObjTmul X (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) A U
      (unitSection X U 1) a := by
  have h := leftUnitor_tmul X A U 1 a
  rw [one_smul] at h
  exact inv_app_apply_of_hom_app_apply X (λ_ A) U h

/-- The inverse right unitor sends `a` to `a ⊗ 1`. -/
theorem rightUnitor_inv_apply (A : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) :
    (((ρ_ A).inv).val.app U).hom a =
    tensorObjTmul X A (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) U a
      (unitSection X U 1) := by
  have h := rightUnitor_tmul X A U a 1
  rw [one_smul] at h
  exact inv_app_apply_of_hom_app_apply X (ρ_ A) U h

/-! ### Sections of the tensor product -/

/-- `tensorObjSection` respects finite sums. -/
theorem tensorSection_sum (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) {I : Type*} (s : Finset I)
    (t : I → A.val.obj U ⊗[X.presheaf.obj U] B.val.obj U) :
    tensorObjSection X A B U (∑ i ∈ s, t i) =
      ∑ i ∈ s, tensorObjSection X A B U (t i) :=
  map_sum (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val)).app U).hom _ _

/-- `tensorObjTmul` is the map `A(U) ⊗ B(U) → (A ⊗ B)(U)` on pure tensors. -/
theorem tensorObjTmul_eq (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    tensorObjTmul X A B U a b =
      toTensorSheafSection X A B U (a ⊗ₜ[X.presheaf.obj U] b) := rfl

/-- The section `a ⊗ b` is additive in `a`. -/
theorem tensorObjTmul_sum_left (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) {I : Type*} (s : Finset I) (a : I → A.val.obj U)
    (b : B.val.obj U) :
    tensorObjTmul X A B U (∑ i ∈ s, a i) b = ∑ i ∈ s, tensorObjTmul X A B U (a i) b :=
  (congrArg (tensorObjSection X A B U) (TensorProduct.sum_tmul s a b)).trans
    (tensorSection_sum X A B U s _)

/-- The section `a ⊗ b` is additive in `b`. -/
theorem tensorObjTmul_sum_right (A B : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (a : A.val.obj U) {I : Type*} (s : Finset I)
    (b : I → B.val.obj U) :
    tensorObjTmul X A B U a (∑ i ∈ s, b i) = ∑ i ∈ s, tensorObjTmul X A B U a (b i) :=
  (congrArg (tensorObjSection X A B U) (TensorProduct.tmul_sum a s b)).trans
    (tensorSection_sum X A B U s _)

/-- The restriction of `a ⊗ b` is the tensor product of the restrictions. -/
theorem tensorSection_restrict (A B : SheafOfModules.{u} (structureSheafRing X))
    {U V : Opens X.carrier} (k : V ⟶ U)
    (a : A.val.obj (op U)) (b : B.val.obj (op U)) :
    (((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (A)).obj (B))).val.map k.op).hom
      (toTensorSheafSection X A B (op U) (a ⊗ₜ[X.presheaf.obj (op U)] b)) =
    toTensorSheafSection X A B (op V)
      ((A.val.map k.op).hom a ⊗ₜ[X.presheaf.obj (op V)] (B.val.map k.op).hom b) :=
  (PresheafOfModules.naturality_apply
    ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.app
        (PresheafOfModules.tensorObj (O := X.presheaf) A.val B.val)) k.op
    (a ⊗ₜ[X.presheaf.obj (op U)] b)).symm

end DCAG.SheafOfModules.OnSpace
