/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/DerivedSectionsOfAPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusComparisons
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow

/-!
# Derived sections and direct image

For a morphism `f : X ⟶ Y` of ringed spaces and an open `V ⊆ Y`, derived sections over `f⁻¹(V)`,
with scalars restricted to `Γ(V, 𝒪_Y)`, are the derived sections over `V` of the derived direct
image.

## Main definitions

* `squareIso`: the square of right derived functors of a commutative square of additive functors.
* `sectionsRestrictionIso`: sections of a direct image over `V` are sections over `f⁻¹(V)`.
* `rightDerivedSectionsRestrictionIso`: the commutative square of bounded below derived categories.

## References

* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.DerivedPushforwardSections

attribute [local instance] HasDerivedCategory.standard

/-! ### The derived square attached to a commutative square of additive functors -/

section Square

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F₁ : A ⥤ B) (G₁ : B ⥤ D) (F₂ : A ⥤ C) (G₂ : C ⥤ D)
  [F₁.Additive] [G₁.Additive] [F₂.Additive] [G₂.Additive]
  (e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂)

/-- The isomorphism of functors `K⁺(𝒜) ⥤ D⁺(𝒟)` induced by a commutative square of additive
functors. -/
noncomputable def squareUnitIso :
    (F₁ ⋙ G₁).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      (F₂ ⋙ G₂).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  Functor.isoWhiskerRight
    ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F₁ ⋙ G₁))).symm.trans
      (Functor.mapHomotopyCategoryPlusCompIso (F := F₁) (G := G₁) e))
    DerivedCategory.Plus.Qh

variable (h₁ : ∀ I : A, Injective I → G₁.rightAcyclic (F₁.obj I))
  (h₂ : ∀ I : A, Injective I → G₂.rightAcyclic (F₂.obj I))

/-- **The derived square.** Let `e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂` be a commutative square of additive functors
such that `F₁` carries injectives to `G₁`-acyclic objects and `F₂` carries injectives to
`G₂`-acyclic objects. Then `RF₁ ⋙ RG₁ ≅ RF₂ ⋙ RG₂` on bounded below derived categories. -/
noncomputable def squareIso :
    F₁.rightDerivedFunctorPlus ⋙ G₁.rightDerivedFunctorPlus ≅
      F₂.rightDerivedFunctorPlus ⋙ G₂.rightDerivedFunctorPlus :=
  (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F₁ G₁ h₁).symm.trans
    ((Functor.rightDerivedNatIso
        (F₁ ⋙ G₁).rightDerivedFunctorPlus (F₂ ⋙ G₂).rightDerivedFunctorPlus
        (F₁ ⋙ G₁).rightDerivedFunctorPlusUnith (F₂ ⋙ G₂).rightDerivedFunctorPlusUnith
        (HomotopyCategory.Plus.quasiIso A)
        (squareUnitIso F₁ G₁ F₂ G₂ e)).trans
      (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F₂ G₂ h₂))

end Square

attribute [local instance] Limits.preservesBinaryBiproducts_of_preservesBinaryProducts
  RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint
  RingedSpaceModuleAdjunction.modulePushforward_additive

/-! ### Derived sections and pushforward for a morphism of ringed spaces -/

section RingedSpace

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Restriction of scalars along a ring homomorphism is exact, so every module is right acyclic for
it. -/
theorem rightAcyclic_restrictScalars {R S : Type u} [Ring R] [Ring S] (g : R →+* S)
    (M : ModuleCat.{u} S) : (ModuleCat.restrictScalars.{u} g).rightAcyclic M :=
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} g) :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  Functor.rightAcyclic_of_exact _ M

-- A shortcut: the search for this instance is slow.
attribute [local instance]
  DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian

/-- Restriction of scalars along `Γ(V, 𝒪_Y) → Γ(f⁻¹(V), 𝒪_X)` is additive. Instance search does not
identify the source ring with `Γ(V, f_* 𝒪_X)`. -/
local instance restrictScalarsSectionsAdditive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    @Functor.Additive
      (ModuleCat.{u} ((structureSheafRing X).obj.obj
        (op ((RingedSpaceModuleAdjunction.opensMap f).obj V))))
      (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V)))
      _ _ _ _
      (ModuleCat.restrictScalars.{u}
        ((RingedSpaceModuleAdjunction.structureSheafHom f).hom.app (op V)).hom) :=
  ⟨by intros; rfl⟩

/-- Sections of a direct image over `V` are sections over `f⁻¹(V)`, with scalars restricted to
`Γ(V, 𝒪_Y)`. -/
@[simps! hom_app inv_app]
noncomputable def sectionsRestrictionIso
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    SheafOfModules.evaluation (structureSheafRing X)
          (op ((RingedSpaceModuleAdjunction.opensMap f).obj V)) ⋙
        ModuleCat.restrictScalars
          ((RingedSpaceModuleAdjunction.structureSheafHom f).hom.app (op V)).hom
      ≅
    RingedSpaceModuleAdjunction.modulePushforward f ⋙
      SheafOfModules.evaluation (structureSheafRing Y) (op V) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The direct image of an injective module is right acyclic for sections over every open: part (2)
of [Stacks, Tag 01EX], with the injectivity as an explicit hypothesis. -/
theorem rightAcyclic_modulePushforward_obj {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier)
    (I : SheafOfModules.{u} (structureSheafRing X)) (hI : Injective I) :
    (SheafOfModules.evaluation (structureSheafRing Y) (op V)).rightAcyclic
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj I) :=
  have : Injective I := hI
  DCAG.Cohomology.PushforwardAcyclic.pushforward_injective_rightAcyclic f I V

/-- **Stacks 01EZ.** For a morphism `f : X ⟶ Y` of ringed spaces and an open `V ⊆ Y` with
`U = f⁻¹(V)`, derived sections over `U` followed by restriction of scalars along
`Γ(V, 𝒪_Y) → Γ(U, 𝒪_X)` agree with the derived direct image followed by derived sections over
`V`. -/
@[stacks 01EZ "the natural isomorphism"]
public noncomputable def rightDerivedSectionsRestrictionIso
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    (SheafOfModules.evaluation (structureSheafRing X)
          (op ((RingedSpaceModuleAdjunction.opensMap f).obj V))).rightDerivedFunctorPlus ⋙
        (ModuleCat.restrictScalars
          ((RingedSpaceModuleAdjunction.structureSheafHom f).hom.app
            (op V)).hom).rightDerivedFunctorPlus
      ≅
    (RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedFunctorPlus ⋙
      (SheafOfModules.evaluation (structureSheafRing Y)
        (op V)).rightDerivedFunctorPlus :=
  squareIso (SheafOfModules.evaluation (structureSheafRing X)
      (op ((RingedSpaceModuleAdjunction.opensMap f).obj V)))
    (ModuleCat.restrictScalars
      ((RingedSpaceModuleAdjunction.structureSheafHom f).hom.app (op V)).hom)
    (RingedSpaceModuleAdjunction.modulePushforward f)
    (SheafOfModules.evaluation (structureSheafRing Y) (op V))
    (sectionsRestrictionIso f V)
    (fun _ _ ↦ rightAcyclic_restrictScalars _ _)
    (rightAcyclic_modulePushforward_obj f V)

end RingedSpace

end DCAG.Cohomology.DerivedPushforwardSections

end
