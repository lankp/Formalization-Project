/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Divisors.GenericPointSheaf.ProductSections
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Comparison
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Basic

/-!
# Restriction of a product of modules to an open subscheme

Restriction along an open immersion commutes with products of `𝒪_X`-modules. A product does not
change when factors are left out to which every object has exactly one morphism. At a generic point
`η` of an irreducible component the morphism `Spec 𝒪_{X, η} ⟶ X` is affine.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The canonical morphism from the spectrum of the local ring at a generic point of an irreducible
component is an affine morphism: the inverse image of an open set is everything if the generic point
lies in it, and empty otherwise. -/
instance isAffineHom_fromSpecStalk_of_mem_genericPoints (η : genericPoints X) :
    IsAffineHom (X.fromSpecStalk η.1) :=
  DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isAffineHom_fromSpecStalk η.2

/-! ### Restriction to an open commutes with products -/

/-- The comparison map from the restriction of a product to the product of the restrictions. -/
noncomputable def restrictPiComparison {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {ι : Type u} (N : ι → X.Modules) :
    (∏ᶜ N).restrict f ⟶ ∏ᶜ fun i ↦ (N i).restrict f :=
  Pi.lift fun i ↦ (Scheme.Modules.restrictFunctor f).map (Pi.π N i)

/-- On sections over `U`, the `i`-th component of the image of a section `x` of the restricted
product under `restrictPiComparison` is the `i`-th component of `x`, viewed as a section of the
product over the image open `f ''ᵁ U`. -/
lemma modulesSectionsPiEquiv_restrictPiComparison {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {ι : Type u} (N : ι → X.Modules) (U : Y.Opens)
    (x : ToType ((modulesSectionsFunctor Y U).obj ((∏ᶜ N).restrict f))) (i : ι) :
    modulesSectionsPiEquiv (fun i ↦ (N i).restrict f) U
        (((restrictPiComparison f N).app U) x) i =
      modulesSectionsPiEquiv N (f ''ᵁ U) x i := by
  refine (modulesSectionsPiEquiv_apply _ _ _ i).trans ?_
  refine Eq.trans ?_ (modulesSectionsPiEquiv_apply N (f ''ᵁ U) x i).symm
  have h : (modulesSectionsFunctor Y U).map (restrictPiComparison f N) ≫
      (modulesSectionsFunctor Y U).map (Pi.π (fun i ↦ (N i).restrict f) i) =
      (modulesSectionsFunctor Y U).map
        ((Scheme.Modules.restrictFunctor f).map (Pi.π N i)) := by
    rw [← Functor.map_comp]
    exact congrArg (modulesSectionsFunctor Y U).map
      (Pi.lift_comp_π (fun i ↦ (Scheme.Modules.restrictFunctor f).map (Pi.π N i)) i)
  exact ConcreteCategory.congr_hom h x

/-- Restriction to an open subscheme commutes with products. -/
lemma isIso_restrictPiComparison {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {ι : Type u} (N : ι → X.Modules) : IsIso (restrictPiComparison f N) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  set e := modulesSectionsPiEquiv (fun i ↦ (N i).restrict f) U with he
  set d := modulesSectionsPiEquiv N (f ''ᵁ U) with hd
  have hcomp : ∀ x, e (((restrictPiComparison f N).app U) x) = d x := fun x ↦
    funext fun i ↦ modulesSectionsPiEquiv_restrictPiComparison f N U x i
  refine ⟨fun a b hab ↦ d.injective (((hcomp a).symm.trans (congrArg e hab)).trans (hcomp b)),
    fun t ↦ ?_⟩
  obtain ⟨a, ha⟩ := d.surjective (e t)
  exact ⟨a, e.injective ((hcomp a).trans ha)⟩

/-- Restriction to an open subscheme commutes with products. -/
noncomputable def restrictPiIso {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {ι : Type u} (N : ι → X.Modules) :
    (∏ᶜ N).restrict f ≅ ∏ᶜ fun i ↦ (N i).restrict f :=
  @asIso _ _ _ _ _ (isIso_restrictPiComparison f N)

/-! ### Discarding the factors with no sections -/

/-- A product is the product over the indices outside a set of factors that have exactly one
morphism from every object. -/
noncomputable def piSubtypeIsoOfSubsingletonHom {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} (P : ι → C) (p : ι → Prop) [HasProductsOfShape ι C]
    [HasProductsOfShape {i // p i} C]
    (hz : ∀ i, ¬ p i → ∀ W : C, Subsingleton (W ⟶ P i)) :
    ∏ᶜ P ≅ ∏ᶜ fun s : {i // p i} ↦ P s.1 :=
  letI : DecidablePred p := Classical.decPred p
  { hom := Pi.lift fun s ↦ Pi.π P s.1
    inv := Pi.lift fun i ↦ if h : p i then Pi.π (fun s : {i // p i} ↦ P s.1) ⟨i, h⟩ else 0
    hom_inv_id := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      by_cases h : p i
      · rw [dite_eq_left_of_eq_true (eq_true h), Pi.lift_comp_π]
      · rw [dite_eq_right_of_eq_false (eq_false h), Limits.comp_zero]
        exact (hz i h (∏ᶜ P)).elim _ _
    inv_hom_id := by
      refine Pi.hom_ext _ _ fun s ↦ ?_
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, dite_eq_left_of_eq_true (eq_true s.2),
        Category.id_comp] }

end AlgebraicGeometry
