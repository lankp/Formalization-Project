/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/ExtensionDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Tensor

/-!
# The difference construction for extensions over a first order thickening

Let `D` be two extensions of modules over a first order thickening of ringed topoi, together
with maps on their quotient and kernel modules. The lifts of those maps to the middle terms are
the splittings of a single extension, built as follows: the pullback of the second extension
along the first quotient map, twisted by the given map of quotients, receives the kernel of the
first extension, and the cokernel of that map is an extension of the first quotient by the
second kernel whose retractions are exactly the lifts.

This file assembles the ingredients. The difference construction and its retraction criterion
are stated for an arbitrary abelian category; the descent ingredients concern a sheaf of modules
annihilated by the kernel of a locally surjective map of sheaves of rings, which is the
situation of a square-zero ideal; and the last section specialises to a first order thickening
of ringed topoi, where it records the compatibility condition on the two ideal actions, the
notion of a lift, and the map whose cokernel is the difference extension.

## Main definitions

* `Deformation.ToposThickening.quotientKerPresheaf` and `.quotientKerInclusion`: the sectionwise
  quotient of a sheaf of rings by the kernel of a map of sheaves of rings, and its injection
  into the target.
* `Deformation.ToposThickening.descendModule`: a sheaf of modules annihilated by the kernel of a
  locally surjective map of sheaves of rings descends along that map.

## Implementation notes

Modules over the source structure sheaf are represented on the target topos by modules over its
direct image. The compatibility of the two ideal-action maps is expressed on pure tensors of
local sections; that is the displayed commutative square of the source.

## References

* [Stacks Project, Tag 08MD](https://stacks.math.columbia.edu/tag/08MD)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry (RingedTopos RingedToposHom)
open DCAG.Sheaves.ToposPushforward (pushforwardCommRingFunctor)

universe v u w v' u' w' e

namespace Deformation.ToposThickening

section ModuleDescent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)

/-- The presheaf of rings obtained by dividing a sheaf of rings, section by section, by the
kernel of a map of sheaves of rings. -/
def quotientKerPresheaf : Cᵒᵖ ⥤ RingCat.{w} where
  obj U := RingCat.of (R.obj.obj U ⧸ RingHom.ker (α.hom.app U).hom)
  map {U V} f := RingCat.ofHom (Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (R.obj.map f).hom) (by
      intro a ha
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change (α.hom.app V) (R.obj.map f a) = 0
      have h := ConcreteCategory.congr_hom (α.hom.naturality f) a
      dsimp at h
      rw [h, show α.hom.app U a = 0 from ha, map_zero]))
  map_id U := by
    ext a
    change Ideal.Quotient.mk _ (R.obj.map (𝟙 U) a) = _
    simp
  map_comp f g := by
    ext a
    change Ideal.Quotient.mk _ (R.obj.map (f ≫ g) a) = _
    simp [Functor.map_comp]

/-- The injection of that sectionwise quotient into the target sheaf of rings. -/
def quotientKerInclusion : quotientKerPresheaf α ⟶ S.obj where
  app U := RingCat.ofHom (α.hom.app U).hom.kerLift
  naturality {U V} f := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ConcreteCategory.congr_hom (α.hom.naturality f) a

/-- The sectionwise quotient injects into the target sheaf of rings. -/
lemma quotientKerInclusion_injective (U : Cᵒᵖ) :
    Function.Injective ((quotientKerInclusion α).app U) :=
  (α.hom.app U).hom.kerLift_injective

/-- If the map of sheaves of rings is locally surjective, so is the injection of the
sectionwise quotient. -/
lemma quotientKerInclusion_locallySurjective
    [Presheaf.IsLocallySurjective J α.hom] :
    Presheaf.IsLocallySurjective J (quotientKerInclusion α) :=
  ⟨fun x => J.superset_covering (by rintro V f ⟨a, ha⟩; exact ⟨Ideal.Quotient.mk _ a, ha⟩)
    (Presheaf.imageSieve_mem J α.hom x)⟩

/-- A sheaf of modules annihilated, section by section, by the kernel of a locally surjective
map of sheaves of rings descends along that map, together with the identification of its
restriction of scalars with the original module. -/
noncomputable def descendModule
    [Presheaf.IsLocallySurjective J α.hom]
    (M : SheafOfModules.{w} R)
    (hM : ∀ (U : Cᵒᵖ) (a : R.obj.obj U), α.hom.app U a = 0 →
      ∀ m : M.val.obj U, a • m = 0) :
    Σ N : SheafOfModules.{w} S, (SheafOfModules.restrictScalars α).obj N ≅ M := by
  let hT (U : Cᵒᵖ) : Module.IsTorsionBySet (R.obj.obj U) (M.val.obj U)
      (RingHom.ker (α.hom.app U).hom) := fun m a => hM U a a.property m
  letI (U : Cᵒᵖ) : Module ((quotientKerPresheaf α).obj U) (M.val.presheaf.obj U) :=
    (hT U).module
  let M₀ : PresheafOfModules.{w} (quotientKerPresheaf α) :=
    PresheafOfModules.ofPresheaf M.val.presheaf (by
      intro U V f a m
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact M.val.map_smul f a m)
  letI : Presheaf.IsLocallyInjective J (quotientKerInclusion α) :=
    Presheaf.isLocallyInjective_of_injective J _ (quotientKerInclusion_injective α)
  letI : Presheaf.IsLocallySurjective J (quotientKerInclusion α) :=
    quotientKerInclusion_locallySurjective α
  let N := PresheafOfModules.sheafify (quotientKerInclusion α)
    (M₀ := M₀) (A := (⟨M₀.presheaf, M.isSheaf⟩ : Sheaf J AddCommGrpCat.{w}))
    (𝟙 M₀.presheaf)
  have hm (U : Cᵒᵖ) (r : R.obj.obj U) (m : M.val.obj U) :
      (α.hom.app U r) • (show N.val.obj U from m) = r • m :=
    (((PresheafOfModules.toSheafify (quotientKerInclusion α)
      (M₀ := M₀) (A := (⟨M₀.presheaf, M.isSheaf⟩ : Sheaf J AddCommGrpCat.{w}))
      (𝟙 M₀.presheaf)).app U).hom.map_smul
      (Ideal.Quotient.mk _ r) m).symm
  let e : (SheafOfModules.restrictScalars α).obj N ⟶ M :=
    ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun U r m => hm U r m)⟩
  let e' : M ⟶ (SheafOfModules.restrictScalars α).obj N :=
    ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun U r m => (hm U r m).symm)⟩
  exact ⟨N, {
    hom := e
    inv := e'
    hom_inv_id := by ext; rfl
    inv_hom_id := by ext; rfl }⟩

end ModuleDescent

end Deformation.ToposThickening

end
