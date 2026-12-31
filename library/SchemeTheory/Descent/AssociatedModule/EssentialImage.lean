/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/EssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Pullbacks and cokernels of morphisms of free modules

The pullback of sheaves of modules along a morphism of ringed sites preserves cokernels and free
modules. Hence the cokernel of a morphism of free modules is a pullback, if the morphism is.

## Main definitions

* `CategoryTheory.Functor.cokernelObjIsoOfIsColimitCokernelCofork`: the image of a cokernel under a
  functor that preserves it.

## Main results

* `SheafOfModules.nonempty_iso_pullbackObj_cokernel_free`: the cokernel of a morphism of free
  modules that is the pullback of a morphism of free modules is a pullback.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

/-- If the functor `Φ` preserves the cokernel of `f`, then `Φ (cokernel f)` is isomorphic to
every cokernel of `Φ f`. -/
noncomputable def cokernelObjIsoOfIsColimitCokernelCofork
    {A : Type u₁} [Category.{v₁} A] [HasZeroMorphisms A]
    {B : Type u₂} [Category.{v₂} B] [HasZeroMorphisms B]
    (Φ : A ⥤ B) [Φ.PreservesZeroMorphisms]
    {X Y : A} (f : X ⟶ Y) [HasCokernel f] [PreservesColimit (parallelPair f 0) Φ]
    {G : B} {π : Φ.obj Y ⟶ G} (hπ : Φ.map f ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hπ)) :
    Φ.obj (cokernel f) ≅ G :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitOfHasCokernelOfPreservesColimit Φ f) hc

end CategoryTheory.Functor

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
  [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.Final]

omit [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.Final] in
/-- Every cokernel of the pullback of `β` is isomorphic to the pullback of the cokernel of `β`. -/
theorem nonempty_iso_pullbackObj_cokernel
    {N₂ N₁ : SheafOfModules.{u} S} (β : N₂ ⟶ N₁) [HasCokernel β]
    {G : SheafOfModules.{u} R} {π : (pullback.{u} φ).obj N₁ ⟶ G}
    (hπ : (pullback.{u} φ).map β ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hπ)) :
    Nonempty ((pullback.{u} φ).obj (cokernel β) ≅ G) :=
  let : PreservesColimitsOfSize.{0, 0} (pullback.{u} φ) :=
    (pullbackPushforwardAdjunction.{u} φ).leftAdjoint_preservesColimits
  ⟨Functor.cokernelObjIsoOfIsColimitCokernelCofork _ β hπ hc⟩

/-- Let `β` be a morphism of free modules whose pullback is the morphism `α` of free modules.
Then every cokernel of `α` is isomorphic to the pullback of the cokernel of `β`. -/
theorem nonempty_iso_pullbackObj_cokernel_free
    {I₁ I₂ : Type u} (α : free (R := R) I₂ ⟶ free I₁)
    (β : free (R := S) I₂ ⟶ free I₁) [HasCokernel β]
    (hβ : (pullback.{u} φ).map β =
      (pullbackObjFreeIso φ I₂).hom ≫ α ≫ (pullbackObjFreeIso φ I₁).inv)
    {G : SheafOfModules.{u} R} {π : free (R := R) I₁ ⟶ G} (hπ : α ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hπ)) :
    Nonempty ((pullback.{u} φ).obj (cokernel β) ≅ G) := by
  set e₁ := pullbackObjFreeIso φ I₁
  set e₂ := pullbackObjFreeIso φ I₂
  have hπ' : (pullback.{u} φ).map β ≫ (e₁.hom ≫ π) = 0 := by
    rw [hβ]
    simp [hπ]
  refine nonempty_iso_pullbackObj_cokernel φ β hπ' ?_
  refine Cofork.isColimitOfIsos _ hc _ e₂.symm e₁.symm (Iso.refl _) ?_ ?_ ?_
  · simp [hβ]
  · simp
  · simp

end SheafOfModules

end
