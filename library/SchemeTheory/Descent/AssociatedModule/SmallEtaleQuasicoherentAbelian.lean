/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleQuasicoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels

/-!
# Colimits and kernels of quasi-coherent modules on the small étale site

The quasi-coherent modules on the small étale site of a scheme are closed under colimits and kernels
in the category of all sheaves of modules.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_of_equivalence` and
  `CategoryTheory.ObjectProperty.isClosedUnderKernels_of_equivalence`: closure under colimits and
  under kernels passes along an equivalence of full subcategories.
* `AlgebraicGeometry.SmallEtale.isClosedUnderColimitsOfShape_isQuasicoherentOnSite`: a colimit
  of quasi-coherent modules on the small étale site is quasi-coherent.
* `AlgebraicGeometry.SmallEtale.isClosedUnderKernels_isQuasicoherentOnSite` and
  `AlgebraicGeometry.SmallEtale.isClosedUnderCokernels_isQuasicoherentOnSite`: so are the kernel
  and the cokernel of a morphism of quasi-coherent modules.

## References

* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}

/-- Let `P` and `Q` be properties of objects with equivalent full subcategories, `Q` closed under
isomorphisms. If the full subcategory of `P` has colimits of shape `K` and the equivalence
followed by the inclusion of the full subcategory of `Q` preserves them, then `Q` is closed under
colimits of shape `K`. -/
theorem isClosedUnderColimitsOfShape_of_equivalence
    (e : P.FullSubcategory ≌ Q.FullSubcategory) [Q.IsClosedUnderIsomorphisms]
    (K : Type*) [Category* K] [HasColimitsOfShape K P.FullSubcategory]
    [PreservesColimitsOfShape K (e.functor ⋙ Q.ι)] :
    Q.IsClosedUnderColimitsOfShape K := by
  have : PreservesColimitsOfShape K Q.ι :=
    preservesColimitsOfShape_of_natIso (e.invFunIdAssoc Q.ι)
  have : HasColimitsOfShape K Q.FullSubcategory :=
    Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  refine ⟨fun X ⟨h⟩ ↦ ?_⟩
  let F := Q.lift h.diag h.prop_diag_obj
  exact Q.prop_of_iso
    ((isColimitOfPreserves Q.ι (colimit.isColimit F)).coconePointUniqueUpToIso h.isColimit)
    (colimit F).property

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- A property of objects closed under colimits of parallel pairs is closed under cokernels. -/
theorem isClosedUnderCokernels_of_isClosedUnderColimitsOfShape
    [Q.IsClosedUnderColimitsOfShape WalkingParallelPair] : Q.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, _, hk, hX, hY⟩
    exact Q.prop_of_isColimit hk (by rintro (_ | _) <;> assumption)

/-- Let `P` and `Q` be properties of objects with equivalent full subcategories, `P` closed under
kernels and `Q` closed under isomorphisms. If the equivalence is the restriction of a functor
preserving kernels, then `Q` is closed under kernels. -/
theorem isClosedUnderKernels_of_equivalence
    (e : P.FullSubcategory ≌ Q.FullSubcategory) [Q.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderKernels] [HasKernels C] (a : C ⥤ D) [a.PreservesZeroMorphisms]
    [PreservesLimitsOfShape WalkingParallelPair a] (eα : e.functor ⋙ Q.ι ≅ P.ι ⋙ a) :
    Q.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, h₁, h₂⟩
    let X₁ : Q.FullSubcategory := ⟨_, h₁⟩
    let X₂ : Q.FullSubcategory := ⟨_, h₂⟩
    let f' : X₁ ⟶ X₂ := ObjectProperty.homMk f
    let g := e.inverse.map f'
    let α₁ : a.obj (e.inverse.obj X₁).obj ≅ X₁.obj :=
      (eα.app _).symm ≪≫ Q.ι.mapIso (e.counitIso.app X₁)
    let α₂ : a.obj (e.inverse.obj X₂).obj ≅ X₂.obj :=
      (eα.app _).symm ≪≫ Q.ι.mapIso (e.counitIso.app X₂)
    have w : a.map g.hom ≫ α₂.hom = α₁.hom ≫ f := by
      have h₁ := eα.inv.naturality g
      have h₂ := e.counitIso.hom.naturality f'
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc, α₁, α₂, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
        Functor.mapIso_hom, Iso.app_hom, ObjectProperty.ι_map]
      rw [reassoc_of% h₁]
      congr 1
      exact congrArg InducedCategory.Hom.hom h₂
    have iso := KernelFork.mapIsoOfIsLimit (isLimitOfHasKernelOfPreservesLimit a g.hom) hk
      (Arrow.isoMk α₁ α₂ w.symm)
    exact Q.prop_of_iso iso <| Q.prop_of_iso
      (eα.app ⟨_, P.prop_kernel g.hom (e.inverse.obj X₁).property (e.inverse.obj X₂).property⟩)
      (e.functor.obj _).property

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A colimit of quasi-coherent modules on the small étale site is quasi-coherent, for every
shape for which modules over a ring and sheaves of modules on `S` have colimits. -/
theorem isClosedUnderColimitsOfShape_isQuasicoherentOnSite (K : Type*) [Category* K]
    [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
    [HasColimitsOfShape K (SheafOfModules.{u} S.ringCatSheaf)] :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureSheaf B S hS)).IsClosedUnderColimitsOfShape K := by
  have := BigFppfOver.preservesColimitsOfShape_isQuasicoherent_ι S K
  have : HasColimitsOfShape K (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory :=
    BigFppfOver.hasColimitsOfShape_isQuasicoherent S K
  have : PreservesColimitsOfShape K
      ((associatedModuleEquivalence' B S hS).functor ⋙
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (structureSheaf B S hS)).ι) :=
    preservesColimitsOfShape_associatedModuleQcoh B S hS K
  exact ObjectProperty.isClosedUnderColimitsOfShape_of_equivalence
    (associatedModuleEquivalence' B S hS) K

/-- The cokernel of a morphism of quasi-coherent modules on the small étale site is
quasi-coherent. -/
instance isClosedUnderCokernels_isQuasicoherentOnSite :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureSheaf B S hS)).IsClosedUnderCokernels :=
  have := isClosedUnderColimitsOfShape_isQuasicoherentOnSite B S hS WalkingParallelPair
  ObjectProperty.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape

/-- The kernel of a morphism of quasi-coherent modules on the small étale site is quasi-coherent. -/
instance isClosedUnderKernels_isQuasicoherentOnSite :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureSheaf B S hS)).IsClosedUnderKernels :=
  ObjectProperty.isClosedUnderKernels_of_equivalence (associatedModuleEquivalence' B S hS)
    (associatedModuleOfSheaf B S hS) (Iso.refl _)

end AlgebraicGeometry.SmallEtale

end
