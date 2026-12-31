/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelIdealEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange

/-!
# The kernel ideal sheaf under étale base change

## Main results

* `AlgebraicGeometry.Space.injective_ringSheafIso_app`: an isomorphism of sheaves of rings is
  injective on sections.
* `AlgebraicGeometry.Space.injective_baseChangeRingMap_app`: the homomorphism `baseChangeRingMap` is
  injective on sections.
* `AlgebraicGeometry.Space.ker_structureSharp_baseChange_eq`: the kernel of `f♯` is compatible with
  étale base change.
* `AlgebraicGeometry.Space.kernelIdealSheaf_baseChange_obj`: the ideal sheaf `kernelIdealSheaf` is
  compatible with étale base change.
* `AlgebraicGeometry.Space.ker_structureSharp_fibreProduct_eq`: the kernel of `f♯` is compatible
  with étale base change to the chosen fibre product.
* `AlgebraicGeometry.Space.kernelIdealSheaf_fibreProduct_obj`: the ideal sheaf `kernelIdealSheaf` is
  compatible with étale base change to the chosen fibre product.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The comparisons are injective on sections -/

/-- An isomorphism of sheaves of rings is injective on sections. -/
theorem injective_ringSheafIso_app (Z : AlgebraicSpaces B S hS)
    {A A' : Sheaf (SmallEtale.topology B S hS Z.1) RingCat.{u}} (e : A ≅ A')
    (T : (SmallEtale B S hS Z.1)ᵒᵖ) :
    Function.Injective (e.hom.hom.app T).hom := by
  have h1 : ∀ y, (e.inv.hom.app T).hom ((e.hom.hom.app T).hom y) = y := fun y ↦
    congrArg (fun m : A ⟶ A ↦ (m.hom.app T).hom y) e.hom_inv_id
  intro a b hab
  exact ((h1 a).symm.trans (congrArg (e.inv.hom.app T).hom hab)).trans (h1 b)

section Square

variable {X X' Y Y' : AlgebraicSpaces B S hS}
    (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The homomorphism `baseChangeRingMap` is injective on sections. -/
theorem injective_baseChangeRingMap_app (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (W : SmallEtale B S hS Y'.1) :
    Function.Injective (((baseChangeRingMap B S hS i f' f g sq hg).hom.app (op W)).hom) :=
  ((isIso_iff_bijective ((sectionsFunctor (SmallEtale.topology B S hS Y'.1) (op W)).map
    ((smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app
      (structureSetSheaf B S hS X)))).1 inferInstance).1

/-- The kernel of `f♯` is compatible with étale base change. -/
theorem ker_structureSharp_baseChange_eq (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (W : SmallEtale B S hS Y'.1) :
    RingHom.ker ((structureSharp B S hS f').hom.app (op W)).hom =
      RingHom.ker ((structureSharp B S hS f).hom.app
        (op ((smallEtalePostcomp B S hS g hg).obj W))).hom := by
  have hi : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  have hkey : ∀ a, ((baseChangeRingMap B S hS i f' f g sq hg).hom.app (op W)).hom
        (((etaleBaseChangeRingCompIso B S hS i f' hi).hom.hom.app (op W)).hom
          (((etaleBaseChangeRingComparison B S hS i f' hi).inv.hom.app (op W)).hom
            (((structureSharp B S hS f').hom.app (op W)).hom a))) =
      ((structureSharp B S hS f).hom.app
        (op ((smallEtalePostcomp B S hS g hg).obj W))).hom a := fun a ↦
    congrArg (fun m : structureRingSheaf B S hS Y' ⟶ baseChangeRightRingSheaf B S hS f g hg ↦
        (m.hom.app (op W)).hom a)
      (baseChangeStructureSharp_comp_baseChangeRingMap B S hS i f' f g sq hg)
  have hinj1 : Function.Injective
      (((etaleBaseChangeRingComparison B S hS i f' hi).inv.hom.app (op W)).hom) :=
    injective_ringSheafIso_app B S hS Y'
      (etaleBaseChangeRingComparison B S hS i f' hi).symm (op W)
  have hinj2 : Function.Injective
      (((etaleBaseChangeRingCompIso B S hS i f' hi).hom.hom.app (op W)).hom) :=
    injective_ringSheafIso_app B S hS Y'
      (etaleBaseChangeRingCompIso B S hS i f' hi) (op W)
  have hinj3 := injective_baseChangeRingMap_app B S hS i f' f g sq hg W
  refine Ideal.ext fun a ↦ ⟨fun ha ↦ RingHom.mem_ker.2 ?_, fun ha ↦ RingHom.mem_ker.2 ?_⟩
  · refine Eq.trans (hkey a).symm ?_
    rw [RingHom.mem_ker.1 ha, map_zero, map_zero]
    exact map_zero _
  · refine (map_eq_zero_iff _ hinj1).1 ((map_eq_zero_iff _ hinj2).1
      ((map_eq_zero_iff _ hinj3).1 ?_))
    exact (hkey a).trans (RingHom.mem_ker.1 ha)

/-- The ideal sheaf `kernelIdealSheaf` is compatible with étale base change. -/
theorem kernelIdealSheaf_baseChange_obj (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (W : SmallEtale B S hS Y'.1) :
    (kernelIdealSheaf B S hS f').obj (op W) =
      (kernelIdealSheaf B S hS f).obj (op ((smallEtalePostcomp B S hS g hg).obj W)) :=
  ker_structureSharp_baseChange_eq B S hS i f' f g sq hg W

end Square

/-! ### The chosen fibre product -/

section FibreProduct

variable {X Y V : AlgebraicSpaces B S hS}

/-- The kernel of `f♯` is compatible with étale base change to the chosen fibre product. -/
theorem ker_structureSharp_fibreProduct_eq (f : X ⟶ Y) (g : V ⟶ Y)
    (hg : IsEtale B S hS g.hom) (W : SmallEtale B S hS V.1) :
    RingHom.ker ((structureSharp B S hS (ObjectProperty.homMk (pullback.snd f.hom g.hom) :
          AlgebraicSpaces.fiberProduct B S hS f g ⟶ V)).hom.app (op W)).hom =
      RingHom.ker ((structureSharp B S hS f).hom.app
        (op ((smallEtalePostcomp B S hS g hg).obj W))).hom :=
  ker_structureSharp_baseChange_eq B S hS _ _ f g
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f g) hg W

/-- The ideal sheaf `kernelIdealSheaf` is compatible with étale base change to the chosen fibre
product. -/
theorem kernelIdealSheaf_fibreProduct_obj (f : X ⟶ Y) (g : V ⟶ Y)
    (hg : IsEtale B S hS g.hom) (W : SmallEtale B S hS V.1) :
    (kernelIdealSheaf B S hS (ObjectProperty.homMk (pullback.snd f.hom g.hom) :
        AlgebraicSpaces.fiberProduct B S hS f g ⟶ V)).obj (op W) =
      (kernelIdealSheaf B S hS f).obj (op ((smallEtalePostcomp B S hS g hg).obj W)) :=
  ker_structureSharp_fibreProduct_eq B S hS f g hg W

end FibreProduct

end AlgebraicGeometry.Space

end
