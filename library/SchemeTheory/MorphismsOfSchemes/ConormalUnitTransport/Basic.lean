/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalUnitTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalSourceTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison

/-!
# The ideal sheaf in a square with isomorphisms and the units of adjunctions

For a square `f ≫ β = ε ≫ k` with isomorphisms `ε` and `β`, the isomorphism `ℐ(f) ≅ β^* ℐ(k)` sends
the pullback of a section of `ℐ(k)` to its image in `𝒪_T`.

## Main results

* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare_inv_comp_ι`: the
  isomorphism and the inclusions of the ideal sheaves.
* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare_unit`: the
  isomorphism and the unit of the adjunction of `β^*` and `β_*`.

## References

* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafRestrict

universe u

namespace DCAG.Conormal.AffineCotangent.SourceTransport

open DCAG.PullbackPseudofunctor

variable {A A' B : Scheme.{u}} (α : A' ≅ A) (g : A ⟶ B)

/-- For `h = α ≫ g`, the isomorphism `ℐ(h) ≅ ℐ(g)` commutes with the inclusions in the structure
sheaf. -/
theorem idealSheafIsoOfIsoSourceOfCompEq_inv_comp_ι (h : A' ⟶ B) (hh : α.hom ≫ g = h) :
    (idealSheafIsoOfIsoSourceOfCompEq α g h hh).inv ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom h.toLRSHom.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom g.toLRSHom.toShHom)) := by
  subst hh
  exact idealSheafIsoOfIsoSource_inv_comp_ι α g

variable {S S' T T' : Scheme.{u}} (f : S ⟶ T) (ε : S ≅ S') (k : S' ⟶ T') (β : T ≅ T')
  (hsq : f ≫ β.hom = ε.hom ≫ k)

/-- The composite of `β^* ℐ(k) ≅ ℐ(f)` with the inclusion of `ℐ(f)` is the pullback of the inclusion
of `ℐ(k)`, followed by `β^* 𝒪_{T'} ≅ 𝒪_T`. -/
theorem idealSheafIsoPullbackOfSquare_inv_comp_ι :
    (idealSheafIsoPullbackOfSquare f ε k β hsq).inv ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom)) =
      (modulePullback β.hom.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom))) ≫
        (pullbackUnitIso β.hom).hom := by
  have hinv : (idealSheafIsoPullbackOfSquare f ε k β hsq).inv =
      (modulePullback β.hom.toLRSHom.toShHom).map
          (idealSheafIsoOfIsoSourceOfCompEq ε k (f ≫ β.hom) hsq.symm).inv ≫
        (DCAG.IdealSheafRestrict.pullbackIdealSheafIso β.hom f).hom := rfl
  rw [hinv, Category.assoc, DCAG.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι,
    ← Category.assoc, ← Functor.map_comp,
    idealSheafIsoOfIsoSourceOfCompEq_inv_comp_ι ε k (f ≫ β.hom) hsq.symm]

/-- The unit `ℐ(k) ⟶ β_* β^* ℐ(k)`, followed by the direct image of `β^* ℐ(k) ≅ ℐ(f) ⟶ 𝒪_T`, is the
inclusion of `ℐ(k)` followed by `𝒪_{T'} ⟶ β_* 𝒪_T`. -/
theorem idealSheafIsoPullbackOfSquare_unit :
    (modulePullbackPushforwardAdjunction β.hom.toLRSHom.toShHom).unit.app
          (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) ≫
        (modulePushforward β.hom.toLRSHom.toShHom).map
          ((idealSheafIsoPullbackOfSquare f ε k β hsq).inv ≫
            kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom f.toLRSHom.toShHom))) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom β.hom.toLRSHom.toShHom) := by
  have hnat : ∀ {M N : SheafOfModules.{u} (structureSheafRing T'.toSheafedSpace)} (ψ : M ⟶ N),
      (modulePullbackPushforwardAdjunction β.hom.toLRSHom.toShHom).unit.app M ≫
          (modulePushforward β.hom.toLRSHom.toShHom).map
            ((modulePullback β.hom.toLRSHom.toShHom).map ψ) =
        ψ ≫ (modulePullbackPushforwardAdjunction β.hom.toLRSHom.toShHom).unit.app N :=
    fun ψ ↦
      ((modulePullbackPushforwardAdjunction β.hom.toLRSHom.toShHom).unit.naturality ψ).symm
  have hunitiso :
      (modulePullbackPushforwardAdjunction β.hom.toLRSHom.toShHom).unit.app
            (SheafOfModules.unit (structureSheafRing T'.toSheafedSpace)) ≫
          (modulePushforward β.hom.toLRSHom.toShHom).map (pullbackUnitIso β.hom).hom =
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom β.hom.toLRSHom.toShHom) :=
    DCAG.Conormal.unit_comp_map_pullbackUnitModuleIso β.hom
  rw [idealSheafIsoPullbackOfSquare_inv_comp_ι, Functor.map_comp, ← Category.assoc, hnat,
    Category.assoc, hunitiso]
  rfl

end DCAG.Conormal.AffineCotangent.SourceTransport
