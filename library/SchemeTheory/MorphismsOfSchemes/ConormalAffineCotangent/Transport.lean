/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineCotangent/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections

/-!
# The ideal sheaf of a morphism and isomorphisms of source and target

## Main definitions

* `DCAG.Conormal.AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget`,
  `DCAG.Conormal.AffineCotangent.Transport.idealSheafIsoOfIsoTarget`: for an isomorphism `β` of the
  target, the ideal sheaf of `g ≫ β` pulls back to that of `g`.

## Main results

* `DCAG.Conormal.AffineCotangent.Transport.mem_ker_app_comp_iso_iff`: an isomorphism of the source
  does not change the kernel on sections.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.AffineCotangent.Transport

/-! ### Isomorphisms of the target -/

/-- For a morphism `g : A ⟶ B` and an isomorphism `β : B ≅ B'` with composite `h`, the isomorphism
`h^* ℐ(h) ≅ g^* ℐ(g)`. -/
noncomputable def idealSheafPullbackIsoOfIsoTarget {A B B' : Scheme.{u}} (g : A ⟶ B)
    (β : B ≅ B') (h : A ⟶ B') (hh : g ≫ β.hom = h) :
    (modulePullback h.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf h.toLRSHom.toShHom) ≅
      (modulePullback g.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom) :=
  DCAG.Conormal.pullbackIdealSheafIsoOfCompEq g β.hom h hh

/-- For a morphism `g : A ⟶ B` and an isomorphism `β : B ≅ B'`, the isomorphism `β^* ℐ(g ≫ β) ≅
ℐ(g)`. -/
noncomputable def idealSheafIsoOfIsoTarget {A B B' : Scheme.{u}} (g : A ⟶ B) (β : B ≅ B') :
    (modulePullback β.hom.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (g ≫ β.hom).toLRSHom.toShHom) ≅
      DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom :=
  DCAG.IdealSheafRestrict.pullbackIdealSheafIso β.hom g

/-! ### Isomorphisms of the source -/

variable {A A' B : Scheme.{u}} (α : A' ≅ A) (g : A ⟶ B) (O : B.Opens)

/-- For an isomorphism `α : A' ≅ A`, the morphisms `α ≫ g` and `g` have the same kernel on sections.
-/
theorem mem_ker_app_comp_iso_iff (x : Γ(B, O)) :
    x ∈ RingHom.ker ((α.hom ≫ g).app O).hom ↔ x ∈ RingHom.ker (g.app O).hom := by
  have hinj : Function.Injective (α.hom.app (g ⁻¹ᵁ O)).hom :=
    (ConcreteCategory.bijective_of_isIso (α.hom.app (g ⁻¹ᵁ O))).1
  rw [RingHom.mem_ker, RingHom.mem_ker, Scheme.Hom.comp_app]
  refine ⟨fun hx ↦ hinj (hx.trans (map_zero _).symm), fun hx ↦ ?_⟩
  exact Eq.trans (congrArg (α.hom.app (g ⁻¹ᵁ O)).hom hx) (map_zero _)

end DCAG.Conormal.AffineCotangent.Transport
