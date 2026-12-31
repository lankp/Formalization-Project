/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction

/-!
# The unit of étale restriction of modules along a composite

For étale morphisms `h : D ⟶ A` and `g : A ⟶ C` of algebraic spaces, the unit `M ⟶ (h ≫ g)_*(M|_D)`
for modules is the composite of the unit for `g`, the direct image of the unit for `h`, and the
comparisons of the direct images and of the restrictions along the composite.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_app`

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The unit of étale restriction along a composite -/

section Comp

variable {A C D : AlgebraicSpaces B S hS} (h : D ⟶ A) (g : A ⟶ C)
    (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)
    (hreph : yoneda.relativelyRepresentable h.hom)
    (hrepg : yoneda.relativelyRepresentable g.hom)
    (hrephg : yoneda.relativelyRepresentable (h ≫ g).hom)

/-- The unit of the composite of the adjunctions for `g` and `h`, with the right adjoint replaced by
`(h ≫ g)_*`. -/
private theorem comp_ofNatIsoRight_unit_app (M : Modules.{u, u} B S hS C.1 C.2) :
    (((etaleModulePullbackAdjunction B S hS g hg).comp
        (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
          (modulePushforwardCompIso B S hS h g)).unit.app M =
      ((etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
          (modulePushforward B S hS g).map
            ((etaleModulePullbackAdjunction B S hS h hh).unit.app
              ((etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
        (modulePushforwardCompIso B S hS h g).hom.app
          ((etaleModulePullback.{u, u} B S hS g hg ⋙
            etaleModulePullback.{u, u} B S hS h hh).obj M) :=
  (NatTrans.congr_app (Adjunction.ofNatIsoRight_unit _ _) M).trans
    (congrArg (fun m ↦ m ≫ (modulePushforwardCompIso B S hS h g).hom.app
        ((etaleModulePullback.{u, u} B S hS g hg ⋙ etaleModulePullback.{u, u} B S hS h hh).obj M))
      (Adjunction.comp_unit_app _ _ M))

/-- The unit of étale restriction of modules along `h ≫ g` is the unit for `g`, followed by `g_*` of
the unit for `h` and by the comparisons `g_*h_* ≅ (h ≫ g)_*` and `(M|_A)|_D ≅ M|_D`. -/
theorem etaleModulePullbackCompAdjunction_unit_app (M : Modules.{u, u} B S hS C.1 C.2) :
    (etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit.app M =
      (((etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
            (modulePushforward B S hS g).map
              ((etaleModulePullbackAdjunction B S hS h hh).unit.app
                ((etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
          (modulePushforwardCompIso B S hS h g).hom.app
            ((etaleModulePullback.{u, u} B S hS g hg ⋙
              etaleModulePullback.{u, u} B S hS h hh).obj M)) ≫
        (modulePushforward B S hS (h ≫ g)).map
          ((etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M) := by
  have h' : (etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit =
      (((etaleModulePullbackAdjunction B S hS g hg).comp
        (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
          (modulePushforwardCompIso B S hS h g)).unit ≫
        Functor.whiskerRight (etaleModulePullbackComp B S hS h g hh hg hhg).hom
          (modulePushforward B S hS (h ≫ g)) :=
    Adjunction.ofNatIsoLeft_unit _ _
  exact (NatTrans.congr_app h' M).trans
    (congrArg (fun m ↦ m ≫ (modulePushforward B S hS (h ≫ g)).map
        ((etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M))
      (comp_ofNatIsoRight_unit_app B S hS h g hh hg M))

end Comp

end AlgebraicGeometry.Space

end
