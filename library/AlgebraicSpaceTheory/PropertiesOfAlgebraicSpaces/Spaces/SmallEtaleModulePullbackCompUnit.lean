/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnitTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp

/-!
# The unit of étale restriction of modules against the unit of étale restriction of sheaves of sets

Let `f : X ⟶ Y` be an étale *representable* morphism of algebraic spaces over a scheme `S` in a
big fppf site `B`.  Restriction of `𝒪`-modules along `f` and restriction of sheaves of sets along
`f` are the same operation on underlying sheaves — both are restriction of sections along
postcomposition of charts — and their direct images likewise agree on underlying sheaves.  The two
adjunctions `AlgebraicGeometry.Space.etaleModulePullbackAdjunction` (Stacks 03LU read through
Stacks 03LW) and `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction` therefore have units
living in the same place, and this file proves that they are **equal**.

That is not formal: the unit of Stacks 03LU is the unit of the inverse image of Stacks 03D6, which
carries an extension of scalars, read through the identification of Stacks 03LW.  What makes the
comparison available is **(†)** of
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeChartUnitTransport.lean`: its
ingredient `AlgebraicGeometry.Space.chartSetProj_etaleModulePullbackAdjunction_unit` says that the
chart projection of the module unit is restriction of sections along the cartesian projection
`V ×_Y X ⟶ V`, and `AlgebraicGeometry.Space.chartSetProj_setRestrictionAdjunction_unit` says the
same of the set-level unit.  The chart projection is an isomorphism, hence injective, so the two
units agree.

## Main results

The identification of the composition comparison of the direct images of modules with the
geometric comparison of Stacks 03G2, part (3), on sections, is *not* here: it is
`AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_val_app` in
`PropertiesOfAlgebraicSpaces/Spaces/ModulePushforwardCompIsoSheafTransfer.lean`, where
Stacks 03M8 states it.
* `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_app`: the unit of the
  adjunction of étale restriction along a composite assembled from the two factors, written out.

## What is not done

The next step of the route to Stacks 03LY — the chart projection of the unit of
`AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction`, and with it the square
`AlgebraicGeometry.Space.SmallBaseChangeModulePushforwardCompSquare` — is **not** taken here.
What it needs is
`AlgebraicGeometry.Space.modulePushforward_map_eq_directImage_map` instantiated at the unit of
Stacks 03LU at `h`, so that
`AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction_unit_comp_app` — the set-level
composition law, which the tree already proves — applies to the composite unit.  That
instantiation does not elaborate: writing the resulting statement forces the elaborator to
reconcile `(Sheaf.moduleSheafFunctor _).obj ((modulePushforward h).obj N)` with
`(smallEtaleDirectImage h).obj (moduleSetSheaf N)` *and*
`moduleSetSheaf ((etaleModulePullback h hh).obj M)` with
`(smallEtaleSetRestriction h hh).obj (moduleSetSheaf M)` inside one declaration, each of which
costs a large fraction of the heartbeat budget on its own.  Splitting the statement moves the
cost but does not remove it: every spelling of the step mentions both reconciliations, because
the direct image along `g` is applied to a morphism whose source and target are the two sides of
the second one.  The obstruction is elaboration, not mathematics.

## Implementation notes

The reconciliations that do not fit the heartbeat budget are performed at *variables*, in the
auxiliary namespace `DCAG.ChartUnitComp`: `DCAG.ChartUnitComp.moduleSheafFunctor_map_eq`
takes the sectionwise identity and the two morphisms as hypotheses, so that the passage from an
equality of sections to an equality of morphisms of sheaves of sets never has to be decided at the
concrete units.  Written directly at the concrete units — with `CategoryTheory.Sheaf.hom_ext` and
`funext`, or with `CategoryTheory.Sheaf.hom_ext_sections` — it does not elaborate.

For the same reason the unit of the composite adjunction is written out in three steps, each the
transport lemma of one of the three adjunction constructions it is built from.  Taking the whole
decomposition by `rfl`, or by `simp only` with the three lemmas, exceeds the budget: the composite
adjunction is `CategoryTheory.Adjunction.mk'`, whose unit does not reduce cheaply.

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

/-- The unit of `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction` is the unit of its
composite adjunction followed by the strict composition of étale restrictions: the first of the
three transports the definition performs. -/
theorem etaleModulePullbackCompAdjunction_unit_eq :
    (etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit =
      (((etaleModulePullbackAdjunction B S hS g hg).comp
          (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
            (modulePushforwardCompIso B S hS h g)).unit ≫
        Functor.whiskerRight (etaleModulePullbackComp B S hS h g hh hg hhg).hom
          (modulePushforward B S hS (h ≫ g)) :=
  Adjunction.ofNatIsoLeft_unit _ _

/-- The second transport: reading the right adjoint of the composite adjunction through the
composition comparison of the direct images composes that comparison onto the unit. -/
theorem ofNatIsoRight_comp_unit_eq :
    (((etaleModulePullbackAdjunction B S hS g hg).comp
        (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
          (modulePushforwardCompIso B S hS h g)).unit =
      ((etaleModulePullbackAdjunction B S hS g hg).comp
          (etaleModulePullbackAdjunction B S hS h hh)).unit ≫
        Functor.whiskerLeft
          (etaleModulePullback.{u, u} B S hS g hg ⋙
            etaleModulePullback.{u, u} B S hS h hh)
          (modulePushforwardCompIso B S hS h g).hom :=
  Adjunction.ofNatIsoRight_unit _ _

/-- The third: the unit of a composite of adjunctions is the unit of the outer one followed by
the direct image of the unit of the inner one. -/
theorem comp_unit_app_eq (M : Modules.{u, u} B S hS C.1 C.2) :
    ((etaleModulePullbackAdjunction B S hS g hg).comp
        (etaleModulePullbackAdjunction B S hS h hh)).unit.app M =
      (etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
        (modulePushforward B S hS g).map
          ((etaleModulePullbackAdjunction B S hS h hh).unit.app
            ((etaleModulePullback.{u, u} B S hS g hg).obj M)) :=
  Adjunction.comp_unit_app _ _ M

/-- The unit of the composite adjunction read through the composition comparison, written
out. -/
theorem ofNatIsoRight_comp_unit_app_eq (M : Modules.{u, u} B S hS C.1 C.2) :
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
  (CategoryTheory.NatTrans.congr_app
      (ofNatIsoRight_comp_unit_eq B S hS h g hh hg) M).trans
    (DCAG.CategoryTheory.proj_congr (comp_unit_app_eq B S hS h g hh hg M)
      (fun m ↦ m ≫ (modulePushforwardCompIso B S hS h g).hom.app
        ((etaleModulePullback.{u, u} B S hS g hg ⋙
          etaleModulePullback.{u, u} B S hS h hh).obj M)))

/-- **The unit of étale restriction along a composite, written out**: the unit at `g`, the direct
image along `g` of the unit at `h`, the composition comparison of the direct images, and the
strict composition of the étale restrictions. -/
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
          ((etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M) :=
  (CategoryTheory.NatTrans.congr_app
      (etaleModulePullbackCompAdjunction_unit_eq B S hS h g hh hg hhg) M).trans
    (DCAG.CategoryTheory.proj_congr
      (ofNatIsoRight_comp_unit_app_eq B S hS h g hh hg M)
      (fun m ↦ m ≫ (modulePushforward B S hS (h ≫ g)).map
        ((etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M)))

end Comp

end AlgebraicGeometry.Space

end
