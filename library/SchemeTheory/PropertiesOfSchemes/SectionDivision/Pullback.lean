/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionDivision/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.SectionDivision.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic

/-!
# The quotient of two pulled back sections

Let `φ : X ⟶ Y` be a morphism of schemes, and `s` and `t` global sections of an invertible module on
`Y`.

## Main results

* `DCAG.SheafOfModules.divBySection_modulePullbackSection`: over an open in the preimage of the
  nonvanishing locus of `s`, the quotient `φ^* t / φ^* s` is the pullback of `t / s`.
* `DCAG.SheafOfModules.modulePullbackSection_eval_preimage`: the value of `φ^* s` over the preimage
  of `U` is the pullback of the value of `s` over `U`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace (structureRingSheaf sharp pullbackUnit pullbackUnit_smul
  pullbackUnit_restrict)

universe u

namespace DCAG.SheafOfModules

section Preimage

variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  (L : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace))

/-- The value of the pullback of `s` over the preimage of `U` is the pullback of the value of `s`
over `U`. -/
theorem modulePullbackSection_eval_preimage (s : L.sections) (U : (Opens X.carrier)ᵒᵖ) :
    (modulePullbackSection f L s).eval ((opensMap f.toShHom).op.obj U) =
      pullbackUnit f.toShHom L U (s.eval U) := by
  have hs : L.val.restrictₛₗ ((homOfLE (le_top : U.unop ≤ ⊤)).op) (s.eval (op ⊤))
      = s.eval U := PresheafOfModules.sections_property s _
  have hunit := pullbackUnit_restrict f.toShHom L ((homOfLE (le_top : U.unop ≤ ⊤)).op)
    (s.eval (op ⊤))
  rw [hs] at hunit
  change ((modulePullback f.toShHom).obj L).val.map
      (homOfLE (le_top : ((opensMap f.toShHom).obj U.unop) ≤ ⊤)).op
      (pullbackUnit f.toShHom L (op ⊤) (s.eval (op ⊤))) = _
  rw [show (homOfLE (le_top : ((opensMap f.toShHom).obj U.unop) ≤ ⊤)).op
      = (opensMap f.toShHom).op.map ((homOfLE (le_top : U.unop ≤ ⊤)).op) from
    Subsingleton.elim _ _]
  exact hunit

end Preimage

section Scheme

variable {X Y : Scheme.{u}} (φ : X ⟶ Y) (L : Y.Modules)
  [hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]

/-- Over the preimage of the nonvanishing locus of `s`, the quotient of the pullbacks of `t` and `s`
is the pullback of `t / s`. -/
theorem divBySection_modulePullbackSection_preimage (s t : L.sections) :
    letI : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
        ((modulePullback φ.toLRSHom.toShHom).obj L) :=
      @DCAG.RingedSpace.modulePullback_isInvertible X.toRingedSpace Y.toRingedSpace
        φ.toLRSHom.toShHom L hL
    divBySection ((modulePullback φ.toLRSHom.toShHom).obj L)
        (modulePullbackSection φ.toLRSHom L s)
        (le_of_eq (preimage_nonvanishingOpen φ L s))
        ((modulePullbackSection φ.toLRSHom L t).eval
          (op (φ ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace) L s)))
      = (φ.app (nonvanishingOpen (X := Y.toRingedSpace) L s)).hom
          (divBySection L s le_rfl
            (t.eval (op (nonvanishingOpen (X := Y.toRingedSpace) L s)))) := by
  have : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
      ((modulePullback φ.toLRSHom.toShHom).obj L) :=
    @DCAG.RingedSpace.modulePullback_isInvertible X.toRingedSpace Y.toRingedSpace
      φ.toLRSHom.toShHom L hL
  have hsmul := pullbackUnit_smul φ.toLRSHom.toShHom L
    (op (nonvanishingOpen (X := Y.toRingedSpace) L s))
    (divBySection L s le_rfl
      (t.eval (op (nonvanishingOpen (X := Y.toRingedSpace) L s))))
    (s.eval (op (nonvanishingOpen (X := Y.toRingedSpace) L s)))
  have hnum := congrArg
    (pullbackUnit φ.toLRSHom.toShHom L (op (nonvanishingOpen (X := Y.toRingedSpace) L s)))
    (smul_divBySection L s (le_rfl :
      nonvanishingOpen (X := Y.toRingedSpace) L s ≤ nonvanishingOpen (X := Y.toRingedSpace) L s)
      (t.eval (op (nonvanishingOpen (X := Y.toRingedSpace) L s))))
  have key := hsmul.symm.trans hnum
  rw [← modulePullbackSection_eval_preimage φ.toLRSHom L s
      (op (nonvanishingOpen (X := Y.toRingedSpace) L s)),
    ← modulePullbackSection_eval_preimage φ.toLRSHom L t
      (op (nonvanishingOpen (X := Y.toRingedSpace) L s))] at key
  exact divBySection_eq_of_smul_eq _ _ _ key

/-- Over an open in the preimage of the nonvanishing locus of `s`, the quotient of the pullbacks of
`t` and `s` is the pullback of `t / s`. -/
theorem divBySection_modulePullbackSection (s t : L.sections) {V : X.Opens}
    (hV : V ≤ φ ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace) L s) :
    letI : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
        ((modulePullback φ.toLRSHom.toShHom).obj L) :=
      @DCAG.RingedSpace.modulePullback_isInvertible X.toRingedSpace Y.toRingedSpace
        φ.toLRSHom.toShHom L hL
    divBySection ((modulePullback φ.toLRSHom.toShHom).obj L)
        (modulePullbackSection φ.toLRSHom L s)
        (hV.trans (le_of_eq (preimage_nonvanishingOpen φ L s)))
        ((modulePullbackSection φ.toLRSHom L t).eval (op V))
      = (φ.appLE (nonvanishingOpen (X := Y.toRingedSpace) L s) V hV).hom
          (divBySection L s le_rfl
            (t.eval (op (nonvanishingOpen (X := Y.toRingedSpace) L s)))) := by
  have : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
      ((modulePullback φ.toLRSHom.toShHom).obj L) :=
    @DCAG.RingedSpace.modulePullback_isInvertible X.toRingedSpace Y.toRingedSpace
      φ.toLRSHom.toShHom L hL
  have hres := map_divBySection ((modulePullback φ.toLRSHom.toShHom).obj L)
    (modulePullbackSection φ.toLRSHom L s) hV
    (le_of_eq (preimage_nonvanishingOpen φ L s))
    ((modulePullbackSection φ.toLRSHom L t).eval
      (op (φ ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace) L s)))
  have hrestr : ((((modulePullback φ.toLRSHom.toShHom).obj L).val).restrictₛₗ ((homOfLE hV).op))
        ((modulePullbackSection φ.toLRSHom L t).eval
          (op (φ ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace) L s)))
      = (modulePullbackSection φ.toLRSHom L t).eval (op V) :=
    PresheafOfModules.sections_property (modulePullbackSection φ.toLRSHom L t)
      (homOfLE hV).op
  exact (congrArg (divBySection ((modulePullback φ.toLRSHom.toShHom).obj L)
        (modulePullbackSection φ.toLRSHom L s)
        (hV.trans (le_of_eq (preimage_nonvanishingOpen φ L s)))) hrestr).symm.trans
      (hres.symm.trans (congrArg (X.presheaf.map (homOfLE hV).op).hom
        (divBySection_modulePullbackSection_preimage φ L s t)))

end Scheme

end DCAG.SheafOfModules
