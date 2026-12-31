/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Ampleness and isomorphisms

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorPowerCongr`: isomorphic invertible modules have isomorphic
  powers.
* `AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso`: the pullback of the `n`-th power of an
  invertible module is the `n`-th power of its pullback.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isAmple_of_iso`: a module isomorphic to an ample one is ample.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Invertible

universe u v w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : CategoryTheory.Presheaf.IsSheaf J
    (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (L M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [DCAG.SheafOfModules.IsInvertible O hO L]
  [DCAG.SheafOfModules.IsInvertible O hO M]

/-- Isomorphic invertible modules have isomorphic `n`-th powers, for `n : ℕ`. -/
def tensorPowerCongr (e : L ≅ M) : ∀ n : ℕ,
    DCAG.SheafOfModules.TensorPower.tensorPower O hO L (n : ℤ) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower O hO M (n : ℤ)
  | 0 => Iso.refl _
  | (n + 1) =>
      (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso O hO L (n : ℤ)).symm ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
              (forget₂ CommRingCat RingCat) hO⟩).flip.obj L).mapIso
          (tensorPowerCongr e n) ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
              (forget₂ CommRingCat RingCat) hO⟩).obj
          (DCAG.SheafOfModules.TensorPower.tensorPower O hO M (n : ℤ))).mapIso e ≪≫
        DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso O hO M (n : ℤ)

end DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property L]
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L)]

/-- The pullback of the `n`-th power of an invertible module along a morphism of schemes is the
`n`-th power of its pullback, for `n : ℕ`. -/
def pullbackTensorPowerIso : ∀ n : ℕ,
    (Scheme.Modules.pullback f).obj
        (DCAG.SheafOfModules.TensorPower.tensorPower Y.toRingedSpace.presheaf
          (structureSheafRing Y.toRingedSpace).property L (n : ℤ)) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property
        ((Scheme.Modules.pullback f).obj L) (n : ℤ)
  | 0 => AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f
  | (n + 1) =>
      (Scheme.Modules.pullback f).mapIso
          (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso Y.toRingedSpace.presheaf
            (structureSheafRing Y.toRingedSpace).property L (n : ℤ)).symm ≪≫
        DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f _ L ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨X.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
              X.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
              (structureSheafRing X.toRingedSpace).property⟩).flip.obj
          ((Scheme.Modules.pullback f).obj L)).mapIso (pullbackTensorPowerIso n) ≪≫
        DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property
          ((Scheme.Modules.pullback f).obj L) (n : ℤ)

/-- An invertible module isomorphic to an ample one is ample. -/
theorem isAmple_of_iso {Z : Scheme.{u}} {L M : Z.Modules}
    [DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (structureSheafRing Z.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (structureSheafRing Z.toRingedSpace).property M]
    (e : L ≅ M) (h : IsAmple Z L) : IsAmple Z M := by
  refine ⟨h.compactSpace, fun x ↦ ?_⟩
  obtain ⟨n, hn, s, hxs, haff⟩ := h.exists_affine_nonvanishingLocus x
  have ep := DCAG.SheafOfModules.Invertible.tensorPowerCongr
    Z.toRingedSpace.presheaf (structureSheafRing Z.toRingedSpace).property L M e n
  have key : DCAG.SheafOfModules.nonvanishingOpen
        (DCAG.SheafOfModules.TensorPower.tensorPower Z.toRingedSpace.presheaf
          (structureSheafRing Z.toRingedSpace).property M (n : ℤ))
        (SheafOfModules.sectionsMap ep.hom s) =
      DCAG.SheafOfModules.nonvanishingOpen
        (DCAG.SheafOfModules.TensorPower.tensorPower Z.toRingedSpace.presheaf
          (structureSheafRing Z.toRingedSpace).property L (n : ℤ)) s :=
    TopologicalSpace.Opens.ext
      (DCAG.SheafOfModules.nonvanishingLocus_sectionsMap Z.toRingedSpace ep s)
  exact ⟨n, hn, SheafOfModules.sectionsMap ep.hom s, key.ge hxs, key ▸ haff⟩

end AlgebraicGeometry.Scheme.Modules
