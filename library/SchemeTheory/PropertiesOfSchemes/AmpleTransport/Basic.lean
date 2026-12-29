/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ampleness under an isomorphism of schemes

An invertible sheaf on a scheme is ample when every point lies in an affine nonvanishing locus of
a global section of some positive tensor power of the sheaf, and the scheme is quasi-compact.
This file transports that property along an isomorphism of schemes and along an isomorphism of
invertible sheaves, and in doing so identifies the pullback of a tensor power with the tensor
power of the pullback.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorPowerCongr`: isomorphic invertible sheaves have
  isomorphic tensor powers, in every nonnegative exponent.
* `AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso`: the pullback of a nonnegative tensor
  power of an invertible sheaf is the corresponding tensor power of its pullback.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isAmple_of_iso`: ampleness depends only on the isomorphism
  class of the invertible sheaf.

## Implementation notes

Both isomorphisms of tensor powers are built by induction on the exponent, over `ℕ` rather than
over `ℤ`, from the successor comparison
`DCAG.SheafOfModules.Invertible.tensorPowerSuccIso`. The nonnegative exponents are all that
`AlgebraicGeometry.Scheme.Modules.IsAmple` quantifies over, and the induction is available there
and not for negative exponents: a negative power is the image of the structure sheaf under the
chosen *quasi-inverse* of the autoequivalence given by tensoring, and commuting a pullback past a
chosen quasi-inverse is a statement about the mate of
[Stacks, Tag 01CD] that this repository does not have.

The two steps of the induction are the only inputs. For `tensorPowerCongr`, tensoring is
functorial in each argument separately, and both one-variable functors are read off the curried
tensor bifunctor `DCAG.SheafOfModules.Tensor.sheafTensor`: tensoring on the right by `L` is
`(DCAG.SheafOfModules.Tensor.sheafTensor _).flip.obj L` and tensoring on the left by `A` is
`(DCAG.SheafOfModules.Tensor.sheafTensor _).obj A`. The value of the first at `A` and of the
second at `L` are both `((DCAG.SheafOfModules.Tensor.sheafTensor _).obj A).obj L`, which is the
spelling `DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso` is stated at, so no comparison has
to be built. For `pullbackTensorPowerIso` the base case is
`AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` — the zeroth power is the structure sheaf
by definition — and the successor step is
`DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso`, which is [Stacks, Tag 01CD] for a
morphism of schemes and is unconditional.

Ampleness itself transports because its three ingredients do: the nonvanishing locus of the image
of a section under an isomorphism of sheaves is unchanged
(`DCAG.SheafOfModules.nonvanishingLocus_sectionsMap`), the nonvanishing locus of a pulled-back
section is the preimage of the nonvanishing locus
(`DCAG.SheafOfModules.preimage_nonvanishingOpen`, [Stacks, Tag 0H78]), and the preimage of an
affine open along an isomorphism is affine. The invertibility of the pullback, which the tensor
powers of the pullback need before they can be written down, is
`DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback` of [Stacks, Tag 0B8L]; it is
not found by instance search and is supplied as an instance binder, which is harmless because
`AlgebraicGeometry.SheafOfModules.IsInvertible` is `Prop`-valued and therefore proof-irrelevant.

Isomorphism of schemes, rather than an arbitrary immersion, is the generality reached here. The
statement of [Stacks, Tag 0B3E] for a quasi-compact immersion needs the nonvanishing locus of the
restricted section to be affine, which is a further input and is not used by anything below.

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
    (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (L M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [AlgebraicGeometry.SheafOfModules.IsInvertible O hO L]
  [AlgebraicGeometry.SheafOfModules.IsInvertible O hO M]

/-- Isomorphic invertible sheaves of modules have isomorphic tensor powers, in every nonnegative
exponent. The isomorphism is built by induction on the exponent: the zeroth powers are both the
structure sheaf, and the successor step tensors the previous comparison with the isomorphism
itself. -/
public def tensorPowerCongr (e : L ≅ M) : ∀ n : ℕ,
    tensorPower O hO L (n : ℤ) ≅ tensorPower O hO M (n : ℤ)
  | 0 => Iso.refl _
  | (n + 1) =>
      (tensorPowerSuccIso O hO L (n : ℤ)).symm ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
              (forget₂ CommRingCat RingCat) hO⟩).flip.obj L).mapIso
          (tensorPowerCongr e n) ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
              (forget₂ CommRingCat RingCat) hO⟩).obj
          (tensorPower O hO M (n : ℤ))).mapIso e ≪≫
        tensorPowerSuccIso O hO M (n : ℤ)

end DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property L]
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L)]

/-- The pullback of the `n`th tensor power of an invertible sheaf of modules is the `n`th tensor
power of its pullback, for every `n : ℕ`. The zeroth powers are the two structure sheaves, and
the successor step is [Stacks, Tag 01CD] for a morphism of schemes. -/
public def pullbackTensorPowerIso : ∀ n : ℕ,
    (Scheme.Modules.pullback f).obj
        (tensorPower Y.toRingedSpace.presheaf
          (structureSheafRing Y.toRingedSpace).property L (n : ℤ)) ≅
      tensorPower X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property
        ((Scheme.Modules.pullback f).obj L) (n : ℤ)
  | 0 => AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f
  | (n + 1) =>
      (Scheme.Modules.pullback f).mapIso
          (tensorPowerSuccIso Y.toRingedSpace.presheaf
            (structureSheafRing Y.toRingedSpace).property L (n : ℤ)).symm ≪≫
        DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f _ L ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨X.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
              X.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
              (structureSheafRing X.toRingedSpace).property⟩).flip.obj
          ((Scheme.Modules.pullback f).obj L)).mapIso (pullbackTensorPowerIso n) ≪≫
        tensorPowerSuccIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property
          ((Scheme.Modules.pullback f).obj L) (n : ℤ)

/-- Ampleness of an invertible sheaf of modules depends only on its isomorphism class. -/
public theorem isAmple_of_iso {Z : Scheme.{u}} {L M : Z.Modules}
    [AlgebraicGeometry.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (structureSheafRing Z.toRingedSpace).property L]
    [AlgebraicGeometry.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (structureSheafRing Z.toRingedSpace).property M]
    (e : L ≅ M) (h : IsAmple Z L) : IsAmple Z M := by
  refine ⟨h.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, s, hxs, haff⟩ := h.exists_affine_nonvanishingLocus x
  have ep := DCAG.SheafOfModules.Invertible.tensorPowerCongr
    Z.toRingedSpace.presheaf (structureSheafRing Z.toRingedSpace).property L M e n
  have key : DCAG.SheafOfModules.nonvanishingOpen
        (tensorPower Z.toRingedSpace.presheaf
          (structureSheafRing Z.toRingedSpace).property M (n : ℤ))
        (SheafOfModules.sectionsMap ep.hom s) =
      DCAG.SheafOfModules.nonvanishingOpen
        (tensorPower Z.toRingedSpace.presheaf
          (structureSheafRing Z.toRingedSpace).property L (n : ℤ)) s :=
    TopologicalSpace.Opens.ext
      (DCAG.SheafOfModules.nonvanishingLocus_sectionsMap Z.toRingedSpace ep s)
  exact ⟨n, hn, SheafOfModules.sectionsMap ep.hom s, key.ge hxs, key ▸ haff⟩

end AlgebraicGeometry.Scheme.Modules

end
