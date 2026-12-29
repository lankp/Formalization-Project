/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence around the affine base-change square

Let
```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```
be a cartesian square of schemes and let `𝓕` be a quasi-coherent module on `X`. When `f` is
affine, the canonical base-change morphism `g^*f_*𝓕 ⟶ f'_*(g')^*𝓕` is expected to be an
isomorphism.

This file supplies the context that invertibility is asserted in, and does **not** prove
invertibility: direct image along an affine morphism as a functor on quasi-coherent modules,
affineness of the base-changed morphism, and quasi-coherence of the two modules the base-change
morphism compares. See the implementation notes for exactly what remains.

Quasi-coherence of the direct image along an affine morphism itself is not proved or restated
here. It is already available twice: as the theorem
`DCAG.Modules.isQuasicoherent_pushforward_of_isAffineHom`, which this file uses, and in
instance form, carrying the corresponding clause of Tag 02KG, as
`AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom`.

## Main definitions

* `DCAG.Modules.pushforwardQcoh` is direct image along an affine morphism of schemes, as a
  functor between the categories of quasi-coherent modules. It is the counterpart for an affine
  morphism of arbitrary schemes of `DCAG.Descent.pushforwardQcoh`, which is stated for a
  morphism of affine schemes, and the dual of `DCAG.Modules.pullbackQcoh`.
* `DCAG.Modules.diagramBaseChange` abbreviates the base-change morphism of a base-change
  diagram, that is `DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` instantiated
  at the diagram's square.

## Main results

* `DCAG.Modules.instIsAffineHomBaseChangeDiagramF'`: the morphism obtained from an affine
  morphism by base change is affine.
* `DCAG.Modules.instIsQuasicoherentPullbackPushforward` and
  `DCAG.Modules.instIsQuasicoherentPushforwardPulledBack`: the source and target of the
  base-change morphism of a base-change diagram with affine `f` are quasi-coherent.

## Implementation notes

The base-change morphism used here is the library's
`DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans`, the inverse mate, with respect
to the adjunctions of `g'` and `g`, of the comparison of the two composite direct images around
the square. It is equally the mate of `DCAG.Modules.pullbackSquareIso` with respect to the
adjunctions `f^* ⊣ f_*` and `(f')^* ⊣ (f')_*` — that is
`DCAG.Modules.baseChangeNatTrans_eq_mateEquiv` of
`SchemeTheory.Descent.FlatBaseChangeComparison`, proved from
`iterated_mateEquiv_conjugateEquiv` and `DCAG.Modules.conjugateEquiv_pullbackSquareIso_hom` —
and in that second description it is pinned down by
`DCAG.Modules.eq_baseChangeNatTrans_app` as the unique morphism with a prescribed adjoint
transpose. Nothing below depends on the second description.
`DCAG.Modules.diagramBaseChange` is an abbreviation for the library morphism instantiated at
the diagram, not a second construction of it.

Quasi-coherence of the two corners is what makes invertibility of the base-change morphism a
question that may be settled affine-locally, since a morphism of quasi-coherent modules on an
affine scheme is determined by the corresponding map of modules. The three bricks still absent
for that reduction are: local-to-global invertibility for a morphism of sheaves of modules on
a scheme, that is that `CategoryTheory.IsIso` of such a morphism may be checked on an affine
open cover (the repository has the analogous statement for quasi-coherence,
`AlgebraicGeometry.isQuasicoherent_of_restrict`, but none for invertibility); compatibility of
`DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` with restriction of the square
to an affine open of `S'`; and the
computation, for a cartesian square of affine schemes, identifying the base-change morphism
with the canonical map `A' ⊗_A M ⟶ M ⊗_B (B ⊗_A A')` through the two halves of Tag 01I9,
`AlgebraicGeometry.pullbackTildeIso` and `AlgebraicGeometry.pushforwardTildeIso`.

Quasi-coherence of a direct image is obtained below from the explicit theorem rather than by
instance search, so that this file introduces no instance competing with the one in
`AlgebraicGeometry.AffinePushforward`, whose tree is imported for the base-change morphism
itself.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Modules

/-- Direct image along an affine morphism of schemes, as a functor between the full
subcategories of quasi-coherent modules. This is the counterpart for an affine morphism of
arbitrary schemes of `DCAG.Descent.pushforwardQcoh`, which is stated for a morphism of
affine schemes, and the dual of `DCAG.Modules.pullbackQcoh`. -/
def pushforwardQcoh {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pushforward f)
    fun M ↦ isQuasicoherent_pushforward_of_isAffineHom f M.obj M.property

/-- The morphism obtained from an affine morphism by base change along the square of a
base-change diagram is affine, affineness of morphisms being stable under base change. -/
@[ega "II 1.6.2"]
instance instIsAffineHomBaseChangeDiagramF' (d : BaseChangeDiagram.{u}) [IsAffineHom d.f] :
    IsAffineHom d.f' :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) d.isPullback ‹_›

/-- The source `g^*f_*𝓕` of the base-change morphism of a base-change diagram with affine `f`
is quasi-coherent: the direct image along the affine `f` is quasi-coherent by Tag 02KG, and
inverse image preserves quasi-coherence along an arbitrary morphism by Tag 01BG. -/
instance instIsQuasicoherentPullbackPushforward (d : BaseChangeDiagram.{u}) [IsAffineHom d.f] :
    ((Scheme.Modules.pullback d.g).obj
      ((Scheme.Modules.pushforward d.f).obj d.F)).IsQuasicoherent :=
  haveI := d.isQuasicoherent
  haveI := isQuasicoherent_pushforward_of_isAffineHom d.f d.F ‹_›
  inferInstance

/-- The target `f'_*(g')^*𝓕` of the base-change morphism of a base-change diagram with affine
`f` is quasi-coherent: the inverse image `𝓕' = (g')^*𝓕` is quasi-coherent by Tag 01BG, and
`f'` is affine because `f` is. -/
instance instIsQuasicoherentPushforwardPulledBack (d : BaseChangeDiagram.{u})
    [IsAffineHom d.f] :
    ((Scheme.Modules.pushforward d.f').obj d.pulledBack).IsQuasicoherent :=
  haveI := d.isQuasicoherent
  isQuasicoherent_pushforward_of_isAffineHom d.f' d.pulledBack inferInstance

end DCAG.Modules

end
