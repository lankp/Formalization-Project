/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stacks 01VH and 0891: relatively ample invertible modules, and quasi-affine morphisms

Stacks Tag 01VH defines an invertible `𝒪_X`-module `L` to be *ample relative to* `f : X ⟶ S`
when `f` is quasi-compact and, for every affine open `V ⊆ S`, the restriction of `L` to
`f⁻¹(V)` is ample. Stacks Tag 0891 says that `𝒪_X` is relatively ample for `f` precisely when
`f` is quasi-affine, and that is what this file proves, alongside the definition.

## Main definitions

* `DCAG.RelativeAmple.IsRelativelyAmple`: **Stacks Tag 01VH**, relative ampleness.
* `DCAG.RelativeAmple.tensorPowModuleIsoUnitModule`: every integer tensor power of a module
  isomorphic to `𝒪_X` is isomorphic to `𝒪_X`.
* `DCAG.RelativeAmple.pullbackUnitModuleIso`: `f^* 𝒪_S ≅ 𝒪_X` for a morphism of schemes.

## Main results

* `DCAG.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule`: a scheme is quasi-affine
  if and only if some (hence any) invertible module isomorphic to `𝒪_X` is ample. This is
  Stacks Tag 01QE freed from the requirement that the module be `𝒪_X` on the nose, which is what
  makes it applicable to a pullback of `𝒪_S`.
* `DCAG.RelativeAmple.isRelativelyAmple_iff`, `IsRelativelyAmple.quasiCompact` and
  `IsRelativelyAmple.isAmple_preimage`: the defining conditions, usable without unfolding.

## The route

Tag 01QE is `DCAG.Ample.isQuasiAffine_iff_isAmple`, already proved in the repository for
`𝒪_X` itself. Tag 0891 needs it for `U.ι^* 𝒪_X`, which is only *isomorphic* to `𝒪_U`, and
ampleness is not known in the repository to depend only on the isomorphism class of the module.
The gap is closed without that general fact: `DCAG.Ample.isQuasiAffine_iff_isAmpleForPowers`
asks exactly for a `DCAG.Ample.NonvanishingBasis` in each tensor degree, and
`AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit` identifies every tensor power of a
unit-isomorphic module with the unit, so `DCAG.Ample.NonvanishingBasis.ofIso` transports the
basis `1` of `𝒪_U` into every degree.

The isomorphism `U.ι^* 𝒪_X ≅ 𝒪_U` is `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, and
the invertibility of `U.ι^* 𝒪_X` that the ampleness predicate needs as an instance is Tag 0B8L in
the form `DCAG.InvertiblePullback.isInvertibleModule_restrict`.

Quasi-compactness of `f` is *implied* by the right-hand side of Tag 0891 rather than assumed:
a quasi-affine scheme is quasi-compact, and
`AlgebraicGeometry.quasiCompact_iff_forall_isAffineOpen` reduces quasi-compactness of `f` to
compactness of the affine preimages.

## Implementation notes

**Ampleness of the restriction, not of a restriction functor.** The restriction of `L` to the
open subscheme `f⁻¹(V)` is taken as the module pullback along the open immersion
`(f ⁻¹ᵁ V).ι`, which is the form Stacks Tag 01VH is stated in and the form Tag 0B8L supplies
invertibility for. `AlgebraicGeometry.Scheme.Modules.restrictFunctor` is isomorphic to it
(`Scheme.Modules.restrictFunctorIsoPullback`) and has better definitional behaviour on sections,
but nothing here looks at sections.

**Monoidal instances are local.** The statement of
`AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit` mentions `𝟙_`, so
`DCAG.SheafInternalHom.monoidalCategory` and `braidedCategory` — deliberately `def`s — are
brought in as local instances in the one section that uses it, exactly as
`library/SchemeTheory/PropertiesOfSchemes/AmpleWire/Basic.lean` does. Nothing in the
`IsRelativelyAmple` interface needs them.

**Compactness of an open subscheme.** `CompactSpace V.toScheme` and `CompactSpace ↥(V : Set X)`
are the same type up to unfolding but instance search does not bridge them, so
`quasiCompact_of_forall_isQuasiAffine_preimage` converts with an explicit term rather than
`infer_instance`.

## What is not done

Only Tag 0891 is proved about relative ampleness. Tag 01VJ — that relative ampleness may be
checked on an affine open covering of the base rather than on every affine open — is not here,
and it is what Tag 0C4K needs in order to get a single tensor-power threshold out of
quasi-compactness of the base; its proof in the source goes through relative `Proj`. The
stability of relative ampleness under restriction of the base to an open is also not stated.

## References

* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 0891](https://stacks.math.columbia.edu/tag/0891)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [EGA II, Definition 4.6.1]
* [EGA II, Proposition 5.1.6]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RelativeAmple

/-! ### Tensor powers of a module isomorphic to the structure sheaf -/

section Monoidal

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- **Every integer tensor power of an invertible module isomorphic to `𝒪_X` is isomorphic to
`𝒪_X`.** This is `AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit` read through the
identification of `𝒪_X` with the monoidal unit of `X.Modules`. -/
def tensorPowModuleIsoUnitModule (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) (n : ℤ) :
    DCAG.Ample.tensorPowModule X L n ≅ DCAG.Ample.unitModule X :=
  AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L
      (e ≪≫ DCAG.Ample.unitModuleIsoTensorUnit X) n ≪≫
    (DCAG.Ample.unitModuleIsoTensorUnit X).symm

end Monoidal

/-- A nowhere-vanishing global basis of every tensor power of an invertible module isomorphic to
`𝒪_X`: the basis `1` of `𝒪_X`, transported along
`DCAG.RelativeAmple.tensorPowModuleIsoUnitModule`. -/
def unitLikeTensorPowBasis (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) (n : ℤ) :
    DCAG.Ample.NonvanishingBasis (DCAG.Ample.tensorPowModule X L n) :=
  (DCAG.Ample.unitBasis X).ofIso (tensorPowModuleIsoUnitModule X L e n).symm

/-- **Stacks Tag 01QE for any module isomorphic to the structure sheaf.** A scheme is
quasi-affine if and only if an invertible module isomorphic to `𝒪_X` is ample.

`DCAG.Ample.isQuasiAffine_iff_isAmple` is the case `L = 𝒪_X`; the point of the present form is
that it applies to a pullback of a structure sheaf, which is isomorphic to `𝒪_X` but not equal
to it. No general invariance of ampleness under isomorphism of modules is used: the only
hypothesis of `DCAG.Ample.isQuasiAffine_iff_isAmpleForPowers` is a global basis in each tensor
degree, and that is transported degreewise. -/
@[ega "II 5.1.2" "more general", ega "II 5.1.4" "special case", ega "II 6.6.13" "more general"]
theorem isQuasiAffine_iff_isAmple_of_iso_unitModule (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) :
    X.IsQuasiAffine ↔ DCAG.Ample.IsAmple X L :=
  DCAG.Ample.isQuasiAffine_iff_isAmpleForPowers X (DCAG.Ample.tensorPowModule X L)
    (unitLikeTensorPowBasis X L e)

/-- **The pullback of the structure sheaf along a morphism of schemes is the structure sheaf**,
`f^* 𝒪_S ≅ 𝒪_X`. This is `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso` for the
underlying morphism of ringed spaces. -/
def pullbackUnitModuleIso {X S : Scheme.{u}} (f : X ⟶ S) :
    (modulePullback f.toLRSHom.toShHom).obj (DCAG.Ample.unitModule S) ≅
      DCAG.Ample.unitModule X :=
  RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom

/-! ### Tag 01VH: relative ampleness -/

/-- **Stacks Tag 01VH.** An invertible `𝒪_X`-module `L` is *ample relative to* `f : X ⟶ S` when
`f` is quasi-compact and, for every affine open `V` of `S`, the restriction of `L` to the open
subscheme `f⁻¹(V)` is ample. The restriction is the module pullback along the open immersion of
`f⁻¹(V)`, whose invertibility is Stacks Tag 0B8L, and ampleness is Stacks Tag 01PS. -/
@[stacks 01VH, ega "II 4.6.1"]
def IsRelativelyAmple {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] : Prop :=
  QuasiCompact f ∧ ∀ V : S.Opens, IsAffineOpen V →
    DCAG.Ample.IsAmple (f ⁻¹ᵁ V).toScheme
      ((modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj L)

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- A relatively ample module is ample relative to a quasi-compact morphism. -/
theorem IsRelativelyAmple.quasiCompact (h : IsRelativelyAmple f L) : QuasiCompact f := h.1

/-- The restriction of a relatively ample module to the preimage of an affine open of the base
is ample. -/
theorem IsRelativelyAmple.isAmple_preimage (h : IsRelativelyAmple f L) (V : S.Opens)
    (hV : IsAffineOpen V) :
    DCAG.Ample.IsAmple (f ⁻¹ᵁ V).toScheme
      ((modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj L) := h.2 V hV

end DCAG.RelativeAmple

end
