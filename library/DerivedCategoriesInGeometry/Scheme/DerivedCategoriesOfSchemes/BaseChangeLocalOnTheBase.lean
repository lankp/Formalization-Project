/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeLocalOnTheBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedBaseChangeGlobal
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import SchemeTheory.CohomologyOfSchemes.BaseChange.TorIndependence.GlobalBaseChange

/-!
# Invertibility of the derived base-change map is local on the base

Let

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

be a commutative square of ringed spaces or of schemes and let

`Lg^*(Rf_*K) ⟶ Rf'_*(L(g')^*K)`

be the derived base-change map of Stacks 08HY.  The proof of Stacks 08IB opens with *"to check
this is an isomorphism we may work locally on `S'`; hence we may assume `g : S' \to S` is a
morphism of affine schemes"*, and the same move is the first of the three the proof of
Stacks 0DJ9 makes.  This module carries that move in full, unconditionally: no
quasi-compactness, quasi-separatedness, quasi-coherence or Tor-independence hypothesis appears
anywhere below, and the square is not even required to be Cartesian except where the restricted
squares are to be produced.

**The mechanism.**  Localizing the base replaces the square by the rectangle obtained by pasting
it, horizontally, with the Cartesian square over the inclusion of an open of `S'`.  Pasting of
base-change maps is Stacks 0ATM,
`DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_comp_horizontal`, and in the pasted
composite three of the four factors are invertible for free: two are components of the
composition isomorphisms of Stacks 0D5S, and the third is the base-change map of a Cartesian
square whose horizontal arrows are open immersions,
`DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions`.  So the
rectangle's base-change map is invertible exactly when the restriction of the square's own
base-change map to that open is — and invertibility in `D(𝒪_{S'})` is local on an open cover,
`DCAG.Cohomology.isIso_of_isIso_jStar_mapDerivedCategory_map`.  Shrinking the base `S` is the
same pasting read with the two squares exchanged.

## Main results

All in the namespace `DCAG.Cohomology.DerivedBaseChange`.

* `isIso_derivedBaseChangeMap_congr`: the base-change map's invertibility only depends on the
  two horizontal arrows up to equality — the transport that lets the two pastings above be
  composed, since the rectangle's legs are produced in two different spellings.

## Implementation notes

*What this does not prove.*  Nothing here says that any base-change map is invertible under the
hypotheses of Stacks 08IB; the affine case is the hypothesis `haff` of
`isIso_derivedBaseChangeMap_of_affineBaseCase` and is not supplied.  Settling it needs the
identification of the chart comparison of Stacks 0DJ8 (2) — available on charts as
`AlgebraicGeometry.BaseChangeChart.isIso_comparison` — with the affine form of the base-change
map, which the library does not carry.  No tag is registered below for that reason: each
statement is a reduction, and a reduction is not the tag.  What the module does remove is the
source's reduction of Stacks 0DJ9 to an affine base ("we may work locally on `S'`"), in the form
the base-change *map* needs it: that reduction for the general composition
`Lg^*Rf_*K ⟶ Rf'_*K'` of a morphism `φ : L(g')^*K ⟶ K'` is not implied, the restriction of `φ`
to an open of `S'` being a datum this module never forms.

*Why the hypotheses of the two pasting lemmas sit where they do.*  In both, the Cartesian square
and the two open immersions belong to the *other* square, the one supplying the invertible
factor; the square whose base-change map is in question carries nothing but commutativity.  That
is what makes the conclusion usable in both directions: `.mp` localizes, `.mpr` globalizes.

*Why `hk` is a hypothesis of the ringed-space statement and not of the scheme one.*  Openness of
the top arrow of each Cartesian square over a cover member is a consequence of the square — an
open immersion is stable under base change — but that stability is packaged for schemes
(`CategoryTheory.MorphismProperty.of_isPullback`) and not for the Cartesian squares of
sheafed spaces, which are produced one at a time.  The scheme-level statement therefore
discharges it, and the ringed-space statement asks for it; it is satisfied by every Cartesian
square with an open-immersion base, in particular by the chosen fibre products
`AlgebraicGeometry.SheafedSpace.IsOpenImmersion.sheafedSpace_pullback_fst_of_right`.

*Why the affine reduction needs a transport of the rectangle.*  The rectangle over an affine open
`V' ⊆ S'` arises twice: once as the paste of the square over `V' \to S'` with the original square,
where its legs read `(f'^{-1}V')_ι ≫ g'` and `V'_ι ≫ g`, and once as the paste of the square over
`V' \to V` with the square over `V \to S`, where they read `g'|_{V'} ≫ (f^{-1}V)_ι` and
`g|_{V'} ≫ V_ι`.  The two spellings are equal by `AlgebraicGeometry.Scheme.Hom.resLE_comp_ι` but
not definitionally, and the base-change map depends on its two horizontal arrows, so the
identification is paid by `isIso_derivedBaseChangeMap_congr` — a substitution of two morphism
variables, which costs nothing, rather than an `eqToHom` inside the derived category.

*The restricted square is Cartesian.*  `AlgebraicGeometry.Scheme.Hom.isPullback_resLE` of Mathlib
gives it, at `U_Y = f'^{-1}(V')`, whose hypothesis `U_Y = g'^{-1}(f^{-1}V) ⊓ f'^{-1}(V')` is the
inclusion `preimage_le_preimage_of_comm` proved below.  So `haff` may assume Cartesianness, which
it must: the affine case of Stacks 08IB is false for a square that merely commutes.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0ATM](https://stacks.math.columbia.edu/tag/0ATM)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-! ### The two horizontal pastings, read for invertibility -/

/-- Invertibility of the derived base-change map depends on the square's two horizontal arrows
only up to equality: equal arrows give the same map, the commutativity proofs being proofs of a
proposition.  This is the transport that composes the two pastings above, the rectangle over an
open of `S'` being produced with its legs spelled one way by the first and the other way by the
second. -/
theorem isIso_derivedBaseChangeMap_congr {X' X Y' Y : RingedSpace.{u, u}} {g₁ g₂ : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {h₁ h₂ : Y' ⟶ Y} (hg : g₁ = g₂) (hh : h₁ = h₂)
    (sq₁ : g₁ ≫ f = f' ≫ h₁) (sq₂ : g₂ ≫ f = f' ≫ h₂)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso (derivedBaseChangeMap g₁ f' f h₁ sq₁ K) ↔
      IsIso (derivedBaseChangeMap g₂ f' f h₂ sq₂ K) := by
  subst hg hh
  exact Iff.rfl

/-! ### Locality on the base, for a square of schemes -/

section Schemes

variable {X' X S' S : Scheme.{u}}

/-- The preimage of an open `V' ⊆ S'` under `f'` lands in the preimage under `g'` of the preimage
of `V` under `f`, as soon as `V'` lands in the preimage of `V` under `g`.  This is the
commutativity of the square read on points. -/
theorem preimage_le_preimage_of_comm (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (w : g' ≫ f = f' ≫ g) {V : S.Opens} {V' : S'.Opens} (hle : V' ≤ g ⁻¹ᵁ V) :
    f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
  intro x hx
  have hb : f.base (g'.base x) = g.base (f'.base x) := by
    simpa using congrArg (fun k : X' ⟶ S => k.base x) w
  change f.base (g'.base x) ∈ V
  rw [hb]
  exact hle hx

/-- **The restricted square is Cartesian.**  For a Cartesian square of schemes, opens `V ⊆ S` and
`V' ⊆ g^{-1}(V)`, the square of restrictions is Cartesian.

This is Mathlib's `AlgebraicGeometry.Scheme.Hom.isPullback_resLE` at `U_Y = f'^{-1}(V')`, whose
hypothesis `U_Y = g'^{-1}(f^{-1}V) ⊓ f'^{-1}(V')` is `preimage_le_preimage_of_comm`; the two
vertical legs are then converted from the `resLE` spelling to the `∣_` one by
`AlgebraicGeometry.Scheme.Hom.resLE_eq_morphismRestrict`. -/
theorem isPullback_resLE_morphismRestrict {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) {V : S.Opens} {V' : S'.Opens} (hle : V' ≤ g ⁻¹ᵁ V) :
    IsPullback (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V')
        (preimage_le_preimage_of_comm g' f' f g sq.w hle))
      (f' ∣_ V') (f ∣_ V) (g.resLE V V' hle) := by
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
    Scheme.Hom.isPullback_resLE sq hle (le_refl (f ⁻¹ᵁ V)) (UY := f' ⁻¹ᵁ V')
      (inf_eq_right.mpr (preimage_le_preimage_of_comm g' f' f g sq.w hle)).symm

end Schemes

end

end DCAG.Cohomology.DerivedBaseChange

end
