/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineModel
public import SchemeTheory.MorphismsOfSchemes.Conormal.IsoSquare
public import SchemeTheory.MorphismsOfSchemes.Conormal.RestrictIdealSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The sections of the pushforward conormal sheaf on an affine open

Let `i : Z ⟶ X` be an immersion of schemes factored as a closed immersion `i' : Z ⟶ U` through an
open subscheme `U` of `X`, let `V ⊆ U` be an affine open and suppose the scheme-theoretic
intersection `Z ∩ V` is `Spec (Γ(U, V) ⧸ I)` for an ideal `I ⊆ Γ(U, V)`. This file identifies the
sections over `V` of the pushforward `(i')_* 𝒞_{Z/X}` of the conormal sheaf with `I/I²`.

This is the glue between `SchemeTheory.MorphismsOfSchemes.Conormal.AffineModel`, which computes the
global sections of the pushforward conormal sheaf of `Spec (R ⧸ I) ⟶ Spec R`, and the statement of
[Stacks Project, Tag 01R3] part (1), which is about an arbitrary immersion. The module docstring of
`AffineModel` lists the two comparisons that were missing; both are now available, and this file is
their composition:

* locality of the conormal sheaf on the ambient space, from
  `SchemeTheory.MorphismsOfSchemes.Conormal.RestrictIdealSheaf`, which turns `𝒞_{Z/X}` restricted
  to `(i')⁻¹V` into the conormal sheaf of the *restricted* morphism `i' ∣_ V`;
* transport along an isomorphism square, from
  `SchemeTheory.MorphismsOfSchemes.Conormal.IsoSquare`, which turns that into the conormal sheaf of
  `Spec (Γ(U, V) ⧸ I) ⟶ Spec Γ(U, V)` through `AlgebraicGeometry.IsAffineOpen.isoSpec`.

## Main results

* `DCAG.Immersion.pushforwardConormalScalarIso_hom_apply` says that the scalar bookkeeping is
  restriction of sections along an equality of opens and nothing else. It holds by `rfl` only
  because the ring-map identity is passed as the hypothesis of
  `CategoryTheory.ModuleCat.restrictScalarsComp'App`; see the implementation notes.

* `AlgebraicGeometry.RingedSpace.restrictHom_eq_morphismRestrict` identifies the ringed-space
  restriction `AlgebraicGeometry.RingedSpace.restrictHom` of a morphism of schemes with Mathlib's
  scheme-level `AlgebraicGeometry.morphismRestrict`. The two are built differently —
  `morphismRestrict` goes through a pullback — so this is not a definitional identity; both
  composites with the monomorphism `ι_V` are the same, which proves it.
* `DCAG.Immersion.morphismRestrict_comp_isoSpec` turns the statement's hypothesis on
  `CategoryTheory.Limits.pullback.snd` into the isomorphism square that the transport consumes.
* `DCAG.Immersion.appLE_eq_ΓSpecIso_inv_comp_appTop` is the ring-map identity that makes the two
  `Γ(U, V)`-module structures on the sections agree: restricting `(i')^♯` to the affine open and
  going around through `Spec Γ(U, V)` give the same map.
## Implementation notes

Every object in sight is a module over a different ring: the sections of a pushforward are the
sections of the source sheaf with scalars restricted along the structure-sheaf map, and the affine
model lands in `ModuleCat R` through `AlgebraicGeometry.moduleSpecΓFunctor`, which restricts
scalars along `AlgebraicGeometry.Scheme.ΓSpecIso`. The underlying modules are *the same*
throughout — restriction of scalars does not change the carrier — so the whole comparison is
assembled from `CategoryTheory.ModuleCat.restrictScalarsComp'App` together with one equality of
ring maps, `DCAG.Immersion.appLE_eq_ΓSpecIso_inv_comp_appTop`. No semilinear algebra is needed.

That equality of ring maps is handed to `CategoryTheory.ModuleCat.restrictScalarsComp'App` **as
its `hgf` hypothesis**, not wrapped in a separate `CategoryTheory.eqToIso`. The two composites are
equal either way, but only this one has an underlying map that reduces to the identity, because
`CategoryTheory.eqToHom` of a non-`rfl` equality does not reduce — and that is exactly what
`DCAG.Immersion.pushforwardConormalScalarIso_hom_apply` needs, and with it any generator formula
for the affine computation.

The one place where sections genuinely move is the passage from the open `(i')⁻¹V` of `Z` to the
top open of its restriction, whose sections are those over `ι ''ᵁ ⊤`. That open equals `(i')⁻¹V`,
by `TopologicalSpace.Opens.isOpenEmbedding_obj_top`, and
`AlgebraicGeometry.RingedSpace.isIso_val_map_op_eqToHom` says the corresponding restriction map of
a sheaf of modules is an isomorphism.

What is **not** proved here is the generator formula for
`DCAG.Immersion.pushforwardConormalIsoCotangent`: that it carries the image of a section of the
ideal sheaf under `DCAG.Conormal.conormalQuotientMap` to that section modulo `I²`. Each
ingredient of the composite is pinned on its own — the affine model
`DCAG.ClosedImmersion.AffineConormal.conormalΓIso` by
`DCAG.ClosedImmersion.AffineConormal.conormalΓIso_unit_toOpen`, which is already a generator
formula, and the transports by their ideal-sheaf characterisations — but the *composite* is not,
because two unit-compatibility statements are missing: that
`DCAG.ClosedImmersion.restrictConormalSheafIso` and
`DCAG.ClosedImmersion.ambientPushforwardConormalIsoOfSquare` carry the unit of one
pullback-pushforward adjunction to the unit of the other. Both reduce, through
`RingedSpaceModuleAdjunction.unit_modulePullbackComp` proved below, to the mate
correspondence for `RingedSpaceModuleAdjunction.modulePullbackComp`; neither is carried out
here.

**Both of those unit-compatibility statements are now available elsewhere**, so the only thing
still missing for the generator formula of `DCAG.Immersion.pushforwardConormalIsoCotangent` is
its assembly. They are `DCAG.ClosedImmersion.restrictConormalSheafIso_comp_unit` of
`StacksFrontier/AlgebraicGeometry/Conormal/RestrictSquareUnit.lean` — with the scheme-level
restatement `DCAG.ClosedImmersion.restrictConormalSheafIso_comp_unit_scheme` next to it — and
`DCAG.ClosedImmersion.ambientPushforwardConormalIsoOfSquare_comp_unit` of
`StacksFrontier/AlgebraicGeometry/Conormal/SquareMate.lean`, whose reading on a global section is
`DCAG.ClosedImmersion.ambientPushforwardConormalIsoOfSquare_val_app_unit` of
`StacksFrontier/AlgebraicGeometry/Conormal/AffineGenerators.lean`.

A consumer that wants the affine computation of [Stacks Project, Tag 01R3] part (1) **pinned**
should not wait for that assembly: `DCAG.Conormal.affineConormalIsoCotangent` of
`library/SchemeTheory/MorphismsOfSchemes/ConormalAlgebra/AffineIdentification.lean` is the same
identification already pinned on generators, by
`DCAG.Conormal.affineConormalIsoCotangent_inv_toCotangent_canonical`, and compatible with
restriction of sections, by `DCAG.ConormalPullback.affineConormalIsoCotangent_restrict`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction 
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.ClosedImmersion DCAG.ClosedImmersion.AffineConormal
open DCAG.ClosedImmersion.IdealSheafAffine

universe u

namespace DCAG.Immersion

/-! ### The comparison of the two module structures -/

/-- **The ring-map identity behind the affine computation.** Restricting a section of `𝒪_Y` over an
affine open `V` along `i'` and then to the top open of `(i')⁻¹V` is the same as transporting it to
`Γ(Spec Γ(Y, V), ⊤)` and pulling it back along `(i' ∣_ V) ≫ isoSpec`.

Both sides are `AlgebraicGeometry.Scheme.Hom.appLE` of `i'` between the same two opens:
`AlgebraicGeometry.IsAffineOpen.isoSpec_hom_appTop` cancels the `Spec`-`Γ` adjunction isomorphism
against `AlgebraicGeometry.Scheme.Opens.topIso`, and
`AlgebraicGeometry.morphismRestrict_appTop` rewrites the restricted morphism. -/
theorem appLE_eq_ΓSpecIso_inv_comp_appTop {Z Y : Scheme.{u}} (i' : Z ⟶ Y) (V : Y.Opens)
    (hV : IsAffineOpen V) :
    i'.app V ≫ Z.presheaf.map (eqToHom (i' ⁻¹ᵁ V).ι_image_top).op =
      (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ ((i' ∣_ V) ≫ hV.isoSpec.hom).appTop := by
  rw [Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop, ← Category.assoc, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp, Scheme.Opens.topIso_inv, morphismRestrict_appTop,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_map]
  exact (Scheme.Hom.map_appLE' i' _ V.ι_image_top).symm

end DCAG.Immersion

end
