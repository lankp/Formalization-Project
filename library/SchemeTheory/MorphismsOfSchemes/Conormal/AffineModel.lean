/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/AffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The conormal sheaf of `Spec (R ⧸ I) ⟶ Spec R`

Let `R` be a commutative ring and `I ⊆ R` an ideal, and let `i : Spec (R ⧸ I) ⟶ Spec R` be the
associated closed immersion. This file computes the conormal sheaf
`𝒞 = i^* Ker(𝒪_{Spec R} ⟶ i_* 𝒪_{Spec (R ⧸ I)})` of `i`: it is the sheaf associated to the
`R ⧸ I`-module `(R ⧸ I) ⊗_R I`, and its global sections, read as an `R`-module through `i_*`, are
Mathlib's `Ideal.Cotangent I`, that is `I/I²`.

The identification is not asserted only up to an arbitrary automorphism: it is pinned by
`DCAG.ClosedImmersion.AffineConormal.conormalΓIso_unit_toOpen`, which says that the section of
the ideal sheaf determined by `x : I` goes, under the canonical map from the ideal sheaf to the
pushforward of the conormal sheaf — the unit of `i^* ⊣ i_*` — to the class `I.toCotangent x`.

This is the **affine model** of [Stacks Project, Tag 01R3] part (2), and only that. Tag 01R3 part
(2) is a statement about an arbitrary immersion `j : Z ⟶ X` of schemes and an affine open
`V ⊆ X` with `Z ∩ V = Spec (Γ(X, V) ⧸ I)`: its conclusion is about the sections of the conormal
sheaf of `j`, a sheaf on all of `Z`, over `j ⁻¹ᵁ V`. Deducing that from what is proved here needs
two comparisons that the library does not have, and neither is proved below:

* the restriction of the conormal sheaf of `j` to `j ⁻¹ᵁ V` is the conormal sheaf of the closed
  immersion `j ⁻¹ᵁ V ⟶ V` obtained by restricting a closed factorization of `j` — a base-change
  statement for `RingedSpaceModuleAdjunction.modulePullback` and
  `DCAG.ClosedImmersion.idealSheaf` along open immersions, which is also the first half of
  [Stacks Project, Tag 01R3] part (1);
* transport of the whole computation along the isomorphisms `V ≅ Spec Γ(X, V)` of
  `AlgebraicGeometry.IsAffineOpen.isoSpec` and `j ⁻¹ᵁ V ≅ Spec (Γ(X, V) ⧸ I)`.

Consequently **nothing here carries a `01R3` attribute**; the tag stays unplaced.

## Main definitions

* `DCAG.ClosedImmersion.AffineConormal.quotImmersion` is the closed immersion
  `Spec (R ⧸ I) ⟶ Spec R`.
* `DCAG.ClosedImmersion.AffineConormal.tildeIdealSheafIso` identifies `I^~` with the ideal
  sheaf of that closed immersion.
* `DCAG.ClosedImmersion.AffineConormal.conormalΓIso` identifies the global sections of the
  pushforward of the conormal sheaf with `I/I²`, as `R`-modules.

## Implementation notes

The three inputs are all already in the library, and the file is their composition.

* `DCAG.ClosedImmersion.IdealSheafAffine.exists_tilde_iso_kernel_quotUnitHom` (the affine case
  of [Stacks Project, Tag 01IN]) identifies `I^~` with the ideal sheaf. Its conclusion is stated
  for `CategoryTheory.Limits.kernel` of
  `CategoryTheory.SheafOfModules.unitToPushforwardObjUnit` of
  `AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom`, which is *definitionally*
  `DCAG.ClosedImmersion.idealSheaf` of the underlying morphism of ringed spaces; likewise
  `AlgebraicGeometry.Scheme.Modules.pullback` is definitionally
  `RingedSpaceModuleAdjunction.modulePullback` on the underlying ringed spaces. Both
  identifications hold by `rfl`, so the two vocabularies may be mixed freely in *terms* — but
  not in `rw`, see below.
* `AlgebraicGeometry.pullbackTildeIso` ([Stacks Project, Tag 01I9]) turns the pullback of `I^~`
  into the sheaf associated to `(R ⧸ I) ⊗_R I`, and
  `AlgebraicGeometry.pullbackTildeIso_hom_app_unit_toOpen` says it sends the image of `x` under
  the adjunction unit to `1 ⊗ x`. That normalization is what makes the generator formulas below
  provable rather than merely plausible.
* `TensorProduct.quotTensorEquivQuotSMul` is `(R ⧸ I) ⊗_R M ≃ₗ[R] M ⧸ I • ⊤`, which at `M = I` is
  `Ideal.Cotangent I` by definition.

Two elaboration points govern the shape of the proofs.

The target of `conormalΓIso` is a module over `R`, not over `R ⧸ I`. That is forced by the
statement being about the *pushforward* of the conormal sheaf, whose sections are `𝒪_{Spec R}`
modules, and it is also what [Stacks Project, Tag 01R3] part (2) asks for. It is fortunate: the
`R ⧸ I`-module structure on `Ideal.Cotangent I` is produced by `deriving instance`, so it is only
definitionally the one on `I ⧸ I • ⊤` that `TensorProduct.quotTensorEquivQuotSMul` lands in, and
an `R ⧸ I`-linear version of that equivalence cannot be assembled by `rw` without the
transparency flag that Mathlib's own `Ideal.Cotangent` lemmas use and this repository forbids.
Over `R` no such comparison is needed.

For the same reason the generator formulas are proved by `Eq.trans` chains over explicitly stated
intermediate equations rather than by rewriting: `AlgebraicGeometry.Scheme.Modules` carries its
own `CategoryTheory.Category` instance, so a goal mentioning
`DCAG.ClosedImmersion.conormalSheaf` — which is `CategoryTheory.SheafOfModules`-typed — under
`AlgebraicGeometry.Scheme.Modules.pushforward` is not type-correct at `implicit` transparency and
`rw` refuses to build its motive. Every step that crosses the two vocabularies is therefore
either `rfl` or a `congr(...)` congruence applied at default transparency.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01IN](https://stacks.math.columbia.edu/tag/01IN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open RingedSpaceModuleAdjunction DCAG.ClosedImmersion.IdealSheafAffine
open scoped ChangeOfRings

universe u

namespace DCAG.ClosedImmersion.AffineConormal

variable (R : CommRingCat.{u}) (I : Ideal R)

/-- The closed immersion `Spec (R ⧸ I) ⟶ Spec R` cut out by an ideal `I` of `R`. -/
abbrev quotImmersion : Spec (quotRing I) ⟶ Spec R := Spec.map (quotHom I)

end DCAG.ClosedImmersion.AffineConormal

end
