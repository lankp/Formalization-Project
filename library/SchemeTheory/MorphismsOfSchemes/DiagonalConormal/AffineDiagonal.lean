/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalConormal/AffineDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Kaehler.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The diagonal of a morphism of affine schemes, and its conormal data

[Stacks, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2) identifies the sheaf of relative
differentials of `f : X ⟶ S` with the conormal sheaf of the diagonal `Δ : X ⟶ X ×_S X`. The
affine case of that identification is Mathlib's *definition* of `KaehlerDifferential`: for
`Spec S ⟶ Spec R` the diagonal is `Spec` of the multiplication map `S ⊗[R] S ⟶ S`, the ideal
of that closed immersion is `KaehlerDifferential.ideal R S`, and `Ω[S⁄R]` is by definition its
`Ideal.Cotangent`. This file assembles the four facts that make that sentence usable: the
factorization, the closed immersion, the ideal, and — the part that fixes the *sign* — the
identification of the section `p₂^♯ b - p₁^♯ b` of [Stacks, Tag 08S2] with the element
`1 ⊗ b - b ⊗ 1` whose class is `d b`.

It also records the coborder bookkeeping that a *closed* diagonal collapses: the construction
of the conormal sheaf goes through `AlgebraicGeometry.Scheme.Hom.coborderRange`, and for a
closed immersion that open is the whole target, so the "restricted diagonal" of the tag is the
diagonal itself up to the canonical identification `↑(⊤ : X.Opens) ≅ X`.

## Main results

* `DCAG.DiagonalConormal.ker_lmulHom`: the ideal of the affine diagonal is
  `KaehlerDifferential.ideal`, by `rfl`.
* `DCAG.DiagonalConormal.kaehlerDifferential_eq_cotangent` and
  `DCAG.DiagonalConormal.toCotangent_one_tmul_sub_tmul_one`: `Ω[S⁄R]` *is* the conormal
  module `I ⧸ I²` of that ideal, and the generator `1 ⊗ b - b ⊗ 1` goes to `d b`; both by
  `rfl`.
* `DCAG.DiagonalConormal.diagonal_specMap_eq` and
  `DCAG.DiagonalConormal.isClosedImmersion_diagonal_specMap`: the diagonal of a morphism of
  affine schemes is `Spec` of the multiplication map followed by an isomorphism, hence a
  closed immersion; and `DCAG.DiagonalConormal.coborderRange_diagonal_specMap_eq_top`.

## Route

`AlgebraicGeometry.diagonal_SpecMap` is Mathlib's factorization of the affine diagonal and
`AlgebraicGeometry.pullbackSpecIso_inv_fst`, `AlgebraicGeometry.pullbackSpecIso_inv_snd`
identify the two projections after it. Those are equalities of morphisms of schemes; the
section-level statements are obtained by applying `AlgebraicGeometry.Scheme.Hom.comp_appTop`
and then `AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality`, which computes the map on global
sections of a `Spec.map`. Subtraction passes through because `Scheme.Hom.appTop` is a ring
homomorphism.

The coborder statement is `IsClosed.coborder_eq` applied to the range of a closed immersion,
which is closed by `AlgebraicGeometry.Scheme.Hom.isClosedEmbedding`; `coborderRange` is that
coborder carried into `X.Opens`, so the two sides are compared with
`TopologicalSpace.Opens.ext`.

## Vocabulary

No clause of any tag is stated here, and no `stacks` attribute is attached. This is an input to
[Stacks, Tag 08S2] and to the part (2) clauses of [Stacks, Tag 01R3].

## What is not done

* **No conormal sheaf appears.** Everything here is about the *ideal* of the affine diagonal
  and about `Ideal.Cotangent` of that ideal as a module. The identification of
  `DCAG.Conormal.conormalSheaf` of the diagonal with `Ω[S⁄R]` additionally needs the affine
  model `DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent` transported from the
  quotient presentation `Spec (A ⧸ I) ⟶ Spec A` to the surjection presentation
  `Spec.map (lmulHom R S)`; the two differ by the isomorphism of schemes induced by
  `(S ⊗[R] S) ⧸ ker (lmul') ≅ S`. That transport is recorded as missing in the
  "What is not done" section of
  `DCAG.AlgebraicGeometry.F3.Conormal.Locality`.
* **Nothing global.** No assembly of these affine identifications into a morphism of sheaves
  on an arbitrary scheme is made here.
* **No statement for a general morphism of `CommRingCat`.** The results are stated for
  `[Algebra R S]` and `Spec.map (CommRingCat.ofHom (algebraMap R S))`, which is the form
  `AlgebraicGeometry.diagonal_SpecMap` is given in. A chart of a general `f : X ⟶ S` arrives
  as a morphism of `CommRingCat`, and converting it needs `RingHom.toAlgebra` as a local
  instance.

## Universe situation

`R` and `S` lie in the same universe `u`: `AlgebraicGeometry.pullbackSpecIso` is stated for
three rings in one universe. `AlgebraicGeometry.Scheme.{u}` for the coborder results, which
carry no further universe constraint.

## Transparency gotchas

`AlgebraicGeometry.Scheme.Hom.coborderRange` takes an `IsImmersion` instance argument, so an
equation in `f` cannot be rewritten inside it: `rw [← f.liftCoborder_ι]` fails with "motive is
not type correct" because the instance in `f.liftCoborder` would have to change type with it.
`liftCoborder_comp_eq` is therefore assembled with `congrArg` and `Eq.trans` out of
`AlgebraicGeometry.Scheme.homOfLE_ι`, whose statement mentions no instance.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace

universe u

namespace DCAG.DiagonalConormal

/-! ### The multiplication map and its ideal -/

section Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The multiplication map `S ⊗[R] S ⟶ S`, `a ⊗ b ↦ a * b`, as a morphism of `CommRingCat`.
`Spec` of it is the diagonal of `Spec S ⟶ Spec R`, up to the comparison of the fibre product
with `Spec (S ⊗[R] S)`. -/
noncomputable abbrev lmulHom : CommRingCat.of (S ⊗[R] S) ⟶ CommRingCat.of S :=
  CommRingCat.ofHom (Algebra.TensorProduct.lmul' R (S := S)).toRingHom

/-- The multiplication map is surjective: `b ⊗ 1` is a preimage of `b`. -/
theorem surjective_lmulHom : Function.Surjective (ConcreteCategory.hom (lmulHom R S)) :=
  fun s => ⟨s ⊗ₜ[R] 1, by simp⟩

/-- `Spec` of the multiplication map is a closed immersion, the map being surjective. -/
instance isClosedImmersion_specMap_lmulHom : IsClosedImmersion (Spec.map (lmulHom R S)) :=
  IsClosedImmersion.spec_of_surjective _ (surjective_lmulHom R S)

/-- **The ideal of the affine diagonal is the Kähler ideal.** `KaehlerDifferential.ideal` is
*defined* as the kernel of the multiplication map, so this holds by `rfl`; it is recorded
because the geometric side names the ideal as a kernel and the differentials side names it as
`KaehlerDifferential.ideal`. -/
theorem ker_lmulHom :
    RingHom.ker (ConcreteCategory.hom (lmulHom R S)) = KaehlerDifferential.ideal R S :=
  rfl

/-- `1 ⊗ b - b ⊗ 1` lies in the ideal of the affine diagonal. -/
theorem one_tmul_sub_tmul_one_mem_ker (b : S) :
    (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) ∈ RingHom.ker (ConcreteCategory.hom (lmulHom R S)) :=
  KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R b

/-- **The generator formula of the affine case.** The conormal class of `1 ⊗ b - b ⊗ 1` is
`d b`. `KaehlerDifferential.D` is defined by this very formula, so it holds by `rfl`; the
content is that the ideal is spelled as `RingHom.ker` of the multiplication map, which is the
spelling the geometric side produces. -/
theorem toCotangent_one_tmul_sub_tmul_one (b : S) :
    (RingHom.ker (ConcreteCategory.hom (lmulHom R S))).toCotangent
        ⟨(1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S), one_tmul_sub_tmul_one_mem_ker R S b⟩ =
      KaehlerDifferential.D R S b :=
  rfl

/-! ### The diagonal of a morphism of affine schemes -/

/-- The diagonal of `Spec S ⟶ Spec R` is `Spec` of the multiplication map followed by the
comparison of `Spec (S ⊗[R] S)` with the fibre product. This is Mathlib's
`AlgebraicGeometry.diagonal_SpecMap`, restated with the multiplication map named. -/
theorem diagonal_specMap_eq :
    pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      Spec.map (lmulHom R S) ≫ (pullbackSpecIso R S S).inv :=
  diagonal_SpecMap R S

/-- The diagonal of a morphism of affine schemes is a closed immersion: it is `Spec` of a
surjection followed by an isomorphism. -/
@[ega "IV 16.3.1" "special case"]
instance isClosedImmersion_diagonal_specMap :
    IsClosedImmersion (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  rw [diagonal_specMap_eq R S]
  infer_instance

end Affine

end DCAG.DiagonalConormal

end
