/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/RelativeSpecCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Faithful
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Full
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# Affine morphisms are the relative spectra of quasi-coherent algebras

A morphism of schemes `f : X ⟶ S` is affine exactly when it is, over `S`, the structure
morphism of the relative spectrum of a quasi-coherent sheaf of `𝒪_S`-algebras. For an affine
morphism that algebra can be taken to be the pushforward `f_* 𝒪_X` of the structure sheaf, and
the resulting comparison `X ⟶ Spec_S(f_* 𝒪_X)` is an isomorphism over `S`.

## Main definitions

* `AlgebraicGeometry.toRelativeSpecOfAlgebraIso` and
  `AlgebraicGeometry.fromRelativeSpecOfAlgebraIso`: the two comparison morphisms between the
  source of an affine morphism and the relative spectrum of an algebra sheaf identified with
  `f_* 𝒪_X`, and `AlgebraicGeometry.relativeSpecOverIsoOfAlgebraIso` the isomorphism they form.
* `AlgebraicGeometry.relativeSpecMapOfAlgebraHom`: **the morphism `Spec_S(B) ⟶ Spec_S(A)` over
  `S` induced by a morphism `A ⟶ B` of quasi-coherent algebra sheaves**, the relative spectrum
  being contravariant in the algebra.

## Main results

* `AlgebraicGeometry.pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso` and
  `AlgebraicGeometry.pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso`: the algebra maps the
  two comparison morphisms induce are the ones they were built from.
* `AlgebraicGeometry.pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom`: likewise for the
  morphism of relative spectra attached to a morphism of algebras.

## Implementation notes

The relative spectrum of a quasi-coherent algebra sheaf `A` is
`DCAG.AffineAlgebraEquivalence.relativeSpec A`, with structure morphism
`DCAG.AffineAlgebraEquivalence.relativeSpecToBase A`; quasi-coherence of `A` is a typeclass
argument of both, so it is bound before the relative spectrum is named in the statements below.

**The comparison morphism is exhibited, not chosen.** It is
`DCAG.AffineAlgebraEquivalence.overHomOfAlgebraHom` of the algebra map
`(Spec_S A ⟶ S)_* 𝒪 ≅ A ≅ f_* 𝒪_X`, which glues the morphisms of affine schemes that algebra
map gives over the affine opens of `S`; its inverse is the same construction applied to the
inverse algebra map. Fullness of the pushforward functor on the schemes affine over `S` would
also produce a comparison morphism, but only through `CategoryTheory.Functor.preimage`, which
is `Exists.choose` of the surjectivity of `CategoryTheory.Functor.map`: that route proves the
comparison exists without naming it, so the isomorphism of a diagram built from it would be
data defined by `Classical.choice`. The two morphisms are mutually inverse because the algebra
maps they induce are, together with faithfulness
(`DCAG.AffineAlgebraEquivalence.eq_of_pushforwardAlgebraMap_eq`), and
`DCAG.AffineAlgebraEquivalence.pushforwardAlgebraIso` is the identification of the
pushed-forward structure sheaf of a relative spectrum with the algebra it is built from.

## References

* [Stacks Project, Tag 01S8](https://stacks.math.columbia.edu/tag/01S8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.AffineAlgebraEquivalence
open DCAG.RelativeSpec (AlgebraSheaf)

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### The comparison morphisms, exhibited -/

section Comparison

variable (f : X ⟶ S) [IsAffineHom f] (A : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent A]
  (e : pushforwardAlgebra f ≅ A)

/-- The structure morphism of `CategoryTheory.Over.mk h` is affine when `h` is. Instance search
does not unfold `CategoryTheory.Over.mk`, so the two constructions below could not otherwise
name `DCAG.AffineAlgebraEquivalence.overHomOfAlgebraHom`. -/
instance isAffineHom_over_mk_hom {T : Scheme.{u}} (h : T ⟶ S) [IsAffineHom h] :
    IsAffineHom (Over.mk h).hom :=
  inferInstanceAs (IsAffineHom h)

/-- **The comparison morphism `X ⟶ Spec_S(A)` over `S`** attached to an identification
`e : f_* 𝒪_X ≅ A` of the pushforward of the structure sheaf with a quasi-coherent algebra sheaf:
the morphism obtained by gluing, over the affine opens of `S`, the maps of affine schemes that
the algebra map `(Spec_S A ⟶ S)_* 𝒪 ≅ A ≅ f_* 𝒪_X` gives on sections. -/
@[ega "II 5.1.6"]
def toRelativeSpecOfAlgebraIso : Over.mk f ⟶ Over.mk (relativeSpecToBase A) :=
  overHomOfAlgebraHom ((pushforwardAlgebraIso A).hom ≫ e.inv)

/-- **The comparison morphism `Spec_S(A) ⟶ X` over `S`** attached to an identification
`e : f_* 𝒪_X ≅ A`: the morphism glued from the inverse algebra map
`f_* 𝒪_X ≅ A ≅ (Spec_S A ⟶ S)_* 𝒪`. -/
def fromRelativeSpecOfAlgebraIso : Over.mk (relativeSpecToBase A) ⟶ Over.mk f :=
  overHomOfAlgebraHom (e.hom ≫ (pushforwardAlgebraIso A).inv)

omit [IsAffineHom f] in
/-- The defining property of `AlgebraicGeometry.toRelativeSpecOfAlgebraIso`: the canonical map
it induces on pushed-forward structure sheaves is the given algebra map. -/
theorem pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso :
    pushforwardAlgebraMap (toRelativeSpecOfAlgebraIso f A e) =
      (pushforwardAlgebraIso A).hom ≫ e.inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

/-- The defining property of `AlgebraicGeometry.fromRelativeSpecOfAlgebraIso`: the canonical map
it induces on pushed-forward structure sheaves is the inverse algebra map. -/
theorem pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso :
    pushforwardAlgebraMap (fromRelativeSpecOfAlgebraIso f A e) =
      e.hom ≫ (pushforwardAlgebraIso A).inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

/-- **The source of an affine morphism `f : X ⟶ S` is, over `S`, the relative spectrum of any
quasi-coherent sheaf of `𝒪_S`-algebras identified with `f_* 𝒪_X`**, by the two comparison
morphisms above: they are mutually inverse because the algebra maps they induce are, and a
morphism over `S` into a scheme affine over `S` is determined by that algebra map. -/
@[sga "3 III 0.1.7" "(a)"]
def relativeSpecOverIsoOfAlgebraIso : Over.mk f ≅ Over.mk (relativeSpecToBase A) where
  hom := toRelativeSpecOfAlgebraIso f A e
  inv := fromRelativeSpecOfAlgebraIso f A e
  hom_inv_id := eq_of_pushforwardAlgebraMap_eq (by
    rw [pushforwardAlgebraMap_comp, pushforwardAlgebraMap_id,
      pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso,
      pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id])
  inv_hom_id := eq_of_pushforwardAlgebraMap_eq (by
    rw [pushforwardAlgebraMap_comp, pushforwardAlgebraMap_id,
      pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso,
      pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id])

end Comparison

/-! ### Contravariant functoriality of the relative spectrum in the algebra -/

section AlgebraFunctoriality

variable (A B : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent A]
  [AlgebraSheaf.IsQuasicoherent B] (φ : A ⟶ B)

/-- **The morphism of relative spectra `Spec_S(B) ⟶ Spec_S(A)` over `S` induced by a morphism
`φ : A ⟶ B` of quasi-coherent `𝒪_S`-algebras.** The relative spectrum is contravariant in the
algebra: the morphism is glued, over the affine opens of `S`, out of the algebra map
`(Spec_S A ⟶ S)_* 𝒪 ≅ A ⟶ B ≅ (Spec_S B ⟶ S)_* 𝒪`, so it is exhibited and not chosen. -/
@[ega "II 8.5.1" "special case"]
def relativeSpecMapOfAlgebraHom : Over.mk (relativeSpecToBase B) ⟶ Over.mk (relativeSpecToBase A) :=
  overHomOfAlgebraHom ((pushforwardAlgebraIso A).hom ≫ φ ≫ (pushforwardAlgebraIso B).inv)

/-- The defining property of `AlgebraicGeometry.relativeSpecMapOfAlgebraHom`: the canonical map
it induces on pushed-forward structure sheaves is the given algebra map, read through the two
identifications of `DCAG.AffineAlgebraEquivalence.pushforwardAlgebraIso`. -/
theorem pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom :
    pushforwardAlgebraMap (relativeSpecMapOfAlgebraHom A B φ) =
      (pushforwardAlgebraIso A).hom ≫ φ ≫ (pushforwardAlgebraIso B).inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

end AlgebraFunctoriality

end AlgebraicGeometry
