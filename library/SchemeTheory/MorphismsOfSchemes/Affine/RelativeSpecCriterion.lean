/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/RelativeSpecCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Faithful
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Full
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# Affine morphisms are relative spectra

An affine morphism `f : X ⟶ S` is, over `S`, the relative spectrum of the quasi-coherent
`𝒪_S`-algebra `f_* 𝒪_X`. The relative spectrum is a contravariant functor of the algebra.

## Main definitions

* `AlgebraicGeometry.relativeSpecOverIsoOfAlgebraIso`: the isomorphism `X ≅ Spec_S(A)` over `S`
  given by an isomorphism `f_* 𝒪_X ≅ A`; its two directions are
  `AlgebraicGeometry.toRelativeSpecOfAlgebraIso` and
  `AlgebraicGeometry.fromRelativeSpecOfAlgebraIso`.
* `AlgebraicGeometry.relativeSpecMapOfAlgebraHom`: the morphism `Spec_S(B) ⟶ Spec_S(A)` over `S`
  given by a morphism `A ⟶ B` of quasi-coherent algebras.

## Main results

* `AlgebraicGeometry.pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso`,
  `AlgebraicGeometry.pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso`,
  `AlgebraicGeometry.pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom`: the maps of algebras that
  these morphisms induce are the given ones.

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

/-! ### The comparison morphisms -/

section Comparison

variable (f : X ⟶ S) [IsAffineHom f] (A : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent A]
  (e : pushforwardAlgebra f ≅ A)

/-- The structure morphism of `CategoryTheory.Over.mk h` is affine when `h` is. -/
instance isAffineHom_over_mk_hom {T : Scheme.{u}} (h : T ⟶ S) [IsAffineHom h] :
    IsAffineHom (Over.mk h).hom :=
  inferInstanceAs (IsAffineHom h)

/-- The morphism `X ⟶ Spec_S(A)` over `S` given by an isomorphism `e : f_* 𝒪_X ≅ A` of
quasi-coherent algebras. -/
@[ega "II 5.1.6"]
def toRelativeSpecOfAlgebraIso : Over.mk f ⟶ Over.mk (relativeSpecToBase A) :=
  overHomOfAlgebraHom ((pushforwardAlgebraIso A).hom ≫ e.inv)

/-- The morphism `Spec_S(A) ⟶ X` over `S` given by an isomorphism `e : f_* 𝒪_X ≅ A` of
quasi-coherent algebras. -/
def fromRelativeSpecOfAlgebraIso : Over.mk (relativeSpecToBase A) ⟶ Over.mk f :=
  overHomOfAlgebraHom (e.hom ≫ (pushforwardAlgebraIso A).inv)

omit [IsAffineHom f] in
/-- The map of algebras that `X ⟶ Spec_S(A)` induces is
`(Spec_S A ⟶ S)_* 𝒪 ≅ A ≅ f_* 𝒪_X`. -/
theorem pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso :
    pushforwardAlgebraMap (toRelativeSpecOfAlgebraIso f A e) =
      (pushforwardAlgebraIso A).hom ≫ e.inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

/-- The map of algebras that `Spec_S(A) ⟶ X` induces is
`f_* 𝒪_X ≅ A ≅ (Spec_S A ⟶ S)_* 𝒪`. -/
theorem pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso :
    pushforwardAlgebraMap (fromRelativeSpecOfAlgebraIso f A e) =
      e.hom ≫ (pushforwardAlgebraIso A).inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

/-- The source of an affine morphism `f : X ⟶ S` is, over `S`, the relative spectrum of every
quasi-coherent sheaf of `𝒪_S`-algebras isomorphic to `f_* 𝒪_X`. -/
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

/-- The morphism `Spec_S(B) ⟶ Spec_S(A)` over `S` given by a morphism `φ : A ⟶ B` of quasi-coherent
`𝒪_S`-algebras. -/
@[ega "II 8.5.1" "special case"]
def relativeSpecMapOfAlgebraHom : Over.mk (relativeSpecToBase B) ⟶ Over.mk (relativeSpecToBase A) :=
  overHomOfAlgebraHom ((pushforwardAlgebraIso A).hom ≫ φ ≫ (pushforwardAlgebraIso B).inv)

/-- The map of algebras that `Spec_S(B) ⟶ Spec_S(A)` induces is
`(Spec_S A ⟶ S)_* 𝒪 ≅ A ⟶ B ≅ (Spec_S B ⟶ S)_* 𝒪`. -/
theorem pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom :
    pushforwardAlgebraMap (relativeSpecMapOfAlgebraHom A B φ) =
      (pushforwardAlgebraIso A).hom ≫ φ ≫ (pushforwardAlgebraIso B).inv :=
  pushforwardAlgebraMap_overHomOfAlgebraHom _

end AlgebraFunctoriality

end AlgebraicGeometry
