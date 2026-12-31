/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/ScalarEquivalenceDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse

/-!
# The derived tensor product along an isomorphism of the base ring

Let `e : R ≃+* S` be an isomorphism of commutative rings. Restriction of scalars along `e` is the
equivalence of abelian categories `ModuleCat.restrictScalarsEquivalenceOfRingEquiv e : ModuleCat.{u}
S ≌ ModuleCat.{u} R`, and it carries the tensor product of `S`-modules to the tensor product of
`R`-modules. This file gives the comparison of *derived* tensor products,

`E(x ⊗^𝐋_S y) ≅ E x ⊗^𝐋_R E y`,

as an isomorphism of bifunctors on the unbounded derived categories, where `E` is restriction of
scalars.

The derived tensor product is `CochainComplex.KFlatBifunctor.derivedBifunctor
(MonoidalCategory.curriedTensor (ModuleCat _))`: it is computed by the total tensor complex of
K-flat complexes ([Stacks, Tag 06YU]). `CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso`
identifies it with the tensor product of the monoidal structure of `D(R)`.

## Main definitions

* `CochainComplex.KFlatBifunctor.restrictScalarsCurriedTensorIso`: the comparison
  `E(M ⊗_S N) ≅ E M ⊗_R E N` for modules.
* `CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorIso`: the comparison of derived
  tensor products, as an isomorphism of bifunctors on the derived categories.
* `CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorObjIso`: the same comparison at a
  pair of objects.

## Main results

* `CochainComplex.KFlatBifunctor.restrictScalarsCurriedTensorIso_naturality_left` and
  `restrictScalarsCurriedTensorIso_naturality_right`: the comparison for modules is natural in each
  variable.

## Implementation notes

The comparison is `CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence`. It needs the
comparison for modules, `CochainComplex.DerivedTensor.restrictScalarsTensorIso`, its two naturality
squares, which are checked on pure tensors, and K-flat resolutions over both rings. It needs no
compatibility with the associator, the unitors or the braiding. The bifunctors
`CochainComplex.DerivedTensor.moduleTensor R` and `MonoidalCategory.curriedTensor (ModuleCat.{u} R)`
are equal by definition.

The rings and the modules are in one universe, as Mathlib's monoidal structure on `ModuleCat` needs.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.KFlatBifunctor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The inverse of the equivalence of `ModuleCat.restrictScalarsEquivalenceOfRingEquiv` is
restriction of scalars along `e.symm`, hence additive. Mathlib records this for the functor
but not for the inverse, and instance search does not unfold the equivalence. -/
instance restrictScalarsEquivalenceOfRingEquiv_inverse_additive (e : R ≃+* S) :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} e).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars _).Additive

/-! ### The abelian comparison -/

/-- **Restriction of scalars along a ring isomorphism commutes with the tensor product**, in
the `MonoidalCategory.curriedTensor` spelling: `E(M ⊗_S N) ≅ E M ⊗_R E N`.

This is `CochainComplex.DerivedTensor.restrictScalarsTensorIso`, read backwards. At module
universe equal to the ring universe `CochainComplex.DerivedTensor.moduleTensor R` and
`MonoidalCategory.curriedTensor (ModuleCat.{u} R)` are definitionally the same bifunctor, so
no comparison of the two spellings intervenes. -/
def restrictScalarsCurriedTensorIso (e : R ≃+* S) (M N : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars e.toRingHom).obj
        (((MonoidalCategory.curriedTensor (ModuleCat.{u} S)).obj M).obj N) ≅
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} R)).obj
          ((ModuleCat.restrictScalars e.toRingHom).obj M)).obj
        ((ModuleCat.restrictScalars e.toRingHom).obj N) :=
  (CochainComplex.DerivedTensor.restrictScalarsTensorIso.{u, u} e M N).symm

/-- A commuting square of isomorphisms transposes to one of their inverses. Stated over an
abstract category, so that it applies by `exact` to a goal in which the two spellings of a
tensor product are not interchangeable at reducible transparency. -/
private theorem comp_inv_eq_inv_comp_of_square {C : Type*} [Category C] {X Y X' Y' : C}
    (i : X ≅ Y) (i' : X' ≅ Y') {A : Y ⟶ Y'} {B : X ⟶ X'}
    (h : i.hom ≫ A = B ≫ i'.hom) : A ≫ i'.inv = i.inv ≫ B := by
  rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The abelian comparison is natural in the first variable.** This is the hypothesis `hε₁`
of `CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence`. -/
theorem restrictScalarsCurriedTensorIso_naturality_left (e : R ≃+* S)
    {M M' : ModuleCat.{u} S} (f : M ⟶ M') (N : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars e.toRingHom).map
          (((MonoidalCategory.curriedTensor (ModuleCat.{u} S)).map f).app N) ≫
        (restrictScalarsCurriedTensorIso e M' N).hom =
      (restrictScalarsCurriedTensorIso e M N).hom ≫
        ((MonoidalCategory.curriedTensor (ModuleCat.{u} R)).map
            ((ModuleCat.restrictScalars e.toRingHom).map f)).app
          ((ModuleCat.restrictScalars e.toRingHom).obj N) :=
  comp_inv_eq_inv_comp_of_square _ _ (by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl)

/-- **The abelian comparison is natural in the second variable.** This is the hypothesis `hε₂`
of `CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence`. -/
theorem restrictScalarsCurriedTensorIso_naturality_right (e : R ≃+* S)
    (M : ModuleCat.{u} S) {N N' : ModuleCat.{u} S} (g : N ⟶ N') :
    (ModuleCat.restrictScalars e.toRingHom).map
          (((MonoidalCategory.curriedTensor (ModuleCat.{u} S)).obj M).map g) ≫
        (restrictScalarsCurriedTensorIso e M N').hom =
      (restrictScalarsCurriedTensorIso e M N).hom ≫
        ((MonoidalCategory.curriedTensor (ModuleCat.{u} R)).obj
            ((ModuleCat.restrictScalars e.toRingHom).obj M)).map
          ((ModuleCat.restrictScalars e.toRingHom).map g) :=
  comp_inv_eq_inv_comp_of_square _ _ (by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl)

/-! ### The derived comparison -/

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- **The derived tensor product commutes with restriction of scalars along a ring
isomorphism**, as an isomorphism of bifunctors on the derived categories:

`E(x ⊗^𝐋_S y) ≅ E x ⊗^𝐋_R E y`

on arbitrary objects of `D(S)`, natural in both variables.

This is `CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence` at
`ModuleCat.restrictScalarsEquivalenceOfRingEquiv e`, with
`CochainComplex.KFlatBifunctor.restrictScalarsCurriedTensorIso` for the abelian comparison. -/
def restrictScalarsDerivedTensorIso (e : R ≃+* S) :
    derivedTransportSource (MonoidalCategory.curriedTensor (ModuleCat.{u} S))
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor ≅
      derivedTransportTarget (MonoidalCategory.curriedTensor (ModuleCat.{u} R))
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor :=
  derivedTransportIsoOfEquivalence (MonoidalCategory.curriedTensor (ModuleCat.{u} S))
    (MonoidalCategory.curriedTensor (ModuleCat.{u} R))
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e)
    (restrictScalarsCurriedTensorIso e)
    (fun f N => restrictScalarsCurriedTensorIso_naturality_left e f N)
    (fun M {_ _} g => restrictScalarsCurriedTensorIso_naturality_right e M g)

/-- **The derived tensor product commutes with restriction of scalars along a ring
isomorphism**, at a pair of objects of the derived category: `E(x ⊗^𝐋_S y) ≅ E x ⊗^𝐋_R E y`,
read off `CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorIso`. -/
def restrictScalarsDerivedTensorObjIso (e : R ≃+* S)
    (x y : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.mapDerivedCategory.obj
        (((derivedBifunctor (MonoidalCategory.curriedTensor (ModuleCat.{u} S))).obj x).obj y) ≅
      ((derivedBifunctor (MonoidalCategory.curriedTensor (ModuleCat.{u} R))).obj
            ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.mapDerivedCategory.obj
              x)).obj
        ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.mapDerivedCategory.obj y) :=
  derivedTransportObjIsoOfEquivalence (MonoidalCategory.curriedTensor (ModuleCat.{u} S))
    (MonoidalCategory.curriedTensor (ModuleCat.{u} R))
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e)
    (restrictScalarsCurriedTensorIso e)
    (fun f N => restrictScalarsCurriedTensorIso_naturality_left e f N)
    (fun M {_ _} g => restrictScalarsCurriedTensorIso_naturality_right e M g) x y

end Derived

end CochainComplex.KFlatBifunctor

end
