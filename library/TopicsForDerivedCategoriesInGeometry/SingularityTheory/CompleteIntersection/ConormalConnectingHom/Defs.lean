/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Regular.RegularSequence
public import Preliminaries.DerivedCategories.Functors.TwoStepTriangleExactFunctor
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSquareMap

/-!
# The morphism $\theta_{R/A}$: definitions

The definitions on which the statements of [Lan26l, Remark 4.3 and Lemmas 4.4 to 4.6] rest.  Let
`A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  The object
$\mathcal T_{R/A}$ of `D(R ⊗[k] R)` has no positive cohomology, $H^0 \cong R$ and
$H^{-1} \cong I / I^2$, so the truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$ for the
canonical t-structure is a distinguished triangle
$$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R
\xrightarrow{\theta_{R/A}} (I / I^2)[2].$$

## Main definitions

In the namespace `DCAG.CompleteIntersection`, with the names of the theorems on each:

* `diagonalBaseChangeTruncGE`: the object $\tau^{\geq -1} \mathcal T_{R/A}$.
* `truncGEHomologyZeroIso`: the isomorphism $H^0(\tau^{\geq -1} \mathcal T_{R/A}) \cong R$, which is
  `diagonalBaseChangeHomologyZeroIso` (`map_truncGEπ_comp_truncGEHomologyZeroIso_hom`).
* `truncGEHomologyNegOneIso`: the isomorphism
  $H^{-1}(\tau^{\geq -1} \mathcal T_{R/A}) \cong I / I^2$, which is
  `diagonalBaseChangeHomologyNegOneIso` (`map_truncGEπ_comp_truncGEHomologyNegOneIso_hom`); it
  sends the class of the cycle $1 \otimes i \otimes 1$ to the class of `i`
  (`cotangentToHomology_mk`).
* `conormalBimodule`: the conormal module `I / I ^ 2` as a diagonal bimodule, in degree `0`.
* `conormalTruncationTriangle`: the truncation triangle.  It is distinguished
  (`conormalTruncationTriangle_distinguished`), and its first two morphisms induce the two
  isomorphisms above (`DerivedCategory.homologyFunctor_map_twoStepTriangle_mor₁`,
  `DerivedCategory.homologyFunctor_map_twoStepTriangle_mor₂`).
* `conormalConnectingHom`: the morphism $\theta_{R/A} : R \to (I / I^2)[2]$, the third morphism of
  the triangle (`conormalConnectingHom_eq`).
* `conormalExtClass`: the element $\nu[2] \circ \theta_{R/A}$ of
  $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ of an `R`-linear map `ν : I / I ^ 2 → R`
  (`conormalExtClass_hom`).
* `conormalBimoduleMap`: the natural map $I / I^2 \to J / J^2$ of a morphism of extensions of `R`.
* `diagonalSquareMap`, `conormalBimoduleSquareMap`: a homomorphism `q : S → R` and the natural map
  $I' / (I')^2 \to I / I^2$ of a morphism of extensions over it, as morphisms of `D(S ⊗[k] S)`.

## Implementation notes

Projective dimension, tensor powers and weakly regular sequences are imported for the statements of
Remark 4.3 and Theorem 4.7 in `preprints/Spaces/Lan26l.lean`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3 and Lemma 4.4.
-/

@[expose] public section

open CategoryTheory Pretriangulated

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DerivedCategory

open DerivedCategory.TStructure (t)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Triangle

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The truncation $\tau^{\geq -1} \mathcal T_{R/A}$ for the canonical t-structure of
`D(R ⊗[k] R)`.  This is an abbreviation, so that the statements about truncations apply to
it. -/
abbrev diagonalBaseChangeTruncGE : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (t.truncGE (-1)).obj (diagonalBaseChange P)

variable [Module.Projective k P.Ring]

/-- The cohomology in degree zero of $\tau^{\geq -1} \mathcal T_{R/A}$ is the diagonal bimodule
`R`. -/
def truncGEHomologyZeroIso :
    (homologyFunctor _ 0).obj (diagonalBaseChangeTruncGE P) ≅ diagonalModule k R :=
  (homologyTruncGEIso (diagonalBaseChange P) (-1) 0 (by lia)).symm ≪≫
    diagonalBaseChangeHomologyZeroIso P

variable [Module.Projective k R]

/-- The conormal module `I / I ^ 2` as a diagonal bimodule, in degree zero of `D(R ⊗[k] R)`. -/
def conormalBimodule : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (diagonalRestrict k R).obj (ModuleCat.of R P.Cotangent)

/-- The cohomology in degree `-1` of $\tau^{\geq -1} \mathcal T_{R/A}$ is the conormal module
`I / I ^ 2`, a diagonal bimodule. -/
def truncGEHomologyNegOneIso :
    (homologyFunctor _ (-1)).obj (diagonalBaseChangeTruncGE P) ≅
      (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
        (ModuleCat.of R P.Cotangent) :=
  (homologyTruncGEIso (diagonalBaseChange P) (-1) (-1) le_rfl).symm ≪≫
    diagonalBaseChangeHomologyNegOneIso P

/-- **Remark 4.3** (`rmk:bar_notation`), the truncation triangle
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \to (I / I^2)[1][1]$ of `D(R ⊗[k] R)`.

Source statement: "Since $\mathcal{T}_{R/A}$ has no positive cohomology, the standard truncation
triangle gives a connecting morphism $\theta_{R/A}$ in $D(R\otimes_k R)$:
$(I/I^2)[1]\to\tau^{\geq -1}\mathcal{T}_{R/A}\to R\xrightarrow{\theta_{R/A}}(I/I^2)[2]$."

The last vertex is written $(I / I^2)[1][1]$; `conormalConnectingHom` is $\theta_{R/A}$ with target
$(I / I^2)[2]$.
Here `k` is a commutative ring and `A`, `R` are projective over `k`, which holds over a field. -/
@[paper Lan26l "rmk:bar_notation" "(truncation triangle)"]
def conormalTruncationTriangle : Triangle (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :=
  twoStepTriangle (diagonalBaseChangeTruncGE P) (truncGEHomologyZeroIso P)
    (truncGEHomologyNegOneIso P)

/-- **Remark 4.3** (`rmk:bar_notation`), the morphism $\theta_{R/A}$: the connecting morphism
$\theta_{R/A} : R \to (I / I^2)[2]$ of the truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$,
in `D(R ⊗[k] R)`.

Source statement: "Since $\mathcal{T}_{R/A}$ has no positive cohomology, the standard truncation
triangle gives a connecting morphism $\theta_{R/A}$ in $D(R\otimes_k R)$: […]."  The displayed
triangle is `conormalTruncationTriangle`. -/
@[paper Lan26l "rmk:bar_notation" "(connecting morphism)"]
def conormalConnectingHom : diagonal k R ⟶ (conormalBimodule P)⟦(2 : ℤ)⟧ :=
  twoStepConnectingHom (diagonalBaseChangeTruncGE P) (truncGEHomologyZeroIso P)
    (truncGEHomologyNegOneIso P)

/-- **Remark 4.3** (`rmk:bar_notation`), the extension classes: for an `R`-linear map
`ν : I / I ^ 2 → R`, the element $\nu[2] \circ \theta_{R/A}$ of
$\operatorname{Ext}^2_{R \otimes_k R}(R, R)$.

Source statement: "As both $I/I^2$ and $R$ have diagonal $R$-bimodule structures, every $R$-linear
morphism $\nu\colon I/I^2\to R$ is a morphism of $R\otimes_k R$-modules.  Consequently,
$\nu[2]\circ\theta_{R/A}$ yields an element of $\operatorname{Ext}^2_{R\otimes_k R}(R,R)$." -/
@[paper Lan26l "rmk:bar_notation" "(extension class)"]
def conormalExtClass (ν : P.Cotangent →ₗ[R] R) :
    Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2 :=
  Abelian.Ext.homEquiv.symm
    (conormalConnectingHom P ≫ ((diagonalRestrict k R).map (ModuleCat.ofHom ν))⟦(2 : ℤ)⟧')

end Triangle

section Base

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P P' : Algebra.Extension.{u} k R} (g : P.Hom P')
  [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k R]

/-- The natural map $I / I^2 \to J / J^2$ of a morphism of extensions, as a morphism of
diagonal bimodules in `D(R ⊗[k] R)`. -/
def conormalBimoduleMap : conormalBimodule P ⟶ conormalBimodule P' :=
  (diagonalRestrict k R).map (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g))

end Base

section Target

/-- The homomorphism `q : S → R`, as a morphism `S ⟶ R` of `D(S ⊗[k] S)` between diagonal
bimodules, where `R` is regarded as an object of `D(S ⊗[k] S)` by restriction of scalars. -/
def diagonalSquareMap (k S R : Type u) [CommRing k] [CommRing S] [CommRing R] [Algebra k S]
    [Algebra k R] [Algebra S R] [IsScalarTower k S R] :
    diagonal k S ⟶ (tensorRestrict k S R).mapDerivedCategory.obj (diagonal k R) :=
  (tensorRestrict k S R).singleToMapSingle (diagonalModuleMap (IsScalarTower.toAlgHom k S R)) 0

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]
  {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')
  [Module.Projective k P.Ring] [Module.Projective k P'.Ring]
  [Module.Projective k S] [Module.Projective k R]

/-- The natural map $\iota : I' / (I')^2 \to I / I^2$ of a morphism of extensions over `S → R`, as
a morphism of `D(S ⊗[k] S)` between diagonal bimodules, where the target is regarded as an object
of `D(S ⊗[k] S)` by restriction of scalars. -/
def conormalBimoduleSquareMap :
    conormalBimodule P ⟶ (tensorRestrict k S R).mapDerivedCategory.obj (conormalBimodule P') :=
  (tensorRestrict k S R).singleToMapSingle (conormalSquareMap g) 0

end Target

end DCAG.CompleteIntersection
