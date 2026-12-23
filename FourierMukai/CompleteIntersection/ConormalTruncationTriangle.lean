/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DiagonalBaseChangeConormal
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.TwoStepTriangle
import FourierMukai.Tags.Attribute
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# The truncation triangle of $\mathcal T_{R/A}$

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  The object
$\mathcal T_{R/A}$ of `D(R ⊗[k] R)` has no positive cohomology, $H^0 \cong R$ and
$H^{-1} \cong I / I^2$, so the truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$ for the
canonical t-structure is a distinguished triangle
$$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \xrightarrow{\theta_{R/A}} (I / I^2)[2]$$
([Lan26l, Remark 4.3]).

## Main definitions

* `FourierMukai.CompleteIntersection.diagonalBaseChangeTruncGE`: the object
  $\tau^{\geq -1} \mathcal T_{R/A}$.
* `FourierMukai.CompleteIntersection.conormalTruncationTriangle`: the truncation triangle.
* `FourierMukai.CompleteIntersection.conormalConnectingHom`: the morphism
  $\theta_{R/A} : R \to (I / I^2)[2]$.
* `FourierMukai.CompleteIntersection.conormalExtClass`: the element $\nu[2] \circ \theta_{R/A}$
  of $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ of an `R`-linear map `ν : I / I ^ 2 → R`.

## Main results

* `FourierMukai.CompleteIntersection.conormalTruncationTriangle_distinguished`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

open CategoryTheory Pretriangulated

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

open ModuleCat DerivedCategory

open DerivedCategory.TStructure (t)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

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

@[reassoc (attr := simp)]
lemma map_truncGEπ_comp_truncGEHomologyZeroIso_hom :
    (homologyFunctor _ 0).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫
      (truncGEHomologyZeroIso P).hom = (diagonalBaseChangeHomologyZeroIso P).hom :=
  (homologyTruncGEIso (diagonalBaseChange P) (-1) 0 (by lia)).hom_inv_id_assoc _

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

@[reassoc (attr := simp)]
lemma map_truncGEπ_comp_truncGEHomologyNegOneIso_hom :
    (homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫
      (truncGEHomologyNegOneIso P).hom = (diagonalBaseChangeHomologyNegOneIso P).hom :=
  (homologyTruncGEIso (diagonalBaseChange P) (-1) (-1) le_rfl).hom_inv_id_assoc _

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

/-- The truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$ is distinguished. -/
lemma conormalTruncationTriangle_distinguished :
    conormalTruncationTriangle P ∈ distTriang _ :=
  twoStepTriangle_distinguished _ _ _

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

/-- The morphism $\theta_{R/A}$ is the third morphism of the truncation triangle, followed by the
identification of $(I / I^2)[1][1]$ with $(I / I^2)[2]$. -/
lemma conormalConnectingHom_eq :
    conormalConnectingHom P = (conormalTruncationTriangle P).mor₃ ≫
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} (R ⊗[k] R)))
        (1 : ℤ) 1 2 (by lia)).inv.app _ :=
  rfl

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

@[simp]
lemma conormalExtClass_hom (ν : P.Cotangent →ₗ[R] R) :
    (conormalExtClass P ν).hom =
      conormalConnectingHom P ≫ ((diagonalRestrict k R).map (ModuleCat.ofHom ν))⟦(2 : ℤ)⟧' :=
  Abelian.Ext.homEquiv.apply_symm_apply _

end FourierMukai.CompleteIntersection
