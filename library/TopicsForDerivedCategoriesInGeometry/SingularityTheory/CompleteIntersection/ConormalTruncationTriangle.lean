/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHom.Defs

/-!
# The truncation triangle of $\mathcal T_{R/A}$

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  The object
$\mathcal T_{R/A}$ of `D(R ⊗[k] R)` has no positive cohomology, $H^0 \cong R$ and
$H^{-1} \cong I / I^2$, so the truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$ for the
canonical t-structure is a distinguished triangle
$$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \xrightarrow{\theta_{R/A}} (I / I^2)[2]$$
([Lan26l, Remark 4.3]).

The triangle and the morphism $\theta_{R/A}$ are defined in
`SingularityTheory.CompleteIntersection.ConormalConnectingHom.Defs`; this file has the statements
that
characterize them.

## Main results

* `DCAG.CompleteIntersection.conormalTruncationTriangle_distinguished`.
* `DCAG.CompleteIntersection.conormalConnectingHom_eq`: the morphism $\theta_{R/A}$ is the
  third morphism of the triangle.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

public section

open CategoryTheory Pretriangulated

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DerivedCategory

open DerivedCategory.TStructure (t)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)
  [Module.Projective k P.Ring]

/-- The isomorphism of $H^0(\tau^{\geq -1} \mathcal T_{R/A})$ with the diagonal bimodule `R` is that
of $H^0(\mathcal T_{R/A})$, by the identification of the two cohomologies. -/
lemma truncGEHomologyZeroIso_hom :
    (truncGEHomologyZeroIso P).hom =
      (homologyTruncGEIso (diagonalBaseChange P) (-1) 0 (by lia)).inv ≫
        (diagonalBaseChangeHomologyZeroIso P).hom :=
  rfl

/-- For a presentation `A → R` with `A` projective over `k`, the isomorphisms from `H⁰` of
`R ⊗ᴸ_A R` and of its truncation in degrees at least `-1` to the diagonal bimodule `R` are
compatible with the projection to the truncation. -/
@[reassoc (attr := simp)]
lemma map_truncGEπ_comp_truncGEHomologyZeroIso_hom :
    (homologyFunctor _ 0).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫
      (truncGEHomologyZeroIso P).hom = (diagonalBaseChangeHomologyZeroIso P).hom := by
  rw [truncGEHomologyZeroIso_hom, ← homologyTruncGEIso_hom _ _ _ (by lia), Iso.hom_inv_id_assoc]

variable [Module.Projective k R]

/-- The isomorphism of $H^{-1}(\tau^{\geq -1} \mathcal T_{R/A})$ with $I / I^2$ is that of
$H^{-1}(\mathcal T_{R/A})$, by the identification of the two cohomologies. -/
lemma truncGEHomologyNegOneIso_hom :
    (truncGEHomologyNegOneIso P).hom =
      (homologyTruncGEIso (diagonalBaseChange P) (-1) (-1) le_rfl).inv ≫
        (diagonalBaseChangeHomologyNegOneIso P).hom :=
  rfl

/-- For a presentation `A → R` with `A` and `R` projective over `k`, the isomorphisms from `H⁻¹` of
`R ⊗ᴸ_A R` and of its truncation in degrees at least `-1` to `I / I ^ 2` are compatible with the
projection to the truncation. -/
@[reassoc (attr := simp)]
lemma map_truncGEπ_comp_truncGEHomologyNegOneIso_hom :
    (homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫
      (truncGEHomologyNegOneIso P).hom = (diagonalBaseChangeHomologyNegOneIso P).hom := by
  rw [truncGEHomologyNegOneIso_hom, ← homologyTruncGEIso_hom _ _ _ le_rfl, Iso.hom_inv_id_assoc]

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The conormal module `I / I ^ 2`, as a complex of diagonal bimodules, is in degrees `≤ 0`. -/
instance instIsLEConormalBimodule : (conormalBimodule P).IsLE 0 :=
  inferInstanceAs (((singleFunctor _ 0).obj _).IsLE 0)

/-- The truncation triangle of $\tau^{\geq -1} \mathcal T_{R/A}$ is distinguished. -/
lemma conormalTruncationTriangle_distinguished :
    conormalTruncationTriangle P ∈ distTriang _ :=
  twoStepTriangle_distinguished _ _ _

/-- The morphism $\theta_{R/A}$ is the connecting morphism of $\tau^{\geq -1} \mathcal T_{R/A}$. -/
lemma conormalConnectingHom_eq_twoStepConnectingHom :
    conormalConnectingHom P = twoStepConnectingHom (diagonalBaseChangeTruncGE P)
      (truncGEHomologyZeroIso P) (truncGEHomologyNegOneIso P) :=
  rfl

/-- The morphism $\theta_{R/A}$ is the third morphism of the truncation triangle, followed by the
identification of $(I / I^2)[1][1]$ with $(I / I^2)[2]$. -/
lemma conormalConnectingHom_eq :
    conormalConnectingHom P = (conormalTruncationTriangle P).mor₃ ≫
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} (R ⊗[k] R)))
        (1 : ℤ) 1 2 (by lia)).inv.app _ :=
  rfl

/-- For `A` and `R` projective over `k` and an `R`-linear form `ν` on `I / I ^ 2`, the morphism of
the derived category given by the class `conormalExtClass P ν` is the composite of
`θ_{R/A} : R ⟶ (I / I ^ 2)⟦2⟧` with the shift of `ν`. -/
@[simp]
lemma conormalExtClass_hom (ν : P.Cotangent →ₗ[R] R) :
    (conormalExtClass P ν).hom =
      conormalConnectingHom P ≫ ((diagonalRestrict k R).map (ModuleCat.ofHom ν))⟦(2 : ℤ)⟧' :=
  Abelian.Ext.homEquiv.apply_symm_apply _

end DCAG.CompleteIntersection
