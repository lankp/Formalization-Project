/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.ConormalTruncationTriangle
public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.ExactFunctorProjective
public import FourierMukai.Tags.Attribute

/-!
# The truncation triangle splits after forgetting one action

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras with kernel `I`,
with `A` and `R` projective over `k`.  The truncation triangle
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \to (I / I^2)[2]$ of `D(R ⊗[k] R)` splits
after forgetting either of the two actions of `R`, because $\operatorname{Ext}^2_R(R, I / I^2) = 0$:
[Lan26l, Remark 4.3].

## Main results

* `FourierMukai.CompleteIntersection.restrictScalars_map_conormalConnectingHom`: the morphism
  $\theta_{R/A}$ becomes zero.
* `FourierMukai.CompleteIntersection.subsingleton_ext_two_cotangent`:
  $\operatorname{Ext}^2_R(R, I / I^2) = 0$.
* `FourierMukai.CompleteIntersection.exists_section_conormalTruncationTriangle`: the triangle
  splits.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory Pretriangulated DerivedCategory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- A homomorphism `i : R → R ⊗[k] R` which is a section of the multiplication, such as one of the
two inclusions, makes the diagonal bimodule the `R`-module `R`. -/
def diagonalModuleRestrictIso (i : R →ₐ[k] R ⊗[k] R)
    (hi : (Algebra.TensorProduct.lmul' k (S := R)).comp i = AlgHom.id k R) :
    (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).obj (diagonalModule k R) ≅
      ModuleCat.of R R :=
  LinearEquiv.toModuleIso (X₂ := ModuleCat.of R R)
    (AddEquiv.toLinearEquiv
      (M := (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).obj (diagonalModule k R))
      (diagonalModuleEquiv k R) fun r m ↦
        (diagonalModuleEquiv_smul (i r) m).trans
          (congrArg (· * diagonalModuleEquiv k R m) (DFunLike.congr_fun hi r)))

variable (P : Algebra.Extension.{u} k R) [Module.Projective k P.Ring] [Module.Projective k R]
  (i : R →ₐ[k] R ⊗[k] R) (hi : (Algebra.TensorProduct.lmul' k (S := R)).comp i = AlgHom.id k R)

omit [Module.Projective k R] in
include hi in
/-- A morphism of `D(R ⊗[k] R)` from the diagonal bimodule to a complex with cohomology in degrees
`≤ n`, where `n < 0`, becomes zero after forgetting one of the two actions of `R`. -/
lemma restrictScalars_map_eq_zero_of_isLE {n : ℤ} (hn : n < 0)
    {Y : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))} [Y.IsLE n] (f : diagonal k R ⟶ Y) :
    (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory.map f = 0 := by
  have : Projective ((ModuleCat.restrictScalars.{u, u, u} i.toRingHom).obj (diagonalModule k R)) :=
    .of_iso (diagonalModuleRestrictIso i hi).symm inferInstance
  exact Functor.mapDerivedCategory_map_eq_zero_of_projective _ hn f

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- **Remark 4.3** (`rmk:bar_notation`), the vanishing behind the splitting:
$\operatorname{Ext}^2_R(R, I / I^2) = 0$, because the `R`-module `R` is projective.

Source statement: "Since $\operatorname{Ext}^2_R(R,I/I^2)=0$, \eqref{eq:truncation_triangle} splits
after forgetting either of the two $R$-actions."  The splitting is
`exists_section_conormalTruncationTriangle`. -/
@[paper Lan26l "rmk:bar_notation" "(vanishing of Ext)"]
theorem subsingleton_ext_two_cotangent :
    Subsingleton (Abelian.Ext (ModuleCat.of R R) (ModuleCat.of R P.Cotangent) 2) :=
  ⟨fun x y ↦ (Abelian.Ext.eq_zero_of_projective x).trans
    (Abelian.Ext.eq_zero_of_projective y).symm⟩

include hi in
/-- The morphism $\theta_{R/A} : R \to (I / I^2)[2]$ becomes zero after forgetting one of the two
actions of `R`. -/
theorem restrictScalars_map_conormalConnectingHom :
    (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory.map
      (conormalConnectingHom P) = 0 := by
  have : (conormalBimodule P).IsLE 0 :=
    inferInstanceAs (((singleFunctor _ 0).obj _).IsLE 0)
  have : ((conormalBimodule P)⟦(2 : ℤ)⟧).IsLE (-2) :=
    TStructure.t.isLE_shift _ 0 2 (-2) (by lia)
  exact restrictScalars_map_eq_zero_of_isLE i hi (by lia : (-2 : ℤ) < 0) _

include hi in
/-- **Remark 4.3** (`rmk:bar_notation`), splitting: after forgetting either of the two actions of
`R`, the truncation triangle
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \to (I / I^2)[2]$ splits, that is, its
second morphism has a section.

Source statement: "Since $\operatorname{Ext}^2_R(R,I/I^2)=0$, \eqref{eq:truncation_triangle} splits
after forgetting either of the two $R$-actions."

Forgetting an action is restriction of scalars along a homomorphism of `k`-algebras
`i : R → R ⊗[k] R` whose composite with the multiplication is the identity;
`exists_section_conormalTruncationTriangle_includeLeft` and `…_includeRight` are the cases of the
two inclusions.  Here `k` is a commutative ring and `A`, `R` are projective over `k`, which holds
over a field. -/
@[paper Lan26l "rmk:bar_notation" "(splitting)"]
theorem exists_section_conormalTruncationTriangle :
    ∃ s : (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory.obj (diagonal k R) ⟶
        (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory.obj
          (diagonalBaseChangeTruncGE P),
      s ≫ (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory.map
        (conormalTruncationTriangle P).mor₂ = 𝟙 _ := by
  let D := (ModuleCat.restrictScalars.{u, u, u} i.toRingHom).mapDerivedCategory
  let T := conormalTruncationTriangle P
  have : (conormalBimodule P).IsLE 0 :=
    inferInstanceAs (((singleFunctor _ 0).obj _).IsLE 0)
  have : ((conormalBimodule P)⟦(1 : ℤ)⟧).IsLE (-1) :=
    TStructure.t.isLE_shift _ 0 1 (-1) (by lia)
  have : ((conormalBimodule P)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧).IsLE (-2) :=
    TStructure.t.isLE_shift _ (-1) 1 (-2) (by lia)
  have h₃ : D.map T.mor₃ = 0 :=
    restrictScalars_map_eq_zero_of_isLE (Y := (conormalBimodule P)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) i hi
      (by lia : (-2 : ℤ) < 0) _
  have hT := D.map_distinguished T (conormalTruncationTriangle_distinguished P)
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 _)
    ((congrArg (fun w ↦ 𝟙 _ ≫ w ≫ (D.commShiftIso (1 : ℤ)).hom.app _) h₃).trans (by simp))
  exact ⟨s, hs.symm⟩

/-- The truncation triangle splits as a triangle of complexes of `R`-modules through the first
factor. -/
lemma exists_section_conormalTruncationTriangle_includeLeft :
    ∃ s, s ≫ (ModuleCat.restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory.map (conormalTruncationTriangle P).mor₂ = 𝟙 _ :=
  exists_section_conormalTruncationTriangle P _ (by ext; simp)

/-- The truncation triangle splits as a triangle of complexes of `R`-modules through the second
factor. -/
lemma exists_section_conormalTruncationTriangle_includeRight :
    ∃ s, s ≫ (ModuleCat.restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeRight (R := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory.map (conormalTruncationTriangle P).mor₂ = 𝟙 _ :=
  exists_section_conormalTruncationTriangle P _ (by ext; simp)

end FourierMukai.CompleteIntersection
