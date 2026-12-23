/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DiagonalBaseChangeMap
import FourierMukai.Tags.Attribute

/-!
# The derived tensor product of a quotient with itself and the bar complex

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring`, with `A` and `R` projective over `k`.  The
two-sided bar resolution of `A` tensored over its right `A`-action with `R` is a resolution of `R`
by projective left `A`-modules, and tensoring it over the left `A`-action with `R` gives the complex
which computes $\mathcal T_{R/A}$.  Hence the object of `D(R)` underlying $\mathcal T_{R/A}$, with
`R` acting through the first factor, is $R \otimes^{\mathbf L}_A R$ ([Lan26l, Remark 4.3]).

## Main definitions

* `FourierMukai.CompleteIntersection.extendExtensionBarIso`: the bar resolution of `R` tensored over
  `A` with `R` is the complex computing $\mathcal T_{R/A}$.
* `FourierMukai.CompleteIntersection.diagonalBaseChangeRestrictIso`: the isomorphism of `D(R)`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

open ModuleCat CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "ι₁" => (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)

set_option quotPrecheck false in
/-- The first inclusion `A → A ⊗[k] R`. -/
local notation "j₁" => (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)

/-- For an `A ⊗[k] A`-module `X`, the `R`-modules `R ⊗[A] ((A ⊗[k] R) ⊗[A ⊗[k] A] X)` and
`(R ⊗[k] R) ⊗[A ⊗[k] A] X`, with `R` acting through the first factor, are isomorphic, naturally in
`X`. -/
def extendScalarsExtensionIso :
    (extendScalars.{u, u, u} (extensionTensorRight P) ⋙ restrictScalars.{u, u, u} j₁) ⋙
        extendScalars.{u, u, u} (algebraMap P.Ring R) ≅
      extendScalars.{u, u, u} (extensionTensorMap P) ⋙ restrictScalars.{u, u, u} ι₁ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (extendScalarsBaseChangeIso j₁ (algebraMap P.Ring R)
      (extensionTensorLeft P) ι₁
        (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendScalarsComp' (extensionTensorLeft_comp_extensionTensorRight P)) _

variable [Module.Projective k P.Ring] [Module.Projective k R]

/-- The bar resolution of `R` by projective `A`-modules tensored over `A` with `R` is the tensored
bar complex computing $\mathcal T_{R/A}$, as a complex of `R`-modules through the first factor. -/
def extendExtensionBarIso :
    ((extendScalars.{u, u, u} (algebraMap P.Ring R)).mapHomologicalComplex _).obj
        (extensionBarResolutionRestrict P).complex ≅
      ((restrictScalars.{u, u, u} ι₁).mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
          (diagonalBarResolution k P.Ring).complex) :=
  (NatIso.mapHomologicalComplex (extendScalarsExtensionIso P) (ComplexShape.down ℕ)).app
    (diagonalBarResolution k P.Ring).complex

/-- **Remark 4.3** (`rmk:bar_notation`), the derived tensor product of `R` with itself: the object
of `D(R)` underlying $\mathcal T_{R/A}$, with `R` acting through the first factor, is $R
\otimes^{\mathbf L}_A R$, the derived extension of scalars along `A → R` of the `A`-module `R`.

Source statement: "In particular, $R\otimes_A^{\mathbf{L}}R$ is realized in $D(R\otimes_k R)$ by
this complex, and for every $n\geq 0$ there is an isomorphism
$H^{-n}(\mathcal{T}_{R/A})\cong\operatorname{Tor}^A_n(R,R)$ of $R\otimes_k R$-modules."

This is the first clause; the second is `diagonalBaseChangeHomologyIsoTor_hom_tmul_smul`.  The
isomorphism is the printed one: the two-sided bar resolution of `A` tensored over its right
`A`-action with `R` is a resolution of `R` by projective `A`-modules, which computes $R
\otimes^{\mathbf L}_A R$, and tensoring it over the left `A`-action with `R` gives the complex which
computes $\mathcal T_{R/A}$ (`extendExtensionBarIso`).  Here `k` is a commutative ring over which
`A` and `R` are projective, for example a field. -/
@[paper Lan26l "rmk:bar_notation" "(derived self-tensor product)"]
def diagonalBaseChangeRestrictIso :
    (restrictScalars.{u, u, u} ι₁).mapDerivedCategory.obj (diagonalBaseChange P) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R)) :=
  let L := totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)
  let G := restrictScalars.{u, u, u} ι₁
  let e := ComplexShape.embeddingDownNat
  G.mapDerivedCategory.mapIso (diagonalBaseChangeIsoExtend P) ≪≫
    G.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.mapHomologicalComplexExtendIso G _ e).symm ≪≫
      (e.extendFunctor _).mapIso (extendExtensionBarIso P).symm ≪≫
      HomologicalComplex.mapHomologicalComplexExtendIso
        (extendScalars.{u, u, u} (algebraMap P.Ring R)) _ e) ≪≫
    (derivedExtensionComparisonIso (algebraMap P.Ring R)
      ((extensionBarResolutionRestrict P).complex.extend e)).symm ≪≫
    L.functor.mapIso (projectiveResolutionIsoSingle (extensionBarResolutionRestrict P) ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (extensionModuleRestrictIso P))

end FourierMukai.CompleteIntersection
