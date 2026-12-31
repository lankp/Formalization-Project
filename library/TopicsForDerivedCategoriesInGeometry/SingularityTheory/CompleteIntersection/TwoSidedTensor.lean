/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorExtend
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleCompositionUnit
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalExtension

/-!
# Extension of scalars of bimodules as a two-sided tensor product

Let `R → S` be a homomorphism of commutative algebras over a commutative ring `k`, with `R` and `S`
flat over `k`.  For `P` in `D(R ⊗[k] R)` this file identifies the derived extension of scalars of
`P` along `R ⊗[k] R → S ⊗[k] S` with
$S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$, naturally in `P` ([Lan26l, proof of
Lemma 5.2]).  Here `S` is an `(S, R)`-bimodule on the left and an `(R, S)`-bimodule on the right.

## Main definitions

* `DCAG.CompleteIntersection.twoSidedTensor`: the functor
  $P \mapsto S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$.
* `DCAG.CompleteIntersection.leftTensorIso`,
  `DCAG.CompleteIntersection.rightTensorIso`: the one-sided tensor products as extensions of
  scalars.
* `DCAG.CompleteIntersection.bimoduleExtendIsoTwoSidedTensor`: the identification.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.2.
-/

@[expose] public section

open CategoryTheory CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R S C : Type u) [CommRing k] [CommRing R] [CommRing S] [CommRing C] [Algebra k R]
  [Algebra k S] [Algebra k C] [Algebra R S] [IsScalarTower k R S]

set_option quotPrecheck false in
/-- The first inclusion `X → X ⊗[k] Y`. -/
local notation "inl" X:arg Y:arg =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `Y → X ⊗[k] Y`. -/
local notation "inr" X:arg Y:arg =>
  (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toRingHom

/-! ### The tensor product on the left -/

/-- The homomorphism `S ⊗[k] R → S`, `s ⊗ r ↦ s r`. -/
def leftAction : S ⊗[k] R →ₐ[k] S :=
  Algebra.TensorProduct.productMap (AlgHom.id k S) (IsScalarTower.toAlgHom k R S)

/-- The homomorphism `R ⊗[k] C → S ⊗[k] C` induced by `R → S`. -/
def extendLeft : R ⊗[k] C →ₐ[k] S ⊗[k] C :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (AlgHom.id k C)

/-- The homomorphism `extendLeft` is the tensor product of `R → S` and the identity of `C`. -/
lemma extendLeft_eq_map :
    extendLeft k R S C =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (AlgHom.id k C) :=
  rfl

/-- The homomorphism `S ⊗[k] R ⊗[k] C → S ⊗[k] C`, `s ⊗ r ⊗ c ↦ s r ⊗ c`. -/
def leftActionTriple : S ⊗[k] (R ⊗[k] C) →ₐ[k] S ⊗[k] C :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft (extendLeft k R S C)

/-- The homomorphism `leftAction` from `S ⊗[k] R` to `S` sends `s ⊗ r` to the product of `s` and the
image of `r`. -/
@[simp]
lemma leftAction_tmul (s : S) (r : R) : leftAction k R S (s ⊗ₜ[k] r) = s * algebraMap R S r :=
  rfl

/-- The homomorphism `extendLeft` from `R ⊗[k] C` to `S ⊗[k] C` sends `r ⊗ c` to the tensor product
of the image of `r` and `c`. -/
@[simp]
lemma extendLeft_tmul (r : R) (c : C) :
    extendLeft k R S C (r ⊗ₜ[k] c) = algebraMap R S r ⊗ₜ[k] c :=
  rfl

/-- The homomorphism `leftActionTriple` from `S ⊗[k] R ⊗[k] C` to `S ⊗[k] C` sends `s ⊗ r ⊗ c` to
`s r' ⊗ c`, with `r'` the image of `r` in `S`. -/
@[simp]
lemma leftActionTriple_tmul (s : S) (r : R) (c : C) :
    leftActionTriple k R S C (s ⊗ₜ[k] (r ⊗ₜ[k] c)) = (s * algebraMap R S r) ⊗ₜ[k] c := by
  simp [leftActionTriple]

/-- The homomorphism `x ↦ 1 ⊗ x` from `R ⊗[k] C` to `S ⊗[k] R ⊗[k] C`, followed by the
multiplication of the first two factors, is the homomorphism `R ⊗[k] C → S ⊗[k] C` that extends the
left factor. -/
lemma leftActionTriple_comp_tripleRight :
    (leftActionTriple k R S C).toRingHom.comp (tripleRight k S R C).toRingHom =
      (extendLeft k R S C).toRingHom :=
  congrArg AlgHom.toRingHom ((congrArg (leftActionTriple k R S C).comp
    (tripleRight_eq_includeRight k S R C)).trans (Algebra.TensorProduct.productMap_right _ _))

/-- The homomorphism `s ⊗ c ↦ s ⊗ 1 ⊗ c` from `S ⊗[k] C` to `S ⊗[k] R ⊗[k] C`, followed by the
multiplication of the first two factors, is the identity. -/
lemma leftActionTriple_comp_tripleOuter :
    (leftActionTriple k R S C).toRingHom.comp (tripleOuter k S R C).toRingHom = RingHom.id _ :=
  congrArg AlgHom.toRingHom (show (leftActionTriple k R S C).comp (tripleOuter k S R C) =
    AlgHom.id k _ from by ext <;> simp)

/-- The ring `S ⊗[k] C` is the pushout of `R → S` and of the inclusion of the left factor
`R → R ⊗[k] C`. -/
lemma isPushout_extendLeft :
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (inl R C))
      (CommRingCat.ofHom (inl S C)) (CommRingCat.ofHom (extendLeft k R S C).toRingHom) := by
  have h₁ : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R S) =
      CommRingCat.ofHom (algebraMap k S) :=
    CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k R S).symm
  have h₂ : CommRingCat.ofHom (inr R C) ≫ CommRingCat.ofHom (extendLeft k R S C).toRingHom =
      CommRingCat.ofHom (inr S C) :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom (show (extendLeft k R S C).comp
      (Algebra.TensorProduct.includeRight) = Algebra.TensorProduct.includeRight from by
        ext; simp))
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap k R))
    (v₁₁ := CommRingCat.ofHom (algebraMap k C)) (h₂₁ := CommRingCat.ofHom (inr R C)) ?_ ?_
      (CommRingCat.isPushout_tensorProduct k R C)
  · rw [h₁, h₂]
    exact CommRingCat.isPushout_tensorProduct k S C
  · exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp)

/-- The ring `S ⊗[k] C` is the pushout of `S ⊗[k] R → S` and `S ⊗[k] R → S ⊗[k] R ⊗[k] C`. -/
lemma isPushout_leftActionTriple :
    IsPushout (CommRingCat.ofHom (leftAction k R S).toRingHom)
      (CommRingCat.ofHom (tripleLeft k S R C).toRingHom) (CommRingCat.ofHom (inl S C))
      (CommRingCat.ofHom (leftActionTriple k R S C).toRingHom) := by
  have h₁ : CommRingCat.ofHom (inr S R) ≫ CommRingCat.ofHom (leftAction k R S).toRingHom =
      CommRingCat.ofHom (algebraMap R S) :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp)
  have h₂ : CommRingCat.ofHom (tripleRight k S R C).toRingHom ≫
      CommRingCat.ofHom (leftActionTriple k R S C).toRingHom =
        CommRingCat.ofHom (extendLeft k R S C).toRingHom :=
    CommRingCat.hom_ext (leftActionTriple_comp_tripleRight k R S C)
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (inr S R)) (v₁₁ := CommRingCat.ofHom (inl R C))
    (h₂₁ := CommRingCat.ofHom (tripleRight k S R C).toRingHom) ?_ ?_
      (isPushout_tripleTensor k S R C).flip
  · rw [h₁, h₂]
    exact isPushout_extendLeft k R S C
  · refine CommRingCat.hom_ext (congrArg AlgHom.toRingHom (show
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := C)).comp
        (leftAction k R S) = (leftActionTriple k R S C).comp (tripleLeft k S R C) from ?_))
    ext <;> simp

/-- The `(S, R)`-bimodule `S`, in degree `0` of `D(S ⊗[k] R)`. -/
def leftBimodule : DerivedCategory (ModuleCat.{u} (S ⊗[k] R)) :=
  DerivedCategory.Q.obj (retractComplex (leftAction k R S).toRingHom)

/-- **The tensor product on the left.** For `C` flat over `k`, the functor
$P \mapsto S \otimes^{\mathbf L}_R P$ from `D(R ⊗[k] C)` to `D(S ⊗[k] C)` is the derived extension
of scalars. -/
def leftTensorIso [Module.Flat k C] :
    (bimoduleComposition k S R C).obj (leftBimodule k R S) ≅
      (totalDerivedExtensionScalars.{u, u, u} (extendLeft k R S C).toRingHom).functor :=
  derivedBimoduleCompExtendIso (leftActionTriple_comp_tripleRight k R S C)
    (leftActionTriple_comp_tripleOuter k R S C)
    (extendRetractComplexIso (isPushout_leftActionTriple k R S C))
    ((extendRetractComplexIso_hom_f_mk (isPushout_leftActionTriple k R S C) 1).trans
      (congrArg (singleMk (ρ := (ModuleCat.restrictScalars.{u, u, u}
        (leftActionTriple k R S C).toRingHom).obj (ModuleCat.of (S ⊗[k] C) (S ⊗[k] C))))
          (map_one (inl S C))))
    ((totalDerivedExtensionScalars.{u, u, u} _).isIso_comparison_app_of_flat
      (flat_tripleLeft k S R C) _)

/-! ### The tensor product on the right -/

/-- The homomorphism `R ⊗[k] S → S`, `r ⊗ s ↦ r s`. -/
def rightAction : R ⊗[k] S →ₐ[k] S :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k R S) (AlgHom.id k S)

/-- The homomorphism `C ⊗[k] R → C ⊗[k] S` induced by `R → S`. -/
def extendRight : C ⊗[k] R →ₐ[k] C ⊗[k] S :=
  Algebra.TensorProduct.map (AlgHom.id k C) (IsScalarTower.toAlgHom k R S)

/-- The homomorphism `extendRight` is the tensor product of the identity of `C` and `R → S`. -/
lemma extendRight_eq_map :
    extendRight k R S C =
      Algebra.TensorProduct.map (AlgHom.id k C) (IsScalarTower.toAlgHom k R S) :=
  rfl

/-- The homomorphism `C ⊗[k] R ⊗[k] S → C ⊗[k] S`, `c ⊗ r ⊗ s ↦ c ⊗ r s`. -/
def rightActionTriple : C ⊗[k] (R ⊗[k] S) →ₐ[k] C ⊗[k] S :=
  Algebra.TensorProduct.map (AlgHom.id k C) (rightAction k R S)

/-- The homomorphism `rightAction` from `R ⊗[k] S` to `S` sends `r ⊗ s` to the product of the image
of `r` and `s`. -/
@[simp]
lemma rightAction_tmul (r : R) (s : S) : rightAction k R S (r ⊗ₜ[k] s) = algebraMap R S r * s :=
  rfl

/-- The homomorphism `extendRight` from `C ⊗[k] R` to `C ⊗[k] S` sends `c ⊗ r` to the tensor product
of `c` and the image of `r`. -/
@[simp]
lemma extendRight_tmul (c : C) (r : R) :
    extendRight k R S C (c ⊗ₜ[k] r) = c ⊗ₜ[k] algebraMap R S r :=
  rfl

/-- The homomorphism `rightActionTriple` from `C ⊗[k] R ⊗[k] S` to `C ⊗[k] S` is the identity on `C`
and the multiplication `R ⊗[k] S → S` on the last two factors. -/
@[simp]
lemma rightActionTriple_tmul (c : C) (x : R ⊗[k] S) :
    rightActionTriple k R S C (c ⊗ₜ[k] x) = c ⊗ₜ[k] rightAction k R S x :=
  rfl

/-- The homomorphism `c ⊗ r ↦ c ⊗ r ⊗ 1` from `C ⊗[k] R` to `C ⊗[k] R ⊗[k] S`, followed by the
multiplication of the last two factors, is the homomorphism `C ⊗[k] R → C ⊗[k] S` that extends the
right factor. -/
lemma rightActionTriple_comp_tripleLeft :
    (rightActionTriple k R S C).toRingHom.comp (tripleLeft k C R S).toRingHom =
      (extendRight k R S C).toRingHom :=
  congrArg AlgHom.toRingHom (show (rightActionTriple k R S C).comp (tripleLeft k C R S) =
    extendRight k R S C from by
      ext <;> simp)

/-- The homomorphism `c ⊗ s ↦ c ⊗ 1 ⊗ s` from `C ⊗[k] S` to `C ⊗[k] R ⊗[k] S`, followed by the
multiplication of the last two factors, is the identity. -/
lemma rightActionTriple_comp_tripleOuter :
    (rightActionTriple k R S C).toRingHom.comp (tripleOuter k C R S).toRingHom = RingHom.id _ :=
  congrArg AlgHom.toRingHom (show (rightActionTriple k R S C).comp (tripleOuter k C R S) =
    AlgHom.id k _ from by ext <;> simp)

/-- The ring `C ⊗[k] S` is the pushout of `R ⊗[k] S → S` and `R ⊗[k] S → C ⊗[k] R ⊗[k] S`. -/
lemma isPushout_rightActionTriple :
    IsPushout (CommRingCat.ofHom (rightAction k R S).toRingHom)
      (CommRingCat.ofHom (tripleRight k C R S).toRingHom) (CommRingCat.ofHom (inr C S))
      (CommRingCat.ofHom (rightActionTriple k R S C).toRingHom) := by
  rw [tripleRight_eq_includeRight]
  have h₁ : CommRingCat.ofHom (algebraMap k (R ⊗[k] S)) ≫
      CommRingCat.ofHom (rightAction k R S).toRingHom = CommRingCat.ofHom (algebraMap k S) :=
    CommRingCat.hom_ext (RingHom.ext fun c ↦ (rightAction k R S).commutes c)
  have h₂ : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k)) ≫
      CommRingCat.ofHom (rightActionTriple k R S C).toRingHom =
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k)) :=
    CommRingCat.hom_ext (RingHom.ext fun c ↦ by simp)
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap k (R ⊗[k] S)))
    (v₁₁ := CommRingCat.ofHom (algebraMap k C))
    (h₂₁ := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := C)
      (B := R ⊗[k] S))) ?_ ?_ (CommRingCat.isPushout_tensorProduct k C (R ⊗[k] S)).flip
  · rw [h₁, h₂]
    exact (CommRingCat.isPushout_tensorProduct k C S).flip
  · exact CommRingCat.hom_ext (RingHom.ext fun z ↦ by simp)

/-- The `(R, S)`-bimodule `S`, in degree `0` of `D(R ⊗[k] S)`. -/
def rightBimodule : DerivedCategory (ModuleCat.{u} (R ⊗[k] S)) :=
  DerivedCategory.Q.obj (retractComplex (rightAction k R S).toRingHom)

/-- **The tensor product on the right.** For `C` flat over `k`, the functor
$P \mapsto P \otimes^{\mathbf L}_R S$ from `D(C ⊗[k] R)` to `D(C ⊗[k] S)` is the derived extension
of scalars. -/
def rightTensorIso [Module.Flat k C] :
    (bimoduleComposition k C R S).flip.obj (rightBimodule k R S) ≅
      (totalDerivedExtensionScalars.{u, u, u} (extendRight k R S C).toRingHom).functor :=
  ((flipFunctor _ _ _).mapIso (derivedBimoduleCompCommIso (tripleOuter k C R S).toRingHom
      (tripleLeft k C R S).toRingHom (tripleRight k C R S).toRingHom)).app (rightBimodule k R S) ≪≫
    derivedBimoduleCompExtendIso (rightActionTriple_comp_tripleLeft k R S C)
      (rightActionTriple_comp_tripleOuter k R S C)
      (extendRetractComplexIso (isPushout_rightActionTriple k R S C))
      ((extendRetractComplexIso_hom_f_mk (isPushout_rightActionTriple k R S C) 1).trans
        (congrArg (singleMk (ρ := (ModuleCat.restrictScalars.{u, u, u}
          (rightActionTriple k R S C).toRingHom).obj (ModuleCat.of (C ⊗[k] S) (C ⊗[k] S))))
            (map_one (inr C S))))
      ((totalDerivedExtensionScalars.{u, u, u} _).isIso_comparison_app_of_flat
        (flat_tripleRight k C R S) _)

/-! ### The two-sided tensor product -/

/-- The functor $P \mapsto S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$ from
`D(R ⊗[k] R)` to `D(S ⊗[k] S)`. -/
def twoSidedTensor : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
    DerivedCategory (ModuleCat.{u} (S ⊗[k] S)) :=
  (bimoduleComposition k S R R).obj (leftBimodule k R S) ⋙
    (bimoduleComposition k S R S).flip.obj (rightBimodule k R S)

/-- The homomorphism `R ⊗[k] R → S ⊗[k] S` is the extension of the left factor to `S`, followed by
the extension of the right factor to `S`. -/
lemma extendRight_comp_extendLeft :
    (extendRight k R S S).toRingHom.comp (extendLeft k R S R).toRingHom = tensorSquareMap k R S :=
  congrArg AlgHom.toRingHom (show (extendRight k R S S).comp (extendLeft k R S R) =
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (IsScalarTower.toAlgHom k R S) from by
      ext <;> simp)

/-- **The extension of scalars of bimodules as a two-sided tensor product.**  For `R` and `S` flat
over `k` and `P` in `D(R ⊗[k] R)`, the derived extension of scalars of `P` along
`R ⊗[k] R → S ⊗[k] S` is $S \otimes^{\mathbf L}_R P \otimes^{\mathbf L}_R S$, naturally in `P`. -/
def bimoduleExtendIsoTwoSidedTensor [Module.Flat k R] [Module.Flat k S] :
    bimoduleExtend k R S ≅ twoSidedTensor k R S :=
  eqToIso (congrArg (fun f ↦ (totalDerivedExtensionScalars.{u, u, u} f).functor)
      (extendRight_comp_extendLeft k R S).symm) ≪≫
    (DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso
      (extendLeft k R S R).toRingHom (extendRight k R S S).toRingHom).symm ≪≫
    Functor.isoWhiskerRight (leftTensorIso k R S R).symm _ ≪≫
    Functor.isoWhiskerLeft _ (rightTensorIso k R S S).symm

end DCAG.CompleteIntersection
