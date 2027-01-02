/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelUnit
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Skyscraper

/-!
# The integral transform of the residue field of a closed point

Let $a \colon X \to S$ and $b \colon Y \to S$ be morphisms of schemes with $b$ flat, $E$ a complex
on $X \times_S Y$ and $i \colon Z \to X$ a closed immersion, with base change
$i' \colon Z \times_S Y \to X \times_S Y$. Then
$\Phi_E(Ri_*\mathcal{O}_Z) \cong R(p_2 \circ i')_*L(i')^*E$. Over a field $k$ and for the inclusion
of a closed point $z$ of a scheme locally of finite type, $p_2 \circ i'$ is finite, and it is an
isomorphism if $k$ is algebraically closed.

## Main definitions

* `DCAG.FieldKernels.integralTransformPushforwardUnitIso`: the isomorphism for a closed
  immersion.
* `DCAG.FieldKernels.integralTransformSkyscraperIso`: the isomorphism for a closed point.
* `DCAG.FieldKernels.integralTransformSkyscraperIsoFibre`: over an algebraically closed
  field, $\Phi_E(R(\iota_z)_*\mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong L(\iota_z')^*E$.

## Main results

* `DCAG.FieldKernels.isFinite_baseChangeInclusion_snd`: $p_2 \circ i'$ is finite.
* `DCAG.FieldKernels.isIso_baseChangeInclusion_snd`: it is an isomorphism over an
  algebraically closed field.

## References

* [Stacks, Tags 01TF, 08IB, 0B55, 0E23]
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.EtaleFrobenius (derivedStructureSheaf)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward

universe u

noncomputable section

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

section General

variable {S X Y Z : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) (i : Z ⟶ X)

/-- The base change $i'$ is compatible with the first projections: $p_1 i' = i p_1$. -/
@[reassoc (attr := simp)]
theorem baseChangeInclusion_fst :
    baseChangeInclusion a b i ≫ pullback.fst a b = pullback.fst (i ≫ a) b ≫ i :=
  pullback.lift_fst _ _ _

/-- The base change $i'$ is compatible with the second projections: $p_2 i' = p_2$. -/
@[reassoc (attr := simp)]
theorem baseChangeInclusion_snd :
    baseChangeInclusion a b i ≫ pullback.snd a b = pullback.snd (i ≫ a) b := by
  simp [baseChangeInclusion]

/-- The square with sides $i'$, the first projections and $i$ is cartesian. -/
theorem isPullback_baseChangeInclusion :
    IsPullback (baseChangeInclusion a b i) (pullback.fst (i ≫ a) b) (pullback.fst a b) i := by
  refine IsPullback.of_right ?_ (baseChangeInclusion_fst a b i) (IsPullback.of_hasPullback a b).flip
  rw [baseChangeInclusion_snd]
  exact (IsPullback.of_hasPullback (i ≫ a) b).flip

instance isClosedImmersion_baseChangeInclusion [IsClosedImmersion i] :
    IsClosedImmersion (baseChangeInclusion a b i) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_baseChangeInclusion a b i).flip inferInstance

instance isOpenImmersion_baseChangeInclusion [IsOpenImmersion i] :
    IsOpenImmersion (baseChangeInclusion a b i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_baseChangeInclusion a b i).flip inferInstance

/-- For a closed immersion $i \colon Z \to X$ and $b$ flat, the isomorphism
$\Phi_E(Ri_*\mathcal{O}_Z) \cong R(p_2 \circ i')_*L(i')^*E$: base change along the flat morphism
$p_1$ and the projection formula for the closed immersion $i'$ ([Stacks, Tags 0E23, 0B55]). -/
def integralTransformPushforwardUnitIso [Flat b] [IsClosedImmersion i]
    (E : DerivedCategory (pullback a b).Modules) :
    (fourierMukai a b E).obj ((derivedPushforward i).obj (derivedStructureSheaf Z)) ≅
      (derivedPushforward (baseChangeInclusion a b i ≫ pullback.snd a b)).obj
        ((derivedPullback (baseChangeInclusion a b i)).obj E) :=
  (fourierMukaiPushforward a b).mapIso
      ((fourierMukaiTensor a b E).mapIso
          ((DCAG.Cohomology.ClosedImmersionBaseChange.derivedBaseChangeSquareIso
              (isPullback_baseChangeInclusion a b i)
              (torIndependent_of_flat_right _ _)).app _ ≪≫
            (derivedPushforward (baseChangeInclusion a b i)).mapIso
              (DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackUnitIso
                (pullback.fst (i ≫ a) b).toLRSHom.toShHom)) ≪≫
        structPushforwardTensorIso (baseChangeInclusion a b i) E) ≪≫
    (derivedPushforwardCompIso (baseChangeInclusion a b i).toLRSHom.toShHom
        (pullback.snd a b).toLRSHom.toShHom).app _

end General

section Point

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType a]

/-- **Lemma 3.4 (first claim)** (`lem:transform-of-point`).

Source statement: "Then $p_2 \circ \iota_z^\prime$ is finite, and there exists an isomorphism
$\Phi_E(\mathbf{R}(\iota_z)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong \mathbf{R}(p_2
\circ \iota_z^\prime)_\ast \mathbf{L}(\iota_z^\prime)^\ast E$."

For a closed point $z$ of a scheme $X$ locally of finite type over a field $k$, the projection
from $\operatorname{Spec}(\kappa(z)) \times_k Y$ to $Y$ is finite. -/
@[paper Lan26n "lem:transform-of-point" "(first claim)"]
theorem isFinite_baseChangeInclusion_snd {z : X} (hz : IsClosed ({z} : Set X)) :
    IsFinite (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) := by
  have := LocallyOfFiniteType.jacobsonSpace a
  have := isClosed_singleton_iff_isClosedImmersion.1 hz
  have : IsFinite (X.fromSpecResidueField z ≫ a) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  rw [baseChangeInclusion_snd]
  infer_instance

/-- **Lemma 3.4 (last claim)** (`lem:transform-of-point`).

Source statement: "If $k$ is algebraically closed, then $p_2 \circ \iota_z^\prime$ is an
isomorphism."

If $k$ is algebraically closed, the projection from
$\operatorname{Spec}(\kappa(z)) \times_k Y$ to $Y$ is an isomorphism. -/
@[paper Lan26n "lem:transform-of-point" "(last claim)"]
theorem isIso_baseChangeInclusion_snd [IsAlgClosed k] {z : X} (hz : IsClosed ({z} : Set X)) :
    IsIso (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) := by
  have : IsIso (X.fromSpecResidueField z ≫ a) := by
    rw [← SpecMap_residueFieldIsoBase_inv a z hz]
    infer_instance
  rw [baseChangeInclusion_snd]
  infer_instance

/-- **Lemma 3.4 (second claim)** (`lem:transform-of-point`).

Source statement: "Then $p_2 \circ \iota_z^\prime$ is finite, and there exists an isomorphism
$\Phi_E(\mathbf{R}(\iota_z)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong \mathbf{R}(p_2
\circ \iota_z^\prime)_\ast \mathbf{L}(\iota_z^\prime)^\ast E$."

**The transform of a closed point.** For a closed point $z$ of $X$ with inclusion
$\iota_z \colon \operatorname{Spec}(\kappa(z)) \to X$ and its base change $\iota_z'$ along $p_1$,
the isomorphism $\Phi_E(R(\iota_z)_*\mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong
R(p_2 \circ \iota_z')_*L(\iota_z')^*E$. -/
@[paper Lan26n "lem:transform-of-point" "(second claim)"]
def integralTransformSkyscraperIso {z : X} (hz : IsClosed ({z} : Set X))
    (E : DerivedCategory (pullback a b).Modules) :
    (fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (derivedPushforward (baseChangeInclusion a b (X.fromSpecResidueField z) ≫
        pullback.snd a b)).obj
        ((derivedPullback (baseChangeInclusion a b (X.fromSpecResidueField z))).obj E) :=
  have := isClosed_singleton_iff_isClosedImmersion.1 hz
  integralTransformPushforwardUnitIso a b (X.fromSpecResidueField z) E

end Point

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] {z : X} (hz : IsClosed ({z} : Set X))

/-- The inclusion of the fibre over $z$, followed by the first projection, is constant with value
$z$. -/
@[reassoc (attr := simp)]
theorem fibreInclusion_fst :
    fibreInclusion a b hz ≫ pullback.fst a b = b ≫ pointOfClosedPoint a z hz :=
  pullback.lift_fst _ _ _

/-- The inclusion of the fibre is a section of the second projection. -/
@[reassoc (attr := simp)]
theorem fibreInclusion_snd : fibreInclusion a b hz ≫ pullback.snd a b = 𝟙 Y :=
  pullback.lift_snd _ _ _

/-- The identification of $\operatorname{Spec}(\kappa(z)) \times_k Y$ with $Y$ carries the base
change of the inclusion of $z$ to `fibreInclusion`. -/
theorem baseChangeInclusion_snd_fibreInclusion :
    (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) ≫
      fibreInclusion a b hz = baseChangeInclusion a b (X.fromSpecResidueField z) := by
  have h : (X.fromSpecResidueField z ≫ a) ≫ pointOfClosedPoint a z hz =
      X.fromSpecResidueField z := by
    rw [← SpecMap_residueFieldIsoBase_inv a z hz, pointOfClosedPoint, ← Category.assoc,
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  apply pullback.hom_ext
  · rw [baseChangeInclusion_snd, Category.assoc, fibreInclusion_fst, ← Category.assoc,
      ← pullback.condition, Category.assoc, h, baseChangeInclusion_fst]
  · rw [Category.assoc, fibreInclusion_snd, Category.comp_id]

/-- **Lemma 3.14 (1, first claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_E(\mathbf{R}(\iota_y)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong \mathbf{L}(\iota_y^\prime)^\ast E$, and the
support of these objects is the closed subset $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ of
$Y_2$."

Over an algebraically closed field, the transform of the closed point $z$ is the restriction of
the kernel to the fibre over $z$:
$\Phi_E(R(\iota_z)_*\mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong L(\iota_z')^*E$. -/
@[paper Lan26n "lem:fibers" "(1, first claim)"]
def integralTransformSkyscraperIsoFibre (E : DerivedCategory (pullback a b).Modules) :
    (fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (derivedPullback (fibreInclusion a b hz)).obj E :=
  let q := baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b
  have := isIso_baseChangeInclusion_snd a b hz
  integralTransformSkyscraperIso a b hz E ≪≫
    (derivedPushforward q).mapIso
      ((Scheme.Modules.derivedPullbackFactorIso q (fibreInclusion a b hz) _
      (baseChangeInclusion_snd_fibreInclusion a b hz)).app E).symm ≪≫
    ((Scheme.Modules.derivedUnitIso q).app ((derivedPullback (fibreInclusion a b hz)).obj E)).symm

end AlgClosed

end DCAG.FieldKernels
