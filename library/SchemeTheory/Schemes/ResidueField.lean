/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The residue field of a point on an affine chart

Let $j \colon \operatorname{Spec}(R) \to X$ be an open immersion of schemes and $y$ a point of
$\operatorname{Spec}(R)$ with prime $\mathfrak{p} \subseteq R$.  The canonical morphism
$\operatorname{Spec}(\kappa(j(y))) \to X$ factors through a ring homomorphism
$R \to \kappa(j(y))$, which is $R \to R_{\mathfrak{p}} \cong \mathcal{O}_{X, j(y)} \to
\kappa(j(y))$, has kernel $\mathfrak{p}$, and is surjective when $j(y)$ is closed.

## Main definitions

* `AlgebraicGeometry.toResidueFieldOfIsOpenImmersion`: the ring homomorphism
  $R \to \kappa(j(y))$.
* `AlgebraicGeometry.localizationAtPrimeStalkRingEquiv`: $R_{\mathfrak{p}} \cong
  \mathcal{O}_{X, j(y)}$.

## Main results

* `AlgebraicGeometry.Scheme.isClosedImmersion_fromSpecResidueField`: the canonical morphism
  $\operatorname{Spec}(\kappa(x)) \to X$ of a closed point is a closed immersion.
* `AlgebraicGeometry.ker_toResidueFieldOfIsOpenImmersion`,
  `AlgebraicGeometry.toResidueFieldOfIsOpenImmersion_surjective`: the kernel of
  $R \to \kappa(j(y))$ is $\mathfrak{p}$, and the map is surjective when $j(y)$ is closed.
* `AlgebraicGeometry.toResidueFieldOfIsOpenImmersion_eq`: $R \to \kappa(j(y))$ factors through
  $R_{\mathfrak{p}} \cong \mathcal{O}_{X, j(y)}$.

## Tags

residue field, closed point, open immersion, affine scheme
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry

namespace Scheme

variable (X : Scheme.{u}) (x : X)

/-- The canonical morphism $\operatorname{Spec}(\kappa(x)) \to X$ is the morphism of spectra
given by the residue map, followed by the canonical morphism from the spectrum of the local
ring. -/
theorem fromSpecResidueField_eq :
    X.fromSpecResidueField x = Spec.map (X.residue x) ≫ X.fromSpecStalk x :=
  rfl

variable {X x}

/-- For a closed point $x$ of a scheme $X$, the canonical morphism
$\operatorname{Spec}(\kappa(x)) \to X$ is a closed immersion. -/
theorem isClosedImmersion_fromSpecResidueField (hx : IsClosed ({x} : Set X)) :
    IsClosedImmersion (X.fromSpecResidueField x) :=
  isClosed_singleton_iff_isClosedImmersion.mp hx

end Scheme

/-- The ideal of a point of $\operatorname{Spec}(R)$ is prime (`PrimeSpectrum.isPrime`, for a
point given as a point of the scheme). -/
local instance Scheme.Modules.instIsPrimeAsIdealSpec {R : CommRingCat.{u}} (x : Spec R) :
    (PrimeSpectrum.asIdeal x).IsPrime :=
  PrimeSpectrum.isPrime x

variable {X : Scheme.{u}} (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R)

/-- For an open immersion $j \colon \operatorname{Spec}(R) \to X$ and a point $y$ of
$\operatorname{Spec}(R)$, the ring homomorphism $R \to \kappa(j(y))$ through which the
canonical morphism $\operatorname{Spec}(\kappa(j(y))) \to X$ factors. -/
def toResidueFieldOfIsOpenImmersion : R ⟶ X.residueField (j y) :=
  Spec.preimage (IsOpenImmersion.lift j (X.fromSpecResidueField (j y)) (by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.mpr ⟨y, rfl⟩))

/-- The canonical morphism $\operatorname{Spec}(\kappa(j(y))) \to X$ is the morphism of affine
schemes given by $R \to \kappa(j(y))$ followed by $j$. -/
@[reassoc]
theorem specMap_toResidueFieldOfIsOpenImmersion_comp :
    Spec.map (toResidueFieldOfIsOpenImmersion R j y) ≫ j = X.fromSpecResidueField (j y) := by
  rw [toResidueFieldOfIsOpenImmersion, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- The kernel of $R \to \kappa(j(y))$ is the prime ideal $y$. -/
theorem ker_toResidueFieldOfIsOpenImmersion :
    RingHom.ker (toResidueFieldOfIsOpenImmersion R j y).hom = y.asIdeal := by
  let p : Spec (X.residueField (j y)) := IsLocalRing.closedPoint (X.residueField (j y))
  have hp : p.asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have h : Spec.map (toResidueFieldOfIsOpenImmersion R j y) p = y :=
    j.isOpenEmbedding.injective <| by
      rw [← Scheme.Hom.comp_apply, specMap_toResidueFieldOfIsOpenImmersion_comp,
        Scheme.fromSpecResidueField_apply]
  rw [RingHom.ker_eq_comap_bot, ← hp, ← PrimeSpectrum.comap_asIdeal]
  exact congrArg PrimeSpectrum.asIdeal h

/-- If $j(y)$ is a closed point of $X$, then $R \to \kappa(j(y))$ is surjective. -/
theorem toResidueFieldOfIsOpenImmersion_surjective (hy : IsClosed ({j y} : Set X)) :
    Function.Surjective (toResidueFieldOfIsOpenImmersion R j y).hom := by
  have : IsClosedImmersion (Spec.map (toResidueFieldOfIsOpenImmersion R j y) ≫ j) := by
    rw [specMap_toResidueFieldOfIsOpenImmersion_comp]
    exact Scheme.isClosedImmersion_fromSpecResidueField hy
  have := IsClosedImmersion.of_comp (Spec.map (toResidueFieldOfIsOpenImmersion R j y)) j
  exact (RingHom.surjective_respectsIso.arrow_mk_iso_iff
    (arrowIsoΓSpecOfIsAffine (toResidueFieldOfIsOpenImmersion R j y))).mpr
      (IsClosedImmersion.isAffine_surjective_of_isAffine
        (f := Spec.map (toResidueFieldOfIsOpenImmersion R j y))).2

/-- For an open immersion $j \colon \operatorname{Spec}(R) \to X$ and a point $y$ with prime
$\mathfrak{p} \subseteq R$, the isomorphism of rings $R_{\mathfrak{p}} \cong
\mathcal{O}_{\operatorname{Spec}(R), y} \cong \mathcal{O}_{X, j(y)}$. -/
def localizationAtPrimeStalkRingEquiv :
    Localization.AtPrime y.asIdeal ≃+* X.presheaf.stalk (j y) :=
  ((Spec.stalkIso R y).symm ≪≫ (asIso (j.stalkMap y)).symm).commRingCatIsoToRingEquiv

/-- For an open immersion $j \colon \operatorname{Spec}(R) \to X$ and a point $y$ with prime
$\mathfrak{p} \subseteq R$, the ring homomorphism $R \to \kappa(j(y))$ of
`toResidueFieldOfIsOpenImmersion` is the composition $R \to R_{\mathfrak{p}} \cong
\mathcal{O}_{X, j(y)} \to \kappa(j(y))$. -/
theorem toResidueFieldOfIsOpenImmersion_eq :
    toResidueFieldOfIsOpenImmersion R j y =
      CommRingCat.ofHom (algebraMap R (Localization.AtPrime y.asIdeal)) ≫
        (Spec.stalkIso R y).inv ≫ inv (j.stalkMap y) ≫ X.residue (j y) := by
  have h : CommRingCat.ofHom (algebraMap R (Localization.AtPrime y.asIdeal)) ≫
      (Spec.stalkIso R y).inv = (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ y trivial :=
    Spec.algebraMap_stalkIso_inv y
  refine Spec.map_injective ((cancel_mono j).mp ?_)
  rw [specMap_toResidueFieldOfIsOpenImmersion_comp, reassoc_of% h, Scheme.fromSpecResidueField_eq]
  simp only [Spec.map_comp, Category.assoc]
  rw [← Spec.map_comp_assoc (Scheme.ΓSpecIso R).inv, ← Spec.fromSpecStalk_eq,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk j, ← Spec.map_comp_assoc (j.stalkMap y),
    IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

end AlgebraicGeometry
