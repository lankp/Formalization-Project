/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.RestrictScalars
public import FourierMukai.ForMathlib.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde

/-!
# Restriction to an open subscheme of a direct image

On an affine open neighborhood $\operatorname{Spec}(R)$ of a closed point $x$ of a scheme, the
restriction of the direct image of the structure sheaf of $\operatorname{Spec}(\kappa(x))$ is the
sheaf associated with $R/\mathfrak{m}$; this is used in the proof of [Lan26l, Lemma 3.1].

## Main definitions

* `AlgebraicGeometry.restrictScalarsResidueFieldIsoQuotient`: if $x = j(y)$ is closed and
  $\mathfrak{m}$ is the ideal of $y$, the $R$-module $\kappa(x)$ is $R/\mathfrak{m}$.
* `AlgebraicGeometry.restrictPushforwardUnitSpecResidueFieldIsoTilde`: if $x = j(y)$ is closed
  and $\mathfrak{m}$ is the ideal of $y$, the isomorphism
  $j^*(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))} \cong \widetilde{R/\mathfrak{m}}$.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tag 01I9]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R)

/-- If $j(y)$ is a closed point of $X$ and $\mathfrak{m}$ is the ideal of $y$, the $R$-module
$\kappa(j(y))$ is isomorphic to $R/\mathfrak{m}$. -/
def restrictScalarsResidueFieldIsoQuotient (hy : IsClosed ({j y} : Set X)) :
    (ModuleCat.restrictScalars (toResidueFieldOfIsOpenImmersion R j y).hom).obj
        (ModuleCat.of (X.residueField (j y)) (X.residueField (j y))) ≅
      ModuleCat.of R (R ⧸ y.asIdeal) :=
  ModuleCat.restrictScalarsSelfIsoQuotientKer _
      (toResidueFieldOfIsOpenImmersion_surjective R j y hy) ≪≫
    (Submodule.quotEquivOfEq _ _ (ker_toResidueFieldOfIsOpenImmersion R j y)).toModuleIso

/-- Let $j \colon \operatorname{Spec}(R) \to X$ be an open immersion and
$y \in \operatorname{Spec}(R)$ a point with $x = j(y)$ closed in $X$, corresponding to the
ideal $\mathfrak{m}$ of $R$.  The restriction along $j$ of the sheaf
$(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ is the sheaf associated with the
$R$-module $R/\mathfrak{m}$: $i_x$ factors as $j$ after the morphism of affine schemes given by
$R \to \kappa(x)$, whose direct image is restriction of scalars ([Stacks, Tag 01I9]). -/
def restrictPushforwardUnitSpecResidueFieldIsoTilde (hy : IsClosed ({j y} : Set X)) :
    (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward (X.fromSpecResidueField (j y))).obj
          (SheafOfModules.unit (Spec (X.residueField (j y))).ringCatSheaf)) ≅
      (tilde.functor R).obj (ModuleCat.of R (R ⧸ y.asIdeal)) :=
  (Scheme.Modules.restrictFunctor j).mapIso
      ((Scheme.Modules.pushforwardCongr
          (specMap_toResidueFieldOfIsOpenImmersion_comp R j y).symm).app _ ≪≫
        ((Scheme.Modules.pushforwardComp
          (Spec.map (toResidueFieldOfIsOpenImmersion R j y)) j).app _).symm) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso j).app _ ≪≫
    (Scheme.Modules.pushforward (Spec.map (toResidueFieldOfIsOpenImmersion R j y))).mapIso
      (tildeSelf (R := X.residueField (j y))).symm ≪≫
    (pushforwardTildeIso R (X.residueField (j y)) (toResidueFieldOfIsOpenImmersion R j y)).app
      (ModuleCat.of (X.residueField (j y)) (X.residueField (j y))) ≪≫
    (tilde.functor R).mapIso (restrictScalarsResidueFieldIsoQuotient R j y hy)

end AlgebraicGeometry
