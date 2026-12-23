/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedPushforwardAffine
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedTilde.GlobalSections
import FourierMukai.ForStacks.AlgebraicGeometry.Modules.PushforwardRestrict
import FourierMukai.ForStacks.Homology.HomComplex.Single
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.SquareZeroExtensionDerivedHom
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.StructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectNotFibrewise
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence

/-!
# The skyscraper sheaf at a closed point

For a closed point $x$ of a scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$, the object
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of $D(X)$ and its restriction to an affine
open neighborhood $U = \operatorname{Spec}(R)$ of $x$, where $x$ corresponds to an ideal
$\mathfrak{m}$ of $R$: the affine description used in the proof of [Lan26l, Lemma 3.1]
(`lem:skyscraper`).

## Main definitions

* `FourierMukai.CompleteIntersection.skyscraperObjIsoSingle`: it is
  $(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ in degree zero.
* `FourierMukai.CompleteIntersection.derivedGlobalSectionsRestrictSkyscraperObjIso`:
  $R\Gamma(U, Lj^*R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}) \cong R/\mathfrak{m}$.
* `FourierMukai.CompleteIntersection.tildeIsoRestrictSkyscraperObj`:
  $\widetilde{R/\mathfrak{m}} \cong Lj^*R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.

## Main results

* `FourierMukai.CompleteIntersection.isZero_homology_skyscraperObj`: its cohomology sheaves
  vanish outside degree zero.
* `FourierMukai.CompleteIntersection.derivedCategoryBBounded_isCoherent_skyscraperObj`: it lies
  in $D^b_{\mathrm{coh}}(X)$.
* `FourierMukai.CompleteIntersection.isZero_restrictFunctor_mapDerivedCategory_skyscraperObj`:
  it is supported on $\{x\}$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.  The derived pullback $Lj^*$ along the open immersion $j$ is the derived functor of the
exact restriction functor.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 0G9R, 087T, 01I9, 06Z0]
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} (x : X)

/-- For a closed point $x$ of a scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$, the object
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ is the sheaf
$(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ in degree zero, since $i_x$ is affine
([Stacks, Tag 0G9R], `AlgebraicGeometry.Scheme.Modules.derivedPushforwardModulesSingleIso`). -/
def skyscraperObjIsoSingle (hx : IsClosed ({x} : Set X)) :
    skyscraperObj X x ≅ (DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
        (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)) :=
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  (Scheme.Modules.derivedPushforwardModulesSingleIso (X.fromSpecResidueField x) _).symm

/-- For a closed point $x$, the cohomology sheaves of
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ vanish outside degree zero. -/
theorem isZero_homology_skyscraperObj (hx : IsClosed ({x} : Set X)) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj (skyscraperObj X x)) :=
  (Stacks.SquareZeroExt.isZero_homology_singleFunctor _ hn).of_iso
    ((DerivedCategory.homologyFunctor X.Modules n).mapIso (skyscraperObjIsoSingle x hx))

/-- For a closed point $x$ of a locally Noetherian scheme $X$, the object
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ lies in $D^b_{\mathrm{coh}}(X)$: it is
the direct image of a coherent module along a closed immersion ([Stacks, Tag 087T]) in degree
zero. -/
theorem derivedCategoryBBounded_isCoherent_skyscraperObj [IsLocallyNoetherian X]
    (hx : IsClosed ({x} : Set X)) :
    DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent)
      (skyscraperObj X x) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  have := Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit (Spec (X.residueField x))
  have h := derivedCategoryBBounded_singleFunctor_obj X _
    (isCoherent_pushforward_of_isClosedImmersion (X.fromSpecResidueField x)
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf))
  exact ⟨DerivedCategoryB.isBounded_of_iso (skyscraperObjIsoSingle x hx).symm h.1, fun n ↦
    isCoherent_of_modulesIso ((DerivedCategory.homologyFunctor X.Modules n).mapIso
      (skyscraperObjIsoSingle x hx).symm) (h.2 n)⟩

/-- For a closed point $x$, the object $R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$
is supported on $\{x\}$: its restriction to every open subset not containing $x$ is zero. -/
theorem isZero_restrictFunctor_mapDerivedCategory_skyscraperObj (hx : IsClosed ({x} : Set X))
    (V : X.Opens) (hV : x ∉ V) :
    IsZero ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj (skyscraperObj X x)) := by
  have hpre : X.fromSpecResidueField x ⁻¹ᵁ V = ⊥ := by
    ext p
    simpa [Scheme.fromSpecResidueField_apply] using hV
  exact ((DerivedCategory.singleFunctor _ 0).map_isZero
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.isZero_restrict_pushforward_of_preimage_eq_bot
      _ _ V hpre)).of_iso
      ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.mapIso
          (skyscraperObjIsoSingle x hx) ≪≫
        ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategorySingleFunctor 0).app _)

variable (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R)

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion and $y \in U$ a
point with $x = j(y)$ closed in $X$, corresponding to the ideal $\mathfrak{m}$ of $R$.  This is
the isomorphism $\widetilde{R/\mathfrak{m}} \cong
Lj^*R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$. -/
def tildeIsoRestrictSkyscraperObj (hy : IsClosed ({j y} : Set X)) :
    (tilde.functor R).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R (R ⧸ y.asIdeal))) ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj (skyscraperObj X (j y)) :=
  ((tilde.functor R).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (Spec R).Modules 0).mapIso
      (restrictPushforwardUnitSpecResidueFieldIsoTilde R j y hy).symm ≪≫
    (((Scheme.Modules.restrictFunctor j).mapDerivedCategorySingleFunctor 0).app _).symm ≪≫
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.mapIso
      (skyscraperObjIsoSingle (j y) hy).symm

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion and $y \in U$ a
point with $x = j(y)$ closed in $X$, corresponding to the ideal $\mathfrak{m}$ of $R$.  This is
the isomorphism $R\Gamma(U, Lj^*R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}) \cong
R/\mathfrak{m}$ in $D(R)$. -/
def derivedGlobalSectionsRestrictSkyscraperObjIso (hy : IsClosed ({j y} : Set X)) :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj (skyscraperObj X (j y))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (R ⧸ y.asIdeal)) :=
  (derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
      (tildeIsoRestrictSkyscraperObj R j y hy).symm ≪≫
    derivedGlobalSectionsTildeIso R _

end FourierMukai.CompleteIntersection
