/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Localization
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionCriteria.ComplementTildeStalk
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth
public import SchemeTheory.Schemes.ResidueField

/-!
# Stalks of a module which is associated with a module on an affine open

Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion of schemes, $G$ an
$\mathcal{O}_X$-module whose restriction to $U$ is the sheaf $\widetilde{N}$ associated with an
$R$-module $N$, and $x \in U$ a point with prime ideal $\mathfrak{p} \subseteq R$.  The stalk of
$G$ at $j(x)$ is the localization $N_{\mathfrak{p}} = N \otimes_R R_{\mathfrak{p}}$, linearly over
$R_{\mathfrak{p}} \cong \mathcal{O}_{U, x} \cong \mathcal{O}_{X, j(x)}$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.stalkLinearEquivLocalizedModule`: the
  $R_{\mathfrak{p}}$-linear equivalence $G_{j(x)} \cong N_{\mathfrak{p}}$.
* `AlgebraicGeometry.Scheme.Modules.stalkIsoExtendScalarsLocalization`: the isomorphism of
  $R_{\mathfrak{p}}$-modules $G_{j(x)} \cong N \otimes_R R_{\mathfrak{p}}$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.stalkAddEquivLocalizedModule_smul`: the bijection
  $G_{j(x)} \cong N_{\mathfrak{p}}$ is $R_{\mathfrak{p}}$-linear.

## Implementation notes

The stalk of $G$ at $j(x)$ is the stalk of the underlying presheaf of abelian groups, a module
over $\mathcal{O}_{X, j(x)}$; the ring $R_{\mathfrak{p}}$ acts on it by restriction of scalars
along `(Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)`.

## References

* [Stacks, Tag 01HV]
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.AlgebraicGeometry.ReflexiveEquivalence DCAG.Algebraization

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] instIsPrimeAsIdealSpec tildeStalkModule

variable {X : Scheme.{u}} (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j]
  (G : X.Modules) (N : ModuleCat.{u} R)
  (e : (Scheme.Modules.restrictFunctor j).obj G ≅ (tilde.functor R).obj N) (x : Spec R)

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion, $G$ an
$\mathcal{O}_X$-module with $G|_U \cong \widetilde{N}$ for an $R$-module $N$, and $x \in U$ with
prime $\mathfrak{p} \subseteq R$.  This is the bijection $G_{j(x)} \cong N_{\mathfrak{p}}$ of
abelian groups: the stalk of $G$ at $j(x)$ is the stalk of $G|_U$ at $x$
(`restrictStalkNatIso`), hence that of $\widetilde{N}$, which is $N_{\mathfrak{p}}$
(`DCAG.Algebraization.tildeStalkAddEquiv`, [Stacks, Tag 01HV]). -/
def stalkAddEquivLocalizedModule :
    TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j x) ≃+
      LocalizedModule x.asIdeal.primeCompl N :=
  ((Scheme.Modules.restrictStalkNatIso j x).app G).addCommGroupIsoToAddEquiv.symm.trans
    (((Scheme.Modules.toPresheaf (Spec R) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).mapIso
      e).addCommGroupIsoToAddEquiv.trans (tildeStalkAddEquiv N x))

/-- On the image of a germ $y$ of $G|_U$ at $x$, the bijection `stalkAddEquivLocalizedModule`
is the image of $y$ in the stalk of $\widetilde{N}$, read in $N_{\mathfrak{p}}$. -/
theorem stalkAddEquivLocalizedModule_restrictStalkHom (y : (G.restrict j).presheaf.stalk x) :
    stalkAddEquivLocalizedModule R j G N e x (restrictStalkHom j G x y) =
      tildeStalkAddEquiv N x (Scheme.Modules.stalkMapOfHom e.hom x y) :=
  congrArg (fun z ↦ tildeStalkAddEquiv N x (Scheme.Modules.stalkMapOfHom e.hom x z))
    (((Scheme.Modules.restrictStalkNatIso j x).app
      G).addCommGroupIsoToAddEquiv.symm_apply_apply y)

omit N e in
/-- The comparison $(G|_U)_x \to G_{j(x)}$ of stalks carries the action of $b \in
\mathcal{O}_{U, x}$ to the action of its image under $\mathcal{O}_{U, x} \cong
\mathcal{O}_{X, j(x)}$
(`DCAG.AlgebraicGeometry.ReflexiveEquivalence.restrictStalkHom_smul`). -/
theorem restrictStalkHom_smul_inv_stalkMap (b : (Spec R).presheaf.stalk x)
    (y : (G.restrict j).presheaf.stalk x) :
    restrictStalkHom j G x (b • y) =
      (inv (j.stalkMap x)).hom b • restrictStalkHom j G x y := by
  have h := restrictStalkHom_smul j G x ((inv (j.stalkMap x)).hom b) y
  have hb : (j.stalkMap x).hom ((inv (j.stalkMap x)).hom b) = b := by
    simp
  rwa [hb] at h

/-- The bijection `stalkAddEquivLocalizedModule` is $R_{\mathfrak{p}}$-linear, the ring
$R_{\mathfrak{p}}$ acting on $G_{j(x)}$ through $R_{\mathfrak{p}} \cong
\mathcal{O}_{\operatorname{Spec}(R), x} \cong \mathcal{O}_{X, j(x)}$: the three bijections it
is made of are semilinear, by `restrictStalkHom_smul_inv_stalkMap`,
`AlgebraicGeometry.Scheme.Modules.stalkMapOfHom_smul` and
`DCAG.Algebraization.tildeStalkAddEquiv_smul`. -/
theorem stalkAddEquivLocalizedModule_smul (r : Localization.AtPrime x.asIdeal)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j x)) :
    stalkAddEquivLocalizedModule R j G N e x
        (((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom r • m) =
      r • stalkAddEquivLocalizedModule R j G N e x m := by
  have : IsIso (restrictStalkHom j G x) :=
    ((Scheme.Modules.restrictStalkNatIso j x).app G).isIso_hom
  obtain ⟨m', rfl⟩ := (ConcreteCategory.bijective_of_isIso (restrictStalkHom j G x)).2 m
  have hr : (Spec.stalkIso R x).commRingCatIsoToRingEquiv ((Spec.stalkIso R x).inv.hom r) = r :=
    (Spec.stalkIso R x).commRingCatIsoToRingEquiv.apply_symm_apply r
  calc stalkAddEquivLocalizedModule R j G N e x
        (((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom r • restrictStalkHom j G x m')
      = stalkAddEquivLocalizedModule R j G N e x
          (restrictStalkHom j G x ((Spec.stalkIso R x).inv.hom r • m')) :=
        congrArg (stalkAddEquivLocalizedModule R j G N e x)
          (restrictStalkHom_smul_inv_stalkMap R j G x _ m').symm
    _ = tildeStalkAddEquiv N x
          (Scheme.Modules.stalkMapOfHom e.hom x ((Spec.stalkIso R x).inv.hom r • m')) :=
        stalkAddEquivLocalizedModule_restrictStalkHom R j G N e x _
    _ = tildeStalkAddEquiv N x ((Spec.stalkIso R x).inv.hom r •
          Scheme.Modules.stalkMapOfHom e.hom x m') :=
        congrArg (tildeStalkAddEquiv N x) (Scheme.Modules.stalkMapOfHom_smul e.hom x _ m')
    _ = (Spec.stalkIso R x).commRingCatIsoToRingEquiv ((Spec.stalkIso R x).inv.hom r) •
          tildeStalkAddEquiv N x (Scheme.Modules.stalkMapOfHom e.hom x m') :=
        tildeStalkAddEquiv_smul N x _ _
    _ = r • stalkAddEquivLocalizedModule R j G N e x (restrictStalkHom j G x m') := by
        rw [hr, stalkAddEquivLocalizedModule_restrictStalkHom]

/-- The bijection `stalkAddEquivLocalizedModule` as an $R_{\mathfrak{p}}$-linear equivalence
$G_{j(x)} \cong N_{\mathfrak{p}}$, the ring $R_{\mathfrak{p}}$ acting on the stalk through
$R_{\mathfrak{p}} \cong \mathcal{O}_{\operatorname{Spec}(R), x} \cong \mathcal{O}_{X, j(x)}$. -/
def stalkLinearEquivLocalizedModule :
    (ModuleCat.restrictScalars ((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (j x))
          (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j x)))
      ≃ₗ[Localization.AtPrime x.asIdeal] LocalizedModule x.asIdeal.primeCompl N where
  __ := stalkAddEquivLocalizedModule R j G N e x
  map_smul' := stalkAddEquivLocalizedModule_smul R j G N e x

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion, $G$ an
$\mathcal{O}_X$-module with $G|_U \cong \widetilde{N}$ for an $R$-module $N$, and $x \in U$ with
prime $\mathfrak{p} \subseteq R$.  This is the isomorphism of $R_{\mathfrak{p}}$-modules
$G_{j(x)} \cong N \otimes_R R_{\mathfrak{p}}$, the ring $R_{\mathfrak{p}}$ acting on the stalk
through $R_{\mathfrak{p}} \cong \mathcal{O}_{\operatorname{Spec}(R), x} \cong
\mathcal{O}_{X, j(x)}$: `stalkLinearEquivLocalizedModule` followed by $N_{\mathfrak{p}} \cong
N \otimes_R R_{\mathfrak{p}}$ (`extendScalars_iso_localizedModuleFunctor`). -/
def stalkIsoExtendScalarsLocalization :
    (ModuleCat.restrictScalars ((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (j x))
          (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j x))) ≅
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime x.asIdeal))).obj N :=
  ((stalkLinearEquivLocalizedModule R j G N e x).trans
      (Shrink.linearEquiv.{u} (Localization.AtPrime x.asIdeal)
        (LocalizedModule x.asIdeal.primeCompl N)).symm).toModuleIso ≪≫
    ((extendScalars_iso_localizedModuleFunctor.{u, u} x.asIdeal.primeCompl).app N).symm

end AlgebraicGeometry.Scheme.Modules
