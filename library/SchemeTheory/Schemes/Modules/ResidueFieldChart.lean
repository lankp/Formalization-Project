/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.Annihilator
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.Schemes.Modules.ResidueField
public import SchemeTheory.Schemes.Modules.StalkTilde

/-!
# Modules on a scheme at a closed point, on an affine chart

Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion of schemes and $y \in U$ a
point with prime $\mathfrak{p} \subseteq R$ and image $x = j(y)$, and let $G$ be an
$\mathcal{O}_X$-module whose restriction to $U$ is the sheaf $\widetilde{N}$ associated with an
$R$-module $N$.  This file relates $N$ with the stalk $G_x$ and with the pullback of $G$ along
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$, and gives a criterion for a module to be
annihilated by the ideal sheaf of a closed point.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackFromSpecResidueFieldIsoTilde`: $(i_x)^*G$ is the
  sheaf associated with $G_x \otimes_{\mathcal{O}_{X,x}} \kappa(x)$.

## Main results

* `DCAG.ClosedImmersion.annihilatedByKer_fromSpecResidueField`: a module supported on a closed
  point $x$ whose stalk at $x$ is annihilated by the maximal ideal is annihilated by the ideal
  sheaf of $i_x$.
* `AlgebraicGeometry.Scheme.Modules.maximalIdeal_le_annihilator_stalk_of_le_annihilator`: if
  $\mathfrak{p}$ annihilates $N$, the maximal ideal of $\mathcal{O}_{X,x}$ annihilates $G_x$.

## Implementation notes

The stalk of a module is the stalk of its underlying presheaf of abelian groups, a module over
the local ring $\mathcal{O}_{X,x}$.

## References

* [Stacks, Tags 01HV, 01I9, 08KS]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.instIsPrimeAsIdealSpec

noncomputable section

/-! ### Modules annihilated by the ideal sheaf of a closed point -/

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

/-- A section of $\mathcal{O}_X$ over an open neighborhood $U$ of a point $x$ which vanishes on
$\operatorname{Spec}(\kappa(x))$ has its germ at $x$ in the maximal ideal of
$\mathcal{O}_{X,x}$. -/
theorem germ_mem_maximalIdeal_of_app_fromSpecResidueField_eq_zero (U : X.Opens) (hxU : x ∈ U)
    (a : Γ(X, U)) (ha : ((X.fromSpecResidueField x).app U).hom a = 0) :
    X.presheaf.germ U x hxU a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have hle : ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := (fromSpecResidueField_preimage_eq_top hxU).ge
  have h : (X.fromSpecResidueField x).app U ≫
      (Spec (X.residueField x)).presheaf.map (homOfLE hle).op ≫
        (Scheme.ΓSpecIso (X.residueField x)).hom = X.presheaf.germ U x hxU ≫ X.residue x := by
    rw [X.germ_residue, ← fromSpecResidueField_appLE_eval X U x hxU hle, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_map_assoc]
  have h' := congr($h a)
  simp only [CommRingCat.comp_apply, ha, map_zero] at h'
  exact (IsLocalRing.residue_eq_zero_iff _).mp h'.symm

end AlgebraicGeometry.Scheme

namespace DCAG.ClosedImmersion

variable {X : Scheme.{u}} (x : X)

/-- A module $M$ on $X$ is annihilated by the ideal sheaf of a morphism $i \colon Z \to X$ if and
only if every section of $\mathcal{O}_X$ over an open subset $U$ which vanishes on $Z$ annihilates
the sections of $M$ over $U$. -/
theorem annihilatedByKer_iff {Z : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules) :
    AnnihilatedByKer i M ↔
      ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(M, U), a • m = 0 :=
  Iff.rfl

/-- Let $x$ be a closed point of a scheme $X$ and $M$ an $\mathcal{O}_X$-module without nonzero
sections over the open subsets not containing $x$, whose stalk at $x$ is annihilated by the
maximal ideal of $\mathcal{O}_{X,x}$.  Then $M$ is annihilated by the ideal sheaf of the closed
immersion $\operatorname{Spec}(\kappa(x)) \to X$. -/
theorem annihilatedByKer_fromSpecResidueField (hx : IsClosed ({x} : Set X)) (M : X.Modules)
    (h₀ : ∀ V : X.Opens, x ∉ V → Subsingleton Γ(M, V))
    (h₁ : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Module.annihilator (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    AnnihilatedByKer (X.fromSpecResidueField x) M := by
  refine (annihilatedByKer_iff _ M).mpr fun U a ha m ↦ ?_
  refine M.isSheaf.section_ext (U := op U) (s := a • m) (t := 0) fun p hp ↦ ?_
  by_cases hpx : p = x
  · subst hpx
    have hg : M.presheaf.germ U p hp (a • m) = M.presheaf.germ U p hp 0 := by
      rw [map_zero]
      exact (PresheafOfModules.germ_smul (R := X.presheaf) M.val p U hp a m).trans
        (Module.mem_annihilator.mp
          (h₁ (Scheme.germ_mem_maximalIdeal_of_app_fromSpecResidueField_eq_zero p U hp a ha)) _)
    obtain ⟨W, hpW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq M.presheaf p hp hp _ _ hg
    exact ⟨W, leOfHom iU, hpW, hW⟩
  · have := h₀ (U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩) fun h ↦ h.2 rfl
    exact ⟨U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩, inf_le_left, ⟨hp, hpx⟩, Subsingleton.elim _ _⟩

end DCAG.ClosedImmersion

/-! ### Modules which are associated with a module on an affine open -/

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

variable (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R)

namespace Scheme.Modules

variable (G : X.Modules) (N : ModuleCat.{u} R)
  (e : (Scheme.Modules.restrictFunctor j).obj G ≅ (tilde.functor R).obj N)

include e in
/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion, $G$ an
$\mathcal{O}_X$-module with $G|_U \cong \widetilde{N}$ for an $R$-module $N$, and $y \in U$ with
prime $\mathfrak{p} \subseteq R$.  If $\mathfrak{p}$ annihilates $N$, then the maximal ideal of
$\mathcal{O}_{X, j(y)}$ annihilates the stalk $G_{j(y)}$: the stalk is $N_{\mathfrak{p}}$
(`stalkAddEquivLocalizedModule`), which $\mathfrak{p}R_{\mathfrak{p}}$ annihilates. -/
theorem maximalIdeal_le_annihilator_stalk_of_le_annihilator
    (hN : y.asIdeal ≤ Module.annihilator R N) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk (j y)) ≤
      Module.annihilator (X.presheaf.stalk (j y))
        (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j y)) := by
  intro r hr
  obtain ⟨r', rfl⟩ := (localizationAtPrimeStalkRingEquiv R j y).surjective r
  have hr' : r' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime y.asIdeal) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
    exact fun h ↦ hr (h.map (localizationAtPrimeStalkRingEquiv R j y))
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := y.asIdeal)] at hr'
  refine Module.mem_annihilator.mpr fun m ↦
    (stalkAddEquivLocalizedModule R j G N e y).injective ?_
  rw [map_zero]
  exact (stalkAddEquivLocalizedModule_smul R j G N e y r' m).trans
    (Module.mem_annihilator.mp
      (Ideal.map_algebraMap_le_annihilator_localizedModule _ N _ hN hr') _)

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion, $G$ an
$\mathcal{O}_X$-module with $G|_U \cong \widetilde{N}$ for an $R$-module $N$, and $y \in U$.
This is the isomorphism of $\kappa(j(y))$-vector spaces $N \otimes_R \kappa(j(y)) \cong
G_{j(y)} \otimes_{\mathcal{O}_{X, j(y)}} \kappa(j(y))$ given by
`stalkIsoExtendScalarsLocalization` ([Stacks, Tag 01HV]). -/
def extendScalarsToResidueFieldIso :
    (ModuleCat.extendScalars (toResidueFieldOfIsOpenImmersion R j y).hom).obj N ≅
      (ModuleCat.extendScalars (X.residue (j y)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (j y))
          (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j y))) :=
  eqToIso (congrArg (fun f : R ⟶ X.residueField (j y) ↦ (ModuleCat.extendScalars f.hom).obj N)
      (toResidueFieldOfIsOpenImmersion_eq R j y)) ≪≫
    (ModuleCat.extendScalarsComp
      ((localizationAtPrimeStalkRingEquiv R j y).toRingHom.comp (algebraMap R _))
      (X.residue (j y)).hom).app N ≪≫
    (ModuleCat.extendScalars (X.residue (j y)).hom).mapIso
      ((ModuleCat.extendScalarsComp (algebraMap R _)
          (localizationAtPrimeStalkRingEquiv R j y).toRingHom).app N ≪≫
        (ModuleCat.extendScalars (localizationAtPrimeStalkRingEquiv R j y).toRingHom).mapIso
          (stalkIsoExtendScalarsLocalization R j G N e y).symm ≪≫
        (ModuleCat.restrictExtendScalarsSelfIso (localizationAtPrimeStalkRingEquiv R j y)).app _)

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion, $G$ an
$\mathcal{O}_X$-module with $G|_U \cong \widetilde{N}$ for an $R$-module $N$, and $y \in U$ with
$x = j(y)$ and $i_x \colon \operatorname{Spec}(\kappa(x)) \to X$.  The pullback $(i_x)^*G$ is
the sheaf associated with the $\kappa(x)$-vector space
$G_x \otimes_{\mathcal{O}_{X,x}} \kappa(x)$: $i_x$ factors as $j$ after the morphism of affine
schemes given by $R \to \kappa(x)$, along which the pullback of $\widetilde{N}$ is the sheaf
associated with $N \otimes_R \kappa(x)$ (`pullbackTildeIso`, [Stacks, Tag 01I9]). -/
def pullbackFromSpecResidueFieldIsoTilde :
    (Scheme.Modules.pullback (X.fromSpecResidueField (j y))).obj G ≅
      (tilde.functor (X.residueField (j y))).obj
        ((ModuleCat.extendScalars (X.residue (j y)).hom).obj
          (ModuleCat.of (X.presheaf.stalk (j y))
            (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (j y)))) :=
  (Scheme.Modules.pullbackCongr (specMap_toResidueFieldOfIsOpenImmersion_comp R j y).symm).app G ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (toResidueFieldOfIsOpenImmersion R j y)) j).app
      G).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (toResidueFieldOfIsOpenImmersion R j y))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app G ≪≫ e) ≪≫
    (pullbackTildeIso R (X.residueField (j y)) (toResidueFieldOfIsOpenImmersion R j y)).app N ≪≫
    (tilde.functor (X.residueField (j y))).mapIso (extendScalarsToResidueFieldIso R j y G N e)

end Scheme.Modules

end AlgebraicGeometry
