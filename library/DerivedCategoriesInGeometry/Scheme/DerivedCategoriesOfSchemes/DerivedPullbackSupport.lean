/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedNakayama
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.MoreOnAlgebra.Tor.DerivedFibreBoundedBelow
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic

/-!
# The support of a derived pullback

Let $E$ be a complex on a locally Noetherian scheme $X$ with coherent cohomology sheaves. A
morphism $h \colon \operatorname{Spec}(K) \to X$ from the spectrum of a field satisfies
$Lh^*E \neq 0$ if and only if its image lies in $\operatorname{Supp}(E)$. It follows that
$\operatorname{Supp}(Lg^*E) = g^{-1}(\operatorname{Supp}(E))$ for every morphism
$g \colon Y \to X$ of Noetherian schemes and every pseudo-coherent $E$, in particular for every $E$
in $D^b_{\mathrm{coh}}(X)$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_derivedSupp_iff_not_isZero_derivedStalk`: the support in
  terms of derived stalks.
* `AlgebraicGeometry.Scheme.Modules.isZero_derivedPullback_Spec_iff`: the criterion by points with
  values in fields.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_isPseudoCoherent`: the support of
  a derived pullback.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived`: the case
  of $D^b_{\mathrm{coh}}(X)$.

## References

* [GL26, Lemma 2.9]
* [Stacks, Tags 08DW, 08E8, 09U7]
-/

public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
  (totalDerivedExtensionScalars isGE_totalDerivedExtensionScalars_comp_iff)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)
open DCAG.AlgebraicSpace.DerivedNakayama
  (FGHomology isZero_of_isZero_extendScalars_residueField)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let $\varphi \colon R \to L$ be a local homomorphism from a Noetherian local ring to a field,
and $M$ a complex of $R$-modules with finitely generated cohomology. If
$M \otimes^{\mathbf{L}}_R L = 0$, then $M = 0$. -/
theorem DerivedCategory.isZero_of_isZero_extendScalars_field {R L : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Field L] (φ : R →+* L) [IsLocalHom φ]
    {M : DerivedCategory (ModuleCat.{u} R)} (hM : FGHomology M)
    (h : IsZero ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj M)) : IsZero M := by
  refine isZero_of_isZero_extendScalars_residueField hM ?_
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro i
  have hφ : (IsLocalRing.ResidueField.lift φ).comp
      (algebraMap R (IsLocalRing.ResidueField R)) = φ :=
    IsLocalRing.ResidueField.lift_comp_residue φ
  have hge : ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj M).IsGE (i + 1) :=
    (DerivedCategory.isGE_iff _ _).2 fun j _ ↦ Functor.map_isZero _ h
  rw [← hφ, isGE_totalDerivedExtensionScalars_comp_iff] at hge
  exact (DerivedCategory.isGE_iff _ _).1 hge i (by lia)

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A point $x$ lies in the support of a complex $E$ of sheaves of modules if and only if the stalk
$E_x$ is not zero in the derived category of $\mathcal{O}_{X,x}$. -/
theorem mem_derivedSupp_iff_not_isZero_derivedStalk (E : DerivedCategory X.Modules) (x : X) :
    x ∈ derivedSupp E ↔ ¬ IsZero ((derivedStalkFunctor x).obj E) := by
  rw [mem_derivedSupp_iff, DerivedCategory.isZero_iff_forall_isZero_homology, not_forall]
  refine exists_congr fun i ↦ ?_
  refine (SheafOfModules.mem_supp_iff_nontrivial_stalk (R := X.ringCatSheaf) _ x).trans
    (Iff.trans ?_ (not_congr (((DCAG.ModuleSkyscraper.modulesStalkFunctor X
      x).mapDerivedCategoryHomologyIso i).app E).isZero_iff).symm)
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  exact Iff.rfl

/-- The derived stalks of a complex with coherent cohomology sheaves have finitely generated
cohomology. -/
theorem fgHomology_derivedStalk {E : DerivedCategory X.Modules}
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsFiniteType) (x : X) :
    FGHomology ((derivedStalkFunctor x).obj E) := fun i ↦
  have := hE i
  have : Module.Finite (X.presheaf.stalk x) ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj
      ((DerivedCategory.homologyFunctor X.Modules i).obj E)) :=
    DCAG.StalkFiniteType.finite_stalk ((DerivedCategory.homologyFunctor X.Modules i).obj E) x
  @Module.Finite.equiv _ _ _ _ _ _ _ _ this (((DCAG.ModuleSkyscraper.modulesStalkFunctor X
    x).mapDerivedCategoryHomologyIso i).app E).toLinearEquiv.symm

/-- **[GL26, Lemma 2.9]** for schemes: let $h \colon \operatorname{Spec}(K) \to X$ be a morphism
from the spectrum of a field to a locally Noetherian scheme and $E$ a complex on $X$ whose
cohomology sheaves are of finite type. Then $Lh^*E = 0$ if and only if the image of $h$ does not lie
in $\operatorname{Supp}(E)$. -/
theorem isZero_derivedPullback_Spec_iff [IsLocallyNoetherian X] {K : Type u} [Field K]
    (h : Spec (.of K) ⟶ X) {E : DerivedCategory X.Modules}
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsFiniteType)
    (p : Spec (.of K)) :
    IsZero ((derivedPullbackModules h).obj E) ↔ h p ∉ derivedSupp E := by
  have hp : IsZero ((derivedPullbackModules h).obj E) ↔
      IsZero ((derivedStalkFunctor p).obj ((derivedPullbackModules h).obj E)) := by
    rw [isZero_iff_derivedSupp_eq_empty, ← not_not (a := IsZero ((derivedStalkFunctor p).obj _)),
      ← mem_derivedSupp_iff_not_isZero_derivedStalk]
    refine ⟨fun h0 ↦ h0 ▸ Set.notMem_empty p, fun h0 ↦ Set.eq_empty_of_forall_notMem fun q hq ↦ ?_⟩
    exact h0 (Subsingleton.elim q p ▸ hq)
  rw [hp, mem_derivedSupp_iff_not_isZero_derivedStalk, not_not]
  refine ((derivedPullbackStalkIso h p).app E).isZero_iff.trans ?_
  let φ := (h.stalkMap p).hom
  have hL : IsField ((Spec (.of K)).presheaf.stalk p) :=
    Subsingleton.elim (genericPoint (Spec (.of K))) p ▸ Field.toIsField (Spec (.of K)).functionField
  let := hL.toField
  exact ⟨DerivedCategory.isZero_of_isZero_extendScalars_field φ (fgHomology_derivedStalk hE _),
    fun h0 ↦ (totalDerivedExtensionScalars.{u, u, u} φ).functor.map_isZero h0⟩

/-- **The support of a derived pullback.** For a morphism $g \colon Y \to X$ of Noetherian schemes
and a pseudo-coherent complex $E$ on $X$,
$\operatorname{Supp}(Lg^*E) = g^{-1}(\operatorname{Supp}(E))$. -/
theorem derivedSupp_derivedPullback_of_isPseudoCoherent [IsNoetherian X] [IsNoetherian Y]
    (g : Y ⟶ X) {E : DerivedCategory X.Modules}
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    derivedSupp ((derivedPullbackModules g).obj E) = g ⁻¹' derivedSupp E := by
  have hft {Z : Scheme.{u}} [IsNoetherian Z] {F : DerivedCategory Z.Modules}
      (hF : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace) F) (j : ℤ) :
      ((DerivedCategory.homologyFunctor Z.Modules j).obj F).IsFiniteType := by
    have := (isPseudoCoherent_iff_boundedAbove_coherent_homology Z
      ⟨F, isQuasicoherentDerived_of_isPseudoCoherent Z F hF⟩).1 hF |>.2 j
    exact this.isFiniteType
  ext y
  let i := Y.fromSpecResidueField y
  let p : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
  have hp : i p = y := Scheme.fromSpecResidueField_apply y p
  have h₁ := isZero_derivedPullback_Spec_iff i
    (hft (DerivedFibreBetti.isPseudoCoherent_derivedPullback g E hE)) p
  have h₂ := isZero_derivedPullback_Spec_iff (i ≫ g) (hft hE) p
  have e := (derivedPullbackCompIso i g).app E
  exact (congrArg (· ∈ derivedSupp ((derivedPullbackModules g).obj E)) hp).symm.to_iff.trans
      ((not_iff_not.1 (h₁.symm.trans (e.isZero_iff.trans h₂))).trans
        (congrArg (g · ∈ derivedSupp E) hp).to_iff)

/-- **Lemma 2.2 (1)** (`lem:supports`).

Source statement: "For every morphism $g\colon Z^\prime \to Z$ of Noetherian schemes,
$\operatorname{Supp}(\mathbf{L}g^\ast A) = g^{-1}(\operatorname{Supp}(A))$."

For a morphism $g \colon Y \to X$ of Noetherian schemes and $E$ in $D^b_{\mathrm{coh}}(X)$,
$\operatorname{Supp}(Lg^*E) = g^{-1}(\operatorname{Supp}(E))$. -/
@[paper Lan26n "lem:supports" "(1)"]
theorem derivedSupp_derivedPullback_of_boundedCoherentDerived [IsNoetherian X] [IsNoetherian Y]
    (g : Y ⟶ X) {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived X E) :
    derivedSupp ((derivedPullbackModules g).obj E) = g ⁻¹' derivedSupp E :=
  derivedSupp_derivedPullback_of_isPseudoCoherent g
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent X E hE)

end AlgebraicGeometry.Scheme.Modules
