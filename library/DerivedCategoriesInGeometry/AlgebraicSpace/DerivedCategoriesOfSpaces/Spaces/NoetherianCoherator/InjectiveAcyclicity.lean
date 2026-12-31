/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/InjectiveAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Cohomology.InjectiveQcoh.InjectiveQcohSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianCoherator.HigherDirectImageBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.InjectiveRestrictionUnit
public import Preliminaries.DerivedCategories.Spaces.NoetherianCoherator.LerayAcyclicity
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.NoetherianAffineScheme
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule

/-!
# Injective quasi-coherent modules on Noetherian algebraic spaces are acyclic for direct images

Let `J` be an injective quasi-coherent module on a Noetherian algebraic space `X`. If `X` is affine,
the higher direct images of `J` can be computed after a base change to an affine étale chart of the
target. In general `J` is a direct summand of the direct image of an injective quasi-coherent module
on an affine étale chart of `X`.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_injective_of_isAffine`: the
  affine case.
* `AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_injective`: the higher direct
  images of `J` along a morphism to a quasi-compact quasi-separated algebraic space vanish.

## References

* [Stacks Project, Tag 09TL](https://stacks.math.columbia.edu/tag/09TL)
* [Stacks Project, Tag 09TJ](https://stacks.math.columbia.edu/tag/09TJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  isGrothendieckAbelian_modules

attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `U` be an affine scheme with Noetherian ring of functions and `J` an injective
quasi-coherent module on it. The higher direct images of `J` along every morphism to a quasi-compact
quasi-separated algebraic space vanish. -/
theorem isZero_rightDerived_modulePushforward_of_injective_of_isAffine
    (W : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)]
    {Y : AlgebraicSpaces B S hS} (g : schemeSpace W ⟶ Y) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (J : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2)
    (hJ : Injective J) (p : ℕ) :
    IsZero (((modulePushforward B S hS g).rightDerived (p + 1)).obj J.obj) := by
  have hWN : IsNoetherian B S hS (schemeSpace W).1 :=
    isNoetherian_yoneda_of_isAffine B S hS (T := W)
  obtain ⟨U, c₀, hU, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hYqc
  let c : schemeSpace U ⟶ Y := ObjectProperty.homMk c₀
  have hVaff : IsAffineSpace B S hS (schemeSpace U).1 := isAffineSpace_yoneda B S hS U hU
  let X₀ := AlgebraicSpaces.fiberProduct B S hS g c
  have hX₀qc : IsQuasiCompactSpace B S hS X₀.1 :=
    isQuasiCompactSpace_pullback B S hS g.hom c.hom (schemeSpace W).2 Y.2 hWN.1
      hVaff.isQuasiCompactSpace hYqs
  have hX₀qs : IsAbsolutelyQuasiSeparated B S hS X₀.1 :=
    isAbsolutelyQuasiSeparated_pullback B S hS g.hom c.hom (schemeSpace W).2
      (schemeSpace U).2 Y.2 hWN.2.1 (hVaff.isAbsolutelyQuasiSeparated B S hS)
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS g c
  let i : X₀ ⟶ schemeSpace W := ObjectProperty.homMk (pullback.fst g.hom c.hom)
  let h : X₀ ⟶ schemeSpace U := ObjectProperty.homMk (pullback.snd g.hom c.hom)
  have hi : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS h i c g sq.flip het
  have hvan := isZero_rightDerived_restriction_of_restrictionUnitPushforwardEpi B S hS hX₀qc
    hX₀qs i hi hVaff h J.obj J.2 (restrictionUnitPushforwardEpi_of_injective B S hS W J hJ)
  have := faithful_etaleModulePullback.{u, u} B S hS U c het hsurj
  have := etaleModulePullback_additive.{u, u} B S hS c het
  refine (etaleModulePullback.{u, u} B S hS c het).isZero_of_isZero_obj_of_faithful ?_
  exact IsZero.of_iso (hvan p)
    ((moduleHigherPushforwardEtaleBaseChangeIso B S hS _ _ g c sq het (p + 1)).app J.obj).symm

/-- A Noetherian algebraic space `X` has an étale surjective morphism `j : W ⟶ X` from an affine
scheme with Noetherian ring of functions, and `j` is quasi-compact and quasi-separated. -/
private theorem exists_isAffine_isEtale_of_isNoetherian
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherian B S hS X.1) :
    ∃ (W : BigFppfOver B S hS) (j : schemeSpace W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
      IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ∧
      IsEtale B S hS j.hom ∧
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
        (BigFppfOver.toScheme B S hS)).presheaf j.hom ∧
      IsQuasiCompact B S hS j.hom ∧ IsQuasiSeparated B S hS j.hom := by
  obtain ⟨W, j₀, hW, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX.1
  let j : schemeSpace W ⟶ X := ObjectProperty.homMk j₀
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj W) := hW
  have hWaff : IsAffineSpace B S hS (schemeSpace W).1 := isAffineSpace_yoneda B S hS W hW
  have hWN : IsNoetherian B S hS (schemeSpace W).1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS (schemeSpace W).2 X.2 j.hom het hWaff
      hX.2.2
  have hWloc : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W) :=
    (exists_atlas_iff_forall_etale B S hS X.1
        (fun T : Scheme.{u} => IsLocallyNoetherian T) X.2).mp hX.2.2 W j₀
      ((isEtale_iff_presheaf_of_yoneda B S hS j₀).1 het)
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hX.2.1 hWN.1 j.hom
  have hjqs : IsQuasiSeparated B S hS j.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS (schemeSpace W).2 hWN.2.1 j.hom
  exact ⟨W, j, hW, this, het, hsurj, hjqc, hjqs⟩

/-- Let `j : W ⟶ X` be an étale surjective morphism from a scheme whose direct image preserves
quasi-coherence. An injective quasi-coherent module on `X` is a direct summand of `j_* P` for an
injective quasi-coherent module `P` on `W`. -/
private theorem exists_injective_retract_chartQuasicoherentPushforward {X : AlgebraicSpaces B S hS}
    (W : BigFppfOver B S hS) (j : schemeSpace W ⟶ X) (het : IsEtale B S hS j.hom)
    (hsurj : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf j.hom)
    (hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite)
    (J : QuasicoherentSheaves.{u, u} B S hS X.1 X.2) (hJ : Injective J) :
    ∃ P : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2, Injective P ∧
      Nonempty (Retract J ((chartQuasicoherentPushforward B S hS j hqc).obj P)) := by
  have hinj := quasicoherentSheaves_enoughInjectives B S hS (schemeSpace W).1 (schemeSpace W).2
  obtain ⟨P⟩ := EnoughInjectives.presentation
    (C := QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2)
    ((quasicoherentPullbackOfIsEtale B S hS j het).obj J)
  have := faithful_modulePullback B S hS W j het hsurj
  have := faithful_quasicoherentPullbackOfIsEtale B S hS j het
  let μ : J ⟶ (chartQuasicoherentPushforward B S hS j hqc).obj P.J :=
    (chartQuasicoherentAdjunction B S hS j het hqc).homEquiv J P.J P.f
  have : Mono μ := inferInstance
  exact ⟨P.J, P.injective, ⟨
    { i := μ
      r := Injective.factorThru (𝟙 J) μ
      retract := Injective.comp_factorThru (𝟙 J) μ }⟩⟩

/-- Let `X` be a Noetherian algebraic space and `J` an injective quasi-coherent module on it. The
higher direct images of `J` along every morphism to a quasi-compact quasi-separated algebraic space
vanish. -/
theorem isZero_rightDerived_modulePushforward_of_injective
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherian B S hS X.1) (f : X ⟶ Y)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (J : QuasicoherentSheaves.{u, u} B S hS X.1 X.2) (hJ : Injective J) (p : ℕ) :
    IsZero (((modulePushforward B S hS f).rightDerived (p + 1)).obj J.obj) := by
  obtain ⟨W, j, hW, hWR, het, hsurj, hjqc, hjqs⟩ :=
    exists_isAffine_isEtale_of_isNoetherian B S hS hX
  have hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite := fun M =>
    isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j hjqc hjqs M.obj M.2
  obtain ⟨P, hP, ⟨r⟩⟩ :=
    exists_injective_retract_chartQuasicoherentPushforward B S hS W j het hsurj hqc J hJ
  have hj0 : ∀ q : ℕ, IsZero (((modulePushforward B S hS j).rightDerived (q + 1)).obj P.obj) :=
    fun q => isZero_rightDerived_modulePushforward_of_injective_of_isAffine B S hS W j
      hX.1 hX.2.1 P hP q
  have hjf := isZero_rightDerived_modulePushforward_of_injective_of_isAffine B S hS W
    (j ≫ f) hYqc hYqs P hP p
  have hpush := isZero_rightDerived_modulePushforward_obj_of_isEtale B S hS j het f P.obj hj0 p
    hjf
  exact hpush.of_retract
    (r.map (ObjectProperty.ι _ ⋙ (modulePushforward B S hS f).rightDerived (p + 1)))

end AlgebraicGeometry.Space

end
