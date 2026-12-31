/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDiagonalEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpenPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedPushforwardScheme

/-!
# The derived category of quasi-coherent modules on a scheme with affine diagonal

Let `X` be a quasi-compact quasi-separated scheme and `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` the
comparison functor ([Stacks, Tag 06VT]).  If for every affine open `j : U ⟶ X` the right derived
functor `Φ` of `j_*` on quasi-coherent modules fits into the square `i_X ∘ Φ ≅ Rj_* ∘ i_U`, then
`i_X` is an equivalence ([Stacks, Tag 09T6]).  This holds if `X` has affine diagonal ([Stacks, Tag
08DB]).  The derived categories are the locally small models.

## Main definitions

* `DCAG.DerivedQCoh.coheratorDerivedAdjunction`: the derived coherator as a right adjoint of
  `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)`.

## Main results

* `DCAG.DerivedQCoh.quasiSeparatedSpace_of_affineDiagonal`: a scheme with affine diagonal is
  quasi-separated.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_compatible`: `i_X` is an
  equivalence if `i_X ∘ Φ ≅ Rj_* ∘ i_U` for every affine open.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_affineDiagonal`: `i_X` is an
  equivalence on a quasi-compact scheme with affine diagonal.

## References

* [Stacks Project, Tag 08DB](https://stacks.math.columbia.edu/tag/08DB)
* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

-- The locally small models of `D(R)` for modules, of `D(R)` for sheaves of modules on a small site
-- and of `D(𝒪_X)`, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.DerivedQCoh

/-! ### The derived coherator as a right adjoint of the derived inclusion -/

/-- **The derived coherator of a scheme as a right adjoint.** The functor `D(ι) : D(QCoh(𝒪_X)) ⥤
D(𝒪_X)` induced by the inclusion of the quasi-coherent modules is left adjoint to `RQ_X`, the right
derived functor of the coherator `Q_X`, which is the right adjoint of the inclusion `ι` ([Stacks,
Tags 077P, 09T5]). -/
@[sga "6 II 3.3" "more general"]
def coheratorDerivedAdjunction (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⊣
      derivedCoheratorOfScheme X :=
  (derivedCoheratorAdjunction X (derivedCoheratorOfScheme X)
    (derivedCoheratorOfSchemeUnit X)).ofNatIsoLeft
    (derivedFunctorOfExactIsoMapDerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-! ### Affine diagonal and quasi-separatedness -/

/-- **A scheme with affine diagonal is quasi-separated.** -/
theorem quasiSeparatedSpace_of_affineDiagonal (X : Scheme.{u})
    [IsAffineHom (pullback.diagonal (terminal.from X))] : QuasiSeparatedSpace X :=
  (quasiSeparatedSpace_iff_quasiSeparated X).2 ⟨inferInstance⟩

/-! ### The criterion for the comparison functor to be an equivalence -/

/-- Let `U ⊆ X` be an affine open for which the square `i_X ∘ Φ ≅ Rj_* ∘ i_U` commutes.  Then
`Rj_*E` has quasi-coherent cohomology for every `E` in `D_QCoh(𝒪_U)`. -/
private theorem derivedCategoryB_derivedOpenPushforward (X : Scheme.{u}) (U : X.Opens)
    (hU : IsAffineOpen U) [QuasiCompact U.ι] [QuasiSeparated U.ι]
    (e : derivedQuasicoherentPushforward U.ι ⋙ derivedQuasicoherentComparison.{u} X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{u} U.toScheme ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙
        DCAG.Duality.derivedPushforward U.ι)
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).FullSubcategory) :
    DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((DCAG.Duality.derivedPushforward U.ι).obj E.obj) := by
  have : IsAffine U.toScheme := hU
  have := derivedQuasicoherentComparison_isEquivalence_of_isAffine U.toScheme
  have : (DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
  let B := (derivedQuasicoherentComparison.{u} U.toScheme).objPreimage E
  exact (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).prop_of_iso
      (e.app B ≪≫ (DCAG.Duality.derivedPushforward U.ι).mapIso
        ((DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι.mapIso
          ((derivedQuasicoherentComparison.{u} U.toScheme).objObjPreimageIso E)))
      ((derivedQuasicoherentComparison.{u} X).obj
        ((derivedQuasicoherentPushforward U.ι).obj B)).property

/-- The restriction to an open subscheme of an object with quasi-coherent cohomology has
quasi-coherent cohomology. -/
private theorem derivedCategoryB_openRestriction (X : Scheme.{u}) (U : X.Opens)
    {E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)}
    (hE : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} U.toScheme.ringCatSheaf)
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)
      ((DCAG.Duality.OpenImmersion.derivedRestrict U.ι).obj E) :=
  @isQuasicoherent_derivedRestriction X U (modulesRestrict U) (modulesRestrict_eq_jStar U)
    (modulesRestrict_additive_resRing U) (modulesRestrict_preservesFiniteLimits_resRing U)
    (modulesRestrict_preservesFiniteColimits_resRing U) E hE

/-- If `E` is supported on a closed `S`, then so is `Rj_*` of its restriction to an open
subscheme. -/
private theorem cohomologySupportedOn_derivedPushforward_derivedRestrict (X : Scheme.{u})
    (U : X.Opens) (S : Set X) (hS : IsClosed S)
    {E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)}
    (hE : CohomologySupportedOn X.ringCatSheaf S E) :
    CohomologySupportedOn X.ringCatSheaf S
      ((DCAG.Duality.derivedPushforward U.ι).obj
        ((DCAG.Duality.OpenImmersion.derivedRestrict U.ι).obj E)) :=
  cohomologySupportedOn_derivedPushforward_scheme X U S hS _
    (@cohomologySupportedOn_derivedRestriction _ X.ringCatSheaf U S (modulesRestrict U)
      (modulesRestrict_eq_jStar U) (modulesRestrict_additive_resRing U)
      (modulesRestrict_preservesFiniteLimits_resRing U)
      (modulesRestrict_preservesFiniteColimits_resRing U) E hE)

/-- If the square `i_X ∘ Φ ≅ Rj_* ∘ i_U` commutes for every affine open `U` of a quasi-compact
quasi-separated scheme `X`, then the comparison functor `i_X` is an equivalence. -/
theorem derivedQuasicoherentComparison_isEquivalence_of_square (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hsquare : ∀ U : X.Opens, IsAffineOpen U →
      ∀ [QuasiCompact U.ι] [QuasiSeparated U.ι],
      Nonempty (derivedQuasicoherentPushforward U.ι ⋙ derivedQuasicoherentComparison.{u} X ⋙
          (DerivedCategoryB.derivedCategoryB
            (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
        derivedQuasicoherentComparison.{u} U.toScheme ⋙
          (DerivedCategoryB.derivedCategoryB
            (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙
          DCAG.Duality.derivedPushforward U.ι)) :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  refine derivedQuasicoherentComparison_isEquivalence_of_supportedTriangles X
    (derivedCoheratorOfScheme X) (coheratorDerivedAdjunction X) ?_
  intro U hU S hS E hE hsup
  have hclosed : (DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
  have hclosed₃ : (DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulatedClosed₃ := inferInstance
  have : IsAffine U.toScheme := hU
  have : CompactSpace U.toScheme := Scheme.compactSpace_of_isAffine _
  obtain ⟨e⟩ := hsquare U hU
  let EU : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).FullSubcategory :=
    ⟨(DCAG.Duality.OpenImmersion.derivedRestrict U.ι).obj E,
      derivedCategoryB_openRestriction X U hE⟩
  obtain ⟨T, hT1, hT2, hTdist, hTsupp⟩ := exists_derivedRestriction_triangle X U S hS E hsup
    (cohomologySupportedOn_derivedPushforward_derivedRestrict X U S hS hsup)
  have hqcoh : DerivedCategoryB.derivedCategoryB (A := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) T.obj₂ :=
    hT2 ▸ derivedCategoryB_derivedOpenPushforward X U hU e EU
  refine ⟨T, hT1, hTdist, ?_, @ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ _ _ _ _ _ _
    hclosed₃ hclosed T hTdist (hT1.symm ▸ hE) hqcoh, hTsupp⟩
  rw [hT2]
  exact isIso_coheratorCounit_derivedOpenPushforward X U hU _ (coheratorDerivedAdjunction X) _
    (coheratorDerivedAdjunction U.toScheme) e EU

/-- **[Stacks, Tag 09T6], the equivalence.** Let `X` be a quasi-compact quasi-separated scheme such
that for every affine open `U ⊆ X` the right derived functor `Φ` of `j_* : QCoh(𝒪_U) ⥤ QCoh(𝒪_X)`
fits into the commutative square `i_X ∘ Φ ≅ Rj_* ∘ i_U`. Then the comparison functor `i_X` is an
equivalence. -/
@[stacks 09T6 "the equivalence"]
theorem derivedQuasicoherentComparison_isEquivalence_of_compatible (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsAffineOpenPushforwardCompatible.{u, u} X) :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  refine derivedQuasicoherentComparison_isEquivalence_of_square X ?_
  intro U hU _ _
  obtain ⟨Rj, ηj, Φ, ηΦ, hRj, hΦ, ⟨e⟩⟩ := h U hU
  have eRj : Rj ≅ DCAG.Duality.derivedPushforward U.ι :=
    @derivedPushforwardIsoOfCochainUnit _ _ U.ι Rj ηj hRj
  have eΦ : Φ ≅ derivedQuasicoherentPushforward U.ι :=
    @derivedQuasicoherentPushforwardIsoOfCochainUnit _ _ U.ι _ _ Φ ηΦ hΦ
  exact ⟨Functor.isoWhiskerRight eΦ.symm _ ≪≫ e ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ eRj)⟩

/-! ### Schemes with affine diagonal -/

/-- **[Stacks, Tag 08DB], the equivalence.** Let `X` be a quasi-compact scheme with affine diagonal.
Then the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. -/
@[stacks 08DB "the equivalence"]
theorem derivedQuasicoherentComparison_isEquivalence_of_affineDiagonal (X : Scheme.{u})
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence :=
  have := quasiSeparatedSpace_of_affineDiagonal X
  derivedQuasicoherentComparison_isEquivalence_of_compatible X
    (isAffineOpenPushforwardCompatible_of_isAffineHom_diagonal X)

end DCAG.DerivedQCoh

end
