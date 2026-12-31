/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationAffineMember.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareGeometry
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement

/-!
# Approximation on the affine member of an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces with `V` affine
and `U ×_X V` quasi-compact, and let `T ⊆ |X|` be closed with quasi-compact open complement.
Approximation by perfect complexes holds on `V` for the closed subset `j^{-1}(T ∖ |U|)`.

## Main results

* `AlgebraicGeometry.Space.exists_approximation_edsEtale`

## References

* [Stacks Project, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks Project, Tag 08HM](https://stacks.math.columbia.edu/tag/08HM)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

attribute [local instance] pointTopology

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Under an isomorphism `V ≅ V₀`, the preimage of `U` in `V₀` is the image of `U ×_X V`. -/
private theorem preimage_range_eq_range_edsSnd {V₀ : AlgebraicSpaces B S hS}
    (eV : edsEtale B S hS hsq ≅ V₀) :
    pointsMap B S hS V₀.1 (eV.inv.hom ≫ (edsEtaleHom B S hS hsq).hom) ⁻¹'
        Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) =
      Set.range (pointsMap B S hS (edsInter B S hS hsq).1
        ((edsSnd B S hS hsq).hom ≫ eV.hom.hom)) := by
  have hc := pullback.condition (f := (edsOpenHom B S hS hsq).hom)
    (g := (edsEtaleHom B S hS hsq).hom)
  ext p
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, -, hv₂⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback (edsOpenHom B S hS hsq).hom (edsEtaleHom B S hS hsq).hom) w
      (pointsMap B S hS V₀.1 eV.inv.hom p) (hw.trans (pointsMap_comp_apply B S hS _ _ p))
    exact ⟨v, (pointsMap_comp_apply B S hS _ _ v).trans
      ((congrArg (pointsMap B S hS _ eV.hom.hom) hv₂).trans
        (pointsMap_inv_pointsMap_hom B S hS eV.symm p))⟩
  · rintro ⟨v, rfl⟩
    refine ⟨pointsMap B S hS (edsInter B S hS hsq).1
      (pullback.fst (edsOpenHom B S hS hsq).hom (edsEtaleHom B S hS hsq).hom) v, ?_⟩
    refine (pointsMap_apply_comm B S hS hc v).trans ?_
    rw [pointsMap_comp_apply, pointsMap_comp_apply]
    exact congrArg _ (pointsMap_inv_pointsMap_hom B S hS eV _).symm

/-- Let `V ≅ V₀` be an isomorphism with an affine scheme.  If `U ×_X V` is quasi-compact and `T` is
a closed subset of `|X|` with quasi-compact complement, then the preimage in `V₀` of `T ∩ (X ∖ U)`
has quasi-compact complement. -/
private theorem isCompact_compl_preimage_inter_edsComplementPoints
    (hUVqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS W.1 W.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι)
    (V₀ : BigFppfOver B S hS) (hV₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj V₀))
    (eV : edsEtale B S hS hsq ≅ ⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩) :
    IsCompact (pointsMap B S hS (yoneda.obj V₀) eV.inv.hom ⁻¹'
      (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
        (T ∩ edsComplementPoints B S hS Uo)))ᶜ := by
  rw [← Set.preimage_comp, ← pointsMap_comp, ← Set.preimage_compl, Set.compl_inter,
    edsComplementPoints, compl_compl, Set.preimage_union]
  refine (isCompact_preimage_compl_of_isAffine B S hS T hT hTqc V₀ hV₀ _).union ?_
  have := compactSpace_points_of_isQuasiCompactSpace B S hS (edsInter B S hS hsq).2 hUVqc
  rw [preimage_range_eq_range_edsSnd B S hS hsq eV]
  exact isCompact_range (continuous_pointsMap B S hS _)

/-- Let `T ⊆ |X|` be closed with quasi-compact open complement.  There is an integer `r` such that
approximation holds on `V` for each triple `(j^{-1}(T ∖ |U|), E, m)` with `E`
`(m - r)`-pseudo-coherent and `Hⁱ(E)` supported on `j^{-1}(T ∖ |U|)` for `i ≥ m - r`. -/
theorem exists_approximation_edsEtale (hVaff : IsAffineSpace B S hS Ve)
    (hUVqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS W.1 W.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι) :
    ∃ r : ℤ, ∀ (E : QuasicoherentDerivedCategory.{u, u} B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2) (m : ℤ),
      (smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2).IsPseudoCoherentFrom E.obj (m - r) →
      (∀ i : ℤ, m - r ≤ i →
        supportOfSheaf B S hS (edsEtale B S hS hsq).1
          ((SheafOfModules.toSheaf
              ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
                (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2).O))).obj
            ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
              (edsEtale B S hS hsq).2) i).obj E.obj)) ⊆
          pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
            (T ∩ edsComplementPoints B S hS Uo)) →
      ApproximationHolds B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
        (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
          (T ∩ edsComplementPoints B S hS Uo)) E m := by
  obtain ⟨V₀, hV₀, O, hO, eV, eI, hcomm⟩ := exists_eds_represented B S hS hsq hVaff hUVqc
  set Z := pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
    (T ∩ edsComplementPoints B S hS Uo) with hZdef
  set Zh := pointsMap B S hS (yoneda.obj V₀) eV.inv.hom ⁻¹' Z with hZhdef
  have hZ₀cl : IsClosed (schemePointsHomeomorph B S hS V₀ '' Zh) :=
    (schemePointsHomeomorph B S hS V₀).isClosed_image.2 (((hT.inter
      hsq.isClosedComplement).preimage (continuous_pointsMap B S hS _)).preimage
        (continuous_pointsMap B S hS _))
  have hZhc : IsCompact Zhᶜ :=
    isCompact_compl_preimage_inter_edsComplementPoints B S hS hsq hUVqc T hT hTqc V₀ hV₀ eV
  have hZ₀c : IsCompact (schemePointsHomeomorph B S hS V₀ '' Zh)ᶜ := by
    rw [← Set.image_compl_eq (schemePointsHomeomorph B S hS V₀).bijective]
    exact hZhc.image (schemePointsHomeomorph B S hS V₀).continuous
  obtain ⟨r, hr⟩ := PerfectApproximation.hasApproximationByPerfectComplexes_of_isAffine _ _ hZ₀cl
    (hZ₀c.isRetrocompact hZ₀cl.isOpen_compl)
  refine ⟨r, fun E m hpc hsupp ↦ approximationHolds_of_iso B S hS eV Z E m ?_⟩
  have hsupp' : ∀ i : ℤ, m - r ≤ i →
      supportOfSheaf B S hS (yoneda.obj V₀) ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS (yoneda.obj V₀)
          (isAlgebraicSpace_yoneda B S hS V₀)) i).obj (isoQcohTransport B S hS eV E).obj)) ⊆
        Zh := fun i hi p hp ↦
    hsupp i hi ((Set.ext_iff.1 (supportOfSheaf_homology_isoQcohTransport B S hS eV E i) p).1 hp)
  obtain ⟨E₀, hqc₀, ⟨eE⟩⟩ := exists_representedDerivedAssociatedModule_iso B S hS V₀
    (isoQcohTransport B S hS eV E).obj (isoQcohTransport B S hS eV E).property
  obtain ⟨K, hK, ⟨f⟩⟩ := isPseudoCoherentFrom_isoQcohTransport B S hS eV E (m - r) hpc
  exact approximationHolds_of_approximationHolds_scheme B S hS V₀ Zh _ m E₀ eE
    (hr E₀ m hqc₀ (isPseudoCoherentFrom_of_representedDerivedAssociatedModule B S hS V₀ E₀ (m - r)
      ⟨K, hK, ⟨f ≪≫ eE.symm⟩⟩) fun i x hi hx ↦
        isZero_stalk_homology_of_supportOfSheaf_subset B S hS V₀ _ E₀ eE hqc₀ Zh i
          (hsupp' i hi) x hx)

end AlgebraicGeometry.Space
