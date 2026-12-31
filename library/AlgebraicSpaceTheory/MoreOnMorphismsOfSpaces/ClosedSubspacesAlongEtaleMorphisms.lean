/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeIdealEtaleFittingDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceExtension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FittingIdealClopenSplitting
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteFactorization
public import Preliminaries.Categories.SubfunctorPullback
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange

/-!
# Closed subspaces along étale morphisms

## Main results

* `exists_isFinitePresentation_preimageClosedSubspace_eq_sumClosedSubspaces`: let `φ : W ⟶ X` be
  étale, quasi-compact and separated and `Z_W` a closed subspace of `W` of finite presentation.
  There are closed subspaces `Z_X` of `X` and `Z'` of `W` of finite presentation with `φ⁻¹(Z_X) =
  Z_W + Z'`, and `Z_X` can be chosen disjoint from a quasi-compact open subspace of `X` whose
  inverse image does not meet `Z_W`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 087B
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

/-- The ideal `Fit₀` of the zero module is the unit ideal. -/
private theorem fittingIdeal_zero_eq_top_of_subsingleton {C : Type u} [CommRing C] {M : Type u}
    [AddCommGroup M] [Module C M] [Module.Finite C M] [Subsingleton M] :
    Module.fittingIdeal (R := C) (M := M) 0 = ⊤ := by
  simpa using (Module.fittingIdeal_basic_properties.{u, u, u, u} (R := C) (M := M)).1 0
    ⟨Fin.elim0, Subsingleton.elim _ _⟩

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `U` be a subspace of `X` that does not meet the image of `τ : Z ⟶ X`.  The base change of
`Z` to a chart of `U` is empty. -/
private theorem isEmpty_pullback_of_disjoint {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {τ : Z ⟶ X}
    (hτ : yoneda.relativelyRepresentable τ) {U : Subfunctor X}
    (h : Disjoint (Set.range (pointsMap B S hS Z τ)) (subspacePointSet B S hS X U))
    {W : BigFppfOver B S hS} (b : yoneda.obj W ⟶ U.toFunctor) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj (hτ.pullback (b ≫ U.ι))) := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS _ a
  refine Set.disjoint_left.1 h ⟨pointsMap B S hS _ (hτ.fst (b ≫ U.ι)) p, rfl⟩ ?_
  rw [← pointsMap_comp_apply, hτ.w, pointsMap_comp_apply, pointsMap_comp_apply]
  exact ⟨_, rfl⟩

/-- Let `τ : Z ⟶ X` be finite and `U` an open subspace of `X` that does not meet the image of `τ`.
Then the zero locus of `Fit₀(τ_* 𝒪_Z)` does not meet `U`. -/
private theorem disjoint_idealZeroLocus_fittingIdeal_zero {X Z : AlgebraicSpaces B S hS} (τ : Z ⟶ X)
    (hτ : IsFinite B S hS τ.hom) (U : Subfunctor X.1) (hU : IsOpenSubspace B S hS U)
    (h : Disjoint (Set.range (pointsMap B S hS Z.1 τ.hom)) (subspacePointSet B S hS X.1 U)) :
    Disjoint (idealZeroLocus B S hS X (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit τ hτ) 0))
      (subspacePointSet B S hS X.1 U) := by
  rw [Set.disjoint_right]
  rintro x ⟨u, rfl⟩ hx
  obtain ⟨Wc, b, hWaff, hbet, w, hw⟩ :=
    exists_affine_etale_chart_at_point B S hS U.toFunctor hU.1 u
  let V : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (b ≫ U.ι),
    (isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition.comp_mem _ _ hbet
      (presheaf_etale_of_isOpenImmersion B S hS hU.2)⟩
  have hVaff : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V) :=
    hWaff
  set hτr := relativelyRepresentable_hom_of_isFinite B S hS τ hτ
  have : IsEmpty ((BigFppfOver.toScheme B S hS).obj (hτr.pullback V.1.hom)) :=
    isEmpty_pullback_of_disjoint hτr h b
  have hJ : (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit τ hτ) 0).obj (op V) = ⊤ := by
    rw [fittingIdeal_obj_eq_fittingIdealOnChart _
      (isCartesianOnAffineCharts_finiteDirectImageUnit τ hτ)
      (fun A hA ↦ moduleFinite_sections_finiteDirectImageUnit τ hτ A hA) 0 hVaff]
    have := moduleFinite_sections_finiteDirectImageUnit τ hτ V hVaff
    have : Subsingleton ((finiteDirectImageUnit τ hτ).val.obj (op V)) :=
      (inferInstance : Subsingleton
        Γ((BigFppfOver.toScheme B S hS).obj (hτr.pullback V.1.hom), ⊤))
    change _root_.Module.fittingIdeal (R := chartRing B S hS X.1 X.2 V)
      (M := (finiteDirectImageUnit τ hτ).val.obj (op V)) ((0 : ℕ) : ℤ) = ⊤
    rw [Nat.cast_zero]
    exact fittingIdeal_zero_eq_top_of_subsingleton
  refine (mem_idealZeroLocus_iff B S hS X _ _).1 hx V hJ ⟨w, ?_⟩
  change pointsMap B S hS _ (b ≫ U.ι) w = _
  rw [pointsMap_comp_apply, hw]

section GraphPiece

variable {W Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
  (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X)
  (j : W ⟶ Y) (π : Y ⟶ X) (φ : W ⟶ X) (hfac : j ≫ π = φ) (Z : Subfunctor Y)

/-- Let `φ = j ≫ π` and `Z ⊆ Y`. The morphism `W ×_X Z ⟶ W ×_X Y`. -/
private def fibreToGraphTarget :
    pullback φ (Z.ι ≫ π) ⟶ pullback (j ≫ π) π :=
  pullback.map φ (Z.ι ≫ π) (j ≫ π) π (𝟙 W) Z.ι (𝟙 X) (by simp [hfac]) (by simp)

/-- The points of `W ×_X Z` over the graph of `j`. -/
private abbrev graphPoints : Set (points B S hS (pullback φ (Z.ι ≫ π))) :=
  pointsMap B S hS _ (fibreToGraphTarget j π φ hfac Z) ⁻¹'
    Set.range (pointsMap B S hS W (graph B S hS j π))

include hW hY hX in
/-- The open subspace of `W ×_X Z` on the points over the graph of `j` is the inverse image of `Z`
under the open immersion `j : W ⟶ Y`. -/
private theorem isPullback_graphPiece (hj : IsOpenImmersion B S hS j) (hφ : IsEtale B S hS φ) :
    IsPullback ((openSubspaceOfPoints B S hS _ (graphPoints j π φ hfac Z)).ι ≫
        pullback.snd φ (Z.ι ≫ π))
      ((openSubspaceOfPoints B S hS _ (graphPoints j π φ hfac Z)).ι ≫
        pullback.fst φ (Z.ι ≫ π)) Z.ι j := by
  let m := fibreToGraphTarget j π φ hfac Z
  let Γ := graph B S hS j π
  let G := openSubspaceOfPoints B S hS _ (graphPoints j π φ hfac Z)
  have hm₁ : m ≫ pullback.fst (j ≫ π) π = pullback.fst φ (Z.ι ≫ π) := by
    simp [m, fibreToGraphTarget]
  have hm₂ : m ≫ pullback.snd (j ≫ π) π = pullback.snd φ (Z.ι ≫ π) ≫ Z.ι := by
    simp [m, fibreToGraphTarget]
  have : Mono Γ := mono_graph B S hS j π
  have hG : Subfunctor.range G.ι = (Subfunctor.range Γ).preimage m := by
    rw [Subfunctor.range_ι,
      range_eq_openSubspaceOfPoints_of_isOpenImmersion_of_isAlgebraicSpace B S hS hW
        (isOpenImmersion_graph B S hS hW hY hX j π (isEtale_of_isOpenImmersion B S hS hj)
        (by rwa [hfac])), preimage_openSubspaceOfPoints']
  obtain ⟨r, hr⟩ := Subfunctor.isPullback_of_range_eq_preimage hG
  have hΓ : r ≫ inv (Subfunctor.toRange Γ) ≫ Γ = G.ι ≫ m := by
    rw [hr.w, (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι Γ).symm]
  have hfst : r ≫ inv (Subfunctor.toRange Γ) = G.ι ≫ pullback.fst φ (Z.ι ≫ π) := by
    rw [← hm₁, ← reassoc_of% hΓ, graph_comp_fst, Category.comp_id]
  have hsnd := hΓ =≫ pullback.snd (j ≫ π) π
  simp only [Category.assoc, Γ, graph_comp_snd, hm₂] at hsnd
  refine IsPullback.mk' (by rw [Category.assoc, ← hsnd, ← Category.assoc, hfst]) (fun _ a b h₁ h₂ ↦
    (cancel_mono G.ι).1 (pullback.hom_ext (by simpa using h₂) (by simpa using h₁)))
    fun T a b hab ↦ ?_
  let c : T ⟶ pullback φ (Z.ι ≫ π) := pullback.lift b a (by rw [reassoc_of% hab, hfac])
  have hc : c ≫ m = (b ≫ Subfunctor.toRange Γ) ≫ (Subfunctor.range Γ).ι := by
    refine pullback.hom_ext ?_ ?_
    · simp [c, hm₁, Γ]
    · simp [c, hm₂, Γ, hab]
  exact ⟨hr.lift c _ hc, by simp [c, G], by simp [c, G]⟩

end GraphPiece

/-- A closed subspace is of finite presentation if and only if its ideal is of finite type. -/
private theorem isFinitePresentation_iff_isFiniteTypeOnSite_definingIdealSheaf
    {V : AlgebraicSpaces B S hS} (Z : ClosedSubspaces B S hS V.1) :
    IsFinitePresentation B S hS Z.1.ι ↔
      SheafOfModules.IsFiniteTypeOnSite (definingIdealSheaf B S hS V Z).toSheafOfModules :=
  isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf B S hS
    (ObjectProperty.homMk Z.1.ι : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ V) Z.2.2

/-- A quasi-coherent ideal of finite type is the ideal of a closed subspace of finite presentation.
-/
private theorem exists_isFinitePresentation_definingIdealSheaf_eq {W : AlgebraicSpaces B S hS}
    (I : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule)
    (hI : IsFiniteTypeQuasicoherentIdeal B S hS W I) :
    ∃ Z : ClosedSubspaces B S hS W.1,
      IsFinitePresentation B S hS Z.1.ι ∧ definingIdealSheaf B S hS W Z = I := by
  obtain ⟨Z, hZ⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS W I hI.1
  exact ⟨Z, (isFinitePresentation_iff_isFiniteTypeOnSite_definingIdealSheaf Z).2
    (hZ ▸ hI.2), hZ⟩

/-- Let `j : W ⟶ Y` be an open immersion of quasi-compact algebraic spaces, with `Y`
quasi-separated, `U` a quasi-compact open subspace of `Y` and `Z_W` a closed subspace of `W` of
finite presentation that does not meet `U`.  There is a closed subspace `Z` of `Y` of finite
presentation that does not meet `U` with `j⁻¹(Z) = Z_W`. -/
private theorem exists_closedSubspace_preimage_eq_of_isOpenImmersion {W : AlgebraicSpaces B S hS}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) (hWqc : IsQuasiCompactSpace B S hS W.1)
    (j : W.1 ⟶ Y) (hj : IsOpenImmersion B S hS j) (U : Subfunctor Y)
    (hU : IsOpenSubspace B S hS U) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (ZW : ClosedSubspaces B S hS W.1) (hZWfp : IsFinitePresentation B S hS ZW.1.ι)
    (hZWU : Disjoint (subspacePointSet B S hS W.1 ZW.1)
      (subspacePointSet B S hS W.1 (U.preimage j))) :
    ∃ Z : Subfunctor Y, IsClosedSubspace B S hS Z ∧ IsFinitePresentation B S hS Z.ι ∧
      Disjoint (subspacePointSet B S hS Y U) (subspacePointSet B S hS Y Z) ∧
        Z.preimage j = ZW.1 := by
  have : Mono j := mono_of_isOpenImmersion B S hS j hj
  let V := Subfunctor.range j
  have hV : IsOpenSubspace B S hS V := isOpenSubspace_range_of_open B S hS j W.2 hj
  let e : W.1 ⟶ V.toFunctor := Subfunctor.toRange j
  have he : e ≫ V.ι = j := Subfunctor.toRange_ι j
  let Z' : Subfunctor V.toFunctor := ZW.1.preimage (inv e)
  have hZ'c : IsClosedSubspace B S hS Z' :=
    isClosedSubspace_preimage B S hS (inv e) ZW.1 W.2 hV.1 ZW.2
  have hWU : Disjoint (subspacePointSet B S hS V.toFunctor (U.preimage V.ι))
      (subspacePointSet B S hS V.toFunctor Z') := by
    refine .of_preimage (bijective_pointsMap_of_isIso B S hS e).2 ?_
    rw [← subspacePointSet_preimage, ← subspacePointSet_preimage, ← Subfunctor.preimage_comp,
      ← Subfunctor.preimage_comp, he, IsIso.hom_inv_id, Subfunctor.preimage_id]
    exact hZWU.symm
  obtain ⟨Z, hZc, hZfp, hZdisj, hZW⟩ := exists_closedSubspace_extension_disjoint
    (X := ⟨Y, hY⟩) hYqc hYqs U V hU hV hUqc
    (isQuasiCompactSpace_of_iso B S hS (asIso e) hWqc) Z' hZ'c
    (isFinitePresentation_of_isPullback B S hS hZ'c.1 ZW.2.1 hV.1 W.2
      (Subfunctor.isPullback_preimage (inv e) ZW.1) hZWfp) hWU
  refine ⟨Z, hZc, hZfp, hZdisj, ?_⟩
  rw [← he, Subfunctor.preimage_comp, hZW, ← Subfunctor.preimage_comp, IsIso.hom_inv_id,
    Subfunctor.preimage_id]

/-- Let `τ : Z ⟶ X` be finite and of finite presentation and `T` an open and closed set of points of
`W ×_X Z`. The projection to `W` of the open subspace on `T` is finite and of finite presentation.
-/
private theorem isFinite_fibrePieceHom_of_isClosed {X W Z : AlgebraicSpaces B S hS} (φ : W ⟶ X)
    (τ : Z ⟶ X) (hτ : IsFinite B S hS τ.hom) (hτfp : IsFinitePresentation B S hS τ.hom)
    (T : Set (points B S hS (pullback φ.hom τ.hom))) (hTo : IsOpen T) (hTc : IsClosed T) :
    IsFinite B S hS (fibrePieceHom φ τ T hTo).hom ∧
      IsFinitePresentation B S hS (fibrePieceHom φ τ T hTo).hom := by
  have hP := isAlgebraicSpace_pullback_hom φ τ
  have hc := isClosedSubspace_openSubspaceOfPoints B S hS hP T hTo hTc
  have hpb := (IsPullback.of_hasPullback φ.hom τ.hom).flip
  exact ⟨isFinite_comp B S hS (isFinite_of_isClosedImmersion B S hS _ hc.2)
      (isFinite_of_isPullback B S hS hpb hτ),
    isFinitePresentation_comp B S hS hc.1 hP W.2 _ _
      ⟨isLocallyOfFinitePresentation_of_isOpenImmersion B S hS
        (isOpenSubspace_openSubspaceOfPoints B S hS hP T hTo).2,
        isQuasiCompact_of_isClosedImmersion' B S hS hc.2,
        isQuasiSeparated_of_mono B S hS _ inferInstance⟩
      (isFinitePresentation_of_isPullback B S hS hP Z.2 W.2 X.2 hpb hτfp)⟩

/-- If `f : Z ⟶ X` is finite and of finite presentation, then `Fit₀(f_* 𝒪_Z)` is a quasi-coherent
ideal of finite type. -/
private theorem isFiniteTypeQuasicoherentIdeal_fittingIdeal_finiteDirectImageUnit
    {X Z : AlgebraicSpaces B S hS} (f : Z ⟶ X) (hf : IsFinite B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom) :
    IsFiniteTypeQuasicoherentIdeal B S hS X
      (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit f hf) 0) :=
  isFiniteTypeQuasicoherentIdeal_fittingIdeal X _
    (isQuasicoherentOnSite_smallBaseChangeModulePushforward B S hS f hf _
      (SheafOfModules.isQuasicoherentOnSite_unit _))
    (fun A hA ↦ moduleFinitePresentation_sections_finiteDirectImageUnit f hf hfp A hA) 0

/-- Let `φ : W ⟶ X` be the composition of an open immersion `j : W ⟶ Y` and a finite morphism, `Z` a
closed subspace of `Y`, finite and of finite presentation over `X`, and `Z_W = j⁻¹(Z)`.  Then
`φ⁻¹(Fit₀(τ_* 𝒪_Z)) = I · I'` on the affine étale charts of `W`, with `I` the ideal of `Z_W` and
`I'` a quasi-coherent ideal of finite type. -/
private theorem exists_isFiniteTypeQuasicoherentIdeal_chartSectionsIdeal_fittingIdeal_eq_mul
    {X W : AlgebraicSpaces B S hS} (φ : W ⟶ X) (hφet : IsEtale B S hS φ.hom)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (j : W.1 ⟶ Y)
    (hj : IsOpenImmersion B S hS j) (π : Y ⟶ X.1) (hπ : IsFinite B S hS π)
    (hfac : j ≫ π = φ.hom) (Z : Subfunctor Y) (hZc : IsClosedSubspace B S hS Z)
    (ZW : ClosedSubspaces B S hS W.1) (hZW : Z.preimage j = ZW.1)
    (hτ : IsFinite B S hS (Z.ι ≫ π)) (hτfp : IsFinitePresentation B S hS (Z.ι ≫ π)) :
    ∃ I' : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule,
      IsFiniteTypeQuasicoherentIdeal B S hS W I' ∧
        ∀ V : SmallEtale B S hS W.1,
          IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj V) →
            chartSectionsIdeal B S hS W (etaleIdealRestrict B S hS φ hφet
              (fittingIdeal B S hS X.1 X.2 (finiteDirectImageUnit
                (ObjectProperty.homMk (Z.ι ≫ π) :
                  (⟨Z.toFunctor, hZc.1⟩ : AlgebraicSpaces B S hS) ⟶ X) hτ) 0)) V =
              chartSectionsIdeal B S hS W (definingIdealSheaf B S hS W ZW) V *
                chartSectionsIdeal B S hS W I' V := by
  let τ : (⟨Z.toFunctor, hZc.1⟩ : AlgebraicSpaces B S hS) ⟶ X := ObjectProperty.homMk (Z.ι ≫ π)
  let T := graphPoints j π φ.hom hfac Z
  have hP : IsAlgebraicSpace B S hS (pullback φ.hom τ.hom) := isAlgebraicSpace_pullback_hom φ τ
  have hjet : IsEtale B S hS j := isEtale_of_isOpenImmersion B S hS hj
  have hT : IsClopen T :=
    (isClopen_range_pointsMap_graph B S hS W.2 hY X.2 j π hjet (by rwa [hfac])
      (isSeparated_of_isFinite B S hS π hY X.2 hπ)).preimage (continuous_pointsMap B S hS _)
  have sq := isPullback_graphPiece W.2 hY X.2 j π φ.hom hfac Z hj hφet
  have he₁ : IsClosedImmersion B S hS (fibrePieceHom φ τ T hT.isOpen).hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback sq hZc.2
  have sq' := isPullback_homMk B S hS hZc.1 W.2 hY
    (isOpenSubspace_openSubspaceOfPoints B S hS hP T hT.isOpen).1 sq
  have hker : kernelIdealSheaf B S hS (fibrePieceHom φ τ T hT.isOpen) =
      definingIdealSheaf B S hS W ZW := by
    obtain rfl : ZW = ⟨Z.preimage j, isClosedSubspace_preimage B S hS j Z hY W.2 hZc⟩ :=
      Subtype.ext hZW.symm
    exact SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦
      (kernelIdealSheaf_baseChange_obj B S hS _ _ _ _ sq' hjet V.unop).trans
        (definingIdealAt_preimage_eq_definingIdealAt_postcomp B S hS
          (ObjectProperty.homMk j : W ⟶ ⟨Y, hY⟩) hjet ⟨Z, hZc⟩ V.unop).symm)
  obtain ⟨he₂, he₂fp⟩ := isFinite_fibrePieceHom_of_isClosed φ τ hτ hτfp Tᶜ
    hT.isClosed.isOpen_compl hT.isOpen.isClosed_compl
  exact ⟨_, isFiniteTypeQuasicoherentIdeal_fittingIdeal_finiteDirectImageUnit _ he₂ he₂fp,
    fun V hV ↦ hker ▸
      chartSectionsIdeal_etaleIdealRestrict_fittingIdeal_eq_mul φ hφet τ hτ T hT he₁ he₂ V hV⟩

/-- Let `φ : W ⟶ X` be étale, quasi-compact and separated, with `X` quasi-compact and
quasi-separated. There are an open immersion `j : W ⟶ Y` and a finite morphism `π : Y ⟶ X` of finite
presentation, with `Y` quasi-compact and quasi-separated, such that `φ = j ≫ π`. -/
private theorem exists_isOpenImmersion_isFinitePresentation_of_isEtale
    {X W : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) (φ : W ⟶ X)
    (hφqc : IsQuasiCompact B S hS φ.hom) (hφsep : IsSeparated B S hS φ.hom)
    (hφet : IsEtale B S hS φ.hom) :
    ∃ (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : W.1 ⟶ Y) (π : Y ⟶ X.1),
      IsAlgebraicSpace B S hS Y ∧ IsQuasiCompactSpace B S hS Y ∧
        IsAbsolutelyQuasiSeparated B S hS Y ∧ IsOpenImmersion B S hS j ∧
          IsFinite B S hS π ∧ IsFinitePresentation B S hS π ∧ j ≫ π = φ.hom := by
  obtain ⟨Y, j, π, hY, hj, -, hπ, hπfp, hfac⟩ :=
    exists_isOpenImmersion_isFinitePresentation_of_isQuasiFinite φ.hom W.2 X.2
      ⟨isLocallyQuasiFinite_of_isEtale' B S hS hφet, hφqc⟩ hφsep hXqc hXqs
      (isLocallyOfFinitePresentation_of_isEtale B S hS hφet)
  exact ⟨Y, j, π, hY, isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hπfp.2.1,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY hXqs hπfp.2.2, hj,
    hπ, hπfp, hfac⟩

/-- Let `φ : W ⟶ X` be étale, quasi-compact and separated, with `X` quasi-compact and
quasi-separated, `U` a quasi-compact open subspace of `X` and `Z_W` a closed subspace of `W` of
finite presentation that does not meet `φ⁻¹(U)`.  There are quasi-coherent ideals of finite type `J`
on `X`, with zero locus disjoint from `U`, and `I'` on `W`, such that `φ⁻¹(J) = I · I'` on the
affine étale charts of `W`, with `I` the ideal of `Z_W`. -/
private theorem exists_isFiniteTypeQuasicoherentIdeal_chartSectionsIdeal_eq_mul
    {X W : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (φ : W ⟶ X) (hφqc : IsQuasiCompact B S hS φ.hom) (hφsep : IsSeparated B S hS φ.hom)
    (hφet : IsEtale B S hS φ.hom)
    (U : Subfunctor X.1) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (ZW : ClosedSubspaces B S hS W.1)
    (hZW : IsFinitePresentation B S hS ZW.1.ι) (hZWU : Disjoint (subspacePointSet B S hS W.1 ZW.1)
      (subspacePointSet B S hS W.1 (U.preimage φ.hom))) :
    ∃ J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule,
      IsFiniteTypeQuasicoherentIdeal B S hS X J ∧
        Disjoint (idealZeroLocus B S hS X J) (subspacePointSet B S hS X.1 U) ∧
        ∃ I' : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule,
          IsFiniteTypeQuasicoherentIdeal B S hS W I' ∧
            ∀ V : SmallEtale B S hS W.1,
              IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj V) →
                chartSectionsIdeal B S hS W (etaleIdealRestrict B S hS φ hφet J) V =
                  chartSectionsIdeal B S hS W (definingIdealSheaf B S hS W ZW) V *
                    chartSectionsIdeal B S hS W I' V := by
  obtain ⟨Y, j, π, hY, hYqc, hYqs, hj, hπ, hπfp, hfac⟩ :=
    exists_isOpenImmersion_isFinitePresentation_of_isEtale hXqc hXqs φ hφqc hφsep hφet
  have hUY : IsOpenSubspace B S hS (U.preimage π) := isOpenSubspace_preimage B S hS π U X.2 hY hU
  rw [← hfac, Subfunctor.preimage_comp] at hZWU
  obtain ⟨Z, hZc, hZfp, hZdisj, hZW⟩ := exists_closedSubspace_preimage_eq_of_isOpenImmersion
    hY hYqc hYqs
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hφqc) j hj _ hUY
    (isQuasiCompactSpace_of_iso B S hS (Subfunctor.isPullback_preimage π U).isoPullback.symm
      (hπfp.2.1 U.toFunctor hU.1 hUqc U.ι)) ZW hZW hZWU
  let τ : (⟨Z.toFunctor, hZc.1⟩ : AlgebraicSpaces B S hS) ⟶ X := ObjectProperty.homMk (Z.ι ≫ π)
  have hτ : IsFinite B S hS τ.hom :=
    isFinite_comp B S hS (isFinite_of_isClosedImmersion B S hS Z.ι hZc.2) hπ
  have hτfp : IsFinitePresentation B S hS τ.hom :=
    isFinitePresentation_comp B S hS hZc.1 hY X.2 Z.ι π hZfp hπfp
  have hτU : Disjoint (Set.range (pointsMap B S hS Z.toFunctor τ.hom))
      (subspacePointSet B S hS X.1 U) := by
    rw [subspacePointSet_preimage] at hZdisj
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    exact Set.disjoint_left.1 hZdisj (Set.mem_preimage.2 (by rwa [← pointsMap_comp_apply])) ⟨z, rfl⟩
  exact ⟨_, isFiniteTypeQuasicoherentIdeal_fittingIdeal_finiteDirectImageUnit τ hτ hτfp,
    disjoint_idealZeroLocus_fittingIdeal_zero τ hτ U hU hτU,
    exists_isFiniteTypeQuasicoherentIdeal_chartSectionsIdeal_fittingIdeal_eq_mul φ hφet hY j hj π hπ
      hfac Z hZc ZW hZW hτ hτfp⟩

/-- Let the inverse image of the ideal of `Z_X` be `I · I'` on the affine étale charts of `W`, with
`I` and `I'` the ideals of `Z` and `Z'`.  Then `φ⁻¹(Z_X) = Z + Z'`. -/
private theorem preimageClosedSubspace_eq_sumClosedSubspaces
    {X W : AlgebraicSpaces B S hS} (φ : W ⟶ X) (hφ : IsEtale B S hS φ.hom)
    (ZX : ClosedSubspaces B S hS X.1) (Z Z' : ClosedSubspaces B S hS W.1)
    (h : ∀ V : SmallEtale B S hS W.1,
      IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj V) →
        chartSectionsIdeal B S hS W
            (etaleIdealRestrict B S hS φ hφ (definingIdealSheaf B S hS X ZX)) V =
          chartSectionsIdeal B S hS W (definingIdealSheaf B S hS W Z) V *
            chartSectionsIdeal B S hS W (definingIdealSheaf B S hS W Z') V) :
    preimageClosedSubspace φ ZX = sumClosedSubspaces B S hS W Z Z' := by
  refine definingIdealSheaf_injective B S hS W ?_
  refine structureSubmodule_ext_of_forall_isAffine_hom B S hS W
    ⟨CostructuredArrow.mk (atlasHom B S hS W), atlasHom_etale B S hS W⟩
    ((presheafSurjective_iff_isSurjective_yoneda B S hS W.1 W.2 _ _).1
      (atlasHom_surjective B S hS W)) _ _ fun A hA m ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  exact (definingIdealAt_preimage_eq_definingIdealAt_postcomp B S hS φ hφ ZX A).trans <|
    (h A hA).trans (definingIdealAt_sumClosedSubspaces_of_isAffine B S hS W Z Z' A m).symm

/-- Let `X` be a quasi-compact and quasi-separated algebraic space, `φ : W ⟶ X` étale, quasi-compact
and separated, `U` a quasi-compact open subspace of `X` and `Z_W` a closed subspace of `W` of finite
presentation that does not meet `φ⁻¹(U)`.  There are a closed subspace `Z_X` of `X` of finite
presentation that does not meet `U` and a closed subspace `Z'` of `W` of finite presentation with
`φ⁻¹(Z_X) = Z_W + Z'`. -/
@[stacks 087B]
theorem exists_isFinitePresentation_preimageClosedSubspace_eq_sumClosedSubspaces
    {X W : AlgebraicSpaces B S hS} (φ : W ⟶ X)
    (U : OpenSubspaces B S hS X.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hφqc : IsQuasiCompact B S hS φ.hom) (hφsep : IsSeparated B S hS φ.hom)
    (hφet : IsEtale B S hS φ.hom) (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (ZW : ClosedSubspaces B S hS W.1) (hZWfp : IsFinitePresentation B S hS ZW.1.ι)
    (hZWU : Disjoint (subspacePointSet B S hS W.1 (U.1.preimage φ.hom))
      (subspacePointSet B S hS W.1 ZW.1)) :
    ∃ ZX : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS ZX.1.ι ∧
      Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 ZX.1) ∧
      ∃ Z' : ClosedSubspaces B S hS W.1, IsFinitePresentation B S hS Z'.1.ι ∧
        preimageClosedSubspace φ ZX = sumClosedSubspaces B S hS W ZW Z' := by
  obtain ⟨J, hJ, hJU, I', hI', h⟩ :=
    exists_isFiniteTypeQuasicoherentIdeal_chartSectionsIdeal_eq_mul hXqc hXqs φ hφqc hφsep hφet
      U.1 U.2 hUqc ZW hZWfp hZWU.symm
  obtain ⟨ZX, hZXfp, rfl⟩ := exists_isFinitePresentation_definingIdealSheaf_eq J hJ
  obtain ⟨Z', hZ'fp, rfl⟩ := exists_isFinitePresentation_definingIdealSheaf_eq I' hI'
  rw [← range_pointsMap_ι_eq_idealZeroLocus] at hJU
  exact ⟨ZX, hZXfp, hJU.symm, Z', hZ'fp,
    preimageClosedSubspace_eq_sumClosedSubspaces φ hφet ZX ZW Z' h⟩

end AlgebraicGeometry.Space
