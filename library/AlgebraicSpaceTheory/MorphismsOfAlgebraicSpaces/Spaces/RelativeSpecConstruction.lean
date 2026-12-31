/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineChartDiagramSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineOverFromAffineChartsAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecAffineChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecAffineChartExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartAffineOpenCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOfOpenImmersion

/-!
# The relative spectrum of a bounded quasi-coherent algebra on an algebraic space

Let `X` be an algebraic space over a scheme `S` of a big fppf site and `𝒜` a quasi-coherent sheaf of
commutative `𝒪_X`-algebras with fewer than `B.cutoff` sections over every étale chart. This file
assembles the relative spectrum `\underline{Spec}_X(𝒜)`, the algebraic space affine over `X` on
which the direct image of the structure sheaf is `𝒜` ([Stacks, Tag 081W]), from its functor of
points `P = AlgebraicGeometry.Space.relativeSpecPoints 𝒜`:

* `P` is an algebraic space and `π : P ⟶ X` is representable and affine: over every affine open `V`
  of an atlas of `X` the fibre is `Spec 𝒜(V)`, and the sections of `𝒜` over all these opens are
  dominated by the sections over one chart;
* the universal morphism `𝒜 ⟶ π_* 𝒪_P` is an isomorphism, since over an affine chart `V` it is
  `𝒜(V) ≅ Γ(Spec 𝒜(V))`.

That the functor of points is an fppf sheaf is a hypothesis here; it is
`AlgebraicGeometry.Space.isSheaf_relativeSpecPoints`.

## Main definitions

* `AlgebraicGeometry.Space.relativeSpecAffineOverOf`: the relative spectrum as an algebraic space
  affine over `X`.
* `AlgebraicGeometry.Space.pushforwardAlgebraRelativeSpecAffineOverOfIso`: the identification of
  the direct image of its structure sheaf with `𝒜`.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints`: `P` is an
  algebraic space, representable and affine over `X`.
* `AlgebraicGeometry.Space.isIso_relativeSpecUniversalMap`: the universal morphism is an
  isomorphism.

## References

* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Assembly

variable {X : AlgebraicSpaces B S hS} (A : AlgebraSheaf.{u, u} B S hS X.1 X.2)
  (hA : AlgebraSheaf.SectionsBelowCutoff B S hS A)
  (hsheaf : Presheaf.IsSheaf (BigFppfOver.topology B S hS) (relativeSpecPoints B S hS A))
  (hAq : A.IsQuasicoherent)

include hAq in
/-- The chart reading at an affine chart is injective. -/
theorem injective_chartEval_of_isAffine (V : SmallEtale B S hS X.1) [hV : IsAffine (chartScheme V)]
    {T : BigFppfOver B S hS} (v : T ⟶ V.obj.left) (x : X.1.obj (op T))
    (hxv : yonedaEquiv.symm x = yoneda.map v ≫ V.obj.hom) :
    Function.Injective (AlgebraicGeometry.Space.chartEval B S hS A V v x hxv) :=
  fun _ _ h ↦ algebraHom_ext_of_chartEval B S hS hAq hV v x hxv h

/-- If the sections of `𝒜` over the chart `V'` surject onto those over every affine open of the
chart `U`, then `Spec 𝒜(V)` has size at most `max ℵ₀ #𝒜(V')` for every affine open `V` of `U`. -/
theorem size_spec_sections_le_of_isOpenImmersion {U V' : SmallEtale B S hS X.1}
    (hV' : ∀ W : (chartScheme U).affineOpens,
      ∃ k : (chartOpens B S hS U).obj (W : (chartScheme U).Opens) ⟶ V',
        Function.Surjective ((CategoryTheory.forget CommRingCat.{u}).map (A.right.obj.map k.op)))
    {V : BigFppfOver B S hS} (u : V ⟶ U.obj.left)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    (Spec (A.right.obj.obj (op (etaleChartOfIsEtale B S hS (yoneda.map u ≫ U.obj.hom)
      (isEtale_yoneda_map_comp_of_isOpenImmersion B S hS U u))))).size ≤
        max ℵ₀ #(A.right.obj.obj (op V')) := by
  obtain ⟨k, hk⟩ := hV' ⟨((BigFppfOver.toScheme B S hS).map u).opensRange,
    isAffineOpen_opensRange ((BigFppfOver.toScheme B S hS).map u)⟩
  rw [Scheme.size_Spec]
  exact max_le_max le_rfl ((mk_congr ((CategoryTheory.forget CommRingCat).mapIso
    (A.right.obj.mapIso (etaleChartIsoChartOpensOfIsOpenImmersion B S hS U u).op)).toEquiv.symm
      ).trans_le (mk_le_of_surjective hk))

include hA hAq hsheaf in
/-- **The functor of points of the relative spectrum is an algebraic space, representable and
affine over `X`.** -/
theorem isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints :
    IsAlgebraicSpace B S hS (relativeSpecPoints B S hS A) ∧
      (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf
          (relativeSpecPointsπ B S hS A) := by
  obtain ⟨U, a, hs, he⟩ := X.2.exists_atlas
  let Uc : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk a, he⟩
  obtain ⟨V', hV'⟩ := AlgebraSheaf.exists_surjective_map_affineOpens B S hS A Uc
  refine isAlgebraicSpace_and_presheaf_isAffineHom_of_atlas B S hS X.2 hsheaf
    (relativeSpecPointsπ B S hS A) hs he
    (μ := max ℵ₀ #(A.right.obj.obj (op V'))) (max_lt B.aleph0_lt_cutoff (hA V')) ?_
  intro V u hu hVaff
  let Vc : SmallEtale B S hS X.1 :=
    etaleChartOfIsEtale B S hS (yoneda.map u ≫ Uc.obj.hom)
      (isEtale_yoneda_map_comp_of_isOpenImmersion B S hS Uc u)
  have : IsAffine (chartScheme Vc) := hVaff
  exact ⟨affineChartSpec B S hS A hA Vc,
    affineChartSpecToPoints B S hS A hA Vc (exists_chartEval_eq B S hS A hAq Vc),
    affineChartSpecHom B S hS A hA Vc,
    isPullback_affineChartSpec B S hS A hA Vc (injective_chartEval_of_isAffine B S hS A hAq Vc)
      (exists_chartEval_eq B S hS A hAq Vc),
    inferInstanceAs (IsAffine (Spec (A.right.obj.obj (op Vc)))),
    size_spec_sections_le_of_isOpenImmersion B S hS A hV' u⟩

/-- Over an affine chart `V` the fibre `P ×_X V` is isomorphic to `Spec 𝒜(V)` over `V`, and the
universal point corresponds to the point of the relative spectrum carried by `Spec 𝒜(V)`. -/
private theorem exists_iso_affineChartSpec
    (hπ : yoneda.relativelyRepresentable (relativeSpecPointsπ B S hS A))
    (V : SmallEtale B S hS X.1) [IsAffine (chartScheme V)] :
    ∃ ε : hπ.pullback V.obj.hom ≅ affineChartSpec B S hS A hA V,
      ε.inv ≫ hπ.snd V.obj.hom = affineChartSpecHom B S hS A hA V ∧
      (relativeSpecUniversalPoint B S hS A hπ V).map B S hS ε.inv =
        affineChartSpecPoint B S hS A hA V (exists_chartEval_eq B S hS A hAq V) := by
  have hpb := isPullback_affineChartSpec B S hS A hA V
    (injective_chartEval_of_isAffine B S hS A hAq V) (exists_chartEval_eq B S hS A hAq V)
  refine ⟨Functor.preimageIso yoneda ((hπ.isPullback V.obj.hom).isoIsPullback _ _ hpb),
    yoneda.map_injective ?_, ?_⟩
  · rw [Functor.map_comp, Functor.preimageIso_inv, Functor.map_preimage]
    exact (hπ.isPullback V.obj.hom).isoIsPullback_inv_snd _ _ hpb
  · rw [relativeSpecUniversalPoint, ← relativeSpecPointsEquiv_map, yonedaEquiv_naturality,
      Functor.preimageIso_inv, Functor.map_preimage, IsPullback.isoIsPullback_inv_fst,
      affineChartSpecToPoints, Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply _ _

include hA hAq in
/-- **The universal morphism `𝒜 ⟶ π_* 𝒪_P` is bijective at every affine chart.** -/
theorem bijective_relativeSpecUniversalMapApp_of_isAffine
    (hP : IsAlgebraicSpace B S hS (relativeSpecPoints B S hS A))
    (hπ : yoneda.relativelyRepresentable (relativeSpecPointsπ B S hS A))
    (V : SmallEtale B S hS X.1) [IsAffine (chartScheme V)] :
    Function.Bijective (relativeSpecUniversalMapApp B S hS A hP hπ V).hom := by
  obtain ⟨ε, hε, hpt⟩ := exists_iso_affineChartSpec B S hS A hA hAq hπ V
  have key : (relativeSpecUniversalPoint B S hS A hπ V).chartEval B S hS V (hπ.snd V.obj.hom)
      (relativeSpecUniversalPoint_pt B S hS A hπ V) ≫
        ((BigFppfOver.toScheme B S hS).map ε.inv).appTop =
      (Scheme.ΓSpecIso (A.right.obj.obj (op V))).inv := by
    rw [← RelativeSpecPoint.chartEval_map B S hS V ε.inv _ _ _
      (by rw [hpt, hε]; exact yonedaEquiv_symm_affineChartSpecPt B S hS A hA V),
      ← affineChartSpecPoint_chartEval B S hS A hA V (exists_chartEval_eq B S hS A hAq V)]
    exact RelativeSpecPoint.chartEval_congr B S hS V hε hpt _ _
  have : IsIso ((relativeSpecUniversalPoint B S hS A hπ V).chartEval B S hS V
      (hπ.snd V.obj.hom) (relativeSpecUniversalPoint_pt B S hS A hπ V)) := by
    have : IsIso (((BigFppfOver.toScheme B S hS).map ε.inv).appTop) :=
      inferInstanceAs (IsIso (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ε.inv).op))
    exact IsIso.of_isIso_fac_right key
  rw [relativeSpecUniversalMapApp]
  exact ConcreteCategory.bijective_of_isIso _

include hA hAq hsheaf in
/-- The functor of points of the relative spectrum is an algebraic space. -/
theorem isAlgebraicSpace_relativeSpecPoints :
    IsAlgebraicSpace B S hS (relativeSpecPoints B S hS A) :=
  (isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints B S hS A hA hsheaf hAq).1

include hA hAq hsheaf in
/-- The projection of the relative spectrum to `X` is representable. -/
theorem relativelyRepresentable_relativeSpecPointsπ :
    yoneda.relativelyRepresentable (relativeSpecPointsπ B S hS A) :=
  (isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints B S hS A hA hsheaf hAq).2.rep

/-- **The relative spectrum as an algebraic space affine over `X`.** -/
def relativeSpecAffineOverOf : AffineOver B S hS X :=
  ⟨relativeSpecOver B S hS A (isAlgebraicSpace_relativeSpecPoints B S hS A hA hsheaf hAq),
    isAffineHom_of_presheaf
      (isAlgebraicSpace_and_presheaf_isAffineHom_relativeSpecPoints B S hS A hA hsheaf hAq).2⟩

include hA hAq in
/-- **The universal morphism `𝒜 ⟶ π_* 𝒪_P` is an isomorphism.** -/
theorem isIso_relativeSpecUniversalMap
    (hP : IsAlgebraicSpace B S hS (relativeSpecPoints B S hS A))
    (hπ : yoneda.relativelyRepresentable (relativeSpecPointsπ B S hS A)) :
    IsIso (relativeSpecUniversalMap B S hS A hP hπ) :=
  AlgebraSheaf.isIso_of_bijective_affineChartDiagram B S hS (𝟙 X) _ fun d hU _ ↦ by
    have : IsAffine (chartScheme d.U) := hU
    exact bijective_relativeSpecUniversalMapApp_of_isAffine B S hS A hA hAq hP hπ d.U

/-- **The direct image of the structure sheaf of the relative spectrum is `𝒜`.** -/
def pushforwardAlgebraRelativeSpecAffineOverOfIso :
    pushforwardAlgebra B S hS (relativeSpecAffineOverOf B S hS A hA hsheaf hAq).obj ≅ A :=
  have := isIso_relativeSpecUniversalMap B S hS A hA hAq
    (isAlgebraicSpace_relativeSpecPoints B S hS A hA hsheaf hAq)
    (relativelyRepresentable_relativeSpecPointsπ B S hS A hA hsheaf hAq)
  (asIso (relativeSpecUniversalMap B S hS A
    (isAlgebraicSpace_relativeSpecPoints B S hS A hA hsheaf hAq)
    (relativelyRepresentable_relativeSpecPointsπ B S hS A hA hsheaf hAq))).symm

end Assembly

end AlgebraicGeometry.Space

end
