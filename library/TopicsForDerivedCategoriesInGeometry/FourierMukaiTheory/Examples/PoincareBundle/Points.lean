/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.LocalRingDepth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.DepthBound
public import Preliminaries.Tags.Attribute
public import SchemeTheory.EtaleCohomology.Curves.ClosedPointCodimension
public import SchemeTheory.EtaleCohomology.Trace.PointCountMonotone
public import SchemeTheory.Varieties.Curve.SmoothStalk
public import SchemeTheory.Varieties.Smooth.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Equivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Section
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.DualSupport
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.InvertibleSupport
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular

/-!
# The transform of a point of an elliptic curve under the Poincaré bundle

Let `A` be an abelian variety of dimension one over an algebraically closed field `k`, `𝒫` the
Poincaré bundle on `A ×_k A` and `a` a closed point of `A`. The sheaf `𝒪_a` is perfect with the
support `{a}`, and its transform `Φ_𝒫(𝒪_a)` is the restriction of `𝒫` to `{a} × A`, an invertible
sheaf in degree zero; so its support is `|A|`. All closed points of `A` have depth one, and there
are infinitely many of them.

In `DCAG.Invariance.localRingDepth_eq_of_isEquivalenceOn` ([Lan26k, Theorem 5.2]) the transform is
an equivalence on `D^b_coh`, and the closed points in the support of the transform of a perfect
complex with support `{x}` have the depth of `x`. By this example there can be infinitely many of
them.

## Main results

* `DCAG.Examples.exists_spacePoint_eq`: every closed point of `|A|` is a rational point.
* `DCAG.Examples.isInvertible_and_isTrivial_poincareSheaf`: `𝒫` is invertible and
  normalized.
* `DCAG.Examples.isRegularSpace_of_isAbelianVariety`: `A` is regular.
* `DCAG.Examples.perf_pointSheaf_and_supp_eq`: `𝒪_a` is perfect with support `{a}`.
* `DCAG.Examples.nonempty_transformOver_pointSheaf_iso`: the transform of `𝒪_a`.
* `DCAG.Examples.supp_transformOver_pointSheaf`: its support is `|A|`.
* `DCAG.Examples.localRingDepth_eq_one`: closed points have depth one.
* `DCAG.Examples.infinite_supp_transformOver_pointSheaf`: the support of the transform
  contains infinitely many closed points.

## References

* [Lan26k, Example 5.3]

## Tags

elliptic curve, Poincaré bundle, skyscraper sheaf, support, depth
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.Examples.Elliptic DCAG.IntegralTransform
open scoped CategoryTheory.MonObj

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] BigFppfSite.hasPullbacks_schemes pointTopology
  Space.preservesLimitsOfShape_walkingCospan_toScheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k)))

/-! ### Rational points -/

section Points

variable [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- For a scheme `A` of finite type over a field `k`, the morphism of algebraic spaces `Spec k ⟶ A`
given by a `k`-rational point `a` of `A` is a section of the structure morphism `A ⟶ Spec k`. -/
theorem pointSpaceHom_comp_structure :
    pointSpaceHom hS hk σ a ≫ schemeSpaceMap (overHom hS hk σ A) = 𝟙 _ := by
  rw [← schemeSpaceMap_comp, ← schemeSpaceMap_id]
  congr 1
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  exact Over.w a

/-- The morphism of algebraic spaces of a rational point has the image `{a}`. -/
theorem range_pointsMap_pointSpaceHom :
    Set.range (pointsMap B S hS _ (pointSpaceHom hS hk σ a).hom) = {spacePoint hS hk σ a} := by
  have key (x) : pointsMap B S hS _ (pointSpaceHom hS hk σ a).hom x = spacePoint hS hk σ a := by
    refine (pointsEquivScheme B S hS (overObject hS hk σ A)).injective ?_
    refine (pointsToScheme_pointsMap_yoneda B S hS (pointSiteHom hS hk σ a) x).trans ?_
    rw [spacePoint_eq, Equiv.apply_symm_apply]
    exact congrArg a.left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · exact ⟨(pointsEquivScheme B S hS (AlgebraicSpace.fieldObject hS hk σ)).symm
    (IsLocalRing.closedPoint k),
      key _⟩
  · rintro _ ⟨x, rfl⟩
    exact key x

/-- Over an algebraically closed field every closed point of `|A|` is a rational point. -/
theorem exists_spacePoint_eq [IsAlgClosed k] {p : Pts (schemeSpace (overObject hS hk σ A))}
    (hp : IsClosedPt p) : ∃ a : 𝟙_ (Over (Spec (.of k))) ⟶ A, spacePoint hS hk σ a = p := by
  let e := pointsEquivScheme B S hS (overObject hS hk σ A)
  have hx : IsClosed ({e p} : Set A.left) := by
    have := hp.preimage (schemePointsHomeomorph B S hS (overObject hS hk σ A)).symm.continuous
    exact (Set.ext fun x ↦ e.symm_apply_eq : e.symm ⁻¹' {p} = {e p}) ▸ this
  refine ⟨Over.homMk (pointOfClosedPoint A.hom (e p) hx) (pointOfClosedPoint_comp _ _ _), ?_⟩
  rw [spacePoint_eq]
  exact (congrArg e.symm (pointOfClosedPoint_apply A.hom (e p) hx _)).trans (e.symm_apply_apply p)

variable [IsSeparated A.hom]

omit [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] in
/-- A rational point of a separated scheme is a closed immersion. -/
theorem isClosedImmersion_point_left : AlgebraicGeometry.IsClosedImmersion a.left := by
  have : AlgebraicGeometry.IsClosedImmersion (a.left ≫ A.hom) := by
    rw [Over.w]
    exact inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (𝟙 (Spec (.of k))))
  exact IsClosedImmersion.of_comp _ A.hom

/-- A rational point of a separated scheme is a closed immersion of algebraic spaces. -/
theorem isClosedImmersion_pointSpaceHom :
    Space.IsClosedImmersion B S hS (pointSpaceHom hS hk σ a).hom :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsClosedImmersion.{u}) _).2 (isClosedImmersion_point_left a)

/-- The point of `|A|` of a rational point of a separated scheme is closed. -/
theorem isClosedPt_spacePoint : IsClosedPt (spacePoint hS hk σ a) := by
  rw [spacePoint_eq]
  have := isClosedImmersion_point_left a
  have hc : IsClosed ({IsLocalRing.closedPoint k} : Set (PrimeSpectrum k)) := isClosed_discrete _
  have h := (schemePointsHomeomorph B S hS (overObject hS hk σ A)).symm.isClosedMap _
    (a.left.isClosedEmbedding.isClosedMap _ hc)
  have hi : (pointsEquivScheme B S hS (overObject hS hk σ A)).symm ''
      (a.left '' {IsLocalRing.closedPoint k}) =
        {(pointsEquivScheme B S hS (overObject hS hk σ A)).symm
          (a.left (IsLocalRing.closedPoint k))} :=
    (congrArg _ Set.image_singleton).trans Set.image_singleton
  exact hi.subst (motive := fun Z ↦ IsClosed Z) h

end Points

/-! ### The transform of a point -/

variable [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] (hA : topologicalKrullDim A.left = 1)

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the bundle: the Poincaré sheaf `𝒫` on `A ×_k A` is
invertible, trivial on `{o} × A` and on `A × {o}`, and its restriction to `{a} × A` is
`t_a^*𝒪(o) ⊗ 𝒪(-o)`, for the translation `t_a` by a rational point `a`.

Source statement: "Suppose $A$ is an elliptic curve over $k$. Identify $A$ with its dual abelian
variety via the principal polarization given by the origin. Denote by $\mathcal{P}$ the normalized
Poincar\'{e} bundle on $A\times_kA$."

The principal polarization given by the origin sends `a` to `t_a^*𝒪(o) ⊗ 𝒪(-o)`. -/
@[paper Lan26k "exm:poincare" "(bundle)"]
theorem isInvertible_and_isTrivial_poincareSheaf :
    DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (DCAG.Groupoids.poincareSheaf A) ∧
      DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (DCAG.Groupoids.pullbackOver (lift (1 : A ⟶ A) (𝟙 A))
          (DCAG.Groupoids.poincareSheaf A)) ∧
      DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (DCAG.Groupoids.pullbackOver (lift (𝟙 A) (1 : A ⟶ A))
          (DCAG.Groupoids.poincareSheaf A)) ∧
      ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ A,
        Nonempty (DCAG.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
            (DCAG.Groupoids.poincareSheaf A) ≅
          DCAG.SheafOfModules.schemeTensor A.left
            (DCAG.Groupoids.pullbackOver (DCAG.Groupoids.translate a)
              (DCAG.Divisors.invertibleSheaf' (DCAG.Groupoids.unitIdeal A)))
            (DCAG.Divisors.negativeTwist' (DCAG.Groupoids.unitIdeal A))) := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A
  have hL := DCAG.Groupoids.isInvertible_invertibleSheaf_unitIdeal A hA
  have hN := DCAG.Groupoids.isInvertible_negativeTwist_unitIdeal A hA
  have hLN := DCAG.Groupoids.isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  have hP := DCAG.Groupoids.isInvertible_poincareSheaf A hA
  rw [DCAG.Groupoids.poincareSheaf_eq] at hP ⊢
  exact ⟨hP, DCAG.Groupoids.isTrivial_pullbackOver_one_id_mumfordSheaf A _ _ hL hN hLN,
    DCAG.Groupoids.isTrivial_pullbackOver_id_one_mumfordSheaf A _ _ hL hN hLN,
    DCAG.Groupoids.nonempty_pullbackOver_point_mumfordSheaf_iso A _ _ hL hN⟩

/-- **[Lan26k, Example 5.3]** (`exm:poincare`), regularity: an abelian variety over a field is
regular, as an algebraic space.

Source statement: "Indeed, $A$ is regular". -/
@[paper Lan26k "exm:poincare" "(regularity)"]
theorem isRegularSpace_of_isAbelianVariety :
    IsRegularSpace (schemeSpace (overObject hS hk σ A)) :=
  have := smooth_of_isAbelianVariety k A
  hasEtaleLocalProperty_of_representable B S hS _ (fun T : Scheme.{u} ↦ IsRegular T)
    (overObject hS hk σ A) (Iso.refl _) (isRegular_of_smooth_over_field A.hom)

variable {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the sheaf of a point: for a closed point `a` of an
elliptic curve `A`, the sheaf `𝒪_a` is perfect and `Supp(𝒪_a) = {a}`.

Source statement: "For a closed point $a\in A$, the skyscraper sheaf $\mathcal{O}_a$ is perfect.
Indeed, $A$ is regular, and $\operatorname{Supp}(\mathcal{O}_a)=\{a\}$."

Closed points are given as rational points (`exists_spacePoint_eq`, `isClosedPt_spacePoint`). The
statement holds for an abelian variety of any dimension over any field and a rational point `a`. -/
@[paper Lan26k "exm:poincare" "(sheaf of a point)"]
theorem perf_pointSheaf_and_supp_eq :
    Perf _ (pointSheaf hS hk σ a) ∧ supp _ (pointSheaf hS hk σ a) = {spacePoint hS hk σ a} := by
  have hf : IsProperHom (schemeSpaceMap (overHom hS hk σ A)) :=
    (Examples.Elliptic.isProper_yoneda_map_iff (overHom hS hk σ A)).2
      (inferInstanceAs (IsProper A.hom))
  have hN : IsNoetherianSpace (schemeSpace (overObject hS hk σ A)) :=
    DCAG.AlgebraicSpace.isNoetherianSpace_of_isProperHom_fieldSpace hf
  have ha := isClosedImmersion_pointSpaceHom hS hk σ a
  have hap : IsProperHom (pointSpaceHom hS hk σ a) :=
    (Examples.Elliptic.isProper_yoneda_map_iff (pointSiteHom hS hk σ a)).2
      (have := isClosedImmersion_point_left a; inferInstanceAs (IsProper a.left))
  rw [pointSheaf_eq]
  exact ⟨Perfectness.dbCoh_le_perf_of_isRegularSpace hN.1
      (isRegularSpace_of_isAbelianVariety hS hk σ A) _
      (BaseChange.dbCoh_push_of_isProper _ hN hap (dbCoh_structureObj _)),
    supp_push_structureObj_eq_singleton _ ha (range_pointsMap_pointSpaceHom hS hk σ a)⟩

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the transform of a point: `Φ_𝒫(𝒪_a)` is the
restriction of `𝒫` to `{a} × A ≅ A`, in degree zero, and this restriction is invertible.

Source statement: "Moreover, its transform $\Phi_{\mathcal{P}}(\mathcal{O}_a)$ is the restriction of
$\mathcal{P}$ to $\{a\}\times_kA\cong A$, which is an invertible sheaf."

The restriction is the inverse image under `(a, 1) : A ⟶ A ×_k A`, the module of
`isInvertible_and_isTrivial_poincareSheaf`.  The statement holds over any field. -/
@[paper Lan26k "exm:poincare" "(transform of a point)"]
theorem nonempty_transformOver_pointSheaf_iso :
    Nonempty ((transformOver (schemeSpaceMap (overHom hS hk σ A))
        (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
          (pointSheaf hS hk σ a) ≅
      representedModuleSingle (overObject hS hk σ A)
        (DCAG.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
          (DCAG.Groupoids.poincareSheaf A))) ∧
    DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (DCAG.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
        (DCAG.Groupoids.poincareSheaf A)) := by
  have hK := dqc_poincareKernel hS hk σ A hA
  rw [poincareKernel_eq] at hK ⊢
  have hP := DCAG.Groupoids.isInvertible_poincareSheaf A hA
  have := smooth_of_isAbelianVariety k A
  have ha := isClosedImmersion_pointSpaceHom hS hk σ a
  have hfl : IsFlatHom (schemeSpaceMap (overHom hS hk σ A)) :=
    isFlat_of_isGorenstein B S hS _
      (isEllipticFibration_of_isAbelianVariety hS hk σ A hA).isGorenstein
  obtain ⟨e⟩ := nonempty_transformOver_push_section_iso (schemeSpaceMap (overHom hS hk σ A))
    (schemeSpaceMap (overHom hS hk σ A)) (pointSpaceHom hS hk σ a)
    (pointSpaceHom_comp_structure hS hk σ a)
    (isQuasiCompact_of_isClosedImmersion B S hS _ (schemeSpace _).2 (schemeSpace _).2 ha)
    (isQuasiSeparated_of_isClosedImmersion B S hS ha) hfl hK
  obtain ⟨e'⟩ := nonempty_pull_squareModule_iso hS hk σ A
    (f' := overHom hS hk σ A ≫ pointSiteHom hS hk σ a) (g' := 𝟙 _) (f := toUnit A ≫ a) (g := 𝟙 A)
    (Functor.map_comp _ _ _) (CategoryTheory.Functor.map_id _ _)
    ((sectionFibre_fst _ _ _ (pointSpaceHom_comp_structure hS hk σ a)).trans
      (schemeSpaceMap_comp _ _).symm)
    ((sectionFibre_snd _ _ _ _).trans (schemeSpaceMap_id _).symm)
    (DCAG.Groupoids.poincareSheaf A) hP
  rw [pointSheaf_eq]
  exact ⟨⟨e ≪≫ e'⟩, DCAG.Groupoids.isInvertible_pullbackOver _ _ hP⟩

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the support of the transform:
`Supp(Φ_𝒫(𝒪_a)) = |A|`.

Source statement: "In particular, $\operatorname{Supp}(\Phi_{\mathcal{P}}(\mathcal{O}_a))=|A|$." -/
@[paper Lan26k "exm:poincare" "(support)"]
theorem supp_transformOver_pointSheaf :
    supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a)) = Set.univ := by
  obtain ⟨⟨e⟩, hL⟩ := nonempty_transformOver_pointSheaf_iso hS hk σ hA a
  obtain ⟨N, hN, ⟨t⟩⟩ := DCAG.SheafOfModules.exists_invertible_isTrivial_tensorSheaf _ hL
  rw [AlgebraicSpace.supp_eq_of_iso e]
  exact supp_eq_univ_of_tensorObj_iso
    (isEllipticFibration_of_isAbelianVariety hS hk σ A hA).isNoetherian_source
    ((representedModuleSingleTensorIso (overObject hS hk σ A) _ N hN).symm ≪≫
      representedModuleSingleMapIso (overObject hS hk σ A) t ≪≫
      representedModuleSingleUnitIso (overObject hS hk σ A))

/-! ### Closed points -/

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the depth: every closed point of an elliptic curve
has depth one.

Source statement: "Here every closed point of $A$ has depth $1$". -/
@[paper Lan26k "exm:poincare" "(depth)"]
theorem localRingDepth_eq_one {p : Pts (schemeSpace (overObject hS hk σ A))} (hp : IsClosedPt p) :
    AlgebraicGeometry.Space.localRingDepth B S hS p = 1 := by
  let U := overObject hS hk σ A
  let e := pointsEquivScheme B S hS U
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  have hx : IsClosed ({e p} : Set A.left) :=
    (Set.ext fun x ↦ e.symm_apply_eq : e.symm ⁻¹' {p} = {e p}) ▸
      hp.preimage (schemePointsHomeomorph B S hS U).symm.continuous
  have hR : IsDiscreteValuationRing (A.left.presheaf.stalk (e p)) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k A.hom hx
  have ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
        (yoneda.map (𝟙 U)) :=
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (𝟙 U)).2 (by
      rw [CategoryTheory.Functor.map_id]
      infer_instance)
  have hu : ChartPoint B S hS U (yoneda.map (𝟙 U)) (e p) p := by
    have h := chartPoint_pointsToScheme B S hS U (yoneda.map (𝟙 U)) p
    have hid : pointsMap B S hS (yoneda.obj U) (yoneda.map (𝟙 U)) p = p := by
      rw [CategoryTheory.Functor.map_id]
      exact Quot.inductionOn p fun _ ↦ rfl
    rwa [hid] at h
  have hN := (isEllipticFibration_of_isAbelianVariety hS hk σ A hA).isNoetherian_source
  rw [localRingDepth_eq_of_chartPoint (schemeSpace U).2 hN.2.2 ha hu]
  have h := IsRegularLocalRing.depth_eq_ringKrullDim (A.left.presheaf.stalk (e p))
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
  exact_mod_cast h

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the conclusion: the support of the transform of the
perfect complex `𝒪_a`, whose support is the closed point `a`, contains infinitely many closed
points.

Source statement: "Thus, the support appearing in Theorem 5.2 need not be finite." -/
@[paper Lan26k "exm:poincare" "(infinite support)"]
theorem infinite_supp_transformOver_pointSheaf :
    {p | IsClosedPt p ∧ p ∈ supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a))}.Infinite := by
  have := isCurve_of_isAbelianVariety A hA
  rw [supp_transformOver_pointSheaf hS hk σ hA a]
  refine ((DCAG.EtaleCohomology.infinite_closedPoints_of_isCurve A.hom).image
    (pointsEquivScheme B S hS (overObject hS hk σ A)).symm.injective.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, Set.mem_univ _⟩
  have h := (schemePointsHomeomorph B S hS (overObject hS hk σ A)).symm.isClosedMap {x} hx
  rwa [Set.image_singleton] at h

end DCAG.Examples
