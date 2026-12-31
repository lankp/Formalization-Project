/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.Surfaces
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FibreProjectiveSpace
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.Dimension
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FibreProductDimension
import SchemeTheory.Varieties.Defs.Dimension.Cover
import SchemeTheory.Varieties.Smooth.Regular

/-!
# The fibre product of the determinantal partners

Let $Y_1$ and $Y_2$ be the determinantal partners over an algebraically closed field $k$ of a
characteristic other than two and three. The matrix of the partners vanishes at the point
$o = (0 : 0 : 0 : 1)$ of $\mathbf{P}^3$, so the fibres of $Y_1$ and $Y_2$ over $o$ are projective
lines. Outside $o$ both are the cubic surface, so they have dimension two, and the fibre product
$Y_1 \times_{\mathbf{P}^3} Y_2$ is a subscheme of $Y_1$. It has dimension two.

## Main definitions

* `DCAG.DeterminantalPartners.vertex`: the point $o$.

## Main results

* `DCAG.DeterminantalPartners.topologicalKrullDim_projectiveThreeSpace`,
  `DCAG.DeterminantalPartners.isRegular_projectiveThreeSpace`: the space $\mathbf{P}^3$ is regular
  of dimension three.
* `DCAG.DeterminantalPartners.exists_isPullback_vertex_first`,
  `DCAG.DeterminantalPartners.exists_isPullback_vertex_second`: the fibres over $o$.
* `DCAG.DeterminantalPartners.topologicalKrullDim_first`,
  `DCAG.DeterminantalPartners.topologicalKrullDim_second`: the surfaces have dimension two.
* `DCAG.DeterminantalPartners.topologicalKrullDim_fibreProduct`: the dimension of the fibre product.

## Tags

determinantal variety, projective bundle, fibre product
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.RelativeProj

universe u

namespace DCAG.RelativeProj

/-- The cokernel of a morphism given by a matrix is free of rank two where the matrix vanishes. -/
theorem HasCoordinateMatrix.nonempty_unitPair_iso_pullback {S T : Scheme.{u}} {I : Type u}
    [DecidableEq I] {N E Q : (projectiveBundle S (freeModule (T := S) I)).Modules} {σ : N ⟶ E}
    {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)} (hA : HasCoordinateMatrix σ A) (v : E ⟶ Q)
    (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w)) (j : I)
    (f : T ⟶ projectiveBundle S (freeModule (T := S) I))
    (hf : Set.range f.base ⊆ coordinateOpen S j) (h : evalMatrix A (affineCoordinate j f hf) = 0) :
    Nonempty (Scheme.unitPair T ≅ (Scheme.Modules.pullback f).obj Q) := by
  obtain ⟨α, β, hαβ⟩ := hA j f hf
  have h₀ : (Scheme.Modules.pullback f).map σ = 0 := by
    have h₁ : biprod.lift (Scheme.unitScalar 0) (Scheme.unitScalar 0) =
        (0 : Scheme.unitModule T ⟶ Scheme.unitPair T) := by
      apply biprod.hom_ext <;> simp [Scheme.unitScalar_zero]
    have h₂ : Scheme.unitPairMap (0 : Matrix (Fin 2) (Fin 2) Γ(T, ⊤)) = 0 := by
      apply biprod.hom_ext' <;> simp [Scheme.unitPairMap, h₁]
    rw [← cancel_epi α.hom, hαβ, h, h₂, zero_comp, comp_zero]
  have hc := CokernelCofork.mapIsColimit _ hv (Scheme.Modules.pullback f)
  have : IsIso ((Scheme.Modules.pullback f).map v) := CokernelCofork.IsColimit.isIso_π _ hc h₀
  exact ⟨β ≪≫ asIso ((Scheme.Modules.pullback f).map v)⟩

end DCAG.RelativeProj

namespace DCAG.DeterminantalPartners

section ProjectiveSpace

variable (k : Type u) [Field k]

/-- The structure morphism of $\mathbf{P}^3$. An abbreviation, so that the results on projective
bundles apply. -/
abbrev spaceMorphism : projectiveThreeSpace (Spec (.of k)) ⟶ Spec (.of k) :=
  projectiveBundleToBase (Spec (.of k)) (freeModule CoordinateIndex.{u})

/-- The module $\mathcal{O}^4$ has rank four. -/
instance isFiniteLocallyFreeOfRank_freeModule (S : Scheme.{u}) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (freeModule (T := S) CoordinateIndex.{u}) (3 + 1) :=
  SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv _ 4 Equiv.ulift

/-- The dimension of $\mathbf{P}^3$ is three. -/
theorem topologicalKrullDim_projectiveThreeSpace :
    topologicalKrullDim (projectiveThreeSpace (Spec (.of k))) = 3 := by
  have h₀ : topologicalKrullDim (Spec (.of k)) = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans (ringKrullDim_eq_zero_of_field k)
  rw [topologicalKrullDim_projectiveBundle _ 3, h₀]
  norm_num

/-- The space $\mathbf{P}^3$ is regular. -/
theorem isRegular_projectiveThreeSpace : IsRegular (projectiveThreeSpace (Spec (.of k))) :=
  have := DCAG.ProjectiveBundleFibre.smooth_projectiveBundleToBase
    (freeModule (T := Spec (.of k)) CoordinateIndex.{u}) 3
  isRegular_of_smooth_over_field (spaceMorphism k)

/-- The space $\mathbf{P}^3$ is integral. -/
instance isIntegral_projectiveThreeSpace : IsIntegral (projectiveThreeSpace (Spec (.of k))) := by
  obtain ⟨θ, -, -⟩ := DCAG.ProjectiveBundleFibre.exists_iso_freeProjectiveBundle k 3
  let ψ := θ ≪≫ bundlePresentationIso (freeModule (T := Spec (.of k)) CoordinateIndex.{u})
  have : Nonempty (projectiveThreeSpace (Spec (.of k))) :=
    (IsIntegral.nonempty (X := AlgebraicGeometry.Proj (polyGrading k 3))).map ψ.hom
  exact isIntegral_of_isOpenImmersion ψ.inv

/-- The space $\mathbf{P}^3$ is proper over the field. -/
instance isProper_projectiveThreeSpace : IsProper (spaceMorphism k) :=
  isProper_projectiveBundleToBase _ _

/-- The space $\mathbf{P}^3$ is Noetherian. -/
instance isNoetherian_projectiveThreeSpace :
    IsNoetherian (projectiveThreeSpace (Spec (.of k))) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (spaceMorphism k)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (spaceMorphism k)

end ProjectiveSpace

section Vertex

variable (k : Type u) [Field k]

/-- There is a rational point with the coordinates $(0 : 0 : 0 : 1)$. -/
theorem exists_vertex : ∃ (o : Spec (.of k) ⟶ projectiveThreeSpace (Spec (.of k)))
    (ho : Set.range o.base ⊆ coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u})),
    o ≫ spaceMorphism k = 𝟙 (Spec (.of k)) ∧
      ∀ i, affineCoordinate (⟨3⟩ : CoordinateIndex.{u}) o ho i = if i = ⟨3⟩ then 1 else 0 :=
  exists_affineCoordinate_eq (⟨3⟩ : CoordinateIndex.{u}) (𝟙 _) (fun i ↦ if i = ⟨3⟩ then 1 else 0)
    (ite_eq_left rfl)

/-- The rational point $o = (0 : 0 : 0 : 1)$ of $\mathbf{P}^3$. -/
def vertex : Spec (.of k) ⟶ projectiveThreeSpace (Spec (.of k)) := (exists_vertex k).choose

/-- The point $o$ lies in the chart $x_3 \ne 0$. -/
theorem range_vertex_subset :
    Set.range (vertex k).base ⊆ coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u}) :=
  (exists_vertex k).choose_spec.choose

/-- The point $o$ is a section of $\mathbf{P}^3 \to \operatorname{Spec}(k)$. -/
@[reassoc (attr := simp)]
theorem vertex_comp_spaceMorphism : vertex k ≫ spaceMorphism k = 𝟙 _ :=
  (exists_vertex k).choose_spec.choose_spec.1

/-- The coordinates $x_i / x_3$ of $o$. -/
theorem affineCoordinate_vertex (i : CoordinateIndex.{u}) :
    affineCoordinate (⟨3⟩ : CoordinateIndex.{u}) (vertex k) (range_vertex_subset k) i =
      if i = ⟨3⟩ then 1 else 0 :=
  (exists_vertex k).choose_spec.choose_spec.2 i

/-- The point $o$ is closed. -/
instance : IsClosedImmersion (vertex k) :=
  have : IsClosedImmersion (vertex k ≫ spaceMorphism k) := by
    rw [vertex_comp_spaceMorphism]
    infer_instance
  .of_comp (vertex k) (spaceMorphism k)

variable {k} in
/-- A point of $\mathbf{P}^3$ with $x_0 = x_1 = x_2 = 0$ is $o$. -/
theorem mem_range_vertex {y : projectiveThreeSpace (Spec (.of k))}
    (hy : ∀ r : Fin 3, y ∉ coordinateOpen (Spec (.of k)) (⟨r.castSucc⟩ : CoordinateIndex.{u})) :
    y ∈ Set.range (vertex k) := by
  have h₃ : y ∈ coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u}) := by
    obtain ⟨⟨j⟩, hj⟩ := exists_mem_coordinateOpen y
    induction j using Fin.lastCases with
    | last => exact hj
    | cast r => exact absurd hj (hy r)
  let g := (projectiveThreeSpace (Spec (.of k))).fromSpecResidueField y
  have hg (s) : g s = y := (projectiveThreeSpace _).fromSpecResidueField_apply y s
  have hf : Set.range g.base ⊆ coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u}) := by
    rintro _ ⟨s, rfl⟩
    exact (hg s).symm ▸ h₃
  let s := g ≫ spaceMorphism k
  have hf' : Set.range (s ≫ vertex k).base ⊆
      coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u}) := by
    rintro _ ⟨z, rfl⟩
    exact range_vertex_subset k ⟨s z, rfl⟩
  have h : g = s ≫ vertex k := by
    refine eq_of_affineCoordinate_eq _ _ _ (by simp [s]) hf hf' fun ⟨i⟩ ↦ ?_
    rw [affineCoordinate_comp _ s (vertex k) (range_vertex_subset k), affineCoordinate_vertex]
    induction i using Fin.lastCases with
    | last => exact (affineCoordinate_self _ g hf).trans (by simp [Fin.last])
    | cast r =>
      have h₀ : pointCoordinate g _ hf ⟨r.castSucc⟩ = 0 := by
        by_contra h
        exact hy r (hg (IsLocalRing.closedPoint _) ▸
          range_subset_coordinateOpen_of_pointCoordinate_ne_zero g _ hf _ h ⟨_, rfl⟩)
      rw [ite_eq_right (by simpa using (Fin.castSucc_lt_last r).ne), map_zero]
      exact (map_eq_zero_iff _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective).1 h₀
  let z : Spec ((projectiveThreeSpace (Spec (.of k))).residueField y) := IsLocalRing.closedPoint _
  exact ⟨s z, congr($h z).symm.trans (hg z)⟩

/-- The matrix of the partners vanishes at $o$. -/
theorem evalMatrix_partnerMatrix_vertex :
    evalMatrix partnerMatrix
      (affineCoordinate (⟨3⟩ : CoordinateIndex.{u}) (vertex k) (range_vertex_subset k)) = 0 := by
  rw [evalMatrix_partnerMatrix]
  simp only [affineCoordinate_vertex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The module of the first surface has rank two at $o$. -/
instance isFiniteLocallyFreeOfRank_pullback_vertex_firstModule :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (vertex k)).obj (firstModule (Spec (.of k)))) (1 + 1) :=
  have ⟨e⟩ := (hasCoordinateMatrix_partnerMorphism _).nonempty_unitPair_iso_pullback _
    (cokernel.condition _) (cokernelIsCokernel _) _ (vertex k) (range_vertex_subset k)
    (evalMatrix_partnerMatrix_vertex k)
  (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 <|
    DCAG.Modules.isFiniteLocallyFreeOfRank_of_iso e 2 <|
      (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
        (Scheme.isFiniteLocallyFreeOfRank_unitPair _)

/-- The module of the second surface has rank two at $o$. -/
instance isFiniteLocallyFreeOfRank_pullback_vertex_secondModule :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (vertex k)).obj (secondModule (Spec (.of k)))) (1 + 1) :=
  have ⟨e⟩ := (hasCoordinateMatrix_dualMap_partnerMorphism _).nonempty_unitPair_iso_pullback _
    (cokernel.condition _) (cokernelIsCokernel _) _ (vertex k) (range_vertex_subset k)
    (by rw [evalMatrix_transpose, evalMatrix_partnerMatrix_vertex, Matrix.transpose_zero])
  (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 <|
    DCAG.Modules.isFiniteLocallyFreeOfRank_of_iso e 2 <|
      (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
        (Scheme.isFiniteLocallyFreeOfRank_unitPair _)

/-- The fibre of $Y_1$ over $o$ is a projective line. -/
theorem exists_isPullback_vertex_first :
    ∃ φ : AlgebraicGeometry.Proj (polyGrading k 1) ⟶
        projectiveBundle _ (firstModule (Spec (.of k))),
      IsPullback φ (projToSpecCoeff k 1)
        (projectiveBundleToBase (projectiveThreeSpace (Spec (.of k))) _) (vertex k) :=
  exists_isPullback_projToSpecCoeff (vertex k) _ 1

/-- The fibre of $Y_2$ over $o$ is a projective line. -/
theorem exists_isPullback_vertex_second :
    ∃ φ : AlgebraicGeometry.Proj (polyGrading k 1) ⟶
        projectiveBundle _ (secondModule (Spec (.of k))),
      IsPullback φ (projToSpecCoeff k 1)
        (projectiveBundleToBase (projectiveThreeSpace (Spec (.of k))) _) (vertex k) :=
  exists_isPullback_projToSpecCoeff (vertex k) _ 1

/-- Let $q \colon Y \to \mathbf{P}^3$ be a projective bundle which is the cubic surface outside $o$
and whose fibre over $o$ is a projective line. Then $Y$ has dimension two. -/
theorem IsCubicOverComplement.topologicalKrullDim_eq_two
    {Q : (projectiveThreeSpace (Spec (.of k))).Modules} [Q.IsQuasicoherent] [Q.IsFiniteType]
    (hQ : IsCubicOverComplement Q) (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {φ : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ projectiveBundle _ Q}
    (hφ : IsPullback φ (projToSpecCoeff k 1) (projectiveBundleToBase _ Q) (vertex k)) :
    topologicalKrullDim (projectiveBundle _ Q) = 2 := by
  have hc (r : Fin 3) : topologicalKrullDim
      (Spec (.of (MvPolynomial (Fin 3) k ⧸ Ideal.span {cubicChart k r}))) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_cubicChart h₂ h₃ r)
  have hφ₁ : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) ≤ 2 := by
    have h := DCAG.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 1 + 1) two_pos
    exact (h.trans (by norm_num : _ = (1 : WithBot ℕ∞))).le.trans one_le_two
  have hφ₂ : Set.range φ = projectiveBundleToBase _ Q ⁻¹' Set.range (vertex k) := by
    have h := Scheme.image_preimage_eq_of_isPullback hφ.flip Set.univ
    rwa [Set.preimage_univ, Set.image_univ, Set.image_univ] at h
  have : IsClosedImmersion φ := MorphismProperty.of_isPullback hφ.flip inferInstance
  refine le_antisymm (topologicalKrullDim_le_of_forall_exists_surjectiveOnStalks
    (structureMorphism Q) fun y ↦ ?_) ?_
  · by_cases hy : ∃ r : Fin 3, projectiveBundleToBase _ Q y ∈
        coordinateOpen (Spec (.of k)) (⟨r.castSucc⟩ : CoordinateIndex.{u})
    · obtain ⟨r, hr⟩ := hy
      obtain ⟨m, hm, hmr⟩ := hQ r
      exact ⟨_, m, inferInstance, inferInstance, (hc r).le, hmr ▸ hr⟩
    · have ho : projectiveBundleToBase _ Q y ∈ Set.range (vertex k) :=
        mem_range_vertex (not_exists.1 hy)
      exact ⟨_, φ, inferInstance, inferInstance, hφ₁, hφ₂.symm.subset ho⟩
  · obtain ⟨m, hm, -⟩ := hQ 0
    exact hc 0 ▸ m.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- **The surface $Y_1$ has dimension two.** -/
theorem topologicalKrullDim_first (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    topologicalKrullDim (projectiveBundle _ (firstModule (Spec (.of k)))) = 2 :=
  have ⟨_, hφ⟩ := exists_isPullback_vertex_first k
  (isCubicOverComplement_first _ (cokernel.condition _) (cokernelIsCokernel _)
    (hasCoordinateMatrix_partnerMorphism _)).topologicalKrullDim_eq_two k h₂ h₃ hφ

/-- **The surface $Y_2$ has dimension two.** -/
theorem topologicalKrullDim_second (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    topologicalKrullDim (projectiveBundle _ (secondModule (Spec (.of k)))) = 2 :=
  have ⟨_, hφ⟩ := exists_isPullback_vertex_second k
  (isCubicOverComplement_second _ (cokernel.condition _) (cokernelIsCokernel _)
    (hasCoordinateMatrix_dualMap_partnerMorphism _)).topologicalKrullDim_eq_two k h₂ h₃ hφ

end Vertex

/-- **The fibre product $Y_1 \times_{\mathbf{P}^3} Y_2$ has dimension two.** -/
theorem topologicalKrullDim_fibreProduct (k : Type u) [Field k]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    topologicalKrullDim (pullback
      (projectiveBundleToBase (projectiveThreeSpace _) (firstModule (Spec (.of k))))
      (projectiveBundleToBase (projectiveThreeSpace _) (secondModule (Spec (.of k)))) :
        Scheme.{u}) = 2 := by
  have := isProper_projectiveBundleToBase_of_isFiniteType _ (secondModule (Spec (.of k)))
  refine topologicalKrullDim_fibreProduct_eq_two (IsPullback.of_hasPullback _ _)
    (pullback.fst _ _ ≫ structureMorphism _) (vertex k) (fun x ↦ ?_)
    (topologicalKrullDim_first k h₂ h₃)
  by_cases hx : ∃ r : Fin 3, x ∈ coordinateOpen (Spec (.of k)) (⟨r.castSucc⟩ : CoordinateIndex.{u})
  · obtain ⟨r, hr⟩ := hx
    exact .inr (coordinateOpen_le_fittingGeneratorOpen_transpose _ (cokernel.condition _)
      (cokernelIsCokernel _) (hasCoordinateMatrix_dualMap_partnerMorphism _) r hr)
  · exact .inl (mem_range_vertex (not_exists.1 hx))

end DCAG.DeterminantalPartners
