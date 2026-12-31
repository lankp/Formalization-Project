/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCurve/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import SchemeTheory.Varieties.CurveAffineOrHProjective.Basic
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# The projective line over a field is a curve

Projective space `ℙᴺ_S` is covered by `N + 1` standard charts, each isomorphic to affine space
`𝔸ᴺ_S`. So it is reduced if `S` is. The two standard charts of the projective line `ℙ¹_k` over a
field are irreducible, and they meet, since otherwise the affine line would be proper over `k`.
Hence `ℙ¹_k` is integral. Its dimension is that of a nonempty open ([Stacks, Tag 0A21]), which is
one.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.affineSpaceCover`: the open cover of `ℙᴺ_S` by the `N + 1`
  standard charts.

## Main results

* `AlgebraicGeometry.ProjectiveSpace.opensRange_fromAffineSpace`: the image of the `i`-th chart is
  the preimage of `D₊(Tᵢ)`.
* `AlgebraicGeometry.ProjectiveSpace.iSup_opensRange_fromAffineSpace`: the `N + 1` standard charts
  cover `ℙᴺ_S`.
* `AlgebraicGeometry.isReduced_projectiveSpace`: `ℙᴺ_S` is reduced if `S` is.
* `AlgebraicGeometry.topologicalKrullDim_affineSpace`, `AlgebraicGeometry.isCurve_affineSpace` and
  `AlgebraicGeometry.not_isProper_affineSpace`: the affine line over a field has dimension one, is a
  curve and is not proper.
* `AlgebraicGeometry.irreducibleSpace_of_union_of_isPreirreducible`: a space covered by an open
  preirreducible subset and a preirreducible subset which meet is irreducible.
* `AlgebraicGeometry.inter_range_fromAffineSpace_nonempty`: the two standard charts of `ℙ¹_k` meet.
* `AlgebraicGeometry.irreducibleSpace_projectiveSpace_one` and
  `AlgebraicGeometry.isIntegral_projectiveSpace_one`: `ℙ¹_k` is irreducible and integral.
* `AlgebraicGeometry.topologicalKrullDim_projectiveSpace_one`: `ℙ¹_k` has dimension one.
* `AlgebraicGeometry.isCurve_projectiveSpaceOver_one`: `ℙ¹_k` is a curve over `k`.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 0A23](https://stacks.math.columbia.edu/tag/0A23)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ProjectiveSpace

/-- The image of the `i`-th standard chart `𝔸ᴺ_S ⟶ ℙᴺ_S` is the preimage of the open `D₊(Tᵢ)` of
`ℙᴺ_ℤ`. -/
theorem opensRange_fromAffineSpace (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    (fromAffineSpace.{u} N i S).opensRange =
      toProjectiveSpaceZ N S ⁻¹ᵁ standardChart.{u} N i := by
  rw [← opensRange_fromAffineSpaceZ N i]
  exact IsOpenImmersion.opensRange_eq_preimage_opensRange
    (isPullback_fromAffineSpace N i S).flip

/-- The `N + 1` standard charts cover `ℙᴺ_S`. See also [Stacks, Tag 01NG]. -/
theorem iSup_opensRange_fromAffineSpace (N : ℕ) (S : Scheme.{u}) :
    (⨆ i : Fin (N + 1), (fromAffineSpace.{u} N i S).opensRange) = ⊤ := by
  simp only [opensRange_fromAffineSpace]
  exact Scheme.Hom.iSup_preimage_eq_top _
    (DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top (ULift.{u} ℤ) N)

/-- Every point of `ℙᴺ_S` lies in one of the `N + 1` standard charts. -/
theorem exists_mem_range_fromAffineSpace (N : ℕ) (S : Scheme.{u})
    (x : ProjectiveSpace N S) :
    ∃ i : Fin (N + 1), x ∈ Set.range ((fromAffineSpace.{u} N i S).base) := by
  have hx : x ∈ (⨆ i : Fin (N + 1), (fromAffineSpace.{u} N i S).opensRange) := by
    rw [iSup_opensRange_fromAffineSpace N S]; trivial
  exact Opens.mem_iSup.mp hx

/-- The standard open cover of `ℙᴺ_S` by the `N + 1` charts `𝔸ᴺ_S ⟶ ℙᴺ_S`. -/
noncomputable def affineSpaceCover (N : ℕ) (S : Scheme.{u}) :
    (ProjectiveSpace N S).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin (N + 1)) (fun _ ↦ AffineSpace (ULift.{u} (Fin N)) S)
    (fun i ↦ fromAffineSpace.{u} N i S) (fun x ↦ by
      obtain ⟨i, y, hy⟩ := exists_mem_range_fromAffineSpace N S x
      exact ⟨i, y, hy⟩)

end ProjectiveSpace

/-- Projective space `ℙᴺ_S` over a reduced scheme `S` is reduced. -/
instance isReduced_projectiveSpace (N : ℕ) (S : Scheme.{u}) [IsReduced S] :
    IsReduced (ProjectiveSpace N S) := by
  have : ∀ i : (ProjectiveSpace.affineSpaceCover N S).I₀,
      IsReduced ((ProjectiveSpace.affineSpaceCover N S).X i) :=
    fun _ ↦ inferInstanceAs (IsReduced (AffineSpace (ULift.{u} (Fin N)) S))
  exact IsReduced.of_openCover _ (ProjectiveSpace.affineSpaceCover N S)

/-! ### Affine space on one coordinate over a field is a curve -/

/-- The affine line over a field, with the coordinate indexed by a one-element type, has dimension
one. -/
theorem topologicalKrullDim_affineSpace (k : Type u) [Field k] (ι : Type u) [Unique ι] :
    topologicalKrullDim (AffineSpace ι (Spec (.of k))) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (AffineSpace.SpecIso ι (.of k))).isHomeomorph,
    show topologicalKrullDim ↥(Spec (.of (MvPolynomial ι k)))
        = topologicalKrullDim (PrimeSpectrum (MvPolynomial ι k)) from rfl,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv k ι).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

/-- The affine line over a field, with the coordinate indexed by a one-element type, is a curve. -/
theorem isCurve_affineSpace (k : Type u) [Field k] (ι : Type u) [Unique ι] :
    IsCurve k (AffineSpace ι (Spec (.of k)) ↘ Spec (.of k)) :=
  { topologicalKrullDim_eq_one := topologicalKrullDim_affineSpace k ι }

/-- The affine line over a field `k`, with the coordinate indexed by a one-element type, is not
proper over `k`. -/
theorem not_isProper_affineSpace (k : Type u) [Field k] (ι : Type u) [Unique ι] :
    ¬ IsProper (AffineSpace ι (Spec (.of k)) ↘ Spec (.of k)) := by
  intro hproper
  have := hproper
  have := isCurve_affineSpace k ι
  exact not_isAffine_of_isCurve k (AffineSpace ι (Spec (.of k)) ↘ Spec (.of k)) inferInstance

/-! ### The projective line over a field is an integral curve -/

/-- Let `X = U ∪ V` be a topological space with `U` open. If `U` and `V` are preirreducible and
meet, then `X` is irreducible. -/
theorem irreducibleSpace_of_union_of_isPreirreducible {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hcover : U ∪ V = Set.univ)
    (hU : IsPreirreducible U) (hV : IsPreirreducible V) (hmeet : (U ∩ V).Nonempty) :
    IrreducibleSpace X := by
  obtain ⟨p, hpU, hpV⟩ := hmeet
  have hdense : Dense U := by
    refine dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_
    obtain ⟨x, hxW⟩ := hWne
    rcases (Set.eq_univ_iff_forall.mp hcover x) with hxU | hxV
    · exact ⟨x, hxW, hxU⟩
    · obtain ⟨y, hyV, hyW, hyU⟩ := hV W U hWo hUo ⟨x, hxV, hxW⟩ ⟨p, hpV, hpU⟩
      exact ⟨y, hyW, hyU⟩
  have : PreirreducibleSpace X :=
    (preirreducibleSpace_iff X).mpr (hdense.closure_eq ▸ hU.closure)
  exact ⟨⟨p⟩⟩

/-- If `𝔸ᴺ_S` is irreducible, then the image of each standard chart of `ℙᴺ_S` is preirreducible. -/
theorem isPreirreducible_range_fromAffineSpace (N : ℕ) (S : Scheme.{u})
    [IrreducibleSpace (AffineSpace (ULift.{u} (Fin N)) S)] (i : Fin (N + 1)) :
    IsPreirreducible (Set.range ((ProjectiveSpace.fromAffineSpace.{u} N i S).base)) := by
  have h := ((preirreducibleSpace_iff (AffineSpace (ULift.{u} (Fin N)) S)).mp inferInstance).image
    ((ProjectiveSpace.fromAffineSpace.{u} N i S).base) (by fun_prop)
  rwa [Set.image_univ] at h

/-- The two standard charts of `ℙ¹_S` cover it. -/
theorem union_range_fromAffineSpace_one (S : Scheme.{u}) :
    Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 0 S).base) ∪
        Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 1 S).base) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := ProjectiveSpace.exists_mem_range_fromAffineSpace 1 S x
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- The two standard charts of the projective line over a field meet. -/
theorem inter_range_fromAffineSpace_nonempty (k : Type u) [Field k] :
    (Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).base) ∩
      Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 1 (Spec (.of k))).base)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcompl : Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).base)
      = (Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 1 (Spec (.of k))).base))ᶜ := by
    refine Set.ext fun x ↦ ⟨fun hx hx1 ↦ ?_, fun hx ↦ ?_⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, hx1⟩
    · exact ((Set.eq_univ_iff_forall.mp
        (union_range_fromAffineSpace_one (Spec (.of k)))) x).resolve_right hx
  have hclosed : IsClosed
      (Set.range ((ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).base)) := by
    rw [hcompl]
    exact (ProjectiveSpace.fromAffineSpace.{u} 1 1 (Spec (.of k))).opensRange.isOpen.isClosed_compl
  have : IsClosedImmersion (ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))) :=
    IsClosedImmersion.of_isPreimmersion _ hclosed
  have hproper : IsProper (AffineSpace (ULift.{u} (Fin 1)) (Spec (.of k)) ↘ Spec (.of k)) := by
    rw [← ProjectiveSpace.fromAffineSpace_over 1 0 (Spec (.of k))]
    infer_instance
  exact not_isProper_affineSpace k (ULift.{u} (Fin 1)) hproper

/-- The projective line over a field is irreducible. -/
instance irreducibleSpace_projectiveSpace_one (k : Type u) [Field k] :
    IrreducibleSpace (ProjectiveSpace 1 (Spec (.of k))) :=
  irreducibleSpace_of_union_of_isPreirreducible
    (ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).opensRange.isOpen
    (union_range_fromAffineSpace_one (Spec (.of k)))
    (isPreirreducible_range_fromAffineSpace 1 (Spec (.of k)) 0)
    (isPreirreducible_range_fromAffineSpace 1 (Spec (.of k)) 1)
    (inter_range_fromAffineSpace_nonempty k)

/-- The projective line over a field is integral. -/
instance isIntegral_projectiveSpace_one (k : Type u) [Field k] :
    IsIntegral (ProjectiveSpace 1 (Spec (.of k))) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- Affine `N`-space is isomorphic, as a scheme, to the image of its `i`-th chart immersion. -/
private noncomputable def affineSpaceIsoOpensRange (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    AffineSpace (ULift.{u} (Fin N)) S ≅
      (ProjectiveSpace.fromAffineSpace.{u} N i S).opensRange.toScheme :=
  IsOpenImmersion.isoOfRangeEq (ProjectiveSpace.fromAffineSpace.{u} N i S)
    (ProjectiveSpace.fromAffineSpace.{u} N i S).opensRange.ι (by simp)

/-- The projective line over a field has dimension one. -/
theorem topologicalKrullDim_projectiveSpace_one (k : Type u) [Field k] :
    topologicalKrullDim (ProjectiveSpace 1 (Spec (.of k))) = 1 := by
  have hdim := topologicalKrullDim_eq_of_isOpen k (ProjectiveSpace 1 (Spec (.of k)))
    (ProjectiveSpace 1 (Spec (.of k)) ↘ Spec (.of k))
    (ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).opensRange
    (ProjectiveSpace.fromAffineSpace.{u} 1 0 (Spec (.of k))).opensRange.isOpen
    (by
      obtain ⟨x, hx, -⟩ := inter_range_fromAffineSpace_nonempty k
      exact ⟨x, hx⟩)
  refine hdim.trans ?_
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso
      (affineSpaceIsoOpensRange 1 0 (Spec (.of k)))).isHomeomorph).symm.trans
    (topologicalKrullDim_affineSpace k (ULift.{u} (Fin 1)))

/-- The projective line over a field is a curve over the field, `AlgebraicGeometry.IsCurve`
([Stacks, Tag 0A23]). -/
@[ega "I 5.5.11"]
theorem isCurve_projectiveSpaceOver_one (k : Type u) [Field k] :
    IsCurve k (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) := by
  have hint : IsIntegral (projectiveSpaceOver 1 (Spec (.of k))) :=
    isIntegral_projectiveSpace_one k
  have hproper : IsProper (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) := inferInstance
  have hqc : QuasiCompact (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) := inferInstance
  have hvar : IsVariety k (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) := IsVariety.mk
  exact (isCurve_iff k _).mpr ⟨hvar, topologicalKrullDim_projectiveSpace_one k⟩

end AlgebraicGeometry
