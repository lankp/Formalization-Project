/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteLocusOnCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import SchemeTheory.Descent.Germs.FiberDimension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleChartAtPointYoneda
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Open subspaces of a chart and the quasi-finite locus

The open subspaces of the algebraic space given by a scheme `V` correspond to the open subsets of
`V`. The points at which a morphism of algebraic spaces is quasi-finite form an open subspace; for a
morphism of schemes that is locally of finite type, it corresponds to the quasi-finite locus of
Mathlib.

## References

* [Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Point sets of inverse images, and descent of open subspaces -/

section Preimage

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A point lies in the inverse image of a subfunctor if and only if its image lies in the
subfunctor. -/
theorem mem_pointsRange_preimage_iff (g : Y ⟶ X) (Z : Subfunctor X) (x : points B S hS Y) :
    x ∈ Set.range (pointsMap B S hS (Z.preimage g).toFunctor (Z.preimage g).ι) ↔
      pointsMap B S hS Y g x ∈ Set.range (pointsMap B S hS Z.toFunctor Z.ι) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨pointsMap B S hS (Z.preimage g).toFunctor (Z.fromPreimage g) q, ?_⟩
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ :=
      exists_points_of_isPullback B S hS (Subfunctor.isPullback_preimage g Z) z x hz
    exact ⟨w, hw⟩

/-- The points of the inverse image of a subfunctor are the inverse image of its points. -/
theorem pointsRange_preimage (g : Y ⟶ X) (Z : Subfunctor X) :
    Set.range (pointsMap B S hS (Z.preimage g).toFunctor (Z.preimage g).ι) =
      pointsMap B S hS Y g ⁻¹' Set.range (pointsMap B S hS Z.toFunctor Z.ι) :=
  Set.ext fun x ↦ mem_pointsRange_preimage_iff B S hS g Z x

/-- Two open subspaces are equal if their inverse images along a surjective morphism are. -/
theorem eq_of_preimage_eq_of_isSurjective (g : Y ⟶ X) (hg : IsSurjective B S hS g)
    {A A' : Subfunctor X} (hA : IsOpenSubspace B S hS A) (hA' : IsOpenSubspace B S hS A')
    (h : A.preimage g = A'.preimage g) : A = A' := by
  have hpts : Set.range (pointsMap B S hS A.toFunctor A.ι) =
      Set.range (pointsMap B S hS A'.toFunctor A'.ι) := by
    ext x
    obtain ⟨z, rfl⟩ := hg x
    rw [← mem_pointsRange_preimage_iff, ← mem_pointsRange_preimage_iff, h]
  exact eq_of_range_pointsMap_ι_eq B S hS hA hA' hpts

end Preimage

/-! ### The image of an open immersion -/

section Range

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The isomorphism from the source of a monomorphism of presheaves to its image. -/
noncomputable def rangeIsoOfMono (p : F ⟶ G) [Mono p] : F ≅ (Subfunctor.range p).toFunctor :=
  asIso (Subfunctor.toRange p)

/-- The isomorphism `rangeIsoOfMono p`, followed by the inclusion of the image, is `p`. -/
@[simp]
theorem rangeIsoOfMono_hom_ι (p : F ⟶ G) [Mono p] :
    (rangeIsoOfMono B S hS p).hom ≫ (Subfunctor.range p).ι = p :=
  Subfunctor.toRange_ι p

/-- The inverse of `rangeIsoOfMono p`, followed by `p`, is the inclusion of the image. -/
@[simp]
theorem rangeIsoOfMono_inv_comp (p : F ⟶ G) [Mono p] :
    (rangeIsoOfMono B S hS p).inv ≫ p = (Subfunctor.range p).ι :=
  (Iso.inv_comp_eq _).2 (rangeIsoOfMono_hom_ι B S hS p).symm

end Range

/-! ### Open subspaces of a chart -/

section Charts

variable {V W : BigFppfOver B S hS}

/-- The open subspace of the algebraic space given by `V` whose points are those of the open subset
`Q` of the scheme `V`. -/
def subspaceOfOpens (V : BigFppfOver B S hS)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) : Subfunctor (yoneda.obj V) :=
  openSubspaceOfPoints B S hS (yoneda.obj V) (pointsToScheme B S hS V ⁻¹' (Q : Set _))

/-- The points of `subspaceOfOpens B S hS V Q` are those whose point of the scheme `V` lies in `Q`.
-/
theorem range_pointsMap_subspaceOfOpens (V : BigFppfOver B S hS)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    Set.range (pointsMap B S hS (subspaceOfOpens B S hS V Q).toFunctor
        (subspaceOfOpens B S hS V Q).ι) =
      pointsToScheme B S hS V ⁻¹' (Q : Set _) :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS _

/-- The subfunctor `subspaceOfOpens B S hS V Q` is an open subspace. -/
theorem isOpenSubspace_subspaceOfOpens (V : BigFppfOver B S hS)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    IsOpenSubspace B S hS (subspaceOfOpens B S hS V Q) := by
  refine isOpenSubspace_openSubspaceOfPoints B S hS (isAlgebraicSpace_yoneda B S hS V) _ ?_
  rw [isOpen_pointTopology_yoneda_iff_isOpen_image,
    Set.image_preimage_eq _ (surjective_pointsToScheme B S hS V)]
  exact Q.isOpen

/-- The comparison of the points of the algebraic space and of the scheme is natural. -/
private theorem pointsToScheme_comp_pointsMap_yoneda (m : W ⟶ V) :
    pointsToScheme B S hS V ∘ pointsMap B S hS (yoneda.obj W) (yoneda.map m) =
      (BigFppfOver.toScheme B S hS).map m ∘ pointsToScheme B S hS W :=
  funext fun z ↦ pointsToScheme_pointsMap_yoneda B S hS m z

/-- Two open subspaces of the algebraic space given by a scheme are equal if they have the same
points in the scheme. -/
theorem eq_of_image_pointsToScheme_eq {A A' : Subfunctor (yoneda.obj V)}
    (hA : IsOpenSubspace B S hS A) (hA' : IsOpenSubspace B S hS A')
    (h : pointsToScheme B S hS V '' Set.range (pointsMap B S hS A.toFunctor A.ι) =
      pointsToScheme B S hS V '' Set.range (pointsMap B S hS A'.toFunctor A'.ι)) :
    A = A' :=
  eq_of_range_pointsMap_ι_eq B S hS hA hA'
    ((Set.image_eq_image (injective_pointsToScheme B S hS V)).mp h)

/-- The image of an open immersion of schemes over `S` is the open subspace given by its image in
the scheme. -/
theorem range_yoneda_map_eq_subspaceOfOpens (i : W ⟶ V)
    (hi : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens)
    (hQ : Set.range ((BigFppfOver.toScheme B S hS).map i) = (Q : Set _)) :
    Subfunctor.range (yoneda.map i) = subspaceOfOpens B S hS V Q := by
  have hopen : IsOpenImmersion B S hS (yoneda.map i) :=
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ i).2 hi
  have _ : Mono (yoneda.map i) := mono_of_presheaf_isOpenImmersion hopen
  refine eq_of_image_pointsToScheme_eq B S hS
    (isOpenSubspace_subfunctorRange B S hS (isAlgebraicSpace_yoneda B S hS W) hopen)
    (isOpenSubspace_subspaceOfOpens B S hS V Q) ?_
  rw [range_pointsMap_ι_range, range_pointsMap_subspaceOfOpens,
    Set.image_preimage_eq _ (surjective_pointsToScheme B S hS V), ← hQ,
    ← Set.range_comp, pointsToScheme_comp_pointsMap_yoneda, Set.range_comp,
    (surjective_pointsToScheme B S hS W).range_eq, Set.image_univ]

/-- The inverse image of `subspaceOfOpens B S hS V Q` along a morphism `m` of schemes is given by `m
⁻¹ᵁ Q`. -/
theorem subspaceOfOpens_preimage_yoneda_map (m : W ⟶ V)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    (subspaceOfOpens B S hS V Q).preimage (yoneda.map m) =
      subspaceOfOpens B S hS W ((BigFppfOver.toScheme B S hS).map m ⁻¹ᵁ Q) := by
  refine eq_of_image_pointsToScheme_eq B S hS
    (isOpenSubspace_preimage B S hS (yoneda.map m) _ (isAlgebraicSpace_yoneda B S hS V)
      (isAlgebraicSpace_yoneda B S hS W) (isOpenSubspace_subspaceOfOpens B S hS V Q))
    (isOpenSubspace_subspaceOfOpens B S hS W _) ?_
  rw [pointsRange_preimage, range_pointsMap_subspaceOfOpens,
    range_pointsMap_subspaceOfOpens, ← Set.preimage_comp,
    pointsToScheme_comp_pointsMap_yoneda, Set.preimage_comp,
    Set.image_preimage_eq _ (surjective_pointsToScheme B S hS W),
    Set.image_preimage_eq _ (surjective_pointsToScheme B S hS W), Scheme.Hom.coe_preimage]

end Charts

/-! ### The quasi-finite locus as an open subspace -/

section QuasiFiniteLocus

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The open subspace of the points at which a morphism of algebraic spaces is quasi-finite. -/
def quasiFiniteLocusSubspace (f : X ⟶ Y) : Subfunctor X :=
  openSubspaceOfPoints B S hS X {x | IsQuasiFiniteAt B S hS f x}

/-- The points of `quasiFiniteLocusSubspace B S hS f` are those at which `f` is quasi-finite. -/
theorem range_pointsMap_quasiFiniteLocusSubspace (f : X ⟶ Y) :
    Set.range (pointsMap B S hS (quasiFiniteLocusSubspace B S hS f).toFunctor
        (quasiFiniteLocusSubspace B S hS f).ι) = {x | IsQuasiFiniteAt B S hS f x} :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS _

/-- The subfunctor `quasiFiniteLocusSubspace B S hS f` is an open subspace. -/
theorem isOpenSubspace_quasiFiniteLocusSubspace (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) :
    IsOpenSubspace B S hS (quasiFiniteLocusSubspace B S hS f) :=
  isOpenSubspace_openSubspaceOfPoints B S hS hX _ (isOpen_setOf_isQuasiFiniteAt B S hS f)

/-- A morphism of schemes that is locally of finite type is quasi-finite at a point if and only if
it is quasi-finite there as a morphism of algebraic spaces. -/
theorem isQuasiFiniteAt_yoneda_map_iff {V W : BigFppfOver B S hS} (k : W ⟶ V)
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map k)]
    (x : points B S hS (yoneda.obj W)) :
    IsQuasiFiniteAt B S hS (yoneda.map k) x ↔
      ((BigFppfOver.toScheme B S hS).map k).QuasiFiniteAt (pointsToScheme B S hS W x) := by
  rw [isQuasiFiniteAt_iff_holdsOnEveryEtaleChartAtPoint B S hS
      (isAlgebraicSpace_yoneda B S hS W) (isAlgebraicSpace_yoneda B S hS V) (yoneda.map k) x,
    holdsOnEveryEtaleChartAtPoint_yoneda_map_iff B S hS _
      (MorphismOfGerms.hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget _
        locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget) k x,
    ← quasiFiniteAt_iff_hasRepresentativeWithProperty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨finiteTypeAt_of_locallyOfFiniteType _ _, h⟩⟩

/-- The quasi-finite locus of a morphism of schemes `k` that is locally of finite type, as a
morphism of algebraic spaces, is given by the open subset `quasiFiniteLocus` of `k`. -/
theorem quasiFiniteLocusSubspace_yoneda_map {V W : BigFppfOver B S hS} (k : W ⟶ V)
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map k)] :
    quasiFiniteLocusSubspace B S hS (yoneda.map k) =
      subspaceOfOpens B S hS W ((BigFppfOver.toScheme B S hS).map k).quasiFiniteLocus :=
  congrArg (openSubspaceOfPoints B S hS (yoneda.obj W))
    (Set.ext fun x ↦ isQuasiFiniteAt_yoneda_map_iff B S hS k x)

end QuasiFiniteLocus

/-! ### The image of an open immersion out of an open subspace -/

section FromPreimage

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The two inclusions between equal subfunctors are inverse to each other. -/
private theorem homOfLe_comp_homOfLe {G₁ G₂ : Subfunctor F} (h₁ : G₁ ≤ G₂) (h₂ : G₂ ≤ G₁) :
    Subfunctor.homOfLe h₁ ≫ Subfunctor.homOfLe h₂ = 𝟙 _ := by
  apply (cancel_mono G₁.ι).mp
  rw [Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.homOfLe_ι, Category.id_comp]

/-- Let `A` be a subfunctor of `F` on which `p : F ⟶ G` is a monomorphism. If `A` is the inverse
image of its image `p A`, then `A ⟶ p A` is an isomorphism. -/
theorem isIso_fromPreimage_range_of_preimage_eq (p : F ⟶ G) (A : Subfunctor F)
    [Mono (A.ι ≫ p)] (h : (Subfunctor.range (A.ι ≫ p)).preimage p = A) :
    IsIso ((Subfunctor.range (A.ι ≫ p)).fromPreimage p) := by
  have hψ : IsIso (Subfunctor.homOfLe (le_of_eq h)) :=
    ⟨⟨Subfunctor.homOfLe (le_of_eq h.symm), homOfLe_comp_homOfLe B S hS _ _,
      homOfLe_comp_homOfLe B S hS _ _⟩⟩
  have hfac : (Subfunctor.range (A.ι ≫ p)).fromPreimage p =
      Subfunctor.homOfLe (le_of_eq h) ≫ Subfunctor.toRange (A.ι ≫ p) := by
    apply (cancel_mono (Subfunctor.range (A.ι ≫ p)).ι).mp
    rw [Subfunctor.fromPreimage_ι, Category.assoc, Subfunctor.toRange_ι, ← Category.assoc,
      Subfunctor.homOfLe_ι]
  rw [hfac]
  infer_instance

end FromPreimage

end AlgebraicGeometry.Space

end
