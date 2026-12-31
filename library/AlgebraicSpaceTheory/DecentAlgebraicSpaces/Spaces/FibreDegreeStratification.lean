/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FibreDegreeStratification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleImageSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import Preliminaries.Categories.PullbackCancelMono
public import SchemeTheory.Descent.LocalOnTarget.Integral
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeOpenness

/-!
# The stratification of an algebraic space by the degree of a fibre

Let `W` be a scheme and `X` an algebraic space over a scheme `S`, and let `W ⟶ X` be flat, locally
of finite presentation, separated and locally quasi-finite. There is a descending chain of open
subspaces `X = X₀ ⊇ X₁ ⊇ X₂ ⊇ …` such that a field-valued point `Spec k ⟶ X` factors through `X_d`
if and only if the fibre `W ×_X Spec k` has degree at least `d` over `k`.

## Main definitions

* `AlgebraicGeometry.Space.DegreeGe`: a morphism of schemes has degree at least `d` if it is not
  finite, or finite locally free of a degree at least `d`

## Main results

* `AlgebraicGeometry.Space.exists_antitone_isOpenSubspace_iff_fibre_degree_ge`: the stratification
* `AlgebraicGeometry.Space.exists_antitone_opens_of_etale_chart`: the stratification of an étale
  chart
* `AlgebraicGeometry.Space.exists_not_fibre_degree_ge_of_isDecentSpace`: the fibres of a
  quasi-compact étale chart of a decent algebraic space have finite degrees
* `AlgebraicGeometry.Space.exists_isOpenSubspace_etaleImage`: the image of an étale chart is an open
  subspace
* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_of_rank_lt`: a chart whose fibres have
  bounded degrees has universally bounded fibres

## Implementation notes

The degree of a fibre is the rank of a finite locally free morphism. A fibre that is not finite
counts as having infinite degree.

## References

* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 06NF](https://stacks.math.columbia.edu/tag/06NF)
* [Stacks Project, Tag 086R](https://stacks.math.columbia.edu/tag/086R)
* [Stacks Project, Tag 086T](https://stacks.math.columbia.edu/tag/086T)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-! ### A degree fact at the level of schemes -/

/-- An open subscheme of a scheme that is finite locally free of rank `r` over a field is finite
locally free of a rank at most `r`. -/
theorem exists_rank_le_of_isOpenImmersion_over_field {k : Type u} [Field k]
    {A C : Scheme.{u}} (i : C ⟶ A) [IsOpenImmersion i] (p : A ⟶ Spec (.of k)) (r : ℕ)
    (hr : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r) :
    ∃ s : ℕ, s ≤ r ∧ DCAG.Morphisms.IsFiniteLocallyFreeOfRank (i ≫ p) s := by
  let : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r := hr
  obtain ⟨hfin, hflat, hlfp⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).1
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p r)
  let : IsFinite p := hfin
  let : Flat p := hflat
  let : LocallyOfFinitePresentation p := hlfp
  let : IsArtinianScheme A :=
    { toIsLocallyArtinian := IsLocallyArtinian.of_locallyQuasiFinite p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  have hdisc : DiscreteTopology A :=
    (IsArtinianScheme.iff_isNoetherian_and_discreteTopology.mp inferInstance).2
  let : IsClosedImmersion i := .of_isPreimmersion i (isClosed_discrete (Set.range i.base))
  let : IsFinite (i ≫ p) := inferInstance
  let : Flat (i ≫ p) := inferInstance
  let : LocallyOfFinitePresentation (i ≫ p) := inferInstance
  let : LocallyQuasiFinite (i ≫ p) := inferInstance
  let : LocallyOfFiniteType (i ≫ p) := inferInstance
  have hcs : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  obtain ⟨s, hs, -⟩ := existsUnique_rank_of_bounded_fiber (i ≫ p)
    (hasUniversallyBoundedFibers_of_locallyQuasiFinite (i ≫ p)) (default : Spec (.of k))
  have hsrank : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (i ≫ p) s :=
    rank_of_constant_fiber_rank (i ≫ p) s fun t => by
      rwa [Subsingleton.elim t (default : Spec (.of k))]
  exact ⟨s, finite_open_rank_le_of_field i p r s hr hsrank, hsrank⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Representability of a morphism from a scheme -/

/-- A morphism from a scheme to an algebraic space is representable. -/
theorem relativelyRepresentable_of_isAlgebraicSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W : BigFppfOver B S hS} (f : yoneda.obj W ⟶ X) :
    yoneda.relativelyRepresentable f :=
  (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X)).1
    hX.diagonal_representable f

/-! ### Properties of étale charts -/

/-- Let `P` be a property of morphisms of schemes that holds for étale morphisms. A representable
étale morphism of presheaves has `P` after every representable base change. -/
theorem presheaf_of_presheafEtale {P : MorphismProperty Scheme.{u}}
    (hP : (@Etale.{u} : MorphismProperty Scheme.{u}) ≤ P)
    {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {φ : G ⟶ H}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf φ :=
  MorphismProperty.relative_monotone (F := yoneda)
    (fun _ _ _ hk => hP _ _ _ hk) _ hφ

/-- A representable étale morphism is flat. -/
theorem isFlat_of_presheafEtale {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {φ : G ⟶ H}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    IsFlat B S hS φ :=
  presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS (@Flat.{u})
    (fun i p hi hp => by
      have : Etale i := hi
      have : Flat p := hp
      infer_instance) φ
    (presheaf_of_presheafEtale B S hS (fun _ _ k hk => by
      have : Etale k := hk
      infer_instance) hφ)

/-- A representable étale morphism is locally of finite presentation. -/
theorem isLocallyOfFinitePresentation_of_presheafEtale
    {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {φ : G ⟶ H}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    IsLocallyOfFinitePresentation B S hS φ :=
  presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS
    (@LocallyOfFinitePresentation.{u})
    (fun i p hi hp => by
      have : Etale i := hi
      have : LocallyOfFinitePresentation p := hp
      infer_instance) φ
    (presheaf_of_presheafEtale B S hS (fun _ _ k hk => by
      have : Etale k := hk
      infer_instance) hφ)

/-- A representable étale morphism is locally quasi-finite. -/
theorem isLocallyQuasiFinite_of_presheafEtale
    {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {φ : G ⟶ H}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    IsLocallyQuasiFinite B S hS φ :=
  presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite B S hS φ
    (presheaf_of_presheafEtale B S hS (fun _ _ k hk => by
      have : Etale k := hk
      exact ⟨inferInstance, (locallyQuasiFinite_of_etale k).2⟩) hφ)

/-- A morphism from a separated scheme to a presheaf is separated. -/
theorem isSeparated_of_scheme_isSeparated {U : BigFppfOver B S hS}
    (hU : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : yoneda.obj U ⟶ X) :
    IsSeparated B S hS φ :=
  isSeparated_of_isSeparatedOver B S hS (isSeparatedOver_yoneda_obj B S hS U hU) φ

/-! ### The image of an étale chart -/

/-- Let `U ⟶ X` be an étale chart of an algebraic space. Its image is an open subspace `X'` of `X`,
and `U ⟶ X'` is étale and surjective ([Stacks, Tag 06NF]). -/
theorem exists_isOpenSubspace_etaleImage {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    ∃ (X' : Subfunctor X) (ψ : yoneda.obj U ⟶ X'.toFunctor),
      IsOpenSubspace B S hS X' ∧ ψ ≫ X'.ι = φ ∧
      (MorphismProperty.inverseImage (@Surjective.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ ∧
      (MorphismProperty.inverseImage (@Etale.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ ∧
      Set.range (pointsMap B S hS X'.toFunctor X'.ι) =
        Set.range (pointsMap B S hS (yoneda.obj U) φ) := by
  have hopen := (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS φ
    hφ).isOpen_range
  set X' := openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS (yoneda.obj U) φ))
    with hX'def
  have hX'open : IsOpenSubspace B S hS X' :=
    isOpenSubspace_openSubspaceOfPoints B S hS hX _ hopen
  have hX'image : Set.range (pointsMap B S hS X'.toFunctor X'.ι) =
      Set.range (pointsMap B S hS (yoneda.obj U) φ) :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS _
  refine ⟨X', factorThroughEtaleImage B S hS hX U φ X' hX'open hX'image, hX'open,
    factorThroughEtaleImage_comp B S hS hX U φ X' hX'open hX'image, ?_, ?_, hX'image⟩
  · exact surjective_factor_through_etaleImage B S hS U φ X' hX'open hX'image _
      (factorThroughEtaleImage_comp B S hS hX U φ X' hX'open hX'image)
  · exact etale_factor_through_etaleImage B S hS U φ hφ X' hX'open _
      (factorThroughEtaleImage_comp B S hS hX U φ X' hX'open hX'image)

/-! ### Universally bounded fibres -/

/-- Let `V` be an open subscheme of `U` whose morphism to `X` factors through a subspace `X'`, and
let `T ⟶ X'` be a morphism from a scheme. Then `V ×_{X'} T` is an open subscheme of `U ×_X T`. -/
private theorem exists_isPullback_openSiteObject {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X} (hφ : yoneda.relativelyRepresentable φ)
    {V : ((BigFppfOver.toScheme B S hS).obj U).Opens} {X' : Subfunctor X}
    {ψ : yoneda.obj (openSiteObject B S hS U V) ⟶ X'.toFunctor}
    (hψ : ψ ≫ X'.ι = yoneda.map (openSiteObjectHom B S hS U V) ≫ φ)
    {T : BigFppfOver B S hS} (ξ : yoneda.obj T ⟶ X'.toFunctor) :
    ∃ (W : BigFppfOver B S hS) (j : W ⟶ hφ.pullback (ξ ≫ X'.ι))
      (i : yoneda.obj W ⟶ yoneda.obj (openSiteObject B S hS U V)),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
        IsPullback i (yoneda.map (j ≫ hφ.snd (ξ ≫ X'.ι))) ψ ξ := by
  let : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) := by
    apply comp_preservesLimitsOfShape
  obtain ⟨f, hf⟩ := yoneda.map_surjective (hφ.fst (ξ ≫ X'.ι))
  let j := openSiteObjectHom B S hS U V
  have hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion V.ι)
  have hsq := ((IsPullback.of_hasPullback f j).map yoneda).flip.paste_vert
    (hf ▸ hφ.isPullback (ξ ≫ X'.ι))
  rw [← Functor.map_comp] at hsq
  exact ⟨pullback f j, pullback.fst f j, yoneda.map (pullback.snd f j),
    MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      ((IsPullback.of_hasPullback f j).map (BigFppfOver.toScheme B S hS)).flip hj,
    isPullback_of_comp_mono X'.ι (hψ ▸ hsq)⟩

/-- Let `φ : U ⟶ X` be a morphism from a scheme to an algebraic space, `V` an open subscheme of `U`,
and `X'` a subspace of `X` through which `V ⟶ X` factors. If the fibre of `φ` over every
field-valued point of `X'` is finite locally free of a rank less than `n`, then `V ⟶ X'` has
universally bounded fibres. -/
theorem hasUniversallyBoundedFibers_of_rank_lt
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (V : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    {X' : Subfunctor X} (ψ : yoneda.obj (openSiteObject B S hS U V) ⟶ X'.toFunctor)
    (hψ : ψ ≫ X'.ι = yoneda.map (openSiteObjectHom B S hS U V) ≫ φ) (n : ℕ)
    (hbound : ∀ (k : Type u) [Field k] (T : BigFppfOver B S hS),
      ((BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) →
      ∀ ξ : yoneda.obj T ⟶ X'.toFunctor, ∃ r : ℕ, r < n ∧
        IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
          ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd (ξ ≫ X'.ι))) r) :
    HasUniversallyBoundedFibers B S hS (openSiteObject B S hS U V) ψ := by
  refine ⟨(n : ℤ), fun k _ T e ξ ↦ ?_⟩
  obtain ⟨r, hrn, hr⟩ := hbound k T e ξ
  obtain ⟨W, j, i, hj, hsq⟩ := exists_isPullback_openSiteObject B S hS
    (relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ) hψ ξ
  obtain ⟨s, hsr, hs⟩ := exists_rank_le_of_isOpenImmersion_over_field
    ((BigFppfOver.toScheme B S hS).map j) ((BigFppfOver.toScheme B S hS).map _ ≫ e.hom) r
    (((IsFiniteLocallyFreeOfRank.property.{u} r).cancel_right_of_respectsIso _ e.hom).2 hr)
  refine ⟨W, _, i, s, by exact_mod_cast (hsr.trans_lt hrn).le, ?_, hsq⟩
  refine ((IsFiniteLocallyFreeOfRank.property.{u} s).cancel_right_of_respectsIso _ e.hom).1 ?_
  rwa [Functor.map_comp, Category.assoc]

/-! ### The degree condition on a morphism of schemes -/

/-- A morphism of schemes has degree at least `d` if it is not finite, or finite locally free of a
rank `r ≥ d`. -/
def DegreeGe {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) : Prop :=
  ¬ _root_.AlgebraicGeometry.IsFinite f ∨ ∃ r : ℕ, d ≤ r ∧ IsFiniteLocallyFreeOfRank f r

/-- A morphism of schemes has degree at least `d` if and only if it is not finite or is finite
locally free of a rank `r ≥ d`. -/
theorem degreeGe_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) :
    DegreeGe f d ↔ (¬ _root_.AlgebraicGeometry.IsFinite f ∨
      ∃ r : ℕ, d ≤ r ∧ IsFiniteLocallyFreeOfRank f r) :=
  Iff.rfl

/-- A morphism whose degree is at least `0` and not at least `n` is finite locally free of a rank
less than `n`. -/
theorem exists_rank_lt_of_degree_ge_zero_of_not_degree_ge {A C : Scheme.{u}} {f : A ⟶ C} {n : ℕ}
    (h0 : DegreeGe f 0) (hn : ¬ DegreeGe f n) :
    ∃ r : ℕ, r < n ∧ IsFiniteLocallyFreeOfRank f r := by
  obtain ⟨hfin, hno⟩ := not_or.1 hn
  obtain ⟨r, -, hr⟩ := h0.resolve_left hfin
  exact ⟨r, not_le.1 fun h ↦ hno ⟨r, h, hr⟩, hr⟩

/-- A scheme over a field that is finite locally free of rank `r` does not have degree at least `d`
for `d > r`. -/
theorem not_degreeGe_of_isFiniteLocallyFreeOfRank {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {r d : ℕ} (hf : IsFiniteLocallyFreeOfRank f r) (hd : r < d) :
    ¬ DegreeGe f d := by
  rintro (hnf | ⟨t, ht, hft⟩)
  · exact hnf ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).1
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r)).1
  · have := finiteLocallyFree_rank_unique f r t hf hft
    lia

/-- Let `P` be a property of morphisms of schemes that is fpqc local on the target. A morphism has
`P` if and only if its base change along an fpqc covering has `P`. -/
theorem property_iff_fpqc_singleton_pullback (P : MorphismProperty Scheme.{u})
    [MorphismProperty.IsLocalAtTarget P Scheme.fpqcPrecoverage]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
    (hcov : Presieve.singleton g ∈ Scheme.fpqcPrecoverage.coverings Y) :
    P f ↔ P (pullback.snd f g) := by
  refine ⟨fun hf => MorphismProperty.IsLocalAtTarget.pullbackSnd
    (P := P) hcov (Presieve.singleton_self g) hf, fun h => ?_⟩
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := P) hcov ?_
  intro U g' _ hg'
  cases hg'
  simpa using h

/-- The condition that the degree is at least `d` is invariant under base change along an fpqc
covering. -/
private theorem degreeGe_iff_pullbackSnd {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (d : ℕ)
    (hcov : Presieve.singleton g ∈ Scheme.fpqcPrecoverage.coverings Y) :
    DegreeGe f d ↔ DegreeGe (pullback.snd f g) d := by
  have hfin : _root_.AlgebraicGeometry.IsFinite f ↔
      _root_.AlgebraicGeometry.IsFinite (pullback.snd f g) :=
    property_iff_fpqc_singleton_pullback (@_root_.AlgebraicGeometry.IsFinite.{u}) f g hcov
  have hrank (r : ℕ) : IsFiniteLocallyFreeOfRank f r ↔
      IsFiniteLocallyFreeOfRank (pullback.snd f g) r :=
    property_iff_fpqc_singleton_pullback (IsFiniteLocallyFreeOfRank.property.{u} r) f g hcov
  simp only [DegreeGe, hfin, hrank]

/-- The condition that the degree is at least `d` respects isomorphisms. -/
private theorem respectsIso_degreeGe (d : ℕ) :
    MorphismProperty.RespectsIso (fun _ _ f ↦ DegreeGe f d : MorphismProperty Scheme.{u}) := by
  let Pfin : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsFinite
  have hl {X Y Z : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ Z) (h : DegreeGe f d) : DegreeGe
    (e.hom ≫ f) d :=
    h.imp (mt (Pfin.cancel_left_of_respectsIso e.hom f).1) fun ⟨r, hr, hf⟩ ↦
      ⟨r, hr, ((IsFiniteLocallyFreeOfRank.property.{u} r).cancel_left_of_respectsIso e.hom f).2 hf⟩
  have hr {X Y Z : Scheme.{u}} (e : Y ≅ Z) (f : X ⟶ Y) (h : DegreeGe f d) : DegreeGe
    (f ≫ e.hom) d :=
    h.imp (mt (Pfin.cancel_right_of_respectsIso f e.hom).1) fun ⟨r, hr, hf⟩ ↦
      ⟨r, hr, ((IsFiniteLocallyFreeOfRank.property.{u} r).cancel_right_of_respectsIso f e.hom).2 hf⟩
  exact .mk _ hl hr

/-- The degree condition is unchanged by swapping the factors of a fibre product. -/
private theorem degreeGe_pullbackSnd_iff_fst {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (d : ℕ) : DegreeGe (pullback.snd f g) d ↔ DegreeGe (pullback.fst g f) d := by
  have := respectsIso_degreeGe.{u} d
  rw [← pullbackSymmetry_hom_comp_fst f g]
  exact MorphismProperty.cancel_left_of_respectsIso
    (P := (fun _ _ f ↦ DegreeGe f d : MorphismProperty Scheme.{u})) _ _

/-- Let `f : W ⟶ X` be representable and let `V = W ×_X A` for a scheme `A` over `X`. A property of
morphisms of schemes that respects isomorphisms holds for `V ⟶ A` if and only if it holds for the
chosen base change of `f` to `A`. -/
theorem property_map_iff_of_isPullback (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W A V : BigFppfOver B S hS} {f : yoneda.obj W ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {a : yoneda.obj A ⟶ X}
    {p : yoneda.obj V ⟶ yoneda.obj W} {q : V ⟶ A} (sq : IsPullback p (yoneda.map q) f a) :
    P ((BigFppfOver.toScheme B S hS).map q) ↔ P ((BigFppfOver.toScheme B S hS).map (hf.snd a)) := by
  let e := yoneda.preimageIso (sq.isoIsPullback _ _ (hf.isPullback a))
  have he : e.hom ≫ hf.snd a = q := yoneda.map_injective (by
    simp [e, sq.isoIsPullback_hom_snd _ _ (hf.isPullback a)])
  rw [← he, Functor.map_comp]
  exact P.cancel_left_of_respectsIso _ _

/-- Let `f : W ⟶ X` be representable, `U` a scheme over `X` and `T ⟶ U` a morphism of schemes. A
property of morphisms of schemes that respects isomorphisms holds for the base change of `f` to `T`
if and only if it holds for the base change to `T` of the base change of `f` to `U`. -/
theorem property_map_snd_yoneda_map_comp_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W U T : BigFppfOver B S hS}
    {f : yoneda.obj W ⟶ X} (hf : yoneda.relativelyRepresentable f)
    (a : yoneda.obj U ⟶ X) (g : T ⟶ U) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd (yoneda.map g ≫ a))) ↔
      P (pullback.snd ((BigFppfOver.toScheme B S hS).map (hf.snd a))
        ((BigFppfOver.toScheme B S hS).map g)) := by
  let : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) := by
    apply comp_preservesLimitsOfShape
  refine (property_map_iff_of_isPullback B S hS P hf
    (((IsPullback.of_hasPullback (hf.snd a) g).map yoneda).paste_horiz
      (hf.isPullback a))).symm.trans ?_
  let sq := (IsPullback.of_hasPullback (hf.snd a) g).map (BigFppfOver.toScheme B S hS)
  rw [← sq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback _ _)]
  exact P.cancel_left_of_respectsIso _ _

/-- The fibre of `f` over a composite `T ⟶ U ⟶ X` has degree at least `d` if and only if the base
change to `T` of the base change of `f` to `U` has degree at least `d`. -/
theorem degreeGe_snd_yoneda_comp_iff {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W U T : BigFppfOver B S hS} {f : yoneda.obj W ⟶ X}
    (hf : yoneda.relativelyRepresentable f) (a : yoneda.obj U ⟶ X) (g : T ⟶ U) (d : ℕ) :
    DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yoneda.map g ≫ a))) d ↔
      DegreeGe (pullback.fst ((BigFppfOver.toScheme B S hS).map g)
        ((BigFppfOver.toScheme B S hS).map (hf.snd a))) d :=
  have := respectsIso_degreeGe.{u} d
  (property_map_snd_yoneda_map_comp_iff B S hS (fun _ _ f ↦ DegreeGe f d) hf a g).trans
    (degreeGe_pullbackSnd_iff_fst _ _ d)

/-- A morphism of spectra of fields is an fpqc covering. -/
theorem fpqc_singleton_of_fieldSpecHom {K L : Type u} [Field K] [Field L]
    (e : Spec (.of L) ⟶ Spec (.of K)) :
    Presieve.singleton e ∈ Scheme.fpqcPrecoverage.coverings (Spec (.of K)) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective e
  exact Scheme.Hom.singleton_mem_fpqcPrecoverage (Spec.map φ)

/-- A morphism from the spectrum of a field to a scheme isomorphic to one is an fpqc covering. -/
private theorem fpqc_singleton_of_iso_fieldSpec {K L : Type u} [Field K] [Field L] {Y : Scheme.{u}}
    (e : Y ≅ Spec (.of K)) (f : Spec (.of L) ⟶ Y) :
    Presieve.singleton f ∈ Scheme.fpqcPrecoverage.coverings Y := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (f ≫ e.hom)
  obtain rfl : f = Spec.map φ ≫ e.inv := by simp [hφ]
  exact Scheme.Hom.singleton_mem_fpqcPrecoverage _

/-- Let `q` be a field-valued point of `X` that is the restriction of `p` to a field extension. The
fibre of `f` over `p` has degree at least `d` if and only if the fibre over `q` does. -/
private theorem degreeGe_iff_of_dominates {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W : BigFppfOver B S hS} {f : yoneda.obj W ⟶ X}
    (hf : yoneda.relativelyRepresentable f) (p q : FieldValuedPoint B S hS X)
    (hpq : FieldValuedPoint.Dominates B S hS X q p) (d : ℕ) :
    DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm p.value))) d ↔
      DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm q.value))) d := by
  obtain ⟨g, hg⟩ := hpq
  have hα : yoneda.map g ≫ yonedaEquiv.symm p.value = yonedaEquiv.symm q.value := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality (yonedaEquiv.symm p.value) g]
    simpa [FieldValuedPoint.siteObject] using hg
  rw [← hα, degreeGe_snd_yoneda_comp_iff B S hS hf (yonedaEquiv.symm p.value) g d]
  exact (degreeGe_iff_pullbackSnd _ ((BigFppfOver.toScheme B S hS).map g) d
    (fpqc_singleton_of_fieldSpecHom _)).trans (degreeGe_pullbackSnd_iff_fst _ _ d)

/-- Let `p` and `q` be field-valued points that represent the same point of `|X|`. The fibre of `f`
over `p` has degree at least `d` if and only if the fibre over `q` does. -/
theorem degreeGe_iff_of_class_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W : BigFppfOver B S hS} {f : yoneda.obj W ⟶ X}
    (hf : yoneda.relativelyRepresentable f) (p q : FieldValuedPoint B S hS X)
    (hclass : p.class B S hS X = q.class B S hS X) (d : ℕ) :
    DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm p.value))) d ↔
      DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm q.value))) d := by
  obtain ⟨r, hp, hq⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X p q).mp hclass
  exact (degreeGe_iff_of_dominates B S hS hf p r hp d).trans
    (degreeGe_iff_of_dominates B S hS hf q r hq d).symm

/-! ### Properties of a fibre -/

/-- Let `f : W ⟶ X` be representable, `A` a scheme over `X`, and `P` a property of morphisms of
schemes that is stable under base change. The projection `A ×_X W ⟶ A` has `P` after every
representable base change if and only if the chosen base change of `f` to `A` has `P`. -/
theorem presheaf_pullback_fst_iff_property_snd
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W A : BigFppfOver B S hS}
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    {f : yoneda.obj W ⟶ X} (hf : yoneda.relativelyRepresentable f) (a : yoneda.obj A ⟶ X) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf
        (pullback.fst a f) ↔
      P ((BigFppfOver.toScheme B S hS).map (hf.snd a)) := by
  set F := BigFppfOver.toScheme B S hS
  let : PreservesLimitsOfShape WalkingCospan F := by apply comp_preservesLimitsOfShape
  let : (MorphismProperty.inverseImage P F).IsStableUnderBaseChange := by
    constructor
    intro _ _ _ _ _ _ _ _ hsq hg
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := P) (hsq.map F) hg
  have hRI : (MorphismProperty.inverseImage P F).RespectsIso := inferInstance
  have hRI' : (MorphismProperty.inverseImage P F).presheaf.RespectsIso := inferInstance
  set e := (IsPullback.of_hasPullback a f).isoIsPullback _ _ (hf.isPullback a).flip
  have he : e.hom ≫ yoneda.map (hf.snd a) = pullback.fst a f := by
    simp [e]
  exact ((MorphismProperty.inverseImage P F).presheaf.arrow_mk_iso_iff
    (Arrow.isoMk e (Iso.refl _) he)).trans
    ((MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage P F)).trans Iff.rfl)

/-- The base change of `f : W ⟶ X` to a scheme `A` has degree at least `d` if and only if
`A ×_X W ⟶ A` is not finite, or finite locally free of a rank `r ≥ d`. -/
theorem degreeGe_iff_presheaf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W A : BigFppfOver B S hS} {f : yoneda.obj W ⟶ X}
    (hf : yoneda.relativelyRepresentable f) (a : yoneda.obj A ⟶ X) (d : ℕ) :
    DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd a)) d ↔
      (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
            (BigFppfOver.toScheme B S hS)).presheaf (pullback.fst a f) ∨
        ∃ r : ℕ, d ≤ r ∧
          (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
            (BigFppfOver.toScheme B S hS)).presheaf (pullback.fst a f)) := by
  have hfin := presheaf_pullback_fst_iff_property_snd B S hS
    (P := @_root_.AlgebraicGeometry.IsFinite.{u}) hf a
  have hrank (r : ℕ) := presheaf_pullback_fst_iff_property_snd B S hS
    (P := IsFiniteLocallyFreeOfRank.property.{u} r) hf a
  constructor
  · rintro (hn | ⟨r, hr, hh⟩)
    · exact Or.inl fun hp => hn (hfin.mp hp)
    · exact Or.inr ⟨r, hr, (hrank r).mpr hh⟩
  · rintro (hn | ⟨r, hr, hh⟩)
    · exact Or.inl fun hp => hn (hfin.mpr hp)
    · exact Or.inr ⟨r, hr, (hrank r).mp hh⟩

/-! ### Open sets of points of a chart -/

/-- A field-valued point of a scheme factors through an open subscheme if and only if its underlying
point lies in it. -/
private theorem factors_through_opens_iff_schemePoint (U : BigFppfOver B S hS)
    (V : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (q : FieldValuedPoint B S hS (yoneda.obj U)) :
    (∃ h : Spec (.of q.carrier) ⟶ V.toScheme,
        h ≫ V.ι = (BigFppfOver.toScheme B S hS).map q.value) ↔
      schemePoint B S hS U q ∈ V := by
  rw [factors_through_open_iff_mem q.carrier _ V]
  have hpt : (default : ↥(Spec (CommRingCat.of q.carrier))) =
      IsLocalRing.closedPoint q.carrier := Subsingleton.elim _ _
  rw [hpt]
  exact Iff.rfl

/-- The image in `|X|` of an open subscheme of a chart of `X`. -/
private def atlasPointImage {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (V : ((BigFppfOver.toScheme B S hS).obj U).Opens) : Set (points B S hS X) :=
  pointsMap B S hS (yoneda.obj U) a '' (schemePointsHomeomorph B S hS U ⁻¹' V)

/-- A point of `X` lies in the image of an open subscheme `V` of a chart `U` if and only if it is
the image of a field-valued point of `U` whose underlying point lies in `V`. -/
private theorem mem_atlasPointImage_iff {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X}
    {V : ((BigFppfOver.toScheme B S hS).obj U).Opens} {x : points B S hS X} :
    x ∈ atlasPointImage B S hS U a V ↔ ∃ q : FieldValuedPoint B S hS (yoneda.obj U),
      schemePoint B S hS U q ∈ V ∧ pointsMap B S hS (yoneda.obj U) a (q.class B S hS _) = x :=
  ⟨fun ⟨y, hy, h⟩ ↦ by obtain ⟨q, rfl⟩ := Quot.exists_rep y; exact ⟨q, hy, h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨q.class B S hS _, hq, h⟩⟩

/-- The image in `|X|` of an open subscheme of an étale chart is open. -/
private theorem isOpen_atlasPointImage {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (V : ((BigFppfOver.toScheme B S hS).obj U).Opens) :
    IsOpen (atlasPointImage B S hS U a V) :=
  AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a ha _
    (V.2.preimage (schemePointsHomeomorph B S hS U).continuous)

/-! ### Field-valued points and open subspaces -/

/-- The image of `Spec k` in `|X|` under a field-valued point of `X` is the point that it
represents. -/
theorem range_pointsMap_yonedaEquiv_symm
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : FieldValuedPoint B S hS X) :
    Set.range (pointsMap B S hS (yoneda.obj p.siteObject) (yonedaEquiv.symm p.value)) =
      {p.class B S hS X} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, FieldValuedPoint.pointsMap_class_tautological B S hS p⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact FieldValuedPoint.pointsMap_eq_class B S hS p y

/-- A field-valued point of an algebraic space factors through an open subspace if and only if the
point that it represents lies in the subspace. -/
theorem exists_comp_ι_eq_iff_class_mem {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {Y : Subfunctor X} (hY : IsOpenSubspace B S hS Y)
    (p : FieldValuedPoint B S hS X) :
    (∃ g : yoneda.obj p.siteObject ⟶ Y.toFunctor, g ≫ Y.ι = yonedaEquiv.symm p.value) ↔
      p.class B S hS X ∈ Set.range (pointsMap B S hS Y.toFunctor Y.ι) := by
  rw [factorsThrough_openSubspace_iff_points B S hS hX (isAlgebraicSpace_yoneda B S hS p.siteObject)
    Y hY (yonedaEquiv.symm p.value), range_pointsMap_yonedaEquiv_symm, Set.singleton_subset_iff]

/-! ### The stratification of a chart -/

/-- Let `f : W ⟶ X` be a flat and separated morphism from a scheme to an algebraic space, locally of
finite presentation and locally quasi-finite. The base change of `f` to an étale chart of `X` has
the same four properties. -/
theorem baseChange_properties_of_etale_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W U : BigFppfOver B S hS}
    {f : yoneda.obj W ⟶ X} (a : yoneda.obj U ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hflat : IsFlat B S hS f) (hfp : IsLocallyOfFinitePresentation B S hS f)
    (hsep : IsSeparated B S hS f) (hlqf : IsLocallyQuasiFinite B S hS f) :
    Flat ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a)) ∧
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a)) ∧
      _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a)) ∧
      LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a)) := by
  set hf := relativelyRepresentable_of_isAlgebraicSpace B S hS hX f with hfdef
  have hfstEtale : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hf.fst a) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage (@Etale.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback (hf.isPullback a).flip ha
  have hsepRelative : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u}) (BigFppfOver.toScheme B S hS))) f :=
    (isSeparated_iff_presheaf B S hS f (isAlgebraicSpace_yoneda B S hS W) hX hf).1 hsep
  exact ⟨hflat (hf.pullback a) U (hf.fst a) a (hf.snd a) hfstEtale ha (hf.w a).symm,
    hfp (hf.pullback a) U (hf.fst a) a (hf.snd a) hfstEtale ha (hf.w a).symm,
    hsepRelative.2 a (hf.fst a) (hf.snd a) (hf.isPullback a),
    (hlqf (hf.pullback a) U (hf.fst a) a (hf.snd a) hfstEtale ha (hf.w a).symm).2⟩

/-- Let `f : W ⟶ X` be a morphism from a scheme to an algebraic space that is flat, locally of
finite presentation, separated and locally quasi-finite, and let `U ⟶ X` be an étale chart. There is
a descending chain of open subschemes `U = V₀ ⊇ V₁ ⊇ …` such that a morphism `Spec k ⟶ U` factors
through `V_d` if and only if the fibre of `W ×_X U` over it has degree at least `d` ([Stacks, Tag
086R]). -/
theorem exists_antitone_opens_of_etale_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W U : BigFppfOver B S hS}
    {f : yoneda.obj W ⟶ X} (a : yoneda.obj U ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hflat : IsFlat B S hS f) (hfp : IsLocallyOfFinitePresentation B S hS f)
    (hsep : IsSeparated B S hS f) (hlqf : IsLocallyQuasiFinite B S hS f) :
    ∃ V : ℕ → ((BigFppfOver.toScheme B S hS).obj U).Opens,
      V 0 = ⊤ ∧ Antitone V ∧
        ∀ (d : ℕ) (k : Type u) [Field k]
          (g : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U),
          (∃ h : Spec (.of k) ⟶ (V d).toScheme, h ≫ (V d).ι = g) ↔
            DegreeGe (pullback.fst g ((BigFppfOver.toScheme B S hS).map
              ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a))) d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    baseChange_properties_of_etale_chart B S hS a hX ha hflat hfp hsep hlqf
  let := h₁; let := h₂; let := h₃; let := h₄
  exact exists_antitone_opens_iff_fiber_degree_ge ((BigFppfOver.toScheme B S hS).map
    ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a))

/-- The morphism `Spec k ⟶ X` of the image in `X` of a field-valued point of a chart `T` is the
composite `Spec k ⟶ T ⟶ X`. -/
private theorem yonedaEquiv_symm_map_value {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {T : BigFppfOver B S hS} (a : yoneda.obj T ⟶ X)
    (q : FieldValuedPoint B S hS (yoneda.obj T)) :
    yonedaEquiv.symm (FieldValuedPoint.map B S hS (yoneda.obj T) a q).value =
      yoneda.map q.value ≫ a :=
  fieldMorphism_map_yoneda B S hS X a q

/-- Let `V ⊆ U` be an open subscheme of a chart `U ⟶ X` such that a morphism `Spec k ⟶ U` factors
through `V` if and only if the fibre of `W ×_X U` over it has degree at least `d`. A field-valued
point `q` of `U` lies in `V` if and only if the fibre of `W ⟶ X` over a field-valued point `p` of
`X` with the same image in `|X|` has degree at least `d`. -/
theorem degreeGe_iff_mem_of_etale_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W U : BigFppfOver B S hS}
    {f : yoneda.obj W ⟶ X} (a : yoneda.obj U ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (V : ((BigFppfOver.toScheme B S hS).obj U).Opens) (d : ℕ)
    (hVdeg : ∀ (k : Type u) [Field k]
        (g : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U),
        (∃ h : Spec (.of k) ⟶ V.toScheme, h ≫ V.ι = g) ↔
          DegreeGe (pullback.fst g ((BigFppfOver.toScheme B S hS).map
            ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a))) d)
    (q : FieldValuedPoint B S hS (yoneda.obj U)) (p : FieldValuedPoint B S hS X)
    (hqclass : pointsMap B S hS (yoneda.obj U) a (q.class B S hS (yoneda.obj U)) =
      p.class B S hS X) :
    schemePoint B S hS U q ∈ V ↔
      DegreeGe ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd
          (yonedaEquiv.symm p.value))) d := by
  set hf := relativelyRepresentable_of_isAlgebraicSpace B S hS hX f with hfdef
  let qX := FieldValuedPoint.map B S hS (yoneda.obj U) a q
  have hqXclass : qX.class B S hS X = p.class B S hS X :=
    (pointsMap_class B S hS _ _ q).symm.trans hqclass
  calc schemePoint B S hS U q ∈ V
      ↔ DegreeGe (pullback.fst ((BigFppfOver.toScheme B S hS).map q.value)
        ((BigFppfOver.toScheme B S hS).map (hf.snd a))) d := by
        rw [← factors_through_opens_iff_schemePoint B S hS U V q]
        exact hVdeg q.carrier ((BigFppfOver.toScheme B S hS).map q.value)
    _ ↔ DegreeGe ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm qX.value))) d
        := by
        rw [yonedaEquiv_symm_map_value]
        exact (degreeGe_snd_yoneda_comp_iff B S hS hf a q.value d).symm
    _ ↔ DegreeGe ((BigFppfOver.toScheme B S hS).map
          (hf.snd (yonedaEquiv.symm p.value))) d :=
        degreeGe_iff_of_class_eq B S hS hf qX p hqXclass d

/-- Let `T` be a scheme over an algebraic space `X` that is isomorphic to the spectrum of a field.
There is a field-valued point of `X` in the image of `T` over which the fibre of `f : W ⟶ X` has
degree at least `d` if and only if the base change of `f` to `T` does, for every `d`. -/
theorem exists_fieldValuedPoint_degreeGe_iff
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W : BigFppfOver B S hS} (f : yoneda.obj W ⟶ X)
    (k : Type u) [Field k] (T : BigFppfOver B S hS)
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) (a : yoneda.obj T ⟶ X) :
    ∃ p : FieldValuedPoint B S hS X,
      p.class B S hS X ∈ Set.range (pointsMap B S hS (yoneda.obj T) a) ∧
      ∀ d : ℕ,
        (DegreeGe ((BigFppfOver.toScheme B S hS).map
            ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd a)) d ↔
          DegreeGe ((BigFppfOver.toScheme B S hS).map
            ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd
              (yonedaEquiv.symm p.value))) d) := by
  set hf := relativelyRepresentable_of_isAlgebraicSpace B S hS hX f with hfdef
  obtain ⟨q, -⟩ := Quot.exists_rep
    ((schemePointsHomeomorph B S hS T).symm (e.inv (IsLocalRing.closedPoint k)))
  refine ⟨FieldValuedPoint.map B S hS (yoneda.obj T) a q, ⟨q.class B S hS (yoneda.obj T), rfl⟩,
    fun d ↦ ?_⟩
  rw [yonedaEquiv_symm_map_value]
  exact ((degreeGe_iff_pullbackSnd _ ((BigFppfOver.toScheme B S hS).map q.value) d
    (fpqc_singleton_of_iso_fieldSpec (L := q.carrier) e _)).trans
      (degreeGe_pullbackSnd_iff_fst _ _ d)).trans
        (degreeGe_snd_yoneda_comp_iff B S hS hf a q.value d).symm

/-- A morphism of presheaves whose composite with a monomorphism is an open immersion is an open
immersion. -/
theorem isOpenImmersion_of_comp_mono {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (m : G ⟶ H) [Mono m] (hcomp : IsOpenImmersion B S hS (f ≫ m)) :
    IsOpenImmersion B S hS f :=
  MorphismProperty.presheaf_of_comp_mono _ hcomp

/-- Let `Y` be an open subspace of an algebraic space `X` and `H` an open subspace of `Y` that is a
scheme. Then `X` has an open subspace that is a scheme and has the same points as `H`. -/
theorem exists_isOpenSubspace_isRepresentable_of_isOpenSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y : Subfunctor X} (hY : IsOpenSubspace B S hS Y)
    {H : Subfunctor Y.toFunctor} (hH : IsOpenSubspace B S hS H)
    (hHrep : H.toFunctor.IsRepresentable) :
    ∃ K : Subfunctor X, IsOpenSubspace B S hS K ∧ K.toFunctor.IsRepresentable ∧
      Set.range (pointsMap B S hS K.toFunctor K.ι) =
        Set.range (pointsMap B S hS H.toFunctor (H.ι ≫ Y.ι)) := by
  have hopen : IsOpenImmersion B S hS (H.ι ≫ Y.ι) :=
    MorphismProperty.comp_mem _ _ _ hH.2 hY.2
  exact ⟨Subfunctor.range (H.ι ≫ Y.ι), isOpenSubspace_range_of_open B S hS _ hH.1 hopen,
    Functor.IsRepresentable.mk' (H.toFunctor.reprW ≪≫ asIso (Subfunctor.toRange (H.ι ≫ Y.ι))),
    range_pointsMap_ι_range B S hS _⟩

/-! ### The stratification -/

/-- Let `f : W ⟶ X` be a flat and separated morphism from a scheme to an algebraic space over a
scheme `S`, locally of finite presentation and locally quasi-finite. There is a descending chain of
open subspaces `X = X₀ ⊇ X₁ ⊇ X₂ ⊇ …` such that a field-valued point of `X` factors through `X_d` if
and only if the fibre of `f` over it has degree at least `d` ([Stacks, Tag 086T]). -/
@[stacks 086T]
theorem exists_antitone_isOpenSubspace_iff_fibre_degree_ge
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W : BigFppfOver B S hS} (f : yoneda.obj W ⟶ X)
    (hflat : IsFlat B S hS f) (hfp : IsLocallyOfFinitePresentation B S hS f)
    (hsep : IsSeparated B S hS f) (hlqf : IsLocallyQuasiFinite B S hS f) :
    ∃ Y : ℕ → Subfunctor X,
      Y 0 = ⊤ ∧ Antitone Y ∧ (∀ d, IsOpenSubspace B S hS (Y d)) ∧
      ∀ (d : ℕ) (p : FieldValuedPoint B S hS X),
        (∃ g : yoneda.obj p.siteObject ⟶ (Y d).toFunctor,
            g ≫ (Y d).ι = yonedaEquiv.symm p.value) ↔
          (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
                (BigFppfOver.toScheme B S hS)).presheaf
                (pullback.fst (yonedaEquiv.symm p.value) f) ∨
            ∃ r : ℕ, d ≤ r ∧
              (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
                (BigFppfOver.toScheme B S hS)).presheaf
                (pullback.fst (yonedaEquiv.symm p.value) f)) := by
  obtain ⟨U, a, hsurj, ha⟩ := hX.exists_atlas
  obtain ⟨V, hV0, hV, hVdeg⟩ :=
    exists_antitone_opens_of_etale_chart B S hS a hX ha hflat hfp hsep hlqf
  have hasurj : Function.Surjective (pointsMap B S hS (yoneda.obj U) a) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).1 hsurj
  have hopen (d : ℕ) := isOpenSubspace_openSubspaceOfPoints B S hS hX _
    (isOpen_atlasPointImage B S hS U a ha (V d))
  refine ⟨fun d ↦ openSubspaceOfPoints B S hS X (atlasPointImage B S hS U a (V d)), ?_, ?_, hopen,
    fun d p ↦ ?_⟩
  · refine le_antisymm le_top fun T x _ ↦ ?_
    rw [mem_openSubspaceOfPoints_iff, hV0]
    exact fun y _ ↦ (hasurj y).imp fun w hw ↦ ⟨trivial, hw⟩
  · intro i j hij T x hx
    rw [mem_openSubspaceOfPoints_iff] at hx ⊢
    exact hx.trans (Set.image_mono (Set.preimage_mono (hV hij)))
  · rw [exists_comp_ι_eq_iff_class_mem B S hS hX (hopen d) p,
      range_pointsMap_ι_openSubspaceOfPoints,
      ← degreeGe_iff_presheaf B S hS (relativelyRepresentable_of_isAlgebraicSpace B S hS hX f)
        (yonedaEquiv.symm p.value) d, mem_atlasPointImage_iff]
    have key (q : FieldValuedPoint B S hS (yoneda.obj U)) (hq : pointsMap B S hS (yoneda.obj U) a
        (q.class B S hS (yoneda.obj U)) = p.class B S hS X) :=
      degreeGe_iff_mem_of_etale_chart B S hS a hX (V d) d (hVdeg d) q p hq
    refine ⟨fun ⟨q, hqV, hq⟩ ↦ (key q hq).1 hqV, fun h ↦ ?_⟩
    obtain ⟨y, hy⟩ := hasurj (p.class B S hS X)
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    exact ⟨q, (key q hy).2 h, hy⟩

/-! ### Decent algebraic spaces -/

/-- A quasi-compact étale scheme over a field is finite locally free over it. -/
theorem exists_isFiniteLocallyFreeOfRank_of_etale {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Etale f] [CompactSpace X] :
    ∃ r : ℕ, IsFiniteLocallyFreeOfRank f r := by
  obtain ⟨_, _⟩ := locallyQuasiFinite_of_etale f
  have : QuasiCompact f := quasiCompact_of_compactSpace f
  have : _root_.AlgebraicGeometry.IsFinite f := IsFinite.of_locallyQuasiFinite f
  obtain ⟨r, hr, -⟩ := existsUnique_rank_of_bounded_fiber f
    (hasUniversallyBoundedFibers_of_locallyQuasiFinite f) default
  exact ⟨r, rank_of_constant_fiber_rank f r fun t ↦ Subsingleton.elim default t ▸ hr⟩

/-- Let `V ⟶ Y` be an étale chart with `V` quasi-compact and let `Spec k ⟶ Y` be quasi-compact. The
fibre of `V` over `Spec k` is finite locally free over `k`. -/
theorem exists_isFiniteLocallyFreeOfRank_snd_fieldMorphism
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : FieldValuedPoint B S hS Y)
    (hp : IsQuasiCompact B S hS (fieldMorphism B S hS Y p))
    {V : BigFppfOver B S hS} (hV : CompactSpace ((BigFppfOver.toScheme B S hS).obj V))
    (φ : yoneda.obj V ⟶ Y)
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    ∃ r : ℕ, IsFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (fieldMorphism B S hS Y p))) r := by
  set g := (BigFppfOver.toScheme B S hS).map (hφ.rep.snd (fieldMorphism B S hS Y p)) with hg
  have hetale : Etale g := hφ.property_snd _
  have hqcs : IsQuasiCompactSpace B S hS (pullback φ (fieldMorphism B S hS Y p)) :=
    hp (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V)
      (isQuasiCompactSpace_yoneda_obj B S hS hV) _
  have hcpt : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (hφ.rep.pullback (fieldMorphism B S hS Y p))) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (hqcs.of_iso B S hS
        ((IsPullback.of_hasPullback φ (fieldMorphism B S hS Y p)).isoIsPullback _ _
          (hφ.rep.isPullback (fieldMorphism B S hS Y p))))
  exact exists_isFiniteLocallyFreeOfRank_of_etale (k := p.carrier) g

/-- Let `U ⟶ X` be an étale chart of a decent algebraic space with `U` quasi-compact. The fibre over
a field-valued point of `X` has finite degree. -/
theorem exists_not_fibre_degree_ge_of_isDecentSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hdec : IsDecentSpace B S hS X)
    {U : BigFppfOver B S hS} (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U))
    (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (p : FieldValuedPoint B S hS X) :
    ∃ d : ℕ, ¬ (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
          (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.fst (yonedaEquiv.symm p.value) φ) ∨
      ∃ r : ℕ, d ≤ r ∧
        (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
          (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.fst (yonedaEquiv.symm p.value) φ)) := by
  obtain ⟨q, hqclass, -, hqqc⟩ := hdec (p.class B S hS X)
  obtain ⟨r, hr⟩ := exists_isFiniteLocallyFreeOfRank_snd_fieldMorphism B S hS q hqqc hU φ hφ
  refine ⟨r + 1, ?_⟩
  rw [← degreeGe_iff_presheaf B S hS hφ.rep (yonedaEquiv.symm p.value) (r + 1),
    degreeGe_iff_of_class_eq B S hS hφ.rep p q hqclass.symm (r + 1)]
  exact not_degreeGe_of_isFiniteLocallyFreeOfRank (k := q.carrier) hr r.lt_succ_self

end AlgebraicGeometry.Space

/-! ### Families of open subschemes -/

namespace AlgebraicGeometry

/-- Let `U` be a nonempty scheme and `(Wₙ)` a sequence of open subschemes. Either some `Wₙ` is
disjoint from a nonempty affine open subscheme, or there is a descending chain of nonempty affine
open subschemes `Vₙ ⊆ Wₙ`. -/
theorem exists_isAffineOpen_disjoint_or_exists_antitone_isAffineOpen
    {U : Scheme.{u}} [Nonempty U] (W : ℕ → U.Opens) :
    (∃ (n : ℕ) (V : U.Opens), IsAffineOpen V ∧ (V : Set U).Nonempty ∧
        ∀ x : U, x ∈ V → x ∉ W n) ∨
      (∃ V : ℕ → U.Opens, Antitone V ∧ (∀ n, IsAffineOpen (V n)) ∧
        (∀ n, (V n : Set U).Nonempty) ∧ ∀ n, V n ≤ W n) := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  have hstep (n : ℕ) (V : {V : U.Opens // IsAffineOpen V ∧ (V : Set U).Nonempty}) :
      ∃ V' : {V : U.Opens // IsAffineOpen V ∧ (V : Set U).Nonempty}, V'.1 ≤ V.1 ⊓ W n := by
    obtain ⟨x, hxV, hxW⟩ : ∃ x ∈ V.1, x ∈ W n := by
      by_contra hc
      exact h ⟨n, V.1, V.2.1, V.2.2, fun x hx hxW ↦ hc ⟨x, hx, hxW⟩⟩
    obtain ⟨V', hV', hxV', hsub⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := V.1 ⊓ W n) ⟨hxV, hxW⟩
    exact ⟨⟨V', hV', ⟨x, hxV'⟩⟩, hsub⟩
  choose step hstep using hstep
  obtain ⟨V₀, hV₀, hxV₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := Classical.arbitrary U) (U := ⊤) trivial
  let V : ℕ → {V : U.Opens // IsAffineOpen V ∧ (V : Set U).Nonempty} :=
    Nat.rec (step 0 ⟨V₀, hV₀, ⟨_, hxV₀⟩⟩) fun n V ↦ step (n + 1) V
  exact ⟨fun n ↦ (V n).1, antitone_nat_of_succ_le fun n ↦ (hstep (n + 1) (V n)).trans inf_le_left,
    fun n ↦ (V n).2.1, fun n ↦ (V n).2.2, fun n ↦ by
      cases n <;> exact (hstep _ _).trans inf_le_right⟩

end AlgebraicGeometry

end
