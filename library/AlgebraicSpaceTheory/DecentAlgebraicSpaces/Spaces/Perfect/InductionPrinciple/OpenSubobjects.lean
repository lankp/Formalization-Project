/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/OpenSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Open subspaces and elementary distinguished squares

This module collects what the induction principle for quasi-compact and quasi-separated algebraic
spaces (Stacks 08GP) needs on open subspaces: the subspaces of a representable space given by open
subschemes, and the elementary distinguished square of the union of two open subspaces.

## Main definitions

* `AlgebraicGeometry.Space.representableOpenSubobject`: the subspace given by an open subscheme.
* `AlgebraicGeometry.Space.siteObjectOfEtaleMap`: an étale morphism, as an object of the étale site.

## Main results

* `AlgebraicGeometry.Space.mem_representableOpenSubobject_iff`: the sections of this subspace.
* `AlgebraicGeometry.Space.openSubspace_eq_of_pointsMap_range_eq`: open subspaces with the same
  points are equal.
* `AlgebraicGeometry.Space.open_union_square`: the square of the union of two open subspaces.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u' u

/-- The intersection `E` of two subfunctors is the fibre product of their inclusions. -/
theorem CategoryTheory.Subfunctor.isPullback_homOfLe {C : Type u'} [Category.{v} C] {F : C ⥤ Type w}
    {A D E : Subfunctor F} (h : E = A ⊓ D) :
    IsPullback (Subfunctor.homOfLe (h.trans_le inf_le_left : E ≤ A))
      (Subfunctor.homOfLe (h.trans_le inf_le_right : E ≤ D)) A.ι D.ι := by
  subst h
  have hw : Subfunctor.homOfLe (inf_le_left : A ⊓ D ≤ A) ≫ A.ι =
      Subfunctor.homOfLe (inf_le_right : A ⊓ D ≤ D) ≫ D.ι := by
    rw [Subfunctor.homOfLe_ι, Subfunctor.homOfLe_ι]
  let l (s : PullbackCone A.ι D.ι) : s.pt ⟶ (A ⊓ D).toFunctor := (A ⊓ D).lift (s.fst ≫ A.ι) <| by
    rintro c _ ⟨x, rfl⟩
    have h : (s.fst.app c x).1 = (s.snd.app c x).1 :=
      congrArg (fun φ : s.pt ⟶ F ↦ φ.app c x) s.condition
    exact ⟨(s.fst.app c x).2, (h ▸ (s.snd.app c x).2 : (s.fst.app c x).1 ∈ D.obj c)⟩
  have hl (s : PullbackCone A.ι D.ι) : l s ≫ (A ⊓ D).ι = s.fst ≫ A.ι := Subfunctor.lift_ι _ _
  refine .of_isLimit (c := PullbackCone.mk _ _ hw) (PullbackCone.IsLimit.mk hw l (fun s ↦ ?_)
    (fun s ↦ ?_) fun s m h _ ↦ ?_)
  · rw [← cancel_mono A.ι, Category.assoc, Subfunctor.homOfLe_ι, hl]
  · rw [← cancel_mono D.ι, Category.assoc, Subfunctor.homOfLe_ι, hl, s.condition]
  · rw [← cancel_mono (A ⊓ D).ι, hl, ← h, Category.assoc, Subfunctor.homOfLe_ι]

/-- For subfunctors `U ⊆ W`, the identification of `U` with its image in `W` is compatible with
the inclusions. -/
theorem CategoryTheory.Subfunctor.inv_toRange_homOfLe_ι {C : Type u'} [Category.{v} C]
    {F : C ⥤ Type w} {U W : Subfunctor F} (h : U ≤ W) :
    inv (Subfunctor.toRange (Subfunctor.homOfLe h)) ≫ U.ι =
      (Subfunctor.range (Subfunctor.homOfLe h)).ι ≫ W.ι := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, Subfunctor.toRange_ι, Subfunctor.homOfLe_ι]

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of open subspaces -/

/-- The set of points of a subspace is monotone in the subspace. -/
theorem pointsRange_mono {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : Subfunctor F} (h : U ≤ V) :
    Set.range (pointsMap B S hS U.toFunctor U.ι) ⊆
      Set.range (pointsMap B S hS V.toFunctor V.ι) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨pointsMap B S hS _ (Subfunctor.homOfLe h) y,
    by rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]⟩

/-- Two open subspaces of an algebraic space with the same set of points are equal. -/
theorem openSubspace_eq_of_pointsMap_range_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (U V : Subfunctor F) (hU : IsOpenSubspace B S hS U)
    (hV : IsOpenSubspace B S hS V)
    (h : Set.range (pointsMap B S hS U.toFunctor U.ι) =
      Set.range (pointsMap B S hS V.toFunctor V.ι)) : U = V := by
  refine congrArg Subtype.val ((openSubspacesOrderIso B S hS F hF).injective
    (a₁ := ⟨U, hU⟩) (a₂ := ⟨V, hV⟩) (TopologicalSpace.Opens.ext ?_))
  exact (openSubspacesOrderIso_apply B S hS F hF ⟨U, hU⟩).trans
    (h.trans (openSubspacesOrderIso_apply B S hS F hF ⟨V, hV⟩).symm)

/-- An étale morphism from an algebraic space to `X`, as an object of the étale site of `X`. -/
def siteObjectOfEtaleMap (X : AlgebraicSpaces B S hS) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (g : F ⟶ X.1) (hg : IsEtale B S hS g) :
    SpacesEtale B S hS X :=
  ⟨Over.mk (ObjectProperty.homMk g : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ X), hg⟩

/-- An open subspace and the identity form an elementary distinguished square. -/
private theorem isElementaryDistinguishedSquare_id {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (U : Subfunctor F) (hU : IsOpenSubspace B S hS U) :
    IsElementaryDistinguishedSquare B S hS hF U (𝟙 F) :=
  ⟨hF, hU, isEtale_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS (𝟙 F)),
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2).isClosed_compl,
    (Subfunctor.isIso_fromPreimage_iff _ _).2 fun _ b _ ↦ ⟨b, rfl, fun _ h ↦ h⟩⟩

/-- The union `W` of two open subspaces `U` and `V` is an open subspace, and `U ⊆ W` and `V ⟶ W`
form an elementary distinguished square. -/
theorem open_union_square {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (U V : Subfunctor F) (hU : IsOpenSubspace B S hS U) (hV : IsOpenSubspace B S hS V) :
    ∃ (W : Subfunctor F) (hW : IsOpenSubspace B S hS W)
      (hUW : U ≤ W) (f : V.toFunctor ⟶ W.toFunctor),
      Set.range (pointsMap B S hS W.toFunctor W.ι) =
        Set.range (pointsMap B S hS U.toFunctor U.ι) ∪
          Set.range (pointsMap B S hS V.toFunctor V.ι) ∧
      f ≫ W.ι = V.ι ∧
      IsElementaryDistinguishedSquare B S hS hW.1
        (Subfunctor.range (Subfunctor.homOfLe hUW)) f :=
  isElementaryDistinguishedSquare_openRestriction B S hS hF U (𝟙 F)
    (isElementaryDistinguishedSquare_id B S hS hF U hU) V hV U hU le_rfl

/-! ### Open subschemes of a representable space -/

variable (T : BigFppfOver B S hS)

/-- The inclusion of an open subscheme is a monomorphism of the site. -/
instance instMonoSiteOpenObjectInclusion (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    Mono (openSiteObjectHom B S hS T W) :=
  (BigFppfOver.toScheme B S hS).mono_of_mono_map (inferInstanceAs (Mono W.ι))

/-- The subspace of the representable space `T` given by an open subscheme. -/
noncomputable def representableOpenSubobject (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    Subfunctor (yoneda.obj T) :=
  Subfunctor.range (yoneda.map (openSiteObjectHom B S hS T W))

/-- An open subscheme represents the subspace that it gives. -/
noncomputable def representableOpenSubobjectIso (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    yoneda.obj (openSiteObject B S hS T W) ≅ (representableOpenSubobject B S hS T W).toFunctor :=
  let e : yoneda.obj (openSiteObject B S hS T W) ≅
      (Subfunctor.range (yoneda.map (openSiteObjectHom B S hS T W))).toFunctor :=
    asIso (Subfunctor.toRange (yoneda.map (openSiteObjectHom B S hS T W)))
  e

/-- The subspace given by an open subscheme is an open subspace. -/
theorem representableOpenSubobject_isOpen (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    IsOpenSubspace B S hS (representableOpenSubobject B S hS T W) :=
  isOpenSubspace_subfunctorRange B S hS (isAlgebraicSpace_yoneda B S hS _)
    (isOpenImmersion_yoneda_map B S hS _
      (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion W.ι)))

/-- A morphism `f : A ⟶ T` lies in the subspace given by the open subscheme `W` if and only if its
image lies in `W`. -/
theorem mem_representableOpenSubobject_iff (T A : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) (f : A ⟶ T) :
    f ∈ (representableOpenSubobject B S hS T W).obj (Opposite.op A) ↔
      Set.range ((BigFppfOver.toScheme B S hS).map f) ⊆ W := by
  let q := BigFppfOver.toScheme B S hS
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ _ ⟨y, rfl⟩
    have hy : q.map (g ≫ openSiteObjectHom B S hS T W) y = W.ι (q.map g y) := by
      rw [Functor.map_comp, map_openSiteObjectHom]
      exact Scheme.Hom.comp_apply _ _ _
    exact hy ▸ (q.map g y : W).2
  · have hf : Set.range (q.map f) ⊆ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    let l : q.obj A ⟶ q.obj (openSiteObject B S hS T W) :=
      IsOpenImmersion.lift (X := W.toScheme) W.ι (q.map f) hf
    have hl : B.inclusion.preimage l ≫ (openSiteObjectHom B S hS T W).left = f.left :=
      B.inclusion.map_injective (by
        rw [Functor.map_comp, Functor.map_preimage]
        exact (congrArg (l ≫ ·) (map_openSiteObjectHom B S hS T W)).trans
          (IsOpenImmersion.lift_fac (X := W.toScheme) W.ι (q.map f) hf))
    exact ⟨Over.homMk (B.inclusion.preimage l) (by
      rw [← Over.w (openSiteObjectHom B S hS T W), reassoc_of% hl, Over.w f]),
      Over.OverMorphism.ext hl⟩

/-- The subspace given by the intersection of two open subschemes is the intersection of the
subspaces. -/
theorem representableOpenSubobject_inf (U V : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    representableOpenSubobject B S hS T (U ⊓ V) =
      representableOpenSubobject B S hS T U ⊓ representableOpenSubobject B S hS T V := by
  ext A f
  exact (mem_representableOpenSubobject_iff B S hS T A.unop (U ⊓ V) f).trans
    (Set.subset_inter_iff.trans ((mem_representableOpenSubobject_iff B S hS T A.unop U f).and
      (mem_representableOpenSubobject_iff B S hS T A.unop V f)).symm)

/-- The subspace given by the whole scheme is the whole space. -/
theorem representableOpenSubobject_top : representableOpenSubobject B S hS T ⊤ = ⊤ :=
  top_unique fun A f _ ↦
    (mem_representableOpenSubobject_iff B S hS T A.unop ⊤ f).2 (Set.subset_univ _)

/-- A point of the space `T` lies in the subspace given by the open subscheme `W` if and only if
its image in the scheme `T` lies in `W`. -/
theorem mem_range_pointsMap_representableOpenSubobject_iff
    (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) (x : points B S hS (yoneda.obj T)) :
    x ∈ Set.range (pointsMap B S hS _ (representableOpenSubobject B S hS T W).ι) ↔
      pointsToScheme B S hS T x ∈ W := by
  constructor
  · rintro ⟨y, rfl⟩
    induction y using Quot.inductionOn with | h p =>
    exact (mem_representableOpenSubobject_iff B S hS T p.siteObject W p.value.1).1 p.value.2
      ⟨IsLocalRing.closedPoint p.carrier, rfl⟩
  · induction x using Quot.inductionOn with | h p =>
    intro hx
    refine ⟨FieldValuedPoint.class B S hS _ ⟨p.carrier, p.contained, p.toBase, ⟨p.value,
      (mem_representableOpenSubobject_iff B S hS T p.siteObject W p.value).2 ?_⟩⟩, rfl⟩
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum p.carrier) z (IsLocalRing.closedPoint p.carrier)]

/-- The subspace given by a quasi-compact open subscheme is quasi-compact. -/
theorem representableOpenSubobject_isQuasiCompact
    (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) (hW : CompactSpace W.toScheme) :
    IsQuasiCompactSpace B S hS (representableOpenSubobject B S hS T W).toFunctor :=
  IsQuasiCompactSpace.of_iso B S hS
    (isQuasiCompact_yoneda_of_compact B S hS (openSiteObject B S hS T W) hW)
    (representableOpenSubobjectIso B S hS T W)

/-- The subspace given by an affine open subscheme is an affine space. -/
theorem isAffineSpace_representableOpenSubobject {W : ((BigFppfOver.toScheme B S hS).obj T).Opens}
    (hW : IsAffineOpen W) :
    IsAffineSpace B S hS (representableOpenSubobject B S hS T W).toFunctor :=
  ⟨openSiteObject B S hS T W, hW, ⟨(representableOpenSubobjectIso B S hS T W).symm⟩⟩

end AlgebraicGeometry.Space

end
