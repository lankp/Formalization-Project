/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/RaynaudGrusonInduction.lean and
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibreFreeBlowup0811.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AffineBlowupCharts
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.MoreOnFlatness.Devissage.PushforwardOnOpen
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibres
public import SchemeTheory.MoreOnFlatness.Flattening.IteratedCentreFlatness
public import SchemeTheory.MoreOnFlatness.Flattening.RaynaudGrusonInductionStep
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# The induction for flattening by blowups

## Main results

* `AlgebraicGeometry.hasFlatteningCentre_of_isFlatOver`: let `X` be quasi-compact and locally of
  finite presentation over a quasi-compact and quasi-separated scheme `S`, and `F` a quasi-coherent
  module of finite type on `X` that is of finite presentation and flat over a quasi-compact open `U`
  of `S`. Some blowup in a centre with support outside `U` makes the strict transform of `F` flat.

## Implementation notes

The induction is on the dimension of the supports of `F` in the fibres.  An elementary
dévissage replaces `X` étale locally by a scheme smooth over `S` with geometrically integral
fibres.  There a blowup makes the module free at the generic points of the fibres, and the cokernel
of a map from a free module has supports of smaller dimension.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 0814](https://stacks.math.columbia.edu/tag/0814)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `S` be quasi-compact and quasi-separated, `f : X ⟶ S` affine, flat and of finite
presentation with geometrically integral fibres and `F` a quasi-coherent module of finite type on
`X` that is of finite presentation and flat over the quasi-compact open `W` of `S`.  Some blowup in
a centre with support outside `W` makes the strict transform of `F` locally free on an open that
surjects onto it. -/
private theorem exists_centre_over_iso_free {S X : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] (f : X ⟶ S) [IsAffineHom f] [Flat f] [GeometricallyIntegral f]
    (hf : AlgebraicGeometry.FinitePresentation f) (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] (W : S.Opens) (hW : IsCompact (W : Set S))
    (hF : ((Scheme.Modules.pullback (f ⁻¹ᵁ W).ι).obj F).IsFinitePresentation)
    (hflat : IsFlatOver (f ∣_ W).toLRSHom.toShHom ((Scheme.Modules.pullback (f ⁻¹ᵁ W).ι).obj F)) :
    ∃ I : S.IdealSheafData, FinitePresentation I.subschemeι ∧
      Disjoint (W : Set S) (I.support : Set S) ∧
      ∃ V : (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens,
        (∀ z : DCAG.StrictTransform.baseChange f (blowUpToBase I), z ∈ V →
          ∃ (O : (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens) (n : ℕ),
            z ∈ O ∧ O ≤ V ∧ Nonempty ((DCAG.StrictTransform.sheaf f (blowUpToBase I)
              (exceptionalIdeal I) F).over O ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)))) ∧
        Function.Surjective (V.ι ≫ pullback.snd f (blowUpToBase I)).base := by
  obtain ⟨I, hI, hIW, -, V, hV, hVs⟩ :=
    exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective f hf F W hW
      ((SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
        ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ W).ι).app F).symm hF)
      fun x hx _ ↦ isFlatOverAt_of_open_restriction f F W x hx hflat
  refine ⟨I, hI, hIW, V, fun z hz ↦ ?_, hVs⟩
  obtain ⟨O, n, hzO, hOV, ⟨e⟩⟩ := hV z hz
  exact ⟨O, n, hzO, hOV, ⟨DCAG.AlgebraicGeometry.IrreducibleDevissage.overIsoOfRestrictIso O
    (ULift.{u} (Fin n)) _ e⟩⟩

/-- Let `h : Y ⟶ V` be a morphism of affine schemes, smooth of relative dimension `n` with
geometrically integral fibres, and `M` a quasi-coherent module of finite type on `Y` that is of
finite presentation and flat over a quasi-compact open `W` of `V`.  If the flattening theorem holds
for supports of relative dimension less than `n`, then it holds for `M`. -/
private theorem hasFlatteningCentre_of_smoothChart
    {Y V : Scheme.{u}} [IsAffine V] [IsAffine Y] (h : Y ⟶ V) [LocallyOfFinitePresentation h]
    (n : ℕ) [SmoothOfRelativeDimension n h] [GeometricallyIntegral h] (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (W : V.Opens) (hW : IsCompact (W : Set V))
    (hM : ((Scheme.Modules.pullback (h ⁻¹ᵁ W).ι).obj M).IsFinitePresentation)
    (hflat : IsFlatOver (h ∣_ W).toLRSHom.toShHom ((Scheme.Modules.pullback (h ⁻¹ᵁ W).ι).obj M))
    (ih : ModuleFlatteningCentreBelow.{u} n) :
    HasFlatteningCentre h M W := by
  have := SmoothOfRelativeDimension.smooth n h
  obtain ⟨I, hI, hIW, O, hO, hOs⟩ := exists_centre_over_iso_free h
    ⟨inferInstance, inferInstance, inferInstance⟩ M W hW hM hflat
  have := isProper_blowUpToBase_of_fg I ((finitePresentation_subschemeι_iff_isFiniteType I).mp hI)
  have : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace (blowUpToBase I)
  have : QuasiSeparatedSpace (blowUp I) := quasiSeparatedSpace_of_quasiSeparated (blowUpToBase I)
  have : CompactSpace (DCAG.StrictTransform.baseChange h (blowUpToBase I)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd h (blowUpToBase I))
  have := isFiniteType_strictTransformSheaf h I M
  have := smoothOfRelativeDimension_isStableUnderBaseChange n
  have : SmoothOfRelativeDimension n (pullback.snd h (blowUpToBase I)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback h (blowUpToBase I)) inferInstance
  have : IsAffineHom (pullback.snd h (blowUpToBase I)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback h (blowUpToBase I)) inferInstance
  obtain ⟨J, hJ, hJW, hJf⟩ := hasFlatteningCentre_of_fiberFree (pullback.snd h (blowUpToBase I)) n
    (DCAG.StrictTransform.sheaf h (blowUpToBase I) (exceptionalIdeal I) M)
    (blowUpToBase I ⁻¹ᵁ W) ((blowUpToBase I).isCompact_preimage hW)
    (isFinitePresentation_strictTransformSheaf_on_admissible_open h I M W hIW hM)
    (isFlatOver_strictTransformSheaf_on_admissible_open h I M inferInstance W hIW hflat)
    O hO hOs ih
  obtain ⟨K, hK, hKW, -, hKf⟩ :=
    exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_successive
      h M W I hI hIW J hJ hJW hJf
  exact ⟨K, hK, hKW, hKf⟩

/-- Let `D` be an elementary dévissage of `F` at `x`.  If `F` is flat over the open `U` of `S`, then
its inverse image to the étale neighbourhood of `x` is flat over the inverse image of `U`. -/
private theorem isFlatOver_pullback_of_elementaryDevissage {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] {U : S.Opens} {x : X}
    {hx : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}
    (D : ElementaryDevissage f F x hx)
    (hflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    IsFlatOver (D.toBase ∣_ (D.V.toBase ⁻¹ᵁ U)).toLRSHom.toShHom
      ((Scheme.Modules.pullback (D.toBase ⁻¹ᵁ (D.V.toBase ⁻¹ᵁ U)).ι).obj
        ((Scheme.Modules.pullback D.U.toBase).obj F)) := by
  refine isFlatOver_restrict_of_flatOnPreimage D.toBase _ (D.V.toBase ⁻¹ᵁ U) fun y hy ↦ ?_
  refine isFlatOverAt_pullback_of_etale_square f D.toBase D.U.toBase D.V.toBase F
    D.commutes_base y (isFlatOverAt_of_open_restriction f F U (D.U.toBase y) ?_ hflat)
  rw [← Scheme.Hom.comp_apply, D.commutes_base, Scheme.Hom.comp_apply]
  exact hy

/-- Let `D` be an elementary dévissage of `F` at `x`, and `F` of finite presentation and flat over
the quasi-compact open `U` of `S`.  If the flattening theorem holds for supports of relative
dimension less than that of `D`, then `x` has a flattening neighbourhood. -/
private theorem nonempty_flatteningNeighborhood_of_centreBelow {X S : Scheme.{u}}
    [QuasiSeparatedSpace S] (f : X ⟶ S) [LocallyOfFinitePresentation f] (F : X.Modules)
    [F.IsQuasicoherent] {U : S.Opens} (hU : IsCompact (U : Set S)) {x : X}
    {hx : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}
    (D : ElementaryDevissage f F x hx)
    (hF : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (hflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F))
    (ih : ModuleFlatteningCentreBelow.{u} D.n) : Nonempty (FlatteningNeighborhood f F U x) := by
  have := D.quasicoherent_G
  have := D.finite_π
  have := D.affine_V
  have := D.affine_Y
  have := D.smooth
  have := SmoothOfRelativeDimension.smooth D.n D.h
  have : GeometricallyIntegral D.h := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_forall_fiberToSpecResidueField]
    exact fun s ↦ (D.integral_fibers s).geometrically_isIntegral
  have := (isFiniteType_iff_pushforward_isFiniteType D.π D.G).mp D.finiteType_G
  have : ((Scheme.Modules.pushforward D.π).obj D.G).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff D.π _).2
      (DCAG.AlgebraicGeometry.QcohLimits.affinePushforward_isQuasicoherent D.π D.G
        D.quasicoherent_G)
  have hUV : D.U.toBase ⁻¹ᵁ (f ⁻¹ᵁ U) = D.toBase ⁻¹ᵁ (D.V.toBase ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, D.commutes_base]
  obtain ⟨K, hK, hKU, hKf⟩ := hasFlatteningCentre_of_smoothChart D.h D.n
    ((Scheme.Modules.pushforward D.π).obj D.G) (D.V.toBase ⁻¹ᵁ U) (D.V.toBase.isCompact_preimage hU)
    (ElementaryDevissage.pushforward_isFinitePresentation_onOpen f F x hx D _
      (hUV ▸ DCAG.Modules.isFinitePresentation_pullback_on_preimage D.U.toBase F (f ⁻¹ᵁ U) hF))
    (ElementaryDevissage.pushforward_isFlatOver_onOpen f F x hx D _
      (isFlatOver_pullback_of_elementaryDevissage f F D hflat)) ih
  exact nonempty_flatteningNeighborhood_of_elementaryDevissage f F U x hx D ⟨K, ⟨hK, hKU⟩, hKf⟩

/-- The flattening theorem for supports of relative dimension less than `n`. -/
private theorem moduleFlatteningCentreBelow (n : ℕ) : ModuleFlatteningCentreBelow.{u} n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro X S f F _ _ _ _ _ _ U hU hF hflat hn
  obtain ⟨I, hI, hIU, -, hIf⟩ :=
    exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_flatteningNeighborhoods
      f F U hU fun x ↦ by
        by_cases hx : x ∈ SheafOfModules.supp F
        · have hx : f.asFiber x ∈
              SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) := by
            simpa [DCAG.Modules.supp_pullback] using hx
          obtain ⟨D⟩ := exists_elementaryDevissage f F x hx
          exact nonempty_flatteningNeighborhood_of_centreBelow f F hU D hF hflat
            (ih D.n (ElementaryDevissage.dimension_lt f F x hx D (hn (f x))))
        · exact nonempty_flatteningNeighborhood_of_notMem_supp f F U x hx
  exact ⟨I, hI, hIU, hIf⟩

/-- Let `S` be quasi-compact and quasi-separated, `f : X ⟶ S` locally of finite presentation with
`X` quasi-compact, and `F` a quasi-coherent module of finite type on `X` that is of finite
presentation and flat over a quasi-compact open `U` of `S`.  Some blowup in a centre of finite
presentation with support outside `U` makes the strict transform of `F` flat. -/
theorem hasFlatteningCentre_of_isFlatOver {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace X]
    [LocallyOfFinitePresentation f] [F.IsQuasicoherent] [F.IsFiniteType] (U : S.Opens)
    (hU : IsCompact (U : Set S))
    (hFfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (hFflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    HasFlatteningCentre f F U := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_supp_fiber_lt f F
  exact moduleFlatteningCentreBelow n f F U hU hFfp hFflat hn

end AlgebraicGeometry
