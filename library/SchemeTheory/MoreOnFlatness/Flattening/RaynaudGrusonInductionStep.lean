/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/RaynaudGrusonInductionStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import SchemeTheory.MoreOnFlatness.Flattening.FlatteningNeighborhoodDescent
public import SchemeTheory.MoreOnFlatness.Flattening.FreeMapOnAffineChart
public import SchemeTheory.MoreOnFlatness.Flattening.FreeMapSectionsInjectivity
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# The induction step for flattening by blowups

## Main definitions

* `AlgebraicGeometry.HasFlatteningCentre`: some blowup in a centre of finite presentation with
  support outside `U` makes the strict transform of `F` flat.
* `AlgebraicGeometry.ModuleFlatteningCentreBelow`: such a centre exists whenever the supports of `F`
  in the fibres have dimension less than `n`.

## Main results

* `AlgebraicGeometry.hasFlatteningCentre_of_fiberFree`: let `q : Z ⟶ T` be affine and smooth of
  relative dimension `n` with geometrically integral fibres, and `M` a module on `Z` that is locally
  free on an open that surjects onto `T`. If centres exist for supports of dimension less than `n`,
  then there is one for `M`.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Some blowup of `S` in an ideal of finite presentation with support outside `U` makes the strict
transform of `F` flat. -/
def HasFlatteningCentre {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (U : S.Opens) : Prop :=
  ∃ I : S.IdealSheafData,
    FinitePresentation I.subschemeι ∧
    Disjoint (U : Set S) (I.support : Set S) ∧
    IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)

/-- The flattening theorem for modules whose supports in the fibres have dimension less than `n`. -/
def ModuleFlatteningCentreBelow (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace X] [LocallyOfFinitePresentation f] [F.IsQuasicoherent] [F.IsFiniteType]
    (U : S.Opens), IsCompact (U : Set S) →
    ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation →
    IsFlatOver (f ∣_ U).toLRSHom.toShHom ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F) →
    (∀ s : S, topologicalKrullDim (SheafOfModules.supp
      ((Scheme.Modules.pullback (f.fiberι s)).obj F)) < (n : WithBot ℕ∞)) →
    HasFlatteningCentre f F U

/-! ### Modules with a map from a free module -/

/-- Let `f : X ⟶ S` be a morphism of affine schemes, smooth of relative dimension `n` with
geometrically integral fibres, `F` a quasi-coherent module of finite type on `X` that is of finite
presentation and flat over a quasi-compact open `U` of `S`, and `β` a map from a finite free module
to `F` that is an isomorphism on an open that surjects onto `S`.  If the flattening theorem holds
for supports of dimension less than `n`, then it holds for `F`. -/
private theorem hasFlatteningCentre_of_freeMap {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S] [LocallyOfFinitePresentation f] (n : ℕ)
    [SmoothOfRelativeDimension n f] [GeometricallyIntegral f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    {r : ℕ} (β : (∐ fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ F)
    (W₂ : X.Opens) (hsurj : Function.Surjective (W₂.ι ≫ f).base)
    (hiso : IsIso ((Scheme.Modules.pullback W₂.ι).map β))
    (U : S.Opens) (hU : IsCompact (U : Set S))
    (hFfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (hFflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F))
    (ih : ModuleFlatteningCentreBelow.{u} n) :
    HasFlatteningCentre f F U := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have hUV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have hα := universallyInjective_schemeApp_of_isIso_on_open f β W₂ hsurj hiso hUV
  have : (cokernel β).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel β
  have : (cokernel β).IsFiniteType := Scheme.Modules.isFiniteType_cokernel β inferInstance
  let C : ShortComplex X.Modules := ShortComplex.cokernelSequence β
  have hCse : C.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact β
      mono_f := mono_of_universallyInjective_sections_of_isAffine f β hUV hα
      epi_g := inferInstance }
  have : C.X₁.IsQuasicoherent := inferInstanceAs
    ((∐ fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent)
  have : C.X₂.IsQuasicoherent := inferInstanceAs F.IsQuasicoherent
  have : C.X₃.IsQuasicoherent := inferInstanceAs (cokernel β).IsQuasicoherent
  have : ∀ t : S, Nonempty (f.fiber t) := fun t ↦ ⟨genericPoint (f.fiber t)⟩
  obtain ⟨J, hJfp, hJdisj, hJflat⟩ := ih f (cokernel β) U hU
    (DCAG.Modules.isFinitePresentation_pullback_cokernel f F _ U hFfp β)
    (isFlatOver_restrict_cokernel_of_universallyInjective_sections_of_isAffine f β U hUV hα hFflat)
    (topologicalKrullDim_supp_cokernel_fiber_lt f β W₂ hsurj hiso
      fun s ↦ (fiberDimension_eq_of_smoothOfRelativeDimension n f s).le)
  have h₁ : IsFlatOver f.toLRSHom.toShHom
      (∐ fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf : X.Modules) := fun x ↦
    isFlatOverAt_of_free_stalk f _ x (DCAG.StalkFreeBridge.free_stalk_coproductUnit r x)
  exact ⟨J, hJfp, hJdisj,
    isFlatOver_strictTransformSheaf_middle_of_shortExact f J C
      (fun {T'} g ↦ shortExact_map_pullback_of_universallyInjective_of_isAffine f C hCse hUV
        (universallyInjective_moduleSpecΓ_of_sections f β (isAffineOpen_top X) hUV hα) g)
      h₁ hJflat⟩

/-! ### Modules that are free at the generic points of the fibres -/

/-- If `M` is flat over the open `W` of `T`, then its restriction to the inverse image of an open
`A` is flat over `W ∩ A`. -/
private theorem isFlatOver_restrict_preimage {Z T : Scheme.{u}} (q : Z ⟶ T) (M : Z.Modules)
    [M.IsQuasicoherent] (W A : T.Opens)
    (hM : IsFlatOver (q ∣_ W).toLRSHom.toShHom ((Scheme.Modules.pullback (q ⁻¹ᵁ W).ι).obj M)) :
    IsFlatOver ((q ∣_ A) ∣_ (A.ι ⁻¹ᵁ W)).toLRSHom.toShHom
      ((Scheme.Modules.pullback ((q ∣_ A) ⁻¹ᵁ (A.ι ⁻¹ᵁ W)).ι).obj
        ((Scheme.Modules.pullback (q ⁻¹ᵁ A).ι).obj M)) := by
  refine isFlatOver_restrict_of_flatOnPreimage (q ∣_ A) _ (A.ι ⁻¹ᵁ W) fun x hx ↦ ?_
  refine isFlatOverAt_pullback_of_etale_square q (q ∣_ A) (q ⁻¹ᵁ A).ι A.ι M
    (morphismRestrict_ι q A).symm x (isFlatOverAt_of_open_restriction q M W _ ?_ hM)
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
  exact hx

/-- Let `q : Z ⟶ T` be affine and smooth of relative dimension `n` with geometrically integral
fibres, and `M` a quasi-coherent module of finite type on `Z` that is of finite presentation and
flat over a quasi-compact open `W` of `T` and locally free on an open that surjects onto `T`.  If
the flattening theorem holds for supports of dimension less than `n`, then it holds for `M`. -/
theorem hasFlatteningCentre_of_fiberFree {Z T : Scheme.{u}} [CompactSpace T]
    [QuasiSeparatedSpace T] [CompactSpace Z] (q : Z ⟶ T) [IsAffineHom q]
    [LocallyOfFinitePresentation q] (n : ℕ) [SmoothOfRelativeDimension n q]
    [GeometricallyIntegral q] (M : Z.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (W : T.Opens) (hWc : IsCompact (W : Set T))
    (hMfp : ((Scheme.Modules.pullback (q ⁻¹ᵁ W).ι).obj M).IsFinitePresentation)
    (hMflat : IsFlatOver (q ∣_ W).toLRSHom.toShHom
      ((Scheme.Modules.pullback (q ⁻¹ᵁ W).ι).obj M))
    (V : Z.Opens)
    (hVfree : ∀ z : Z, z ∈ V → ∃ (W : Z.Opens) (n : ℕ), z ∈ W ∧ W ≤ V ∧
      Nonempty (M.over W ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))))
    (hVsurj : Function.Surjective (V.ι ≫ q).base)
    (ih : ModuleFlatteningCentreBelow.{u} n) :
    HasFlatteningCentre q M W := by
  have := SmoothOfRelativeDimension.smooth n q
  refine (exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_baseOpens q M W hWc
    fun t ↦ ?_).elim fun I ⟨hIfp, hIdisj, _, hIflat⟩ ↦ ⟨I, hIfp, hIdisj, hIflat⟩
  obtain ⟨A, htA, hA, r, β, W₂, hAsurj, hWiso⟩ :=
    exists_affineOpen_freeMap_isIso_surjective q M V hVfree hVsurj t
  have : IsAffine A.toScheme := hA
  have : IsAffine (q ⁻¹ᵁ A).toScheme := hA.preimage q
  have := smoothOfRelativeDimension_isStableUnderBaseChange n
  have : SmoothOfRelativeDimension n (q ∣_ A) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q A).flip inferInstance
  have : GeometricallyIntegral (q ∣_ A) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q A).flip inferInstance
  have : ((Scheme.Modules.pullback (q ⁻¹ᵁ A).ι).obj M).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (q ⁻¹ᵁ A).ι.toLRSHom.toShHom M
  refine ⟨A, htA, hA.isCompact, hasFlatteningCentre_of_freeMap (q ∣_ A) n
    ((Scheme.Modules.pullback (q ⁻¹ᵁ A).ι).obj M) β W₂ hAsurj hWiso
    (A.ι ⁻¹ᵁ W) (isCompact_preimage_ι_of_quasiSeparatedSpace W A hWc hA.isCompact)
    ?_ (isFlatOver_restrict_preimage q M W A hMflat) ih⟩
  rw [show (q ∣_ A) ⁻¹ᵁ (A.ι ⁻¹ᵁ W) = (q ⁻¹ᵁ A).ι ⁻¹ᵁ (q ⁻¹ᵁ W) by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι]]
  exact DCAG.Modules.isFinitePresentation_pullback_on_preimage (q ⁻¹ᵁ A).ι M (q ⁻¹ᵁ W) hMfp

end AlgebraicGeometry
