/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectProperPushforwardBaseChange.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.PerfectDirectImageLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectNoetherianModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChangeIsIso
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion

/-!
# Perfectness of the derived direct image of a relatively perfect object

Let `f : X ⟶ S` be flat, proper and of finite presentation and `E` an `S`-perfect object of
`D(𝒪_X)`. Then `Rf_*E` is perfect and its formation commutes with base change ([Stacks, Tag 0DJT]).
Over an affine base, `f` and `E` come from a Noetherian model, whose derived direct image is
perfect and commutes with base change ([Stacks, Tag 08IB]).

## Main results

* `isPerfect_derivedPushforward_iff_standard`: perfectness of `Rf_*E` does not depend on the choice
  of the derived categories.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0DJT](https://stacks.math.columbia.edu/tag/0DJT)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.RelativelyPerfectProperPushforward

open DCAG.Cohomology.PerfectComplexes DCAG.Cohomology.PerfectComplexTriangles

/-- Perfectness of `Rf_*E` does not depend on the choice of the derived categories. -/
theorem isPerfect_derivedPushforward_iff_standard {X S : Scheme.{u}} (f : X ⟶ S)
    (E : DerivedCategory X.Modules) :
    @IsPerfect S.toRingedSpace (HasDerivedCategory.standard S.Modules)
        ((derivedPushforwardModules f).obj E) ↔
      IsPerfect (X := S.toRingedSpace) ((DCAG.Duality.derivedPushforward f).obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let eQs : @Iso (@DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules)) _
      ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard X.Modules)).obj K) E :=
    (DCAG.Injectives.grothendieckModelEquiv X.Modules).inverse.mapIso eQ
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X K
  let eStd := (derivedPushforwardModules f).mapIso
      (eQs.symm ≪≫ ((@DerivedCategory.quotientCompQhIso X.Modules _ _
        (HasDerivedCategory.standard X.Modules)).app K).symm) ≪≫
    @DCAG.Duality.derivedPushforwardObjIso X S f (HasDerivedCategory.standard X.Modules)
      (HasDerivedCategory.standard S.Modules) K I s hI hs
  let eLS := (DCAG.Duality.derivedPushforward f).mapIso
      (eQ.symm ≪≫ ((DerivedCategory.quotientCompQhIso X.Modules).app K).symm) ≪≫
    DCAG.Duality.derivedPushforwardObjIso f s hI hs
  exact ⟨fun h ↦ isPerfect_of_iso eLS.symm
      (isPerfect_Q_transfer (HasDerivedCategory.standard S.Modules)
        (Scheme.Modules.hasDerivedCategory S) _
        (@isPerfect_of_iso S.toRingedSpace (HasDerivedCategory.standard S.Modules) _ _ eStd h)),
    fun h ↦ @isPerfect_of_iso S.toRingedSpace (HasDerivedCategory.standard S.Modules) _ _ eStd.symm
      (isPerfect_Q_transfer (Scheme.Modules.hasDerivedCategory S)
        (HasDerivedCategory.standard S.Modules) _ (isPerfect_of_iso eLS h))⟩

section BaseChange

open DCAG.Duality

/-- Perfectness of `Rf'_*E'` passes to `Rf_*E` for `E ≅ L(g')^*E'` along a cartesian square of
quasi-compact schemes and quasi-compact quasi-separated morphisms with `f'` flat: the base change
map is invertible there [Stacks, Tag 08IB]. -/
private theorem isPerfect_derivedPushforward_of_baseChange {X S X' S' : Scheme.{u}}
    (f : X ⟶ S) (f' : X' ⟶ S') (g : S ⟶ S') (g' : X ⟶ X') (sq : IsPullback g' f f' g)
    [CompactSpace S] [CompactSpace S']
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] [QuasiCompact g]
    [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g'] [CompactSpace X'] [Flat f']
    (E : DerivedCategory X.Modules) (E' : DerivedCategory X'.Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X'.Modules i).obj E').IsQuasicoherent)
    (hN : IsPerfect (X := S'.toRingedSpace) ((derivedPushforward f').obj E'))
    (eE : (derivedPullback g').obj E' ≅ E) :
    IsPerfect (X := S.toRingedSpace) ((derivedPushforward f).obj E) := by
  let T := quasiCoherentDerivedBaseChange g' f f' g
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
    (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
    sq.w
  have : IsIso T := isIso_quasiCoherentDerivedBaseChange_natTrans _ _ _ _ sq
    (torIndependent_of_flat_left f' g)
  exact isPerfect_of_iso ((ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := S.Modules)
      (SheafOfModules.isQuasicoherent S.ringCatSheaf))).mapIso
      (asIso (NatTrans.app T ⟨E', hqc⟩)) ≪≫ (derivedPushforward f).mapIso eE)
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback
      (hX := Scheme.Modules.hasDerivedCategory S)
      (hY := Scheme.Modules.hasDerivedCategory S') g.toLRSHom.toShHom _ hN)

/-- Perfectness of `Rf_*E` is local on the base: it suffices that `R(f|_W)_*(E|_{f⁻¹W})` is perfect
for the affine opens `W` of `S`. -/
private theorem isPerfect_derivedPushforward_of_isAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    (E : DerivedCategory X.Modules)
    (h : ∀ W : S.Opens, IsAffineOpen W → IsPerfect (X := W.toScheme.toRingedSpace)
      ((derivedPushforward (f ∣_ W)).obj
        ((OpenImmersion.derivedRestrict (f ⁻¹ᵁ W).ι).obj E))) :
    IsPerfect (X := S.toRingedSpace) ((derivedPushforward f).obj E) := by
  refine DCAG.Duality.OpenImmersion.isPerfect_of_forall_exists_isPerfect_derivedRestrict _
    fun y ↦ ?_
  obtain ⟨W₀, hW, hyW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show y ∈ (⊤ : S.Opens) from trivial)
  let W : S.Opens := W₀
  exact ⟨W, W.ι, inferInstance, ⟨y, hyW⟩, rfl, isPerfect_of_iso
    (QcqsGeneration.baseChangeIso f (f ⁻¹ᵁ W).ι W.ι (f ∣_ W)
      (isPullback_morphismRestrict f W).flip E).symm (h W hW)⟩

/-- Restriction along an open immersion, compared with derived pullback at the standard model. -/
def derivedRestrictIsoStandardPullback {U Z : Scheme.{u}} (i : U ⟶ Z) [IsOpenImmersion i]
    (E : DerivedCategory Z.Modules) :=
  (derivedRestrictIsoDerivedPullback i).app E ≪≫
    ((DCAG.DerivedModel.derivedPullbackModelIso i.toLRSHom.toShHom).app E).symm

/-- Perfectness of `Rg_*` of an object, from perfectness at the standard model of `Rg_*` of an
isomorphic object. -/
private theorem isPerfect_derivedPushforward_of_iso_standard {U W : Scheme.{u}} (g : U ⟶ W)
    {A B : DerivedCategory U.Modules} (e : A ≅ B)
    (h : @IsPerfect W.toRingedSpace (HasDerivedCategory.standard W.Modules)
      ((derivedPushforwardModules g).obj B)) :
    IsPerfect (X := W.toRingedSpace) ((derivedPushforward g).obj A) :=
  isPerfect_of_iso ((derivedPushforward g).mapIso e.symm)
    ((isPerfect_derivedPushforward_iff_standard g B).1 h)

end BaseChange

section Affine

attribute [local instance 10000] HasDerivedCategory.standard

open DCAG.Duality in
/-- For `S` affine, `f : X ⟶ S` flat, proper and of finite presentation and `E` an `S`-perfect
object, `Rf_*E` is perfect. The proof reduces to a Noetherian base: `f` and `E` are the base change
of a flat proper `f'` over a Noetherian base and of an `S'`-perfect `E'`, `Rf'_*E'` is perfect, and
`Rf_*E` is its derived pullback. -/
@[sga "5 III 6.2" "special case"]
private theorem isPerfect_derivedPushforward_of_isAffine_aux {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [Flat f] [IsProper f] [LocallyOfFinitePresentation f]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hE : f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    IsPerfect (X := S.toRingedSpace) ((derivedPushforwardModules f).obj E) := by
  obtain ⟨S', X', _, f', _, _, _, g, g', sq, E', hE', ⟨e⟩⟩ :=
    exists_isPerfectRelativeTo_noetherianModel f E hE
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
  have : QuasiSeparatedSpace X' := quasiSeparatedSpace_of_quasiSeparated f'
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiCompact g' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : QuasiSeparated g' := MorphismProperty.of_isPullback sq.flip inferInstance
  exact (isPerfect_derivedPushforward_iff_standard f E).2
    (isPerfect_derivedPushforward_of_baseChange f f' g g' sq E E'
      (fun i ↦ (PerfectApproximation.isQuasicoherent_homology_standard_iff E' i).1
        (isQuasicoherentDerived_of_isPseudoCoherent X' E' hE'.1 i))
      ((isPerfect_derivedPushforward_iff_standard f' E').1
        (isPerfect_derivedPushforward_of_isPerfectRelativeTo f'
          (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) (fun _ ↦ rfl) E'
          hE'))
      (((DCAG.DerivedModel.derivedPullbackModelIso g'.toLRSHom.toShHom).app E').symm ≪≫
        (DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.mapIso e))

/-- For `f : X ⟶ S` flat, proper and of finite presentation and `E` an `S`-perfect object of
`D(𝒪_X)`, the object `Rf_*E` is perfect. The question is local on `S`, and over the affine opens of
`S` it is the affine case. -/
@[sga "5 III 6.2" "special case"]
private theorem isPerfect_derivedPushforward_aux {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [IsProper f] [LocallyOfFinitePresentation f]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hE : f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    IsPerfect (X := S.toRingedSpace) ((derivedPushforwardModules f).obj E) := by
  refine (isPerfect_derivedPushforward_iff_standard f E).2
    (isPerfect_derivedPushforward_of_isAffineOpen f E fun W hW ↦ ?_)
  have : IsAffine W.toScheme := hW
  let ι := (f ⁻¹ᵁ W).ι
  have hpb := (isPullback_morphismRestrict f W).flip
  have : Flat (f ∣_ W) := MorphismProperty.of_isPullback hpb ‹Flat f›
  have : IsProper (f ∣_ W) := MorphismProperty.of_isPullback hpb ‹IsProper f›
  have : LocallyOfFinitePresentation (f ∣_ W) :=
    MorphismProperty.of_isPullback hpb ‹LocallyOfFinitePresentation f›
  have : CompactSpace (f ⁻¹ᵁ W).toScheme := QuasiCompact.compactSpace_of_compactSpace (f ∣_ W)
  let EW := (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    ι.toLRSHom.toShHom).obj E
  have hEW : (f ∣_ W).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) EW :=
    (Scheme.Hom.isPerfectRelativeTo_baseOpen_iff (f ∣_ W) W.ι (morphismRestrict_ι f W) EW).1
      (Scheme.Hom.isPerfectRelativeTo_opens_ι f (f ⁻¹ᵁ W) E hE)
  exact isPerfect_derivedPushforward_of_iso_standard (f ∣_ W)
    (derivedRestrictIsoStandardPullback ι E) (isPerfect_derivedPushforward_of_isAffine_aux _ EW hEW)

/-- Let `f : X ⟶ S` be flat, proper and of finite presentation and let `E ∈ D(𝒪_X)` be `S`-perfect.
Then `Rf_*E` is a perfect object of `D(𝒪_S)`. -/
@[stacks 0DJT "the perfectness of `Rf_*E`"]
alias isPerfect_derivedPushforward_of_isPerfectRelativeTo_of_flat :=
  isPerfect_derivedPushforward_aux

end Affine

end DCAG.AlgebraicGeometry.RelativelyPerfectProperPushforward
