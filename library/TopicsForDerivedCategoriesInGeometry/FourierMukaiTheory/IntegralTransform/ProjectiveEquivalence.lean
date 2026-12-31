/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectionFormulaStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ReflectsIsomorphismsAffineHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.SpanningSet
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.InvertibleStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.StandardModelShift
public import Preliminaries.CommutativeAlgebra.FunctorsAndMorphisms.CoherentKernels.QuasiFiniteSupport
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeFunctionField
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.GradedModule
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.TensorProduct
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.Divisors.PicardUFD.ProjectiveSpace
public import SchemeTheory.GroupoidSchemes.Differentials
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.PropertiesOfSchemes.DerivedVarieties.SiblingFunctors.CoherentDecomposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ProjectiveToAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PerfectOfHomBounded
public import Preliminaries.Categories.ObjectProperty.Linear
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.Varieties.EulerChar.CohomologyLinear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeQuasiCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.BoundedFunctor
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.KernelEquivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.KernelIsomorphism
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
public import TriangulatedCategories.Basic

/-!
# Equivalences of bounded coherent derived categories of projective schemes

Let `Y₁` and `Y₂` be projective schemes over a field `k`. If there is an exact `k`-linear
equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`, then there is a kernel
`E ∈ D^b_coh(Y₁ ×_k Y₂)` whose Fourier–Mukai functor is an equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`.

## Main definitions

* `AlgebraicGeometry.perfectToBoundedCoherent`: the inclusion `D_perf(X) ⥤ D^b_coh(X)`.
* `AlgebraicGeometry.perfectRestriction`: the functor `D_perf(X) ⥤ D_perf(Y)` induced by a functor
  `D^b_coh(X) ⥤ D^b_coh(Y)` which preserves perfect complexes.

## Main results

* `DCAG.CompleteIntersection.areFourierMukaiPartners_of_isEquivalence`: the statement above.

## References

* [Bal09, Theorem 7.13]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Ample
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

section Restriction

variable {X Y : Scheme.{u}} [IsNoetherian X]

/-- The inclusion `D_perf(X) ⥤ D^b_coh(X)` for a Noetherian scheme `X`. -/
def perfectToBoundedCoherent (X : Scheme.{u}) [IsNoetherian X] :
    PerfectDerivedCategory X ⥤ BoundedCoherentDerived X :=
  ObjectProperty.lift (boundedCoherentDerived X) (ObjectProperty.ι _) fun P ↦
    DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X P.obj P.property

instance : (perfectToBoundedCoherent X).CommShift ℤ := ObjectProperty.commShiftLift _ _ _

instance : (perfectToBoundedCoherent X).IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _

/-- The inclusion `D_perf(X) ⥤ D^b_coh(X)` is fully faithful. -/
def fullyFaithfulPerfectToBoundedCoherent : (perfectToBoundedCoherent X).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom

instance : (perfectToBoundedCoherent X).Full :=
  (fullyFaithfulPerfectToBoundedCoherent (X := X)).full

instance : (perfectToBoundedCoherent X).Faithful :=
  (fullyFaithfulPerfectToBoundedCoherent (X := X)).faithful

variable (Φ : BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y)
  (h : ∀ P : BoundedCoherentDerived X, IsPerfect (X := X.toRingedSpace) P.obj →
    IsPerfect (X := Y.toRingedSpace) (Φ.obj P).obj)

/-- The functor `D_perf(X) ⥤ D_perf(Y)` induced by a functor `D^b_coh(X) ⥤ D^b_coh(Y)` which
preserves perfect complexes. -/
def perfectRestriction : PerfectDerivedCategory X ⥤ PerfectDerivedCategory Y :=
  ObjectProperty.lift _ (perfectToBoundedCoherent X ⋙ Φ ⋙ (boundedCoherentDerived Y).ι)
    fun P ↦ h _ P.property

instance [Φ.CommShift ℤ] : (perfectRestriction Φ h).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance [Φ.CommShift ℤ] [Φ.IsTriangulated] : (perfectRestriction Φ h).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- An equivalence `D^b_coh(X) ⥤ D^b_coh(Y)` which preserves and reflects perfect complexes induces
an equivalence `D_perf(X) ⥤ D_perf(Y)`. -/
theorem isEquivalence_perfectRestriction [IsNoetherian Y] [Φ.IsEquivalence]
    (h' : ∀ P : BoundedCoherentDerived X, IsPerfect (X := Y.toRingedSpace) (Φ.obj P).obj →
      IsPerfect (X := X.toRingedSpace) P.obj) : (perfectRestriction Φ h).IsEquivalence where
  full := ObjectProperty.instFullFullSubcategoryLift _ _ _
  faithful := ObjectProperty.instFaithfulFullSubcategoryLift _ _ _
  essSurj := ⟨fun Q ↦ by
    let Q' := (perfectToBoundedCoherent Y).obj Q
    let i := Φ.objObjPreimageIso Q'
    have hP : IsPerfect (X := X.toRingedSpace) (Φ.objPreimage Q').obj :=
      h' _ (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := Y.toRingedSpace)
        ((ObjectProperty.ι _).mapIso i).symm Q.property)
    exact ⟨⟨_, hP⟩, ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso i)⟩⟩⟩

/-- The restriction to perfect complexes of a `k`-linear functor `D^b_coh(X) ⥤ D^b_coh(Y)`, for
schemes `X` and `Y` over a field `k`, is `k`-linear. -/
theorem linear_perfectRestriction {k : Type u} [Field k] (A B : Over (Spec (.of k)))
    [IsNoetherian A.left] (Φ : BoundedCoherentDerived A.left ⥤ BoundedCoherentDerived B.left)
    (h : ∀ P : BoundedCoherentDerived A.left, IsPerfect (X := A.left.toRingedSpace) P.obj →
      IsPerfect (X := B.left.toRingedSpace) (Φ.obj P).obj)
    (hΦ : letI := modulesLinear k A; letI := modulesLinear k B; Φ.Linear k) :
    letI := modulesLinear k A
    letI := modulesLinear k B
    (perfectRestriction Φ h).Linear k := by
  let _ := modulesLinear k A
  let _ := modulesLinear k B
  have : (perfectToBoundedCoherent A.left).Linear k := { map_smul := fun _ _ ↦ rfl }
  exact ObjectProperty.instLinearLift _ _ _ k

end Restriction

section Kernel

variable {k : Type u} [Field k] (A B : Over (Spec (.of k))) [IsProper A.hom] [IsProper B.hom]
  {L₁ : A.left.Modules} [IsInvertibleModule A.left L₁] (hL₁ : IsAmple A.left L₁)
  {L₂ : B.left.Modules} [IsInvertibleModule B.left L₂] (hL₂ : IsAmple B.left L₂)
  (Φ : BoundedCoherentDerived A.left ⥤ BoundedCoherentDerived B.left)
  [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]

include hL₁ hL₂ in
/-- Let `X` and `Y` be proper schemes over a field `k` with ample invertible modules, and
`Φ : D^b_coh(X) ⥤ D^b_coh(Y)` an exact `k`-linear equivalence. There is a kernel
`E ∈ D^b_coh(X ×_k Y)` such that `Φ_E` restricts to equivalences `D_qc(X) ⥤ D_qc(Y)` and
`D^b_coh(X) ⥤ D^b_coh(Y)`. -/
theorem exists_kernel_isEquivalenceOn_boundedCoherentDerived
    (hΦ : letI := modulesLinear k A; letI := modulesLinear k B; Φ.Linear k) :
    ∃ E : DerivedCategory (pullback A.hom B.hom).Modules, boundedCoherentDerived _ E ∧
      DCAG.CategoricalPreliminaries.IsEquivalenceOn
        (DCAG.Duality.derivedQuasiCoherent A.left)
        (DCAG.Duality.derivedQuasiCoherent B.left) (fourierMukai A.hom B.hom E) ∧
      DCAG.CategoricalPreliminaries.IsEquivalenceOn (boundedCoherentDerived A.left)
        (boundedCoherentDerived B.left) (fourierMukai A.hom B.hom E) := by
  have : IsNoetherian A.left :=
    isNoetherian_of_locallyOfFiniteType A.hom
  have : IsNoetherian B.left :=
    isNoetherian_of_locallyOfFiniteType B.hom
  let e := Φ.asEquivalence
  have : e.functor.CommShift ℤ := ‹Φ.CommShift ℤ›
  have hperf := Scheme.Modules.isPerfect_obj_iff_of_isEquivalence A.hom B.hom e
  have hP (P : BoundedCoherentDerived A.left) (h : IsPerfect (X := A.left.toRingedSpace) P.obj) :
      IsPerfect (X := B.left.toRingedSpace) (Φ.obj P).obj := (hperf P).2 h
  have := isEquivalence_perfectRestriction Φ hP fun P ↦ (hperf P).1
  let adj : e.inverse ⊣ Φ := e.symm.toAdjunction
  obtain ⟨a, b, -, hab⟩ :=
    exists_isZero_homology_functor_obj_of_isAmple_of_boundedCoherent B.hom L₂ hL₂ adj
      (Scheme.Modules.isPerfect_obj_of_adjunction A.hom B.hom adj)
  obtain ⟨E, hE, N, f, hf⟩ := exists_kernel_forall_iso_twistPerfect B L₁
    (perfectRestriction Φ hP) (linear_perfectRestriction A B Φ hP hΦ) hL₁
    (.ofFullyFaithful _) (a := a) (b := b) fun P hP₀ hP₁ ↦
      ⟨(DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hab ((perfectToBoundedCoherent A.left).obj P)
          hP₀ hP₁ i fun h ↦ absurd h.1 (by lia),
        (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hab ((perfectToBoundedCoherent A.left).obj P)
          hP₀ hP₁ i fun h ↦ absurd h.2 (by lia)⟩
  have hE' := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have h : DCAG.CategoricalPreliminaries.IsEquivalenceOn
      (DCAG.Duality.derivedQuasiCoherent A.left) (DCAG.Duality.derivedQuasiCoherent B.left)
      (fourierMukai A.hom B.hom E) :=
    DCAG.CategoricalPreliminaries.isEquivalenceOn_iff_exists.2
      ⟨isQuasicoherent_homology_fourierMukai A.hom B.hom E hE',
        isEquivalence_fourierMukaiQCoh_of_twistPerfect L₁ _ E hE' f (fun l l' hl hl' α ↦
          (hf l l' hl hl' α).trans (congrArg _ (kernelIntegralTransformMap_app_eq _ _ _ _))) hL₁⟩
  exact ⟨E, hE, h,
    DCAG.IntegralTransform.isEquivalenceOn_boundedCoherentDerived_fourierMukai
    A.hom B.hom E hE h⟩

end Kernel

end AlgebraicGeometry

namespace DCAG.CompleteIntersection

/-- **[Bal09, Theorem 7.13], for projective schemes.** Let `Y₁` and `Y₂` be projective schemes over
a field `k`. If there is an exact `k`-linear equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`, then `Y₁` and
`Y₂` are Fourier–Mukai partners: there is `E ∈ D^b_coh(Y₁ ×_k Y₂)` such that `Φ_E` restricts to an
equivalence `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)`.

Source statement: "Let $X$ and $Y$ be quasi-projective schemes over a field $k$. Assume that $X$
possesses an ample line bundle, sufficiently high powers of which have trivial higher cohomology.
The following are equivalent: There is an exact equivalence $D(X)\to D(Y)$. There is an exact
equivalence $D^b(X)\to D^b(Y)$. There is an object $E\in D^b_{coh}(X\times Y)$ so that
$\Phi_E\colon D(X)\to D(Y)$ is an exact equivalence. Moreover, if $X$ is projective, then the
following are also equivalent: There is an exact equivalence $D_{perf}(X)\to D_{perf}(Y)$. There is
an exact equivalence $D^b_{coh}(X)\to D^b_{coh}(Y)$."

The declaration is the implication from the last condition to the third one for `k`-linear
equivalences, with the conclusion stated on `D^b_coh`. The conclusion on `D(X)`, the derived
category of complexes with quasi-coherent cohomology, is in
`AlgebraicGeometry.exists_kernel_isEquivalenceOn_boundedCoherentDerived`. -/
@[paper Bal09 "7.13" "projective schemes"]
theorem areFourierMukaiPartners_of_isEquivalence (k : Type u) [Field k] {Y₁ Y₂ : Scheme.{u}}
    (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) (hf₁ : IsProjective f₁)
    (hf₂ : IsProjective f₂) (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    AreFourierMukaiPartners f₁ f₂ := by
  obtain ⟨_, L₁, _, hL₁⟩ := hf₁.isProper_and_exists_isAmple_of_isAffine
  obtain ⟨_, L₂, _, hL₂⟩ := hf₂.isProper_and_exists_isAmple_of_isAffine
  have : IsProper (Over.mk f₁).hom := ‹IsProper f₁›
  have : IsProper (Over.mk f₂).hom := ‹IsProper f₂›
  obtain ⟨E, hE, -, h⟩ :=
    exists_kernel_isEquivalenceOn_boundedCoherentDerived (.mk f₁) (.mk f₂) hL₁ hL₂ Φ hΦ
  obtain ⟨h₁, h₂⟩ := DCAG.CategoricalPreliminaries.isEquivalenceOn_iff_exists.1 h
  exact areFourierMukaiPartners_iff.2 ⟨E, hE, fun M ↦ h₁ M.obj M.property, h₂⟩

end DCAG.CompleteIntersection
