/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedGlobalSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Preliminaries.DerivedCategories.HomologyLength
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFactorization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SectionsLength
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.AffinePoint
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquareCommShift
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SupportDevissage

/-!
# The index of the closed fibre of a proper morphism to a local ring

Let `(R, 𝔪, k)` be a Noetherian local ring with closed point `x` and let `g : V ⟶ Spec R` be a
proper morphism of algebraic spaces.  If the residue field `k` is the derived global sections of an
object of `D^b_coh(V)` supported on the fibre of `g` over `x`, then this fibre has index `1`.

## Main results

* `DCAG.DirectImageLocalization.homologyLengthDvd_eulerIndex`: the index of the closed
  fibre divides the alternating sum of the lengths of the cohomology modules of `RΓ(V, B)`, for
  every object `B` of `D^b_coh(V)` supported on the closed fibre.
* `DCAG.DirectImageLocalization.hasFibreIndexOne_of_iso_residueField`: the fibre has index `1` if
  some object supported on it has the residue field as its cohomology (Lemma A.10).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma A.10.

## Tags

Euler characteristic, index, closed fibre, local ring, length
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- The morphism `Spec k ⟶ X` of the residue field of a closed point is a closed immersion with
image this point. -/
theorem isClosedImmersion_hom_and_range {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) {x : Pts X} (hx : IsClosedPt x) {r : Representative X}
    (hr : r.Represents x) (hm : Mono r.hom.hom) :
    IsClosedImmersion B S hS r.hom.hom ∧ Set.range (ptsMap r.hom) = {x} :=
  have h := isResidualSpaceAt_fieldMorphism_of_mono B S hS x r hr hm
  ⟨(h.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hX.2.2).1 hx,
    range_pointsMap_of_isResidualSpaceAt B S hS _ h⟩

/-- A closed point of the spectrum of a local ring lies in the zero locus of the maximal ideal. -/
theorem singleton_subset_zeroLocusPoints [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) :
    {x} ⊆ Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) := by
  rintro _ rfl
  refine (Set.ext_iff.1 (PrimeSpectrum.zeroLocus_eq_singleton _) _).2 ?_
  exact pointsToScheme_eq_closedPoint_of_isClosedPt ((toScheme B S hS).obj U).isoSpec hx

/-- For a morphism `j : T ⟶ X` to an affine scheme with fibre product `W = V ×_X T`, both ways of
taking the derived global sections of an object of `D(W)` over `X` agree. -/
private theorem nonempty_derivedSections_push_iso (g : V ⟶ Affine.space U)
    {T : AlgebraicSpaces B S hS} (j : T ⟶ Affine.space U) (E : D B S hS (pullback g j)) :
    Nonempty ((Affine.derivedSections U).obj ((push j).obj ((push (pullback.snd g j)).obj E)) ≅
      (Affine.derivedGlobalSections U g).obj ((push (pullback.fst g j)).obj E)) :=
  have w : (push (pullback.snd g j ≫ j)).obj E = (push (pullback.fst g j ≫ g)).obj E := by
    rw [pullback.condition]
  ⟨(Affine.derivedSections U).mapIso
      ((BaseChange.canonicalPushComp (pullback.snd g j) j).symm.app E ≪≫ eqToIso w ≪≫
        (BaseChange.canonicalPushComp (pullback.fst g j) g).app E) ≪≫
    (Affine.pushCompDerivedSectionsIso U g).app _⟩

/-- The step of `homologyLengthDvd_eulerIndex` for the direct image of a coherent module `G` on the
closed fibre: `RΓ(V, Rq_*G)` is bounded with cohomology modules of finite length, and the
alternating sum of the lengths is the Euler characteristic of `G`. -/
private theorem homologyLengthDvd_push_single [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (g : V ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) {r : Representative (Affine.space U)}
    (hr : r.Represents x) (hm : Mono r.hom.hom)
    {G : Space.Modules.{u, u} B S hS (pullback g r.hom).1 (pullback g r.hom).2}
    (hG : IsCoherent B S hS _ (pullback g r.hom).2 G) :
    DerivedCategory.homologyLengthDvd Γ((toScheme B S hS).obj U, ⊤)
      (eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom))
      ((Affine.derivedGlobalSections U g).obj
        ((push (pullback.fst g r.hom)).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  have := isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨hj, hjx⟩ := isClosedImmersion_hom_and_range hU hx hr hm
  let p := pullback.snd g r.hom
  have hp : IsProperHom p := BaseChange.isProperHom_snd hg
  have hN := isNoetherianSpace_of_isProperHom_fieldSpace (hk := r.contained) (σ := r.toBase) hp
  let K := (push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)
  have hK : DbCohSupported _ (ptsMap r.hom ⁻¹' {x}) K :=
    ⟨dbCoh_push p isNoetherianSpace_fieldSpace hp _
      ((BaseChange.dbCoh_iff_of_isNoetherian hN _).2 (BaseChange.dbCohC_singleFunctor_obj hG)),
      fun y _ ↦ hjx.subset ⟨y, rfl⟩⟩
  have hE : DbCohSupported (Affine.space U) {x} ((push r.hom).obj K) :=
    dbCohSupported_push r.hom hU (isProper_of_isClosedImmersion B S hS r.space.2
      (Affine.space U).2 _ hj) hx K hK
  have h := (BaseChange.dbCoh_iff_of_isNoetherian hU _).1 hE.1
  obtain ⟨e⟩ := nonempty_derivedSections_push_iso g r.hom
    ((DerivedCategory.singleFunctor _ 0).obj G)
  refine ObjectProperty.prop_of_iso _ e ⟨Affine.derivedSections_mem_isFiniteLength
    ⟨h.1, fun n ↦ (Duality.coh_iff_isCoherent _ _).2 (h.2 n)⟩
    (hE.2.trans (singleton_subset_zeroLocusPoints hx)), ?_⟩
  exact (eulerIndex_dvd_eulerChar (f := p) G hG).trans
    (homologyLength_derivedSections_push_push_single (hk := r.contained) (σ := r.toBase)
      r.hom hj hp ((Duality.coh_iff_isCoherent _ G).2 hG)).symm.dvd

/-- Let `(R, 𝔪)` be a Noetherian local ring with closed point `x`, let `g : V ⟶ Spec R` be a proper
morphism, and let `B` be an object of `D^b_coh(V)` supported on the fibre of `g` over `x`.  Then
the cohomology modules of `RΓ(V, B)` have finite length, almost all of them vanish, and the
alternating sum of their lengths is divisible by the index of the closed fibre. -/
theorem homologyLengthDvd_eulerIndex [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (g : V ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) {r : Representative (Affine.space U)}
    (hr : r.Represents x) (hm : Mono r.hom.hom) {E : D B S hS V}
    (hE : DbCohSupported V (ptsMap g ⁻¹' {x}) E) :
    DerivedCategory.homologyLengthDvd Γ((toScheme B S hS).obj U, ⊤)
      (eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom))
      ((Affine.derivedGlobalSections U g).obj E) := by
  obtain ⟨hj, hjx⟩ := isClosedImmersion_hom_and_range hU hx hr hm
  have hq : IsClosedImmersion B S hS (pullback.fst g r.hom).hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback g r.hom)).flip hj
  have hrange : Set.range (ptsMap (pullback.fst g r.hom)) = ptsMap g ⁻¹' {x} := by
    rw [← hjx, ← Set.image_univ, ← Set.image_univ, ← Set.preimage_univ]
    exact (preimage_image_pointsMap_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS
      (IsPullback.of_hasPullback g r.hom)).flip Set.univ).symm
  let P := DerivedCategory.homologyLengthDvd Γ((toScheme B S hS).obj U, ⊤)
    (eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom))
  have := isGrothendieckAbelian_modules B S hS V.1 V.2
  let : (Affine.derivedGlobalSections U g).CommShift ℤ :=
    inferInstanceAs ((DCAG.DerivedFunctor.totalRightDerived
      (Affine.globalSections U g)).CommShift ℤ)
  have : (Affine.derivedGlobalSections U g).IsTriangulated :=
    DCAG.Homology.DerivedSquare.totalRightDerived_isTriangulated (Affine.globalSections U g)
  exact dbCohSupported_range_le_of_forall_push_single
    (BaseChange.isNoetherianSpace_of_isProperHom g hU hg) (pullback.fst g r.hom) hq
    (P.inverseImage (Affine.derivedGlobalSections U g))
    (fun G hG ↦ homologyLengthDvd_push_single g hU hg hx hr hm hG) E (hrange ▸ hE)

/-- Let `(R, 𝔪, k)` be a Noetherian local ring with closed point `x` and let `g : V ⟶ Spec R` be a
proper morphism of algebraic spaces.  If `RΓ(V, B) ≅ k` for an object `B` of `D^b_coh(V)` supported
on the fibre of `g` over `x`, then the fibre `V ×_{Spec R} Spec κ(x)` has index `1`, for every
monomorphism `Spec κ(x) ⟶ Spec R` that represents `x`. -/
theorem eulerIndex_pullback_eq_one_of_iso_residueField
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (g : V ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) {E : D B S hS V}
    (hE : DbCohSupported V (ptsMap g ⁻¹' {x}) E)
    (e : (Affine.derivedGlobalSections U g).obj E ≅ (DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
        (ResidueField Γ((toScheme B S hS).obj U, ⊤))))
    {r : Representative (Affine.space U)} (hr : r.Represents x) (hm : Mono r.hom.hom) :
    eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom) = 1 := by
  have h := (homologyLengthDvd_eulerIndex g hU hg hx hr hm hE).2
  have h₁ : Module.length Γ((toScheme B S hS).obj U, ⊤)
      (ResidueField Γ((toScheme B S hS).obj U, ⊤)) = 1 :=
    Module.length_eq_one_iff.2 (isSimpleModule_iff_quot_maximal.2
      ⟨maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩)
  rw [DerivedCategory.homologyLength_congr e, DerivedCategory.homologyLength_singleFunctor, h₁] at h
  exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h)

/-- **Lemma A.10** (`lem:length`).  Let `(R, 𝔪, k)` be a Noetherian local ring with closed point `x`
and let `g : V ⟶ Spec R` be a proper morphism of algebraic spaces.  If there is an object `B` of
`D^b_coh(V)` supported on the fibre of `g` over `x` with `RΓ(V, B) ≅ k` in `D(R)`, then the fibre
`V ×_{Spec R} Spec k` has index `1`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $s$.
Consider a proper morphism $g\colon V \to \operatorname{Spec}(R)$ of algebraic spaces.  Suppose
that there exists an object $B \in D^b_{\operatorname{coh},|g|^{-1}(\{s\})}(V)$ such that
$\mathbf{R}\Gamma(V, B) \cong k$ in $D(R)$.  Then
$d(V \times_{\operatorname{Spec}(R)} \operatorname{Spec}(k)) = 1$."

The ring `R` is the ring of global functions of an affine object `U` of the site.  The conclusion is
`HasFibreIndexOne g x`: a monomorphism `Spec k ⟶ Spec R` represents `x` and the fibre over it has
index `1`.  The equation holds for every such monomorphism, by
`eulerIndex_pullback_eq_one_of_iso_residueField`. -/
@[paper Lan26m "lem:length"]
theorem hasFibreIndexOne_of_iso_residueField [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (g : V ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (h : ∃ E : D B S hS V, DbCohSupported V (ptsMap g ⁻¹' {x}) E ∧
      Nonempty ((Affine.derivedGlobalSections U g).obj E ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
          (ResidueField Γ((toScheme B S hS).obj U, ⊤))))) :
    HasFibreIndexOne g x := by
  obtain ⟨E, hE, ⟨e⟩⟩ := h
  obtain ⟨r, hr, hm, -⟩ := isDecentSpace_of_isNoetherianSpace hU x
  exact ⟨r, hr, hm, eulerIndex_pullback_eq_one_of_iso_residueField g hU hg hx hE e hr hm⟩

end DCAG.DirectImageLocalization
