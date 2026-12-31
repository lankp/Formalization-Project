/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.RankTwoDirectImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedPointsSpanning
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekComparisonLocal
public import SchemeTheory.ConstructionsOfSchemes.ResidueFieldClosedImmersion
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.MoreOnMorphisms.IsomorphismOverOpen
public import SchemeTheory.Schemes.ResidueField
public import TriangulatedCategories.ProjectiveLineOverDivisor
import SchemeTheory.Divisors.RegularSectionExistence

/-!
# The structure sheaves of points

The structure sheaf of a point $y$ of a Noetherian scheme is the direct image of the structure sheaf
of the spectrum of the residue field.

## Main definitions

* `DCAG.Duality.pointSheaf`

## Main results

* `DCAG.Duality.isZero_of_forall_pointSheaf`: closed points detect bounded coherent complexes.
* `DCAG.Duality.exists_pushforward_iso_pointSheaf`: a closed point of a closed subscheme.
* `DCAG.Duality.nonempty_pointSheaf_tensor_iso`: tensor products with invertible modules.
* `DCAG.Duality.nonempty_pullback_pointSheaf_iso`: $\mathcal{O}_y = \pi^*\mathcal{O}_{\pi(y)}$, if
  $\pi$ is an isomorphism over a neighbourhood of $\pi(y)$.

## References

* [Orl05] D. Orlov, *Triangulated categories of singularities and equivalences between
  Landau–Ginzburg models*, Proposition 2.10
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated

universe u

namespace DCAG.Duality

open DerivedPushforward DCAG.Divisors DCAG.CayleyTrick DCAG.CategoricalPreliminaries

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The structure sheaf of a point $y$ of a Noetherian scheme, as the direct image from the spectrum
of the residue field. -/
def pointSheaf {Y : Scheme.{u}} [IsNoetherian Y] (y : Y) : quasiCoherentDerivedCategory Y :=
  (Rp (Y.fromSpecResidueField y)).obj (lineSingle (𝟙_ _) (isInvertible_tensorUnit _))

/-- A complex $R$ in $D^b_{\mathrm{coh}}(Y)$ is zero if
$\operatorname{Hom}(\mathcal{O}_y[n], R) = 0$ for all closed points $y$ and all $n$. -/
theorem isZero_of_forall_pointSheaf {Y : Scheme.{u}} [IsNoetherian Y] [JacobsonSpace Y]
    {K : TwistedInverseImageDuality.Std Y} (hK : TwistedInverseImageDuality.IsDualizing K)
    {R : quasiCoherentDerivedCategory Y} (hR : boundedCoherent Y R)
    (h : ∀ y : Y, IsClosed {y} → ∀ (n : ℤ) (k : (pointSheaf y)⟦n⟧ ⟶ R), k = 0) : IsZero R :=
  TwistedInverseImageDuality.isZero_of_forall_closedPoint hK hR h

/-- The structure sheaf of a closed point on a closed subscheme is a direct image from the
subscheme. -/
theorem exists_pushforward_iso_pointSheaf {D H : Scheme.{u}} [IsNoetherian D] [IsNoetherian H]
    (j : D ⟶ H) [IsClosedImmersion j] (z : D) (hz : IsClosed {j z}) :
    ∃ K, boundedCoherent D K ∧ Nonempty ((Rp j).obj K ≅ pointSheaf (j z)) := by
  have : IsClosedImmersion (H.fromSpecResidueField (j z)) :=
    Scheme.isClosedImmersion_fromSpecResidueField hz
  have := residueFieldMap_isIso_of_isClosedImmersion j z
  let s : Spec (H.residueField (j z)) ⟶ D :=
    inv (Spec.map (j.residueFieldMap z)) ≫ D.fromSpecResidueField z
  have hs : s ≫ j = H.fromSpecResidueField (j z) := by
    rw [Category.assoc, IsIso.inv_comp_eq, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have : IsClosedImmersion (s ≫ j) := hs ▸ ‹_›
  have : IsClosedImmersion s := .of_comp s j
  have := isInvertible_tensorUnit (Spec (H.residueField (j z)))
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible
    (𝟙_ (Spec (H.residueField (j z))).Modules)
  refine ⟨(Rp s).obj (lineSingle (𝟙_ _) (isInvertible_tensorUnit _)), boundedCoherent_pushforward s
    (boundedCoherent_single DCAG.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit),
      ⟨(pushforwardCompIso s j).app _ ≪≫ (pushforwardCongr hs).app _⟩⟩

/-- An invertible module on the spectrum of a local ring is trivial. -/
private theorem nonempty_iso_tensorUnit_of_isLocalRing (R : CommRingCat.{u}) (_ : IsLocalRing R)
    (M : (Spec R).Modules) (_ : SheafOfModules.IsInvertible (Spec R).sheaf.obj
      (Spec R).ringCatSheaf.property M) : Nonempty (M ≅ 𝟙_ _) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (Spec (CommRingCat.of R)).presheaf
      (Spec (CommRingCat.of R)).ringCatSheaf.2 M := ‹_›
  exact AlgebraicGeometry.nonempty_iso_unit_of_isInvertible_spec_isLocalRing R M

/-- The structure sheaf of a point does not change by the tensor product with an invertible
module. -/
theorem nonempty_pointSheaf_tensor_iso {H : Scheme.{u}} [IsNoetherian H] (y : H) {M : H.Modules}
    (hM : SheafOfModules.IsInvertible H.sheaf.obj H.ringCatSheaf.property M) :
    Nonempty (pointSheaf y ⊗ lineSingle M hM ≅ pointSheaf y) := by
  let q := H.fromSpecResidueField y
  have hq := DCAG.RelativeProj.isInvertible_pullback_obj q M hM
  obtain ⟨t⟩ := nonempty_iso_tensorUnit_of_isLocalRing (H.residueField y)
    (inferInstanceAs (IsLocalRing (IsLocalRing.ResidueField (H.presheaf.stalk y)))) _ hq
  obtain ⟨a⟩ := nonempty_lineSingle_pullback q hM (isInvertible_tensorUnit _) t
  exact ⟨pushTensorIso (adjQ q) _ _ ≪≫ (Rp q).mapIso (whiskerLeftIso _ (a ≪≫
    eqToIso (tensorUnit_quasiCoherentDerivedCategory _).symm) ≪≫ ρ_ _)⟩

/-- **A point over which a morphism is an isomorphism**: $\mathcal{O}_y \cong
\pi^*\mathcal{O}_{\pi(y)}$, because $\pi$ is flat at $y$ and its fibre through $y$ is a point. -/
theorem nonempty_pullback_pointSheaf_iso {H S : Scheme.{u}} [IsNoetherian H] [IsNoetherian S]
    (π : H ⟶ S) (U : S.Opens) [IsIso (π ∣_ U)] (y : H) (hy : π y ∈ U) :
    Nonempty ((Lp π).obj (pointSheaf (π y)) ≅ pointSheaf y) := by
  let c := Spec.map (π.residueFieldMap y)
  obtain ⟨a⟩ := nonempty_lineSingle_pullback c (isInvertible_tensorUnit _)
    (isInvertible_tensorUnit _) (AlgebraicGeometry.pullbackTensorUnitIso c)
  let b := (torIndependentBaseChangeIso (isPullback_fromSpecResidueField π U y hy).flip
    (torIndependent_fromSpecResidueField π U y hy)).app
      (lineSingle (𝟙_ _) (isInvertible_tensorUnit _))
  exact ⟨b ≪≫ (Rp (H.fromSpecResidueField y)).mapIso a⟩

end DCAG.Duality
