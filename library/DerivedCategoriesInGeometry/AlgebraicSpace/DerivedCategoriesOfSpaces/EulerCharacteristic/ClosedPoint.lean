/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyOverRing
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFactorization
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections

/-!
# The index of a proper algebraic space with a closed point

Let `P` be a proper algebraic space over a field `k`.  A closed immersion `p : Spec L ⟶ P`, for a
field `L`, has a coherent direct image `p_* L` whose cohomology is the `k`-vector space `L` in
degree `0`, and `L` is finite over `k`.  Hence the index of a nonempty `P` is positive, and it is
`1` when `P` has a `k`-rational point.  The index of the empty space is `0`.

## Main results

* `DCAG.AlgebraicSpace.finite_of_isClosedImmersion_fieldSpace`,
  `DCAG.AlgebraicSpace.isZero_fieldCohomology_structureSheafPushforward`,
  `DCAG.AlgebraicSpace.nonempty_fieldCohomology_structureSheafPushforward_zero`,
  `DCAG.AlgebraicSpace.eulerChar_structureSheafPushforward`: for a closed immersion `Spec L ⟶ P`
  into a proper space over `k`, `L` is finite over `k`, and the Euler characteristic of the direct
  image of `L` is its degree (Lemma 3.8 (1)).
* `DCAG.AlgebraicSpace.exists_isClosedPt_of_isProperHom`,
  `DCAG.AlgebraicSpace.isClosedImmersion_and_finite_of_isClosedPt`,
  `DCAG.AlgebraicSpace.one_le_eulerIndex`: a nonempty proper space over a field has a closed point,
  its residue field is finite over the field, and the index is at least `1` (Lemma 3.8 (2)).
* `DCAG.AlgebraicSpace.eulerIndex_eq_one_of_section`: the index is `1` if the space has a rational
  point (Lemma 3.8 (3)).

## References

* [Lan26m] P. Lank, Lemma 3.8.
* [Stacks] The Stacks Project, Tags 00FV, 0D2U, 0AHB, 03KP.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k L : Type u} [Field k]
  [Field L] {hk : B.Contains (Spec (.of k))} {hL : B.Contains (Spec (.of L))}
  {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S} {P : AlgebraicSpaces B S hS}
  {f : P ⟶ fieldSpace hS hk σ} {p : fieldSpace hS hL τ ⟶ P}

/-! ### Affine morphisms -/

/-- The cohomology of the direct image of a quasi-coherent module along an affine morphism is the
cohomology of the module (Stacks, Tag 0D2U), as a vector space. -/
theorem nonempty_fieldCohomology_modulePushforward_iso {Q : AlgebraicSpaces B S hS} (g : Q ⟶ P)
    (hg : IsAffineHom B S hS g.hom) {F : Space.Modules.{u, u} B S hS Q.1 Q.2}
    (hF : F.IsQuasicoherentOnSite) (q : ℕ) :
    Nonempty (fieldCohomology f ((modulePushforward B S hS g).obj F) q ≅
      fieldCohomology (g ≫ f) F q) :=
  have hr := relativelyRepresentable_of_isAffineHom B S hS g hg
  ⟨(cohomologyUliftOverRingIsoOfIsAffineHom.{u, u + 1} B S hS g hr
    (smallerBaseRingHom B S hS P k hk ⟨σ⟩ f.hom)
    (smallerBaseRingHom B S hS Q k hk ⟨σ⟩ (g ≫ f).hom) hg
    (globalSectionRingHomsCompatible_globalSectionsRingHom B S hS g hr f.hom _) F hF q).symm⟩

/-! ### The spectrum of a field -/

/-- The higher cohomology of a quasi-coherent module on the spectrum of a field vanishes. -/
theorem isZero_fieldCohomology_fieldSpace (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ)
    {F : Space.Modules.{u, u} B S hS (fieldSpace hS hL τ).1 (fieldSpace hS hL τ).2}
    (hF : F.IsQuasicoherentOnSite) {q : ℕ} (hq : q ≠ 0) : IsZero (fieldCohomology g F q) := by
  have hA : IsAffineSpace B S hS (fieldSpace hS hL τ).1 :=
    ⟨fieldObject hS hL τ, inferInstanceAs (IsAffine (Spec (.of L))), ⟨Iso.refl _⟩⟩
  exact .of_iso ((ModuleCat.uliftFunctor _).map_isZero ((ModuleCat.restrictScalars _).map_isZero
    (isZero_rightDerived_globalSections_of_isAffineSpace B S hS _ hA F hF q
      (Nat.pos_of_ne_zero hq))))
    (cohomologyUliftOverRingIso.{u, u + 1} B S hS _
      (smallerBaseRingHom B S hS (fieldSpace hS hL τ) k hk ⟨σ⟩ g.hom) F q)

/-- The cohomology in degree `0` of the structure sheaf of `Spec L` is the vector space `L`. -/
theorem nonempty_fieldCohomology_fieldSpace_zero [Algebra k L]
    (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) (hg : fieldSpaceRingHom g = algebraMap k L) :
    Nonempty (fieldCohomology g
      (SheafOfModules.unit (structureRingSheaf B S hS (fieldSpace hS hL τ))) 0 ≃ₗ[k] L) := by
  have := hasInjectiveResolutions_modules B S hS (fieldSpace hS hL τ).1 (fieldSpace hS hL τ).2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS
    (fieldSpace hS hL τ).1 (fieldSpace hS hL τ).2
  obtain ⟨e⟩ := nonempty_globalSections_fieldSpace_linearEquiv g hg
  exact ⟨(cohomologyUliftOverRingIso.{u, u + 1} B S hS _
      (smallerBaseRingHom B S hS (fieldSpace hS hL τ) k hk ⟨σ⟩ g.hom) _ 0).toLinearEquiv.trans
    (ULift.moduleEquiv.trans (((ModuleCat.restrictScalars _).mapIso
      ((Functor.rightDerivedZeroIsoSelf _).app _)).toLinearEquiv.trans e))⟩

/-! ### A closed point with values in a field -/

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the finiteness: let `P` be a proper
algebraic space over a field `k`, given by `f : P ⟶ Spec k`, and let `p : Spec L ⟶ P` be a closed
immersion, where `L` is a field.  Then `L` is finite over `k` (Stacks, Tag 00FV).  It suffices that
`P` is locally of finite type over `k`.

Source statement: "Let $L$ be a field and $p\colon \operatorname{Spec}(L) \to P$ a closed immersion.
Then $L$ is finite over $\kappa$ [...]." -/
@[paper Lan26m "lem:triangulated-index-point-closed" "(finite)"]
theorem finite_of_isClosedImmersion_fieldSpace (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hp : IsClosedImmersion B S hS p.hom) : (fieldSpaceRingHom (p ≫ f)).Finite := by
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (fieldSpaceRingHom (p ≫ f)))) := by
    rw [specMap_fieldSpaceRingHom]
    refine (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType _).1 ?_
    rw [Yoneda.fullyFaithful.map_preimage]
    exact isLocallyOfFiniteType_comp B S hS (fieldSpace hS hL τ).2 P.2 (fieldSpace hS hk σ).2 _ _
      (isProper_of_isClosedImmersion B S hS (fieldSpace hS hL τ).2 P.2 p.hom hp).2.1.1 hf
  exact (IsFinite.SpecMap_iff _).1 (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 h)

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the higher cohomology: for a closed
immersion `p : Spec L ⟶ P` the cohomology of `p_* L` vanishes in all degrees `q ≠ 0`.  It is the
cohomology of `L` on `Spec L`, since `p` is affine (Stacks, Tag 0D2U).

Source statement: "[...] $\mathbf{R}\Gamma(P, p_\ast L)$ is the $\kappa$-vector space $L$ placed in
degree $0$." -/
@[paper Lan26m "lem:triangulated-index-point-closed" "(higher cohomology)"]
theorem isZero_fieldCohomology_structureSheafPushforward (hp : IsClosedImmersion B S hS p.hom)
    {q : ℕ} (hq : q ≠ 0) : IsZero (fieldCohomology f (structureSheafPushforward B S hS p) q) :=
  have hu : (SheafOfModules.unit
    (structureRingSheaf B S hS (fieldSpace hS hL τ))).IsQuasicoherentOnSite := inferInstance
  .of_iso (isZero_fieldCohomology_fieldSpace (p ≫ f) hu hq)
    (nonempty_fieldCohomology_modulePushforward_iso p
      (isFinite_of_isClosedImmersion B S hS p.hom hp).isAffineHom hu q).some

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), degree `0`: for a closed immersion
`p : Spec L ⟶ P` the `k`-vector space `H^0(P, p_* L)` is `L`, on which `k` acts by the homomorphism
of the morphism `Spec L ⟶ P ⟶ Spec k`.  A complex of vector spaces is determined up to isomorphism
in the derived category by its cohomology, so this and the vanishing in the other degrees are
together the printed statement.

Source statement: "[...] $\mathbf{R}\Gamma(P, p_\ast L)$ is the $\kappa$-vector space $L$ placed in
degree $0$." -/
@[paper Lan26m "lem:triangulated-index-point-closed" "(degree zero)"]
theorem nonempty_fieldCohomology_structureSheafPushforward_zero [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    Nonempty (fieldCohomology f (structureSheafPushforward B S hS p) 0 ≃ₗ[k] L) :=
  have hu : (SheafOfModules.unit
    (structureRingSheaf B S hS (fieldSpace hS hL τ))).IsQuasicoherentOnSite := inferInstance
  ⟨(nonempty_fieldCohomology_modulePushforward_iso p
    (isFinite_of_isClosedImmersion B S hS p.hom hp).isAffineHom hu 0).some.toLinearEquiv.trans
      (nonempty_fieldCohomology_fieldSpace_zero (p ≫ f) h).some⟩

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the Euler characteristic: for a
closed immersion `p : Spec L ⟶ P` the Euler characteristic of `p_* L` is the degree of `L` over `k`.

Source statement: "In particular, $\chi(P, p_\ast L) = [L : \kappa]$." -/
@[paper Lan26m "lem:triangulated-index-point-closed" "(Euler characteristic)"]
theorem eulerChar_structureSheafPushforward [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    eulerChar f (structureSheafPushforward B S hS p) = Module.finrank k L := by
  rw [eulerChar_eq_finsum, finsum_eq_single _ 0 fun q hq ↦ ?_,
    (nonempty_fieldCohomology_structureSheafPushforward_zero hp h).some.finrank_eq]
  · simp
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_fieldCohomology_structureSheafPushforward (f := f) hp hq)
    simp [Module.finrank_zero_of_subsingleton]

/-! ### The index of a proper algebraic space -/

/-- **Definition 3.7** (`def:euler-index`), the empty space: the index of an algebraic space without
points is `0`, since every module on it is zero.

Source statement: "In particular, $d(\emptyset) = 0$." -/
@[paper Lan26m "def:euler-index" "(empty)"]
theorem eulerIndex_eq_zero_of_isEmpty [IsEmpty (Pts P)] : eulerIndex f = 0 := by
  refine (eulerIndex_eq_zero_iff f).2 fun F _ ↦ (eulerChar_eq_finsum f F).trans ?_
  have h := isZero_of_supportOfSheaf_eq_empty B S hS P
    (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1} F) (Set.eq_empty_of_isEmpty _)
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  have : Subsingleton (fieldCohomology f F q) := ModuleCat.subsingleton_of_isZero
    ((ModuleCat.restrictScalars _).map_isZero
      ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, u + 1} _ q).map_isZero
        h))
  simp [Module.finrank_zero_of_subsingleton]

/-- The index divides the degree of `L` over `k`, for every closed immersion `Spec L ⟶ P`. -/
theorem eulerIndex_dvd_finrank [Algebra k L] (hf : IsProperHom f)
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    eulerIndex f ∣ Module.finrank k L := by
  have hc := isCoherent_structureSheafPushforward B S hS
    (isNoetherianSpace_of_isProperHom_fieldSpace hf).2.2 p hp
  have := eulerIndex_dvd_eulerChar f _ hc
  rwa [eulerChar_structureSheafPushforward hp h, Int.natCast_dvd_natCast] at this

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the closed point: a nonempty proper
algebraic space `P` over a field has a closed point (Stacks, Tag 005E).

Source statement: "Suppose that $P$ is nonempty. Then $P$ has a closed point $y$." -/
@[paper Lan26m "lem:triangulated-index-point-nonempty" "(closed point)"]
theorem exists_isClosedPt_of_isProperHom [Nonempty (Pts P)] (hf : IsProperHom f) :
    ∃ y : Pts P, IsClosedPt y :=
  have ⟨y, _, hy⟩ := exists_isClosedPt_of_isClosed
    (isNoetherianSpace_of_isProperHom_fieldSpace hf) isClosed_univ Set.univ_nonempty
  ⟨y, hy⟩

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the residue field: let `y` be a
closed point of a proper algebraic space `P` over a field `k`, and let `Spec κ ⟶ P` be a
monomorphism that represents `y`, so that `κ` is the residue field of `P` at `y`.  Then `Spec κ ⟶ P`
is a closed immersion (Stacks, Tag 0AHB), and `κ` is finite over `k`.

Source statement: "The morphism $\operatorname{Spec}(\kappa(y)) \to P$ is a closed immersion and
$\kappa(y)$ is finite over $\kappa$." -/
@[paper Lan26m "lem:triangulated-index-point-nonempty" "(residue field)"]
theorem isClosedImmersion_and_finite_of_isClosedPt (hf : IsProperHom f) {y : Pts P}
    (hy : IsClosedPt y) {x : Representative P} (hx : x.Represents y) [hm : Mono x.hom.hom] :
    IsClosedImmersion B S hS x.hom.hom ∧
      (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).Finite := by
  have h : IsClosedImmersion B S hS x.hom.hom :=
    have hr := isResidualSpaceAt_fieldMorphism_of_mono B S hS y x hx hm
    (hr.isClosed_singleton_iff_isClosedImmersion B S hS P.2
      (isNoetherianSpace_of_isProperHom_fieldSpace hf).2.2).1 hy
  exact ⟨h, finite_of_isClosedImmersion_fieldSpace (hL := x.contained) (τ := x.toBase) hf.2.1.1 h⟩

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the index: the index of a nonempty
proper algebraic space over a field is at least `1`.

Source statement: "Moreover, $d(P) \geq 1$." -/
@[paper Lan26m "lem:triangulated-index-point-nonempty" "(index)"]
theorem one_le_eulerIndex [Nonempty (Pts P)] (hf : IsProperHom f) : 1 ≤ eulerIndex f := by
  obtain ⟨y, hy⟩ := exists_isClosedPt_of_isProperHom hf
  obtain ⟨x, hx, hm⟩ : ∃ x : Representative P, x.Represents y ∧ Mono x.hom.hom :=
    have hd := (isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf).1
    have ⟨x, hx, hm, _⟩ := hd y
    ⟨x, hx, hm⟩
  obtain ⟨hp, hfin⟩ := isClosedImmersion_and_finite_of_isClosedPt hf hy hx
  let := (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).toAlgebra
  have : Module.Finite k x.carrier := hfin
  exact Nat.pos_of_dvd_of_pos
    (eulerIndex_dvd_finrank (hL := x.contained) (τ := x.toBase) hf hp rfl) Module.finrank_pos

/-- **Lemma 3.8 (3)** (`lem:triangulated-index-point-rational`): the index of a proper algebraic
space `P` over a field `k` with a `k`-rational point, that is with a section of `P ⟶ Spec k`, is
`1`.

Source statement: "If $P$ has a $\kappa$-rational point, then $d(P) = 1$." -/
@[paper Lan26m "lem:triangulated-index-point-rational"]
theorem eulerIndex_eq_one_of_section (hf : IsProperHom f) (s : fieldSpace hS hk σ ⟶ P)
    (hs : s ≫ f = 𝟙 _) : eulerIndex f = 1 := by
  have h := eulerIndex_dvd_finrank hf
    (isClosedImmersion_of_isSeparated_of_section B S hS f.hom hf.1 s.hom
      (congrArg InducedCategory.Hom.hom hs))
    ((congrArg fieldSpaceRingHom hs).trans fieldSpaceRingHom_id)
  rwa [Module.finrank_self, Nat.dvd_one] at h

end DCAG.AlgebraicSpace
