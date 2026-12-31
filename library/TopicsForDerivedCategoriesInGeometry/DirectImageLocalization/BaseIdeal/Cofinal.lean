/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedSubspacePoints
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionFactorization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import Mathlib.CategoryTheory.Subfunctor.Image
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.CofinalNeighbourhoods

/-!
# Full faithfulness over a local ring from a cofinal system of closed subspaces

Let `(R, 𝔪)` be a Noetherian local ring with closed point `x` and let `f : Y ⟶ Spec R` be a proper
morphism of algebraic spaces with `𝒪 ≅ Rf_*𝒪_Y`.  Suppose that for every `b ≥ 1` there are a closed
subspace `Z` of `Y` with ideal contained in `𝔪ᵇ 𝒪_Y` and an ideal `J ⊆ 𝔪ᵇ` of `R` such that `f`
induces a morphism `p : Z ⟶ Spec (R / J)` for which `Φ^{x}_p` is faithful.  Then `Φ^{x}_f` is fully
faithful.

## Main results

* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_cofinal`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Proposition 7.2.

## Tags

local ring, infinitesimal neighbourhood, Verdier quotient, fully faithful
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS}

/-- If the ideal of a closed subspace `Z` contains `J 𝒪_Y`, then the ideal of its `n`-th
infinitesimal neighbourhood contains `Jⁿ⁺¹ 𝒪_Y`. -/
private theorem baseIdealSheaf_pow_le (q : Y ⟶ schemeSpace U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (Z : ClosedSubspaces B S hS Y.1)
    (h : baseIdealSheaf q J ≤ definingIdealSheaf B S hS Y Z) (n : ℕ) :
    baseIdealSheaf q (J ^ (n + 1)) ≤
      kernelIdealSheaf B S hS (nthOrderNeighbourhoodInclusion B S hS Y Z n) := by
  refine structureSubmodule_le_of_forall_isAffine B S hS Y _ _ fun A hA ↦ ?_
  have h₁ := ringHomIdealSheaf_obj_of_isAffine (hX := Y.2) (φ := globalFunctionsOfMap q)
    (J ^ (n + 1)) A hA
  have h₂ : Ideal.map (ringHomChartHom Y.1 Y.2 (globalFunctionsOfMap q) A) J ≤
      definingIdealAt B S hS Y Z (op A) :=
    (map_le_ringHomIdealSheaf_obj (hX := Y.2) J A).trans
      (_root_.SheafOfModules.Submodule.le_iff.1 h (op A))
  exact (h₁.trans (Ideal.map_pow _ _ _)).le.trans <| (Ideal.pow_right_mono h₂ (n + 1)).trans
    (definingIdealAt_nthOrderNeighbourhood_of_isAffine B S hS Y Z n A hA).ge

variable [IsAffine ((toScheme B S hS).obj U)]

/-- The closed subspace `Spec (R / J)` of `Spec R`. -/
private abbrev baseSubspace (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    ClosedSubspaces B S hS (Affine.space U).1 :=
  closedSubspaceOfIsClosedImmersion B S hS (specQuotientHom J) (isClosedImmersion_specQuotientHom J)

/-- The inverse image of a closed set of points is closed. -/
private theorem isClosed_preimage_ptsMap {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    {T : Set (Pts X)} (hT : IsClosed T) : IsClosed (ptsMap g ⁻¹' T) :=
  hT.preimage (continuous_pointsMap B S hS g.hom)

/-- The inclusion of the image of a closed immersion `i` factors through `i`. -/
private theorem exists_comp_eq_ι {X Z : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    ∃ g : (⟨(closedSubspaceOfIsClosedImmersion B S hS i hi).1.toFunctor,
        (closedSubspaceOfIsClosedImmersion B S hS i hi).2.1⟩ : AlgebraicSpaces B S hS) ⟶ Z,
      g ≫ i = ObjectProperty.homMk (closedSubspaceOfIsClosedImmersion B S hS i hi).1.ι := by
  have := mono_of_isClosedImmersion B S hS _ hi
  have h : inv (Subfunctor.toRange i.hom) ≫ i.hom = (Subfunctor.range i.hom).ι :=
    (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι i.hom).symm
  let g := inv (Subfunctor.toRange i.hom)
  exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ h⟩

/-- The ideal of `f⁻¹(Spec (R / J))` contains `J 𝒪_Y`. -/
private theorem baseIdealSheaf_le_preimage (f : Y ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf f J ≤
      definingIdealSheaf B S hS Y (preimageClosedSubspace f (baseSubspace J)) := by
  let Z := preimageClosedSubspace f (baseSubspace J)
  let c : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ Y := ObjectProperty.homMk Z.1.ι
  let a : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨(baseSubspace J).1.toFunctor, (baseSubspace J).2.1⟩ :=
    ObjectProperty.homMk ((baseSubspace J).1.fromPreimage f.hom)
  obtain ⟨g, hg⟩ := exists_comp_eq_ι _ (isClosedImmersion_specQuotientHom J)
  refine (baseIdealSheaf_le_kernelIdealSheaf_iff f c rfl J).2
    ((exists_comp_specQuotientHom_iff (c ≫ f) J).1 ⟨a ≫ g, ?_⟩)
  rw [Category.assoc, hg]
  exact ObjectProperty.hom_ext _ (Subfunctor.fromPreimage_ι _ _)

/-- The ideal of `Spec (R / J)` contains `J 𝒪`. -/
private theorem baseIdealSheaf_le_baseSubspace (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf (𝟙 (Affine.space U)) J ≤
      definingIdealSheaf B S hS (Affine.space U) (baseSubspace J) := by
  let c : (⟨(baseSubspace J).1.toFunctor, (baseSubspace J).2.1⟩ : AlgebraicSpaces B S hS) ⟶
    Affine.space U := ObjectProperty.homMk (baseSubspace J).1.ι
  have h := (exists_comp_specQuotientHom_iff c J).1
    (exists_comp_eq_ι _ (isClosedImmersion_specQuotientHom J))
  exact (baseIdealSheaf_le_kernelIdealSheaf_iff (𝟙 _) c (Category.comp_id c) J).2 h

section LocalRing

variable [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]

attribute [local instance] pointTopology in
/-- A closed point of `Spec R` corresponds to the maximal ideal. -/
private theorem isoSpec_hom_eq_closedPoint {x : Pts (Affine.space U)} (hx : IsClosedPt x) :
    ((toScheme B S hS).obj U).isoSpec.hom (schemePointsHomeomorph B S hS U x) =
      closedPoint Γ((toScheme B S hS).obj U, ⊤) :=
  pointsToScheme_eq_closedPoint_of_isClosedPt ((toScheme B S hS).obj U).isoSpec hx

attribute [local instance] pointTopology in
omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] in
private theorem isoSpec_hom_injective : Function.Injective fun x : Pts (Affine.space U) ↦
    ((toScheme B S hS).obj U).isoSpec.hom (schemePointsHomeomorph B S hS U x) :=
  ((toScheme B S hS).obj U).isoSpec.hom.homeomorph.injective.comp
    (schemePointsHomeomorph B S hS U).injective

/-- `Spec R` has only one closed point. -/
private theorem eq_of_isClosedPt {x y : Pts (Affine.space U)} (hx : IsClosedPt x)
    (hy : IsClosedPt y) : x = y :=
  isoSpec_hom_injective ((isoSpec_hom_eq_closedPoint hx).trans (isoSpec_hom_eq_closedPoint hy).symm)

/-- The closed subspace defined by the maximal ideal of a local ring is the closed point. -/
private theorem range_baseSubspace_maximalIdeal {x : Pts (Affine.space U)} (hx : IsClosedPt x) :
    Set.range (pointsMap B S hS
      (baseSubspace (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))).1.toFunctor
      (baseSubspace (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))).1.ι) = {x} := by
  refine (range_pointsMap_ι_closedSubspaceOfIsClosedImmersion B S hS _ _).trans
    ((range_ptsMap_specQuotientHom _).trans ?_)
  ext y
  refine (Set.ext_iff.1 (PrimeSpectrum.zeroLocus_eq_singleton _) _).trans
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact isoSpec_hom_injective (Eq.trans h (isoSpec_hom_eq_closedPoint hx).symm)
  · obtain rfl : y = x := h
    exact isoSpec_hom_eq_closedPoint hx

/-- The closed point of `Spec (R / J)` is the only point over the closed point of `Spec R`. -/
private theorem preimage_specQuotientHom_singleton {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {x' : Pts (Affine.space (specQuotientOverSite B S hS U J))} (hx' : IsClosedPt x') :
    ptsMap (specQuotientHom J) ⁻¹' {x} = {x'} := by
  have hi := isClosedImmersion_specQuotientHom (B := B) (hS := hS) J
  have h : ptsMap (specQuotientHom J) x' = x := by
    refine eq_of_isClosedPt ?_ hx
    have h₁ := BaseChange.isClosedMap_ptsMap_of_isProperHom (specQuotientHom J)
      (isProper_of_isClosedImmersion B S hS (Affine.space _).2 (Affine.space U).2 _ hi) _ hx'
    rwa [Set.image_singleton] at h₁
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← h]
  exact (pointsMap_injective_of_isClosedImmersion B S hS _ hi).eq_iff

/-- **Proposition 7.2** (`prop:cofinal`).  Let `(R, 𝔪)` be a Noetherian local ring with closed point
`x`, and let `f : Y ⟶ Spec R` be a proper morphism with `𝒪 ≅ Rf_*𝒪_Y`.  Suppose that for every
`b ≥ 1` there are a closed subspace `Z` of `Y` whose ideal lies in `𝔪ᵇ 𝒪_Y` and an ideal `J ⊆ 𝔪ᵇ` of
`R` such that `f` induces a morphism `p : Z ⟶ Spec (R / J)` for which `Φ^{x}_p` is faithful.  Then
`Φ^{x}_f` is fully faithful.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Define $\Lambda$ to be a
set of pairs $(Z,J)$, where $Z \subseteq Y$ is a closed subspace and $J \subsetneq R$ is an ideal
with $J\mathcal{O}_Z = 0$. For $(Z,J) \in \Lambda$, denote by
$\mathcal{I}_Z \subseteq \mathcal{O}_Y$ the ideal of $Z$ and by $i_Z\colon Z \to Y$ the closed
immersion. Given such a pair, let $p_{Z,J}\colon Z \to \operatorname{Spec}(R/J)$ be the morphism
induced by $f \circ i_Z$. Denote also by $x$ the closed point of $\operatorname{Spec}(R/J)$. Assume
the following: (i) for every $b \geq 1$, there exists $(Z,J) \in \Lambda$ with
$\mathcal{I}_Z \subseteq \mathfrak{m}^b\mathcal{O}_Y$ and $J \subseteq \mathfrak{m}^b$; (ii) for
every $(Z,J) \in \Lambda$, $\Phi^{\{x\}}_{p_{Z,J}}$ is faithful. Then $\Phi^{\{x\}}_f$ is fully
faithful."

The hypothesis asks for faithfulness only for one pair for each `b`, so the printed statement
follows.  The pair is given by the morphism `p` over `f`, which exists if and only if `J 𝒪_Z = 0`
(`exists_comp_specQuotientHom_iff`) and is then proper (`isProperHom_of_comp_specQuotientHom`).  As
`J ⊆ 𝔪ᵇ` with `b ≥ 1`, the ring `R / J` is nonzero, so it is Noetherian and local. -/
@[paper Lan26m "prop:cofinal"]
theorem full_and_faithful_quotientPush_of_cofinal
    (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (hΛ : ∀ b : ℕ, 1 ≤ b → ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ Y)
      (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
      (p : Z ⟶ Affine.space (specQuotientOverSite B S hS U J))
      (hJ : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp : IsProperHom p) (x' : Pts (Affine.space (specQuotientOverSite B S hS U J)))
      (hx' : IsClosedPt x'),
      IsClosedImmersion B S hS i.hom ∧ p ≫ specQuotientHom J = i ≫ f ∧
        kernelIdealSheaf B S hS i ≤
          baseIdealSheaf f (maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b) ∧
        J ≤ maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b ∧
        (quotientPush p hJ hp hx').Faithful) :
    (quotientPush f hU hf hx).Full ∧ (quotientPush f hU hf hx).Faithful := by
  let 𝔪 := maximalIdeal Γ((toScheme B S hS).obj U, ⊤)
  refine full_and_faithful_quotientPush_of_forall_exists hU hf h hx (baseSubspace 𝔪)
    (range_baseSubspace_maximalIdeal hx) fun n ↦ ?_
  obtain ⟨Z, i, J, p, hJ, hp, x', hx', hi, w, hZ, hJm, hΦ⟩ := hΛ (n + 1) (Nat.succ_pos n)
  obtain ⟨a, ha⟩ := exists_comp_eq_of_kernelIdealSheaf_le B S hS i hi
    (nthOrderNeighbourhoodInclusion B S hS Y (preimageClosedSubspace f (baseSubspace 𝔪)) n)
    (hZ.trans (baseIdealSheaf_pow_le f 𝔪 _ (baseIdealSheaf_le_preimage f 𝔪) n))
  obtain ⟨e, he⟩ := (exists_comp_specQuotientHom_iff
    (nthOrderNeighbourhoodInclusion B S hS (Affine.space U) (baseSubspace 𝔪) n) J).2
    (hJm.trans ((baseIdealSheaf_le_kernelIdealSheaf_iff (𝟙 _) _ (Category.comp_id _) _).1
      (baseIdealSheaf_pow_le _ 𝔪 _ (baseIdealSheaf_le_baseSubspace 𝔪) n)))
  have hx'' : ptsMap (specQuotientHom J) ⁻¹' {x} = {x'} :=
    preimage_specQuotientHom_singleton hx hx'
  have hT' := isClosed_preimage_ptsMap (specQuotientHom J) hx
  have : (quotientPush p hJ hp hT').Faithful := by
    revert hT'
    rw [hx'']
    exact fun _ ↦ hΦ
  have hι : Mono (specQuotientHom J) := (ObjectProperty.ι _).mono_of_mono_map
    (mono_of_isClosedImmersion B S hS _ (isClosedImmersion_specQuotientHom J))
  exact ⟨Z, _, i, specQuotientHom J, p, hJ, hp, hT', a, e, hi, hι, w, ha, he, this⟩

end LocalRing

end DCAG.DirectImageLocalization
