/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ClosedImmersionModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DivisorUnitCone
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.DivisorOfDegreeOne
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import TriangulatedCategories.ProjectiveLineOverDivisor

/-!
# Orlov's functor for a divisor in a projective line bundle

Let $\varpi \colon P \to S$ be a projective line bundle, $\iota \colon H \to P$ a closed subscheme
with projection $\pi$ to $S$, and $i \colon Z \to S$ a closed subscheme whose inverse image $D$ in
$P$ is contained in $H$.  Let $j \colon D \to H$ be an effective Cartier divisor of class
$\pi^*\lambda \otimes \mathcal{O}(-1)$ and $p \colon D \to Z$ the projection.

## Main results

* `DCAG.Duality.isIso_unit_orlovFunctor`: the unit $G \to p_*j^!j_*p^*G$ is an isomorphism for $G$
  in $D^b_{\mathrm{coh}}(Z)$, so $j_*p^*$ is fully faithful.
* `DCAG.Duality.isEquivalenceOn_push_restrict`: the functor
  $p_*(j^*(-) \otimes \mathcal{O}(-2))$ is an equivalence from the objects $j_*p^*G$ with $G$ in
  $D^b_{\mathrm{coh}}(Z)$ to $D^b_{\mathrm{coh}}(Z)$.
* `DCAG.Duality.isZero_push_orlovPart_tensor`, `DCAG.Duality.essImage_pullback_le_rightOrthogonal`:
  the objects $j_*p^*G$ are orthogonal to the inverse images from $S$.

## References

* [Orl05] D. Orlov, *Triangulated categories of singularities and equivalences between
  Landau–Ginzburg models*, Proposition 2.2
* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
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
local notation "adjS" f:max => twistedInverseImageAdjunction f
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The objects $j_*p^*G$ of $D_{qc}(H)$ with $G$ in $D^b_{\mathrm{coh}}(Z)$. -/
abbrev orlovPart {Z H D : Scheme.{u}} (p : D ⟶ Z) (j : D ⟶ H) [CompactSpace H] [QuasiCompact j]
    [QuasiSeparated j] : ObjectProperty (quasiCoherentDerivedCategory H) :=
  divisorPart (Lp p) (Rp j) (boundedCoherent Z)

variable {S P H Z D : Scheme.{u}} {ϖ : P ⟶ S} {ι : H ⟶ P} {i : Z ⟶ S} {j : D ⟶ H} {p : D ⟶ Z}
  (sq : IsPullback (j ≫ ι) p ϖ i) {𝓛 : P.Modules} (h : IsProjectiveLineBundle ϖ 𝓛)
  {L L' : quasiCoherentDerivedCategory H} (eL : L ⊗ L' ≅ 𝟙_ _)
  (l : L ≅ (Lp ι).obj (lineSingle 𝓛 h.isInvertible))

include sq in
/-- The square of the two projections. -/
theorem comp_comp_eq : j ≫ ι ≫ ϖ = p ≫ i := (Category.assoc _ _ _).symm.trans sq.w

/-- The pullbacks from $S$ around the square of the two projections. -/
def pullProjectionIso : Lp (ι ≫ ϖ) ⋙ Lp j ≅ Lp i ⋙ Lp p :=
  pullbackSquareIso (comp_comp_eq sq)

/-- The restriction of $\mathcal{O}(1)$ to $D$. -/
def restrictTwistIso : (Lp j).obj L ≅ lineSingle ((Scheme.Modules.pullback (j ≫ ι)).obj 𝓛)
    (h.of_isPullback sq).isInvertible :=
  (Lp j).mapIso l ≪≫ (quasiCoherentDerivedPullbackCompIso j ι).app _ ≪≫
    (nonempty_lineSingle_pullback (j ≫ ι) h.isInvertible (h.of_isPullback sq).isInvertible
      (Iso.refl _)).some

/-- The restrictions of $\mathcal{O}(1)$ and $\mathcal{O}(-1)$ to $D$ are inverse. -/
def restrictTwistTensorIso : lineSingle ((Scheme.Modules.pullback (j ≫ ι)).obj 𝓛)
    (h.of_isPullback sq).isInvertible ⊗ (Lp j).obj L' ≅ 𝟙_ _ :=
  whiskerRightIso (restrictTwistIso sq h l).symm _ ≪≫ Functor.Monoidal.μIso (Lp j) _ _ ≪≫
    (Lp j).mapIso eL ≪≫ (Functor.Monoidal.εIso (Lp j)).symm

section DivisorClass

variable [IsEffectiveCartierDivisor j.ker] {lam : S.Modules}
  (hlam : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property lam)
  (m : lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ ϖ)).obj (lineSingle lam hlam) ⊗ L')

/-- The restriction of the class of $D$ to $D$. -/
def restrictClassIso : (Lp j).obj (lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _)) ≅
    (Lp p).obj ((Lp i).obj (lineSingle lam hlam)) ⊗ (Lp j).obj L' :=
  (Lp j).mapIso m ≪≫ (Functor.Monoidal.μIso (Lp j) _ _).symm ≪≫
    whiskerRightIso ((pullProjectionIso sq).app _) _

include sq eL m in
/-- The restriction to $D$ of the inverse class. -/
theorem nonempty_restrict_inverse_class {N : quasiCoherentDerivedCategory H}
    (e : N ⊗ lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _) ≅ 𝟙_ _) :
    ∃ ℓ', Nonempty ((Lp j).obj N ≅ (Lp p).obj ℓ' ⊗ (Lp j).obj L) := by
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor lam hlam
  obtain ⟨n⟩ := nonempty_iso_of_tensor_iso (β_ _ _ ≪≫ e) (whiskerRightIso m _ ≪≫
    tensorInverseIso (Functor.Monoidal.μIso (Lp (ι ≫ ϖ)) _ _ ≪≫
      (Lp (ι ≫ ϖ)).mapIso (β_ _ _ ≪≫ d) ≪≫ (Functor.Monoidal.εIso (Lp (ι ≫ ϖ))).symm)
        (β_ _ _ ≪≫ eL))
  exact ⟨_, ⟨(Lp j).mapIso n ≪≫ (Functor.Monoidal.μIso (Lp j) _ _).symm ≪≫
    whiskerRightIso ((pullProjectionIso sq).app _) _⟩⟩

end DivisorClass

variable [IsNoetherian Z] [IsProper p]

include sq h eL l in
/-- $p_*\mathcal{O}(-1) = 0$. -/
theorem isZero_push_restrict_inv : IsZero ((Rp p).obj ((Lp j).obj L')) :=
  (h.of_isPullback sq).isZero_pushforward_inv (restrictTwistTensorIso sq h eL l)

include sq l in
/-- A complex on $D$ is zero if its direct image and that of its twist are. -/
theorem isZero_of_isZero_push_restrict (K : quasiCoherentDerivedCategory D)
    (h₀ : IsZero ((Rp p).obj K)) (h₁ : IsZero ((Rp p).obj (K ⊗ (Lp j).obj L))) : IsZero K :=
  (h.of_isPullback sq).isZero_of_isZero_pushforward K h₀
    (h₁.of_iso ((Rp p).mapIso (whiskerLeftIso K (restrictTwistIso sq h l).symm)))

include sq h eL l in
/-- The complex $p_*\mathcal{O}(-2)$ is an invertible module in degree one. -/
theorem exists_push_restrict_inv_sq :
    ∃ (δ δ' : Z.Modules) (hδ : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property δ)
      (hδ' : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property δ'),
      Nonempty (lineSingle δ hδ ⊗ lineSingle δ' hδ' ≅ 𝟙_ _) ∧
      Nonempty ((Rp p).obj ((Lp j).obj (L' ⊗ L')) ≅ (lineSingle δ hδ)⟦(-1 : ℤ)⟧) := by
  obtain ⟨δ, hδ, ⟨e⟩⟩ :=
    (h.of_isPullback sq).exists_pushforward_inv_sq (restrictTwistTensorIso sq h eL l)
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor δ hδ
  exact ⟨δ, _, hδ, _, ⟨β_ _ _ ≪≫ d⟩,
    ⟨(Rp p).mapIso (Functor.Monoidal.μIso (Lp j) _ _).symm ≪≫ e⟩⟩

variable [IsNoetherian S] [IsNoetherian P] [IsNoetherian H] [IsNoetherian D] [IsProper ϖ]
  [IsClosedImmersion ι] [IsClosedImmersion i] [IsClosedImmersion j]

/-- The direct images to $S$ around the square of the two projections. -/
def pushProjectionIso : Rp j ⋙ Rp (ι ≫ ϖ) ≅ Rp p ⋙ Rp i :=
  pushforwardSquareIso (comp_comp_eq sq)

omit [AlgebraicGeometry.IsNoetherian Z] in
/-- A complex on a closed subscheme is zero if its direct image is. -/
theorem isZero_of_isZero_push_closedImmersion (K : quasiCoherentDerivedCategory Z)
    (hK : IsZero ((Rp i).obj K)) : IsZero K := isZero_of_isZero_pushforward_of_isAffineHom i hK

variable [IsEffectiveCartierDivisor j.ker] {lam : S.Modules}
  (hlam : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property lam)
  (m : lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ ϖ)).obj (lineSingle lam hlam) ⊗ L')

/-- The tensor product commutes with the shift of its second factor. -/
private def tensorShiftIso (G K : quasiCoherentDerivedCategory Z) (n : ℤ) :
    G ⊗ K⟦n⟧ ≅ (G ⊗ K)⟦n⟧ :=
  β_ _ _ ≪≫ ((tensorRight G).commShiftIso n).app K ≪≫ (shiftFunctor _ n).mapIso (β_ _ _)

omit [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian P] [IsProper ϖ]
  [IsClosedImmersion ι] [IsClosedImmersion i] in
include sq h eL l m in
/-- **Orlov's functor $j_*p^*$ is fully faithful** ([Orl05, Proposition 2.2]): the unit
$G \to p_*j^!j_*p^*G$ is an isomorphism for $G$ in $D^b_{\mathrm{coh}}(Z)$.  It is enough to show
this for a sheaf $G$.  The cone of $p^*G \to j^!j_*p^*G$ is $(p^*G \otimes \mathcal{N})[-1]$, and
$p_*\mathcal{N} = 0$. -/
theorem isIso_unit_orlovFunctor [Flat p] (G : quasiCoherentDerivedCategory Z)
    (hG : boundedCoherent Z G) : IsIso (((adjQ p).comp (adjS j)).unit.app G) := by
  have (K : quasiCoherentDerivedCategory Z) := (h.of_isPullback sq).isIso_unit_app K
  refine isIso_unit_of_generators _ (S := fun G ↦ ∃ (M : Z.Modules) (_ : M.IsQuasicoherent),
    M.IsCoherent ∧ singleQuasiCoherentDegreeZero M = G)
    (fun Q _ _ hS ↦ boundedCoherent_le_of_single Q fun M _ hM ↦ hS _ ⟨M, _, hM, rfl⟩) ?_ G hG
  rintro _ ⟨M, _, hM, rfl⟩
  have := DCAG.Modules.isQuasicoherent_pullback p M inferInstance
  have := isCoherent_pullback p M
  let E := (Scheme.Modules.pullback p).obj M
  let a : (Lp p).obj (singleQuasiCoherentDegreeZero M) ≅ singleQuasiCoherentDegreeZero E :=
    ObjectProperty.isoMk _ (AlgebraicGeometry.derivedPullbackSingleIsoOfFlat p M)
  obtain ⟨B, b, d, hB⟩ := distinguished_cocone_triangle
    ((adjS j).unit.app (singleQuasiCoherentDegreeZero E))
  obtain ⟨e⟩ := nonempty_cone_unit_properShriek_iso j E hB
  have hB' : Triangle.mk ((adjS j).unit.app ((Lp p).obj (singleQuasiCoherentDegreeZero M)))
      ((properShriek j).map ((Rp j).map a.hom) ≫ b) (d ≫ a.inv⟦(1 : ℤ)⟧') ∈ distTriang _ :=
    isomorphic_distinguished _ hB _ (Triangle.isoMk _ _ a
      ((properShriek j).mapIso ((Rp j).mapIso a)) (Iso.refl _)
      ((adjS j).unit.naturality a.hom).symm (Category.comp_id _)
      (by simp [← Functor.map_comp]))
  exact isIso_comp_unit_of_cone (adjQ p) (adjS j) (restrictClassIso sq hlam m)
    (isZero_push_restrict_inv sq h eL l) hB' (e ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso
      (whiskerRightIso a.symm _))

include sq h eL l m in
/-- **The functor $p_*(j^*(-) \otimes \mathcal{O}(-2))$ is an equivalence on the objects
$j_*p^*G$.** -/
theorem isEquivalenceOn_push_restrict [Flat p] :
    IsEquivalenceOn (orlovPart p j) (boundedCoherent Z)
      (Lp j ⋙ tensorRight ((Lp j).obj (L' ⊗ L')) ⋙ Rp p) := by
  obtain ⟨N, ⟨e⟩, a, b, hj⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor j
  obtain ⟨ℓ', ⟨c'⟩⟩ := nonempty_restrict_inverse_class sq eL hlam m e
  obtain ⟨δ, δ', hδ, hδ', ⟨d⟩, ⟨n⟩⟩ := exists_push_restrict_inv_sq sq h eL l
  refine isEquivalenceOn_push_restrict_tensor (adjQ p) (adjQ j) (adjS j) (pushProjectionIso sq) eL
    c' (isZero_push_restrict_inv sq h eL l) isZero_of_isZero_push_closedImmersion hj
    (boundedCoherent Z) (isIso_unit_orlovFunctor sq h eL l hlam m)
      (δ' := (lineSingle δ' hδ')⟦(1 : ℤ)⟧) ?_ (fun G hG ↦ ?_) fun G hG ↦ ?_
  · exact whiskerRightIso n _ ≪≫ tensorShiftIso _ _ (1 : ℤ) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (((tensorRight _).commShiftIso (-1 : ℤ)).app _ ≪≫
        (shiftFunctor _ (-1 : ℤ)).mapIso d) ≪≫ (shiftNegShift (𝟙_ _) (1 : ℤ))
  · exact (boundedCoherent Z).prop_of_iso ((tensorShiftIso G _ (-1 : ℤ)).symm ≪≫
      whiskerLeftIso G n.symm) ((boundedCoherent Z).le_shift _ _
        (boundedCoherent_tensor_lineSingle hδ hG))
  · exact (boundedCoherent Z).prop_of_iso (tensorShiftIso G _ (1 : ℤ)).symm
      ((boundedCoherent Z).le_shift _ _ (boundedCoherent_tensor_lineSingle hδ' hG))

omit [IsEffectiveCartierDivisor j.ker] [AlgebraicGeometry.IsNoetherian D] in
include sq h eL l in
/-- $\pi_*(j_*p^*G \otimes \mathcal{O}(-1)) = 0$. -/
theorem isZero_push_orlovPart_tensor {K : quasiCoherentDerivedCategory H} (hK : orlovPart p j K) :
    IsZero ((Rp (ι ≫ ϖ)).obj (K ⊗ L')) :=
  have (K : quasiCoherentDerivedCategory Z) := (h.of_isPullback sq).isIso_unit_app K
  isZero_push_divisorPart_tensor (adjQ p) (adjQ j) (pushProjectionIso sq)
    (isZero_push_restrict_inv sq h eL l) (boundedCoherent Z) hK

omit [IsEffectiveCartierDivisor j.ker] [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian H]
  [AlgebraicGeometry.IsNoetherian D] [IsProper ϖ] [IsClosedImmersion ι] [IsClosedImmersion i]
  [IsClosedImmersion j] in
include sq h eL l in
/-- The functor $p_*(j^*(-) \otimes \mathcal{O}(-2))$ vanishes on the objects
$\pi^*X \otimes \mathcal{O}(1)$. -/
theorem isZero_push_restrict_pull_tensor (X : quasiCoherentDerivedCategory S) :
    IsZero ((Lp j ⋙ tensorRight ((Lp j).obj (L' ⊗ L')) ⋙ Rp p).obj
      ((Lp (ι ≫ ϖ)).obj X ⊗ L)) := by
  refine (isZero_push_pull_tensor (adjQ p) (isZero_push_restrict_inv sq h eL l)
    ((Lp i).obj X)).of_iso ((Rp p).mapIso (Functor.Monoidal.μIso (Lp j) _ _ ≪≫
      (Lp j).mapIso (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso eL _ ≪≫
        λ_ _)) ≪≫ (Functor.Monoidal.μIso (Lp j) _ _).symm ≪≫
          whiskerRightIso ((pullProjectionIso sq).app X) _))

include sq h eL l m in
/-- There is no nonzero morphism from an object $j_*p^*G$ to an inverse image from $S$. -/
theorem essImage_pullback_le_rightOrthogonal :
    (Lp (ι ≫ ϖ)).essImage ≤ (orlovPart p j).rightOrthogonal := by
  obtain ⟨N, ⟨e⟩, a, b, hj⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor j
  have (K : quasiCoherentDerivedCategory Z) := (h.of_isPullback sq).isIso_unit_app K
  let := (adjS j).rightAdjointCommShift ℤ
  have := (adjS j).commShift_of_leftAdjoint ℤ
  have := (adjS j).isTriangulated_rightAdjoint
  rintro K ⟨X, ⟨x⟩⟩
  refine (orlovPart p j).rightOrthogonal.prop_of_iso x ?_
  exact rightOrthogonal_divisorPart_of_isZero (adjQ p) (adjS j) (boundedCoherent Z)
    (isZero_push_right_pull (adjQ p) (adjQ j) (adjQ (ι ≫ ϖ)) (pushProjectionIso sq)
      (restrictClassIso sq hlam m) (isZero_push_restrict_inv sq h eL l)
      isZero_of_isZero_push_closedImmersion (nonempty_pushforward_properShriek j) X)

omit [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian P]
  [IsEffectiveCartierDivisor j.ker] [IsProper p] in
/-- The objects $j_*p^*G$ are bounded with coherent cohomology. -/
theorem orlovPart_le_boundedCoherent [Flat p] : orlovPart p j ≤ boundedCoherent H := by
  rintro K ⟨G, ⟨e⟩⟩
  exact (boundedCoherent H).prop_of_iso e
    (boundedCoherent_pushforward j (boundedCoherent_pullback_of_flat p G.property))

end DCAG.Duality
