/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PointSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.OrlovFunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.RotationTriangle
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedPointsSpanning

/-!
# Orlov's decomposition for a divisor of degree one in a projective line bundle

Let $\varpi \colon P \to S$ be a projective line bundle over a regular scheme and
$\iota \colon H \to P$ an effective Cartier divisor of class $\varpi^*\nu \otimes \mathcal{O}(1)$,
with projection $\pi$ to $S$.  Let $i \colon Z \to S$ be a closed subscheme whose inverse image $D$
in $P$ is an effective Cartier divisor in $H$ of class $\pi^*\lambda \otimes \mathcal{O}(-1)$.

## Main results

* `DCAG.Duality.boundedCoherent_le_pullback_orlovPart`: each complex in $D^b_{\mathrm{coh}}(H)$ is
  an extension of an object $j_*p^*G$ by an object $\pi^*X \otimes \mathcal{O}(1)$.
* `DCAG.Duality.boundedCoherent_le_orlovPart_pullback`: each complex in $D^b_{\mathrm{coh}}(H)$ is
  an extension of an object $\pi^*X$ by an object $j_*p^*G$.

## References

* [Orl05] D. Orlov, *Triangulated categories of singularities and equivalences between
  Landau–Ginzburg models*, Proposition 2.10
* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated

universe u

namespace DCAG.Duality

open DerivedPushforward DCAG.Divisors DCAG.CayleyTrick DCAG.CategoricalPreliminaries
open TwistedInverseImageDuality (Std IsDualizing)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
local notation "adjS" f:max => twistedInverseImageAdjunction f
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

variable {S P H Z D : Scheme.{u}} [IsNoetherian S] [IsNoetherian P] [IsNoetherian H]
  [IsNoetherian Z] [IsNoetherian D] {ϖ : P ⟶ S} [IsProper ϖ] [Flat ϖ] {ι : H ⟶ P}
  [IsClosedImmersion ι] [IsEffectiveCartierDivisor ι.ker]
  {i : Z ⟶ S} [IsClosedImmersion i] {j : D ⟶ H} [IsClosedImmersion j] {p : D ⟶ Z} [IsProper p]
  [Flat p] (sq : IsPullback (j ≫ ι) p ϖ i) {𝓛 : P.Modules} (h : IsProjectiveLineBundle ϖ 𝓛)
  {L L' : quasiCoherentDerivedCategory H} (eL : L ⊗ L' ≅ 𝟙_ _)
  (l : L ≅ (Lp ι).obj (lineSingle 𝓛 h.isInvertible))
  {ν : S.Modules} (hν : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property ν)
  (k : lineSingle (divisorSheaf ι.ker) (isInvertible_divisorSheaf _) ≅
    (Lp ϖ).obj (lineSingle ν hν) ⊗ lineSingle 𝓛 h.isInvertible)

omit [AlgebraicGeometry.IsNoetherian H] [Flat ϖ] in
include h hν k in
/-- The unit $X \to \pi_*\pi^*X$ is an isomorphism. -/
theorem isIso_unit_projection (X : quasiCoherentDerivedCategory S) :
    IsIso ((adjQ (ι ≫ ϖ)).unit.app X) := by
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor ν hν
  exact isIso_unit_app_of_degree_one h ι rfl (β_ _ _ ≪≫ d) k X

omit [AlgebraicGeometry.IsNoetherian H] [Flat ϖ] [IsEffectiveCartierDivisor (Scheme.Hom.ker ι)] in
omit [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian D] in
include l in
/-- A complex on $H$ is zero if its direct image and that of its twist are. -/
theorem isZero_of_isZero_push_projection (K : quasiCoherentDerivedCategory H)
    (h₀ : IsZero ((Rp (ι ≫ ϖ)).obj K)) (h₁ : IsZero ((Rp (ι ≫ ϖ)).obj (K ⊗ L))) : IsZero K :=
  isZero_of_isZero_pushforward_of_degree_one h ι rfl K h₀
    (h₁.of_iso ((Rp (ι ≫ ϖ)).mapIso (whiskerLeftIso K l.symm)))

omit [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian D] in
include sq h eL l hν k in
/-- **The rotation triangle** for a quasi-coherent module $G$ on $Z$. -/
theorem exists_distinguished_rotation_twist (G : Z.Modules) [G.IsQuasicoherent]
    (ν' : S.Modules)
    (hν' : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property ν')
    (eν : lineSingle ν hν ⊗ lineSingle ν' hν' ≅ 𝟙_ _)
    {G₀ : quasiCoherentDerivedCategory Z}
    (g₀ : singleQuasiCoherentDegreeZero G ⊗ (Lp i).obj (lineSingle ν' hν') ≅ G₀) :
    ∃ (f : (Lp (ι ≫ ϖ)).obj ((Rp i).obj (singleQuasiCoherentDegreeZero G)) ⟶
        (Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G)))
      (g : (Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G)) ⟶
        ((Rp j).obj ((Lp p).obj G₀) ⊗ L')⟦(2 : ℤ)⟧)
      (h : ((Rp j).obj ((Lp p).obj G₀) ⊗ L')⟦(2 : ℤ)⟧ ⟶
        ((Lp (ι ≫ ϖ)).obj ((Rp i).obj (singleQuasiCoherentDegreeZero G)))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (quasiCoherentDerivedCategory H) := by
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor 𝓛 h.isInvertible
  obtain ⟨n⟩ := nonempty_iso_of_tensor_iso eL (whiskerRightIso l _ ≪≫
    Functor.Monoidal.μIso (Lp ι) _ _ ≪≫ (Lp ι).mapIso (β_ _ _ ≪≫ d) ≪≫
      (Functor.Monoidal.εIso (Lp ι)).symm)
  obtain ⟨f, g, w, hT⟩ := exists_distinguished_rotation sq rfl hν hν' eν h.isInvertible _
    (β_ _ _ ≪≫ d) k G
  let t := (shiftFunctor _ (2 : ℤ)).mapIso
    ((Rp j).mapIso ((Lp p).mapIso g₀) ⊗ᵢ n.symm)
  exact ⟨f, g ≫ t.hom, t.inv ≫ w, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) t.symm (by simp) (by simp) (by simp))⟩

variable {U : S.Opens} (hU : (Set.range i)ᶜ ⊆ U) [IsIso ((ι ≫ ϖ) ∣_ U)]

/-- For a cartesian square with a closed immersion `ι`, a point outside the image of `j` does not
map to the image of `i`. -/
private lemma apply_notMem_range_of_isPullback {P S Z H D : Scheme.{u}} {ϖ : P ⟶ S} {ι : H ⟶ P}
    [IsClosedImmersion ι] {i : Z ⟶ S} {j : D ⟶ H} {p : D ⟶ Z} (sq : IsPullback (j ≫ ι) p ϖ i)
    {y : H} (hyj : y ∉ Set.range j) : (ι ≫ ϖ) y ∉ Set.range i := fun ⟨z, hz⟩ ↦ by
  obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback sq (ι y) z (by simpa using hz.symm)
  exact hyj ⟨x, ι.isClosedEmbedding.injective (by simpa using hx)⟩

omit [AlgebraicGeometry.IsNoetherian P] in
include sq h eL l hν k hU in
/-- A triangulated subcategory with all $j_*p^*G$ and all $\pi^*X \otimes \mathcal{O}(1)$ contains
the structure sheaves of the closed points. -/
theorem prop_pointSheaf (Q : ObjectProperty (quasiCoherentDerivedCategory H)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hQ : orlovPart p j ≤ Q)
    (hQ' : (Lp (ι ≫ ϖ) ⋙ tensorRight L).essImage ≤ Q) (y : H) (hy : IsClosed {y}) :
    Q (pointSheaf y) := by
  obtain ⟨z, rfl⟩ | hyj := em (y ∈ Set.range j)
  · obtain ⟨K, hK, ⟨x⟩⟩ := exists_pushforward_iso_pointSheaf j z hy
    have (G : quasiCoherentDerivedCategory Z) := (h.of_isPullback sq).isIso_unit_app G
    obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor ν hν
    refine Q.prop_of_iso x (prop_push (adjQ p) (adjQ j) eL (isZero_push_restrict_inv sq h eL l)
      (isZero_of_isZero_push_restrict sq h l) (boundedCoherent Z) Q hQ (boundedCoherent D)
      (fun K hK ↦ ?_) (fun K hK ↦ ?_) (fun G hG ↦ boundedCoherent_pullback_of_flat p hG)
      (fun K hK ↦ boundedCoherent_pushforward p hK) (fun G hG ↦ ?_) hK)
    · exact (boundedCoherent D).prop_of_iso (whiskerLeftIso K (restrictTwistIso sq h l).symm)
        (boundedCoherent_tensor_lineSingle _ hK)
    · obtain ⟨d'⟩ := nonempty_dual_lineSingle_tensor _ (h.of_isPullback sq).isInvertible
      obtain ⟨n⟩ := nonempty_iso_of_tensor_iso (restrictTwistTensorIso sq h eL l) (β_ _ _ ≪≫ d')
      exact (boundedCoherent D).prop_of_iso (whiskerLeftIso K n.symm)
        (boundedCoherent_tensor_lineSingle _ hK)
    · refine prop_push_pull_tensor eL (boundedCoherent Z) Q hQ hQ'
        (S := fun G ↦ ∃ (M : Z.Modules) (_ : M.IsQuasicoherent), M.IsCoherent ∧
          singleQuasiCoherentDegreeZero M = G)
        (fun Q _ _ hS ↦ boundedCoherent_le_of_single Q fun M _ hM ↦ hS _ ⟨M, _, hM, rfl⟩) ?_ hG
      rintro _ ⟨M, _, hM, rfl⟩
      obtain ⟨f, g, w, hT⟩ := exists_distinguished_rotation_twist sq h eL l hν k M _ _
        (β_ _ _ ≪≫ d) (Iso.refl _)
      exact ⟨_, _, f, g, w, boundedCoherent_tensor_pull_lineSingle i _
        (boundedCoherent_single hM), hT⟩
  · have hy' : (ι ≫ ϖ) y ∈ U := hU (apply_notMem_range_of_isPullback sq hyj)
    obtain ⟨a⟩ := nonempty_pullback_pointSheaf_iso (ι ≫ ϖ) U y hy'
    obtain ⟨b⟩ := nonempty_lineSingle_pullback ι h.isInvertible
      (DCAG.RelativeProj.isInvertible_pullback_obj ι 𝓛 h.isInvertible) (Iso.refl _)
    obtain ⟨c⟩ := nonempty_pointSheaf_tensor_iso y
      (DCAG.RelativeProj.isInvertible_pullback_obj ι 𝓛 h.isInvertible)
    exact hQ' _ ⟨_, ⟨whiskerRightIso a L ≪≫ whiskerLeftIso _ (l ≪≫ b) ≪≫ c⟩⟩

variable {ω : Std H} (hω : IsDualizing ω)

include sq h eL l hν k hU hω in
/-- **Generation by the structure sheaves of the closed points** ([Orl05, Proposition 2.10]): a
complex in $D^b_{\mathrm{coh}}(H)$ which is orthogonal to all $j_*p^*G$ and all
$\pi^*X \otimes \mathcal{O}(1)$ is zero. -/
theorem isZero_of_orthogonal [JacobsonSpace H] {R : quasiCoherentDerivedCategory H}
    (hR : boundedCoherent H R)
    (h₁ : (orlovPart p j).rightOrthogonal R) (h₂ : IsZero ((Rp (ι ≫ ϖ)).obj (R ⊗ L'))) :
    IsZero R := by
  have (X : quasiCoherentDerivedCategory S) := isIso_unit_projection h hν k X
  exact isZero_of_forall_prop (adjQ (ι ≫ ϖ)) eL (boundedCoherent Z)
    (fun y : {y : H // IsClosed {y}} ↦ pointSheaf y.1)
    (fun Q _ _ hQ hQ' y ↦ prop_pointSheaf sq h eL l hν k hU Q hQ hQ' y.1 y.2)
    (fun hz ↦ isZero_of_forall_pointSheaf hω hR fun y hy n f ↦ hz ⟨y, hy⟩ n f) h₁ h₂

variable [IsEffectiveCartierDivisor j.ker] {lam : S.Modules}
  (hlam : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property lam)
  (m : lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ ϖ)).obj (lineSingle lam hlam) ⊗ L')

omit [Flat ϖ] [IsEffectiveCartierDivisor (Scheme.Hom.ker ι)] [Flat p] in
include sq in
/-- The right adjoint of $j_*p^*$ preserves bounded complexes with coherent cohomology. -/
theorem boundedCoherent_push_properShriek {K : quasiCoherentDerivedCategory H}
    (hK : boundedCoherent H K) : boundedCoherent Z ((Rp p).obj ((properShriek j).obj K)) := by
  obtain ⟨N, ⟨e⟩, a, b, hj⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor j
  obtain ⟨f, g, hT⟩ := exists_distinguished_counit_properShriek j e hj K
  refine boundedCoherent_of_pushforward i ((boundedCoherent S).prop_of_iso
    ((pushProjectionIso sq).app _) (boundedCoherent_pushforward (ι ≫ ϖ) ?_))
  exact (boundedCoherent H).ext_of_isTriangulatedClosed₁ _ hT hK
    (boundedCoherent_tensor_lineSingle _ hK)

omit [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian P]
  [AlgebraicGeometry.IsNoetherian H] [IsProper ϖ] [Flat ϖ] [IsClosedImmersion ι]
  [IsEffectiveCartierDivisor (Scheme.Hom.ker ι)] in
include l in
/-- The tensor product with $\mathcal{O}(1)$ preserves $D^b_{\mathrm{coh}}(H)$. -/
theorem boundedCoherent_tensor_twist {K : quasiCoherentDerivedCategory H}
    (hK : boundedCoherent H K) : boundedCoherent H (K ⊗ L) :=
  (boundedCoherent H).prop_of_iso (whiskerLeftIso K l.symm)
    (boundedCoherent_tensor_pull_lineSingle ι _ hK)

omit [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian P]
  [AlgebraicGeometry.IsNoetherian H] [IsProper ϖ] [Flat ϖ] [IsClosedImmersion ι]
  [IsEffectiveCartierDivisor (Scheme.Hom.ker ι)] in
include eL l in
/-- The tensor product with $\mathcal{O}(-1)$ preserves $D^b_{\mathrm{coh}}(H)$. -/
theorem boundedCoherent_tensor_twist_inv {K : quasiCoherentDerivedCategory H}
    (hK : boundedCoherent H K) : boundedCoherent H (K ⊗ L') := by
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor 𝓛 h.isInvertible
  obtain ⟨n⟩ := nonempty_iso_of_tensor_iso eL (whiskerRightIso l _ ≪≫
    Functor.Monoidal.μIso (Lp ι) _ _ ≪≫ (Lp ι).mapIso (β_ _ _ ≪≫ d) ≪≫
      (Functor.Monoidal.εIso (Lp ι)).symm)
  exact (boundedCoherent H).prop_of_iso (whiskerLeftIso K n.symm)
    (boundedCoherent_tensor_pull_lineSingle ι _ hK)

variable [JacobsonSpace H] (hS : IsRegular S)

include sq h eL l hν k m hU hω hS in
/-- **Orlov's decomposition** ([Orl05, Proposition 2.10]): each complex in
$D^b_{\mathrm{coh}}(H)$ is an extension of some $j_*p^*G$ by some
$\pi^*X \otimes \mathcal{O}(1)$. -/
theorem boundedCoherent_le_pullback_orlovPart : boundedCoherent H ≤
    (Lp (ι ≫ ϖ) ⋙ tensorRight L).essImage.extensionProduct (orlovPart p j) := by
  intro K hK
  have (X : quasiCoherentDerivedCategory S) := isIso_unit_projection h hν k X
  let := (adjS j).rightAdjointCommShift ℤ
  have := (adjS j).commShift_of_leftAdjoint ℤ
  have := (adjS j).isTriangulated_rightAdjoint
  exact extensionProduct_pull_divisorPart (adjQ p) (adjQ j) (adjQ (ι ≫ ϖ)) (adjS j)
    (pushProjectionIso sq) eL (isZero_push_restrict_inv sq h eL l) (boundedCoherent Z)
    (boundedCoherent H) (fun K ↦ boundedCoherent_tensor_twist h l)
    (fun K ↦ boundedCoherent_tensor_twist_inv h eL l)
    (fun K hK ↦ boundedCoherent_pullback_of_regular _ hS (boundedCoherent_pushforward _ hK))
    (fun G hG ↦ boundedCoherent_pushforward j (boundedCoherent_pullback_of_flat p hG))
    (fun K ↦ boundedCoherent_push_properShriek sq) (isIso_unit_orlovFunctor sq h eL l hlam m)
    (fun R ↦ isZero_of_orthogonal sq h eL l hν k hU hω) hK

include sq h eL l hν k m hU hω hS in
/-- **The decomposition in negative degrees**: each complex in $D^b_{\mathrm{coh}}(H)$ is an
extension of some $\pi^*X$ by some $j_*p^*G$. -/
theorem boundedCoherent_le_orlovPart_pullback : boundedCoherent H ≤
    (orlovPart p j).extensionProduct (Lp (ι ≫ ϖ)).essImage := by
  intro K hK
  obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor ν hν
  have (X : quasiCoherentDerivedCategory S) := isIso_unit_projection h hν k X
  let := (adjS j).rightAdjointCommShift ℤ
  have := (adjS j).commShift_of_leftAdjoint ℤ
  have := (adjS j).isTriangulated_rightAdjoint
  refine extensionProduct_divisorPart_pull (adjQ p) (adjQ j) (adjQ (ι ≫ ϖ)) (adjS j)
    (pushProjectionIso sq) eL (restrictClassIso sq hlam m) (isZero_push_restrict_inv sq h eL l)
    isZero_of_isZero_push_closedImmersion (boundedCoherent Z) (boundedCoherent H)
      (nonempty_pushforward_properShriek j)
    (fun K ↦ boundedCoherent_tensor_twist h l) (fun K ↦ boundedCoherent_tensor_twist_inv h eL l)
    (fun K hK ↦ boundedCoherent_pullback_of_regular _ hS (boundedCoherent_pushforward _ hK))
    (fun G hG ↦ boundedCoherent_pushforward j (boundedCoherent_pullback_of_flat p hG))
    (fun K ↦ boundedCoherent_push_properShriek sq) (isIso_unit_orlovFunctor sq h eL l hlam m)
    (fun R ↦ isZero_of_orthogonal sq h eL l hν k hU hω)
    (S := fun G ↦ ∃ (M : Z.Modules) (_ : M.IsQuasicoherent), M.IsCoherent ∧
      singleQuasiCoherentDegreeZero M = G)
    (fun Q _ _ hS ↦ boundedCoherent_le_of_single Q fun M _ hM ↦ hS _ ⟨M, _, hM, rfl⟩) ?_ hK
  rintro _ ⟨M, _, hM, rfl⟩
  obtain ⟨M', _, ⟨x⟩⟩ := exists_iso_single_tensor_pullback i M hν
  let y : singleQuasiCoherentDegreeZero M' ⊗ (Lp i).obj (lineSingle _ _) ≅
      singleQuasiCoherentDegreeZero M := whiskerRightIso x.symm _ ≪≫ tensorCancelIso
    (Functor.Monoidal.μIso (Lp i) _ _ ≪≫ (Lp i).mapIso (β_ _ _ ≪≫ d) ≪≫
      (Functor.Monoidal.εIso (Lp i)).symm)
  obtain ⟨f, g, w, hT⟩ := exists_distinguished_rotation_twist sq h eL l hν k M' _ _
    (β_ _ _ ≪≫ d) y
  exact ⟨_, _, f, g, w, (boundedCoherent Z).prop_of_iso x
    (boundedCoherent_tensor_pull_lineSingle i hν (boundedCoherent_single hM)), hT⟩

end DCAG.Duality
