/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Coherent.EssentiallyDense
import FourierMukai.AlgebraicSpace.RegularLocus
import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
import FourierMukai.Perfectness.AffineBoundedCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteMorphismSeparated

/-!
# Classical generators and the regular locus

If the bounded derived category of coherent sheaves of a Noetherian algebraic space has a classical
generator, then its regular locus is open.

## Main results

* `FourierMukai.Perfectness.isJ1_of_exists_triangEnvelope_singleton_eq`: the affine case.
* `FourierMukai.Perfectness.isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq`: **Lemma
  3.6** (`lem:existence_classical_generator_implies_open_cohomological_regular_locus`).

## References

* [Lan26g, Lemma 3.6]
* [IT19, Lemma 2.9]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open CategoryTheory.ObjectProperty

universe u

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace


attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] AlgebraicSpace.isTriangulated_dbCoh
  Affine.isNoetherianRing_globalSections

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If $D^b_{coh}(U)$ has a classical generator, for a Noetherian affine scheme `U`, then the ring
of functions of `U` is J-1 ([IT19, Lemma 2.9]). -/
theorem isJ1_of_exists_triangEnvelope_singleton_eq (hZ : B.Contains (⊤_ Scheme.{u}))
    (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (h : ∃ G : D B S hS (Affine.space U),
      (singleton G).triangEnvelope = DbCoh (Affine.space U)) :
    _root_.IsJ1 Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) := by
  obtain ⟨G, hG⟩ := h
  have hG₀ : DbCoh (Affine.space U) G := hG.le _ (le_triangEnvelope _ _ (by simp))
  let P := (perfectComplexes Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).inverseImage
    (boundedFinite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).ι
  have : IsTriangulated P.trW.Localization := Triangulated.Localization.isTriangulated P.trW.Q P.trW
  have : P.trW.Q.EssSurj := Localization.essSurj P.trW.Q P.trW
  let G' : (boundedFinite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).FullSubcategory :=
    ⟨_, Affine.boundedFinite_representedAffineDerivedSections_obj U hZ hG₀⟩
  have hG' : (singleton G').triangEnvelope = ⊤ := triangEnvelope_singleton_eq_top_of_le _ G'
    (le_triangEnvelope_singleton_obj (representedAffineDerivedSections B S hS U) hG.ge fun M hM ↦
      have ⟨E, hE, ⟨e⟩⟩ :=
        Affine.exists_dbCoh_nonempty_iso_representedAffineDerivedSections_obj U hZ hM
      ⟨E, hE, ⟨.ofIso e⟩⟩)
  exact isJ1_of_generates_singularityCategory P.trW.Q G' (top_le_iff.1
    (le_triangEnvelope_singleton_obj P.trW.Q hG'.ge fun M _ ↦
      ⟨_, trivial, ⟨.ofIso (P.trW.Q.objObjPreimageIso M).symm⟩⟩))

/-- **Lemma 3.6** (`lem:existence_classical_generator_implies_open_cohomological_regular_locus`).
Let `X` be a Noetherian algebraic space.  If $D^b_{coh}(X)$ admits a classical generator, then the
regular locus of `X` is open.

Source statement: Let $X$ be a Noetherian algebraic space.  If $D^b_{\operatorname{coh}}(X)$ admits
a classical generator, then $\operatorname{reg}(X)$ is open. -/
@[paper Lan26g "lem:existence_classical_generator_implies_open_cohomological_regular_locus"]
theorem isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq
    (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)
    (h : ∃ G : D B S hS X, (singleton G).triangEnvelope = DbCoh X) :
    IsOpen (AlgebraicSpace.regularLocus X) := by
  obtain ⟨T, c, hT, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX.1
  let s : Affine.space T ⟶ X := ObjectProperty.homMk c
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)
      X.2).1 hX.2.2 T c ((isEtale_iff_presheaf_of_yoneda B S hS c).1 het)
  have hN := Affine.isNoetherianSpace_space T hZ
  obtain ⟨G, hG⟩ := h
  -- `Ls^*` is essentially dense, so `Ls^*G` is a classical generator
  let : (pull s).CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS s
  have : (pull s).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS s
  have hle := le_triangEnvelope_singleton_obj (pull s) (Q := DbCoh (Affine.space T)) hG.ge
    fun M hM ↦ AlgebraicSpace.exists_dbCoh_nonempty_retract_pull hZ hN hX s het
      (isSeparated_of_isEtale_of_isAffine B S hS X.2 T hT c het) hM
  have hG' : (ObjectProperty.singleton ((pull s).obj G)).triangEnvelope =
      DbCoh (Affine.space T) := by
    refine le_antisymm ?_ hle
    have := AlgebraicSpace.isTriangulated_dbCoh (Affine.space T)
    have := AlgebraicSpace.isStableUnderRetracts_dbCoh hZ hN
    refine (triangEnvelope_le_iff _).2 (singleton_le_iff.2 ?_)
    exact AlgebraicSpace.dbCoh_pull_obj_of_isEtale hZ hX hN s het
      (hG.le _ (le_triangEnvelope _ _ (by simp)))
  have ho := (isOpen_regularLocus_yonedaSpace_iff T).2
    (isJ1_of_exists_triangEnvelope_singleton_eq hZ T ⟨_, hG'⟩)
  rw [← image_ptsMap_regularLocus s het
    ((surjective_iff_surjective_pointsMap B S hS X.1 X.2 T c).1 hsurj)]
  exact isOpenMap_pointsMap_of_isEtale B S hS c (isAlgebraicSpace_yoneda B S hS T) X.2 het _ ho

end FourierMukai.Perfectness
