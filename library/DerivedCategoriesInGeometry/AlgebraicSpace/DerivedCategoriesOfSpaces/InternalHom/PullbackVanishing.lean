/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.PullbackFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalPull
public import Preliminaries.Categories.Monoidal.RetractTensor
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback

/-!
# Internal Homs out of an object with zero pullback

Let `α : V ⟶ Z` be a flat morphism of algebraic spaces and `K ∈ D_qc(Z)` pseudo-coherent and bounded
below with `Lα^*K = 0`.  Then `Lα^*𝐑𝓗om(K, E) = 0` for every `E ∈ D_qc(Z)`, with no bound on `E`.

## Main results

* `isIso_sheafHomPullbackMap_of_isFlat`: `Lα^*` commutes with `R𝓗om(E, G)` for `E` pseudo-coherent
  and `G ∈ D^+_{qc}(Z)`.
* `isZero_pullQc_qcHom_of_isZero_pullQc`: the vanishing ([Nee23, Lemma 5.2]).

## Implementation notes

`𝐑𝓗om(K, K)` is a ring object of the closed monoidal category `D_qc(Z)` and `𝐑𝓗om(K, E)` is a
module over it: Mathlib's `CategoryTheory.MonoidalClosed.id`, `CategoryTheory.MonoidalClosed.comp`
and `CategoryTheory.MonoidalClosed.id_comp`.

## References

* [Nee23], Lemma 5.2.

## Tags

internal hom, derived pullback, pseudo-coherent, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V Z : AlgebraicSpaces B S hS}

section Flat

attribute [local instance 3000] Abelian.toPreadditive

/-- Let `α : V ⟶ Z` be a flat morphism of algebraic spaces, `E ∈ D(𝒪_Z)` pseudo-coherent and
`G ∈ D^+_{qc}(Z)`.  Then `Lα^*R𝓗om(E, G) ⟶ R𝓗om(Lα^*E, Lα^*G)` is an isomorphism. -/
theorem isIso_sheafHomPullbackMap_of_isFlat (α : V ⟶ Z) (hα : IsFlat B S hS α.hom)
    (E : D B S hS Z) (hE : IsPseudoCoherent Z E) (G : D B S hS Z) (hG : DplusQc Z G) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap α E G) := by
  refine isIso_of_forall_covering_isIso_smallEtaleDerivedModulePullback_chartToSpace _
    fun U ↦ ⟨fun W _ ↦ HasAffineChartDiagram B S hS α W, ?_, fun W a hW ↦ ?_⟩
  · rw [SmallEtale.mem_topology_iff_exists_mem_range]
    intro z
    obtain ⟨W, a, hW, z', hz'⟩ := exists_hasAffineChartDiagram B S hS α U z
    exact ⟨W, a, Sieve.le_generate _ _ a hW, z', hz'⟩
  · obtain ⟨hWaff, T, q, hq, hTaff⟩ := hW
    have hw := isEtale_chartToSpace B S hS V W
    have ht := isEtale_chartToSpace B S hS Z T
    have hcomm := chartSpaceMapOver_comp_chartToSpace B S hS α q hq
    exact isIso_pull_map_sheafHomPullbackMap_of_affine_square α hTaff hWaff
      (chartToSpace B S hS Z T) (chartToSpace B S hS V W) q ht hw hcomm
      ((HasFiniteTorDimension.of_isFlat hα).hasFiniteTorDimensionRingHom T.1.left W.1.left _ _ q
        ht hw hcomm) E hE G hG

end Flat

/-- `Lα^*(K ⊗^L L) = 0` if `Lα^*K = 0`. -/
theorem isZero_pullQc_tensorQc_of_isZero (α : V ⟶ Z) (K L : (Dqc Z).FullSubcategory)
    (hK : IsZero ((pullQc α).obj K)) : IsZero ((pullQc α).obj ((tensorQc K).obj L)) := by
  let := monoidalDqc Z
  let := monoidalDqc V
  let := pullQcMonoidal α
  have h : IsZero ((tensorQc ((pullQc α).obj K)).obj ((pullQc α).obj L)) :=
    IsZero.of_full_of_faithful_of_isZero (Dqc V).ι _
      (isZero_tensorObj_left ((Dqc V).ι.map_isZero hK) _)
  exact h.of_iso (Functor.Monoidal.μIso (pullQc α) K L).symm

/-- **Lemma 5.2**, for algebraic spaces: let `α : V ⟶ Z` be a flat morphism of
algebraic spaces with coherators `adjV`, `adjZ` (they exist when `V` and `Z` are quasi-compact and
quasi-separated), and let `K ∈ D_qc(Z)` be pseudo-coherent and bounded below with `Lα^*K = 0`.  Then
`Lα^*𝐑𝓗om(K, E) = 0` for every `E ∈ D_qc(Z)`.

Source statement: Let `Z` be an algebraic stack and let `α : V ⟶ Z` be a flat morphism. Suppose
`D ∈ D^b_qc(Z)` is pseudo-coherent, and assume `α^*D = 0`. Then, for any `E ∈ D_qc(Z)`, we have
`α^* Hom_Z(D, E) = 0`.

The statement is for algebraic spaces, and asks of the object, here `K`, only that it be bounded
below; the internal Hom of `D_qc` is the one given by the coherators. -/
@[paper Nee23 "5.2" "algebraic spaces"]
theorem isZero_pullQc_qcHom_of_isZero_pullQc (α : V ⟶ Z) (hα : IsFlat B S hS α.hom)
    {QZ : D B S hS Z ⥤ (Dqc Z).FullSubcategory} (adjZ : (Dqc Z).ι ⊣ QZ)
    {QV : D B S hS V ⥤ (Dqc V).FullSubcategory} (adjV : (Dqc V).ι ⊣ QV)
    (K : (Dqc Z).FullSubcategory) (hK : IsPseudoCoherent Z K.obj) (hKb : DplusQc Z K.obj)
    (h0 : IsZero ((pullQc α).obj K)) (E : (Dqc Z).FullSubcategory) :
    IsZero ((pullQc α).obj ((qcHom adjZ K).obj E)) := by
  have h1 := isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso α adjZ adjV K K hK hKb
    (isIso_sheafHomPullbackMap_of_isFlat α hα K.obj hK K.obj hKb)
  have := (tensorQcRightQcHomAdj adjV ((pullQc α).obj K)).isRightAdjoint
  have h2 : IsZero ((pullQc α).obj ((qcHom adjZ K).obj K)) :=
    ((qcHom adjV ((pullQc α).obj K)).map_isZero h0).of_iso (@asIso _ _ _ _ _ h1)
  let := monoidalDqc Z
  let := monoidalClosedDqc adjZ
  let r := (MonoidalClosed.retractTensorIhom K E).map (pullQc α)
  have h3 := isZero_pullQc_tensorQc_of_isZero α _ ((qcHom adjZ K).obj E) h2
  exact (IsZero.iff_id_eq_zero _).2
    (r.retract.symm.trans ((congrArg (· ≫ r.r) (h3.eq_of_tgt r.i 0)).trans zero_comp))

end DCAG.AlgebraicSpace
