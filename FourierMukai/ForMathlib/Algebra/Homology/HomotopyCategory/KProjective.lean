/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# K-projective complexes in the homotopy category

The K-projective cochain complexes form a triangulated subcategory of the homotopy category,
the left orthogonal of the acyclic complexes; in particular they are closed under mapping
cones.  In an abelian category with enough projectives, a complex strictly bounded above by `d`
has a quasi-isomorphic complex of projectives strictly bounded above by `d`.

## Main definitions

* `HomotopyCategory.kProjective`: the K-projective objects of `K(C)`.

## Main results

* `CochainComplex.isKProjective_mappingCone`: the mapping cone of a map of K-projective
  complexes is K-projective.
* `CochainComplex.exists_projective_resolution_of_isStrictlyLE`: projective resolutions of
  complexes bounded above.

## Implementation notes

The resolution of a complex bounded above is obtained from Mathlib's injective resolution of the
opposite complex, which is bounded below
(`CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective`), transported back along
`CochainComplex.opEquivalence`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type*} [Category C] [Abelian C]

namespace HomotopyCategory

/-- The K-projective objects, viewed as a full subcategory of the homotopy category. -/
def kProjective : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (HomotopyCategory.subcategoryAcyclic C).leftOrthogonal

instance : (kProjective (C := C)).IsClosedUnderIsomorphisms := by
  dsimp [kProjective]
  infer_instance

instance : (kProjective (C := C)).IsTriangulated := by
  dsimp [kProjective]
  infer_instance

lemma quotient_obj_mem_kProjective_iff (K : CochainComplex C ℤ) :
    kProjective ((HomotopyCategory.quotient C (.up ℤ)).obj K) ↔ K.IsKProjective :=
  (CochainComplex.isKProjective_iff_leftOrthogonal K).symm

end HomotopyCategory

namespace CochainComplex

/-- K-projective complexes are closed under mapping cones. -/
lemma isKProjective_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [K.IsKProjective] [L.IsKProjective] :
    (CochainComplex.mappingCone f).IsKProjective := by
  rw [← HomotopyCategory.quotient_obj_mem_kProjective_iff]
  apply HomotopyCategory.kProjective.ext_of_isTriangulatedClosed₃
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff K).2 inferInstance
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff L).2 inferInstance

/-- Transport of quasi-isomorphisms through the inverse of the opposite-complex
equivalence (with the cohomological reindexing `n ↦ -n`). -/
lemma quasiIso_unop_opEquivalence_inverse_map_iff
    {K L : CochainComplex Cᵒᵖ ℤ} (f : K ⟶ L) :
    QuasiIso ((opEquivalence C).inverse.map f).unop ↔ QuasiIso f := by
  change QuasiIso ((HomologicalComplex.unopFunctor C (.down ℤ)).map
    (HomologicalComplex.restrictionMap f
      ComplexShape.embeddingDownIntUpInt).op) ↔ QuasiIso f
  rw [HomologicalComplex.quasiIso_unopFunctor_map_iff,
    HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective _ _
      (fun n ↦ ⟨-n, by simp⟩)]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A complex strictly bounded above by `d` over an abelian category with enough projectives
has a quasi-isomorphic complex of projectives strictly bounded above by `d`. -/
lemma exists_projective_resolution_of_isStrictlyLE [EnoughProjectives C]
    (K : CochainComplex C ℤ) (d : ℤ) [K.IsStrictlyLE d] :
    ∃ (P : CochainComplex C ℤ) (π : P ⟶ K), QuasiIso π ∧
      P.IsStrictlyLE d ∧ ∀ n, Projective (P.X n) := by
  let E := CochainComplex.opEquivalence C
  let Kop : CochainComplex Cᵒᵖ ℤ := E.functor.obj (op K)
  have hKop : Kop.IsStrictlyGE (-d) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (K.isZero_of_isStrictlyLE d _ (by dsimp; lia)).op
  let : Kop.IsStrictlyGE (-d) := hKop
  obtain ⟨L, i, hi, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective Kop (-d)
  let P : CochainComplex C ℤ :=
    (L.restriction ComplexShape.embeddingDownIntUpInt).unopSymm
  let K₀ : CochainComplex C ℤ := (E.inverse.obj (E.functor.obj (op K))).unop
  let π₀ : P ⟶ K₀ := (E.inverse.map i).unop
  let eK : K₀ ≅ K :=
    (E.unitIso.app (op K)).unop
  have hπ₀ : QuasiIso π₀ :=
    (CochainComplex.quasiIso_unop_opEquivalence_inverse_map_iff i).2 hi
  let : QuasiIso π₀ := hπ₀
  let π : P ⟶ K := π₀ ≫ eK.hom
  have hP : P.IsStrictlyLE d := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    change IsZero (unop (L.X (-n)))
    exact (L.isZero_of_isStrictlyGE (-d) (-n) (by lia)).unop
  have hproj (n : ℤ) : Projective (P.X n) := by
    change Projective (unop (L.X (-n)))
    infer_instance
  refine ⟨P, π, inferInstance, hP, hproj⟩

end CochainComplex
