/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.TorLocus.ProjectiveCoproducts

/-!
# Coproducts can be tested after a flat surjective pullback

For `t : V' ⟶ V` flat and surjective, `Lt^* : D_qc(V) ⥤ D_qc(V')` reflects isomorphisms
([GL26, Lemma 2.14]).  Hence a functor `F : 𝒯 ⥤ D_qc(V)` respects coproducts as soon as
`Lt^* ∘ F` does, for `t` also quasi-compact and quasi-separated.

## Main results

* `FourierMukai.Duality.reflectsIsomorphisms_pullQc`
* `FourierMukai.Duality.preservesCoproducts_of_comp_pullQc`

## References

* [GL26, Lemma 2.14]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- `Lt^* : D_qc(V) ⥤ D_qc(V')` reflects isomorphisms for `t` flat and surjective (GL26
Lemma 2.14, `AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`). -/
theorem reflectsIsomorphisms_pullQc {V V' : AlgebraicSpaces B S hS} (t : V' ⟶ V)
    (htf : IsFlat B S hS t.hom) (hts : IsSurjective B S hS t.hom) :
    (pullQc t).ReflectsIsomorphisms := by
  refine ⟨fun {E F} φ hφ => ?_⟩
  have h : IsIso ((pull t).map φ.hom) :=
    (inferInstance : IsIso ((ObjectProperty.ι _).map ((pullQc t).map φ)))
  have := FourierMukai.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective t htf hts
    φ.hom E.property
      F.property h
  exact (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1 this

/-- **Respecting coproducts can be tested after a flat surjective pullback**: if
`F ⋙ Lt^*` respects coproducts for `t : V' ⟶ V` flat, surjective and quasi-compact and
quasi-separated, then so does `F : 𝒯 ⥤ D_qc(V)`. -/
theorem preservesCoproducts_of_comp_pullQc {𝒯 : Type*} [Category 𝒯]
    {V V' : AlgebraicSpaces B S hS} (t : V' ⟶ V) (htf : IsFlat B S hS t.hom)
    (hts : IsSurjective B S hS t.hom) (htqc : IsQuasiCompact B S hS t.hom)
    (htqs : IsQuasiSeparated B S hS t.hom) {F : 𝒯 ⥤ (AlgebraicSpace.Dqc V).FullSubcategory}
    (J : Type u) (h : PreservesColimitsOfShape (Discrete J) (F ⋙ pullQc t)) :
    PreservesColimitsOfShape (Discrete J) F := by
  have := reflectsIsomorphisms_pullQc t htf hts
  have : HasColimitsOfShape (Discrete J) (AlgebraicSpace.Dqc V).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1
      V.2 : HasCoproducts.{u} _) J
  have := preservesCoproducts_pullQc t htqc htqs J
  have : ReflectsColimitsOfShape (Discrete J) (pullQc t) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves F (pullQc t)

end FourierMukai.Duality

#print axioms FourierMukai.Duality.reflectsIsomorphisms_pullQc
#print axioms FourierMukai.Duality.preservesCoproducts_of_comp_pullQc
