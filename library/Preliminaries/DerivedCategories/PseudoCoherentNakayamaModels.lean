/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentNakayamaModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherence and the derived Nakayama lemma in any model of the derived category

`HasDerivedCategory` is a choice of a localization of cochain complexes at the
quasi-isomorphisms. This file states pseudo-coherence in an arbitrary model (by definition it is
`DCAG.PseudoCoherence.IsPseudoCoherent` at that model), shows that the comparison
equivalence between any two models preserves and reflects it, and proves in any model the
stability results of `Preliminaries.DerivedCategories.PseudoCoherentNakayama`: stability under
derived extension of scalars and under cones, and the derived Nakayama lemma.

## Main definitions

* `DCAG.PseudoCoherence.IsPseudoCoherentIn`: an object of a chosen model of `D(R)` is
  represented by a bounded-above complex of finite free `R`-modules.

## Main results

* `DCAG.PseudoCoherence.isPseudoCoherentIn_iff_isPseudoCoherent`: pseudo-coherence in a
  model is pseudo-coherence of the image in any other model.
* `DCAG.PseudoCoherence.IsPseudoCoherentIn.totalDerivedExtensionScalars_obj`: derived
  extension of scalars preserves pseudo-coherence.
* `IsPseudoCoherentIn.isZero_of_isZero_derivedExtensionScalars_quotient` and
  `IsPseudoCoherentIn.isIso_of_isIso_derivedExtensionScalars_quotient_map`, in the namespace
  `DCAG.PseudoCoherence`: the derived Nakayama lemma modulo an ideal contained in the
  Jacobson radical.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CochainComplex.DerivedExtensionScalars DCAG.DerivedModel
open scoped ZeroObject

universe u v w w' wR wA w''

namespace DCAG.PseudoCoherence

section Model

variable {R : Type u} [Ring R]

/-- An object `K` of a chosen model of the derived category `D(R)` is *pseudo-coherent* when it
is isomorphic to the image of a bounded-above complex of finite free `R`-modules. In every model
this is `IsPseudoCoherent`. -/
@[sga "6 II 2.3.2"]
def IsPseudoCoherentIn [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{v} R) ℤ,
    IsBoundedAboveFiniteFree E ∧ Nonempty ((DerivedCategory.Q).obj E ≅ K)

/-- **Pseudo-coherence does not depend on the model.** An object `K` of a chosen model of
`D(R)` is pseudo-coherent exactly when its image under the comparison equivalence to any other
model `h'` is pseudo-coherent. -/
theorem isPseudoCoherentIn_iff_isPseudoCoherent [h : HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) (h' : HasDerivedCategory.{w''} (ModuleCat.{v} R)) :
    @IsPseudoCoherentIn _ _ h K ↔ IsPseudoCoherent ((Perfect.derivedEquivalence h h').functor.obj K)
        := by
  let e := Perfect.derivedEquivalence h h'
  constructor
  · rintro ⟨E, hE, ⟨i⟩⟩
    exact ⟨E, hE, ⟨((modelCompQIso h h').app E).symm ≪≫ e.functor.mapIso i⟩⟩
  · rintro ⟨E, hE, ⟨i⟩⟩
    exact ⟨E, hE, ⟨((modelInverseCompQIso h h').app E).symm ≪≫
      e.inverse.mapIso i ≪≫ (e.unitIso.app K).symm⟩⟩

/-- A pseudo-coherent object of any model of `D(R)` with no cohomology above degree `b` is
represented by a complex of finite free modules which vanishes above degree `b`. -/
theorem IsPseudoCoherentIn.exists_finiteFree_representative_le
    [HasDerivedCategory.{w'} (ModuleCat.{v} R)] {K : DerivedCategory (ModuleCat.{v} R)}
    (hK : IsPseudoCoherentIn K) (b : ℤ)
    (hvan : ∀ i, b < i → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ) (α : DerivedCategory.Q.obj P ⟶ K),
      (∀ i, Module.Finite R (P.X i) ∧ Module.Free R (P.X i)) ∧
      P.IsStrictlyLE b ∧ IsIso α :=
  PseudoCoherence.exists_finiteFree_representative_le K b hK hvan

end Model

section ExtensionScalars

/-- Derived extension of scalars along `φ : R →+* B`, in any models of the two derived
categories, sends pseudo-coherent objects to pseudo-coherent objects. -/
theorem IsPseudoCoherentIn.totalDerivedExtensionScalars_obj
    {R : Type u} {B : Type w} [CommRing R] [CommRing B] {φ : R →+* B}
    [HasDerivedCategory.{wR} (ModuleCat.{max v u w} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max v u w} B)]
    (D : TotalDerivedExtensionScalars.{u, v, w, wR, wA} φ)
    {K : DerivedCategory (ModuleCat.{max v u w} R)} (hK : IsPseudoCoherentIn K) :
    IsPseudoCoherentIn (D.functor.obj K) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hK
  obtain ⟨b, hb⟩ := hE.upperBound
  have : ∀ i, Projective (E.X i) := fun i => by
    have := (hE.finiteFree i).2
    infer_instance
  have := D.comparison_isIso_of_projective E b
  let : (ModuleCat.extendScalars.{u, w, max v u w} φ).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} φ).isLeftAdjoint
  let F := ModuleCat.extendScalars.{u, w, max v u w} φ
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E, ⟨⟨b, ?_⟩, fun i => ?_⟩,
    ⟨(asIso (D.comparison.app E)).symm ≪≫ D.functor.mapIso e⟩⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact F.map_isZero (E.isZero_of_isStrictlyLE b i hi)
  · have := (hE.finiteFree i).1
    have := (hE.finiteFree i).2
    let : Algebra R B := φ.toAlgebra
    exact ⟨inferInstanceAs (Module.Finite B (TensorProduct R B (E.X i))),
      inferInstanceAs (Module.Free B (TensorProduct R B (E.X i)))⟩

end ExtensionScalars

end DCAG.PseudoCoherence
