/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentNakayamaModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherent complexes and the choice of the derived category

A derived category `D(R)` is a localization of the category of complexes at the quasi-isomorphisms.
The notion of a pseudo-coherent object does not depend on the choice of the localization.

## Main definitions

* `DCAG.PseudoCoherence.IsPseudoCoherentIn`: an object of `D(R)` is pseudo-coherent if it is
  isomorphic to a bounded above complex of finite free modules.

## Main results

* `DCAG.PseudoCoherence.isPseudoCoherentIn_iff_isPseudoCoherent`: the equivalence of two derived
  categories preserves and reflects pseudo-coherent objects.
* `DCAG.PseudoCoherence.IsPseudoCoherentIn.exists_finiteFree_representative_le`: a pseudo-coherent
  object without cohomology in degrees `> b` is represented by a complex of finite free modules that
  is zero in degrees `> b`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CochainComplex.DerivedExtensionScalars DCAG.DerivedModel
open scoped ZeroObject

universe u v w w' wR wA w''

namespace DCAG.PseudoCoherence

section Model

variable {R : Type u} [Ring R]

/-- An object of a derived category `D(R)` is *pseudo-coherent* if it is isomorphic to a bounded
above complex of finite free `R`-modules. -/
@[sga "6 II 2.3.2"]
def IsPseudoCoherentIn [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{v} R) ℤ,
    IsBoundedAboveFiniteFree E ∧ Nonempty ((DerivedCategory.Q).obj E ≅ K)

/-- An object of `D(R)` is pseudo-coherent if and only if its image in any other derived category
`h'` of `R` is. -/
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

/-- A pseudo-coherent object without cohomology in degrees `> b` is represented by a complex of
finite free modules that is zero in degrees `> b`. -/
theorem IsPseudoCoherentIn.exists_finiteFree_representative_le
    [HasDerivedCategory.{w'} (ModuleCat.{v} R)] {K : DerivedCategory (ModuleCat.{v} R)}
    (hK : IsPseudoCoherentIn K) (b : ℤ)
    (hvan : ∀ i, b < i → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ) (α : DerivedCategory.Q.obj P ⟶ K),
      (∀ i, Module.Finite R (P.X i) ∧ Module.Free R (P.X i)) ∧
      P.IsStrictlyLE b ∧ IsIso α :=
  PseudoCoherence.exists_finiteFree_representative_le K b hK hvan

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

end Model

end DCAG.PseudoCoherence
