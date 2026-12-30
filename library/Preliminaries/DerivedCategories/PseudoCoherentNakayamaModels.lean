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

end DCAG.PseudoCoherence
