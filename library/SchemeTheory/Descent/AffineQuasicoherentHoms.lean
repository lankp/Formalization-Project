/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineQuasicoherentHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcQuasicoherent

/-!
# Morphisms of quasi-coherent modules and faithfully flat ring maps

Let `φ : R ⟶ S` be a faithfully flat map of commutative rings.

## Main results

* `DCAG.Descent.isEquivalence_comparison_pullbackQcohAdjunction`: quasi-coherent modules on `Spec R`
  are the same as quasi-coherent modules on `Spec S` with a coaction of the comonad of `φ`.
* `DCAG.Descent.bijective_comparison_map_pullbackQcoh`: the statement for morphisms.

## References

* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe t u

namespace DCAG.Descent

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- For `φ` faithfully flat, the category of quasi-coherent modules on `Spec R` is equivalent to
that of the coalgebras of the comonad of `φ` on `Spec S`. -/
lemma isEquivalence_comparison_pullbackQcohAdjunction (hφ : φ.hom.FaithfullyFlat) :
    (Comonad.comparison (pullbackQcohAdjunction φ)).IsEquivalence :=
  (comonadicPullbackQcoh φ hφ).eqv

/-- For `φ` faithfully flat, the morphisms of quasi-coherent modules on `Spec R` are the morphisms
of the pullbacks to `Spec S` compatible with the coactions. -/
lemma bijective_comparison_map_pullbackQcoh (hφ : φ.hom.FaithfullyFlat)
    (M N : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory) :
    Function.Bijective ((Comonad.comparison (pullbackQcohAdjunction φ)).map : (M ⟶ N) → _) := by
  have := isEquivalence_comparison_pullbackQcohAdjunction φ hφ
  exact (Functor.FullyFaithful.ofFullyFaithful _).map_bijective M N

/-- The pullback of quasi-coherent modules is that of all modules on morphisms. -/
@[simp]
lemma pullbackQcoh_map_hom
    {M N : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory} (g : M ⟶ N) :
    ((pullbackQcoh φ).map g).hom = (Scheme.Modules.pullback (Spec.map φ)).map g.hom :=
  rfl

/-- The pushforward of quasi-coherent modules is that of all modules on morphisms. -/
@[simp]
lemma pushforwardQcoh_map_hom
    {M N : (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).FullSubcategory} (g : M ⟶ N) :
    ((pushforwardQcoh φ).map g).hom = (Scheme.Modules.pushforward (Spec.map φ)).map g.hom :=
  rfl

/-- The unit of the adjunction for quasi-coherent modules is that for all modules. -/
@[simp]
lemma unit_pullbackQcohAdjunction_app_hom
    (M : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory) :
    ((pullbackQcohAdjunction φ).unit.app M).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M.obj := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    (L := pullbackQcoh φ) (R := pushforwardQcoh φ)
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    (Functor.FullyFaithful.ofFullyFaithful
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι)
    (Functor.FullyFaithful.ofFullyFaithful
      (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).ι)
    (Iso.refl _) (Iso.refl _) M
  simp only [ObjectProperty.ι_map, Iso.refl_hom, NatTrans.id_app] at h
  exact h

end DCAG.Descent
