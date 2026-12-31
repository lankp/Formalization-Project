/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/RefinementTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.Descent.QuasiCoherent.DescentData

/-!
# Effectivity of quasi-coherent descent data along a refinement

Let `Φ : 𝒱 ⟶ 𝒰` be a refinement of a family of morphisms with target `S`.  The restriction of an
effective quasi-coherent descent datum along `Φ` is effective, and the converse holds if the
restriction functor is fully faithful.

## Main definitions

In the namespace `AlgebraicGeometry.QuasicoherentDescentData`:

* `canonicalDescentFunctorCompPullFunctorIso`: a canonical descent datum restricts to the canonical
  descent datum of the same module.
* `sigmaFamily`: the family consisting of the morphism `∐ X i ⟶ S`.

## Main results

* `isEffective_pullFunctor_obj`: restriction preserves effectivity.
* `isEffective_of_isEffective_pullFunctor_obj`: effectivity descends along a fully faithful
  restriction.

## References

* [Stacks Project, Tag 00VT](https://stacks.math.columbia.edu/tag/00VT)
* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023C](https://stacks.math.columbia.edu/tag/023C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory Opposite

universe w' w u

namespace AlgebraicGeometry

namespace QuasicoherentDescentData

variable {S : Scheme.{u}} {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}

/-- The descent datum underlying the restriction of the canonical descent datum of a
quasi-coherent module is the restriction of that of the underlying sheaf of modules. -/
private lemma canonical_comp_pullFunctor_comp_ι (Φ : 𝒱.HomOver 𝒰 (𝟙 S)) :
    (canonicalDescentFunctor 𝒰.f ⋙ pullFunctor Φ) ⋙ ObjectProperty.ι _ =
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙
        (modulePullbackPseudofunctor.toDescentData 𝒰.f ⋙
          Pseudofunctor.DescentData.pullFunctor modulePullbackPseudofunctor
            (f := 𝒰.f) (p := 𝟙 S) (f' := 𝒱.f) (α := Φ.s₀) (p' := Φ.h₀) Φ.w₀) := by
  rw [Functor.assoc, pullFunctor_comp_ι, ← Functor.assoc, canonicalDescentFunctor_comp_ι]
  exact Functor.assoc _ _ _

/-- The restriction along a refinement of the canonical descent datum of a quasi-coherent module
on `S` is its canonical descent datum for the refinement, naturally in the module. -/
noncomputable def canonicalDescentFunctorCompPullFunctorIso (Φ : 𝒱.HomOver 𝒰 (𝟙 S)) :
    canonicalDescentFunctor 𝒰.f ⋙ pullFunctor Φ ≅ canonicalDescentFunctor 𝒱.f := by
  exact Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (eqToIso (by exact canonical_comp_pullFunctor_comp_ι Φ) ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι
        (Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso
            modulePullbackPseudofunctor Φ.w₀ ≪≫
          Functor.isoWhiskerRight
            (Cat.Hom.toNatIso (modulePullbackPseudofunctor.mapId (.mk (.op S)))) _ ≪≫
          Functor.leftUnitor _) ≪≫
      eqToIso (by exact (canonicalDescentFunctor_comp_ι 𝒱.f).symm))

/-- The restriction of an effective quasi-coherent descent datum along a refinement is effective. -/
theorem isEffective_pullFunctor_obj (Φ : 𝒱.HomOver 𝒰 (𝟙 S))
    {D : QuasicoherentDescentData 𝒰.f} (hD : D.IsEffective) :
    ((pullFunctor Φ).obj D).IsEffective := by
  obtain ⟨M, ⟨e⟩⟩ := hD
  exact ⟨M, ⟨(canonicalDescentFunctorCompPullFunctorIso Φ).symm.app M ≪≫
    (pullFunctor Φ).mapIso e⟩⟩

/-- A quasi-coherent descent datum isomorphic to the restriction of an effective one along a
refinement is effective. -/
theorem isEffective_of_iso_pullFunctor_obj (Φ : 𝒱.HomOver 𝒰 (𝟙 S))
    {D₀ : QuasicoherentDescentData 𝒰.f} {D : QuasicoherentDescentData 𝒱.f}
    (hD₀ : D₀.IsEffective) (e : (pullFunctor Φ).obj D₀ ≅ D) : D.IsEffective :=
  ObjectProperty.prop_of_iso _ e (isEffective_pullFunctor_obj Φ hD₀)

/-- If restriction along a refinement is fully faithful, then a quasi-coherent descent datum with
effective restriction is effective. -/
theorem isEffective_of_isEffective_pullFunctor_obj (Φ : 𝒱.HomOver 𝒰 (𝟙 S))
    (hff : (pullFunctor Φ).FullyFaithful) {D : QuasicoherentDescentData 𝒰.f}
    (hD : ((pullFunctor Φ).obj D).IsEffective) : D.IsEffective := by
  obtain ⟨M, ⟨e⟩⟩ := hD
  exact ⟨M, ⟨hff.preimageIso ((canonicalDescentFunctorCompPullFunctorIso Φ).app M ≪≫ e)⟩⟩

/-- If restriction along a refinement is bijective on morphisms, then a quasi-coherent descent
datum with effective restriction is effective. -/
theorem isEffective_of_isEffective_pullFunctor_obj_of_bijective (Φ : 𝒱.HomOver 𝒰 (𝟙 S))
    (h : ∀ A B : QuasicoherentDescentData 𝒰.f,
      Function.Bijective ((pullFunctor Φ).map : (A ⟶ B) → _))
    {D : QuasicoherentDescentData 𝒰.f}
    (hD : ((pullFunctor Φ).obj D).IsEffective) : D.IsEffective :=
  isEffective_of_isEffective_pullFunctor_obj Φ
    ((Functor.FullyFaithful.nonempty_iff_map_bijective _).2 h).some hD

section Coproduct

open Limits

variable {T : Scheme.{u}} (𝒱 : PreZeroHypercover.{w} T) [Small.{u} 𝒱.I₀]

/-- A family whose members factor through a morphism `g` refines the family consisting of `g`. -/
def toSingletonFamily {W : Scheme.{u}} (g : W ⟶ T) (h : ∀ i, 𝒱.X i ⟶ W)
    (hg : ∀ i, h i ≫ g = 𝒱.f i) :
    𝒱.HomOver (PreZeroHypercover.singleton.{0} g) (𝟙 T) where
  s₀ _ := PUnit.unit
  h₀ := h
  w₀ i := by rw [Category.comp_id]; exact hg i

/-- The family consisting of the morphism `∐ X i ⟶ T` out of the coproduct of a family. -/
noncomputable abbrev sigmaFamily : PreZeroHypercover.{0} T :=
  PreZeroHypercover.singleton (Sigma.desc 𝒱.f)

end Coproduct

end QuasicoherentDescentData

end AlgebraicGeometry

end
