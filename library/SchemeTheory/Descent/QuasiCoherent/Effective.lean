/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/Effective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import SchemeTheory.Descent.Sites.Descent.LocallyRepresentableSheaves

/-!
# Effectivity and full faithfulness for quasi-coherent descent data

Descent of quasi-coherent modules along a family `f i : X i ⟶ S` follows from descent of sheaves of
modules, provided that quasi-coherence descends along the family.

## Main results

* `DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor`: the canonical descent functor is
  fully faithful if morphisms of quasi-coherent modules descend.
* `DCAG.Descent.isEffective_of_essImage`: a quasi-coherent descent datum is effective if the
  underlying descent datum comes from a sheaf of modules and quasi-coherence descends.

## References

* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite

universe t v' u' v₁ u₁ v u

namespace DCAG.Descent

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- If a functor is bijective on the morphisms between two objects of a full subcategory, then so is
its restriction to the full subcategory. -/
private theorem bijective_ι_comp_map {C D : Type*} [Category C] [Category D]
    {P : ObjectProperty C} (G : C ⥤ D) (M N : P.FullSubcategory)
    (h : Function.Bijective (G.map (X := M.obj) (Y := N.obj))) :
    Function.Bijective ((P.ι ⋙ G).map (X := M) (Y := N)) :=
  h.comp (P.fullyFaithfulι.map_bijective M N)

/-- If the morphisms between two quasi-coherent modules on `S` are in bijection with the
morphisms between their descent data relative to `f`, then the canonical descent functor on
quasi-coherent modules is fully faithful. -/
theorem nonempty_fullyFaithful_canonicalDescentFunctor
    (h : ∀ M N : (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory,
      Function.Bijective
        (((SheafOfModules.isQuasicoherent S.ringCatSheaf).ι ⋙
          modulePullbackPseudofunctor.toDescentData f).map : (M ⟶ N) → _)) :
    Nonempty (canonicalDescentFunctor f).FullyFaithful :=
  ⟨(((Functor.FullyFaithful.nonempty_iff_map_bijective _).2 h).some.ofIso
    (eqToIso (canonicalDescentFunctor_comp_ι f).symm)).ofCompFaithful⟩

/-- If the descent functor on all sheaves of modules is bijective on the morphisms between
quasi-coherent modules, then the canonical descent functor on quasi-coherent modules is fully
faithful. -/
theorem nonempty_fullyFaithful_canonicalDescentFunctor_of_bijective
    (h : ∀ M N : S.Modules, M.IsQuasicoherent → N.IsQuasicoherent →
      Function.Bijective ((modulePullbackPseudofunctor.toDescentData f).map (X := M) (Y := N))) :
    Nonempty (canonicalDescentFunctor f).FullyFaithful :=
  nonempty_fullyFaithful_canonicalDescentFunctor fun M N ↦
    bijective_ι_comp_map _ M N (h M.obj N.obj M.property N.property)

/-- If the descent functor on all sheaves of modules is fully faithful, then so is the canonical
descent functor on quasi-coherent modules. -/
theorem nonempty_fullyFaithful_canonicalDescentFunctor_of_fullyFaithful
    (h : (modulePullbackPseudofunctor.toDescentData f).FullyFaithful) :
    Nonempty (canonicalDescentFunctor f).FullyFaithful :=
  nonempty_fullyFaithful_canonicalDescentFunctor fun _ _ ↦
    ((SheafOfModules.isQuasicoherent S.ringCatSheaf).fullyFaithfulι.comp h).map_bijective _ _

/-- If quasi-coherence descends along `f`, then a quasi-coherent descent datum is effective as
soon as the underlying descent datum is isomorphic to that of a sheaf of modules. -/
theorem isEffective_of_essImage
    (hqc : ∀ M : S.Modules,
      (∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsQuasicoherent) → M.IsQuasicoherent)
    {D : QuasicoherentDescentData f}
    (hD : (modulePullbackPseudofunctor.toDescentData f).essImage D.obj) :
    D.IsEffective := by
  obtain ⟨M, ⟨e⟩⟩ := hD
  have hM : M.IsQuasicoherent := hqc M fun i ↦
    ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent (X i).ringCatSheaf)
      (Pseudofunctor.DescentData.objIso e i).symm (D.property i)
  exact ⟨⟨M, hM⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- If quasi-coherence descends along `f` and every descent datum for sheaves of modules comes
from a sheaf of modules, then every quasi-coherent descent datum is effective. -/
theorem isEffective_of_essSurj
    (hqc : ∀ M : S.Modules,
      (∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsQuasicoherent) → M.IsQuasicoherent)
    [(modulePullbackPseudofunctor.toDescentData f).EssSurj]
    (D : QuasicoherentDescentData f) : D.IsEffective :=
  isEffective_of_essImage hqc (Functor.EssSurj.mem_essImage _ _)

end DCAG.Descent
