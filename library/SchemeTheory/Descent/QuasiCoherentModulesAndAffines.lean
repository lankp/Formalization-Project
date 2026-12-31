/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherentModulesAndAffines.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.ModulesOnSites.Sheaf.QuasicoherentChaoticSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCoarsening

/-!
# Quasi-coherence by base change on a ringed site

For a sheaf of modules `𝓕` on a ringed site and a morphism `U ⟶ V` of the site there is a
base-change map `𝓕(V) ⊗_{𝒪(V)} 𝒪(U) ⟶ 𝓕(U)`. If all of them are isomorphisms, then `𝓕` is
quasi-coherent.

## Main definitions

* `AlgebraicGeometry.RingedSite.chaotic`: a ringed site with the chaotic topology.
* `AlgebraicGeometry.affineRingedSite`: the ringed site given by the restriction of a structure
  sheaf along a continuous functor.

## Main results

* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_canonicalMap_isIso`: a sheaf of modules whose
  base-change maps are isomorphisms is quasi-coherent.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0GZN](https://stacks.math.columbia.edu/tag/0GZN)
* [Stacks Project, Tag 0GZV](https://stacks.math.columbia.edu/tag/0GZV)
* [Stacks Project, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w u₁ v₁ u₂ v₂

namespace AlgebraicGeometry

/-- A ringed site with its topology replaced by the chaotic one. -/
noncomputable def RingedSite.chaotic (X : RingedSite.{u, v, w}) : RingedSite.{u, v, w} where
  C := X.C
  J := ⊥
  O := X.O.ofLE bot_le

/-- The ringed site given by a continuous functor to a site with a structure sheaf and the
restriction of that sheaf. It is reducible, so that the instances of the category and of the
sheaf are found. -/
@[reducible]
noncomputable def affineRingedSite {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D) (i : C ⥤ D)
    [i.IsContinuous J K] (O : Sheaf K CommRingCat.{w}) : RingedSite.{u₁, v₁, w} where
  C := C
  J := J
  O := (i.sheafPushforwardContinuous CommRingCat.{w} J K).obj O

end AlgebraicGeometry

namespace DCAG.SheafOfModules

open AlgebraicGeometry

/-- A sheaf of modules on a ringed site whose base-change maps `F(V) ⊗_{𝒪(V)} 𝒪(U) ⟶ F(U)` are
isomorphisms is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_canonicalMap_isIso (X : RingedSite.{u, v, w})
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (h : ∀ ⦃U V : X.C⦄ (f : U ⟶ V), IsIso (canonicalMap X F f)) :
    F.IsQuasicoherentOnSite := by
  have hs : ∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{max u v w} := fun U ↦
    (GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (X.J.over U)).1
  have hw : ∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v w} := fun U ↦
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (X.J.over U)
  have h0 : ((_root_.SheafOfModules.ofLE bot_le
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj F).IsQuasicoherentOnSite :=
    (isQuasicoherent_iff_canonicalMap_isIso X.chaotic
      ((_root_.SheafOfModules.ofLE bot_le
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj F) rfl).mpr fun _ _ f ↦ h f
  exact _root_.SheafOfModules.IsQuasicoherentOnSite.of_coarser h0

end DCAG.SheafOfModules

end
