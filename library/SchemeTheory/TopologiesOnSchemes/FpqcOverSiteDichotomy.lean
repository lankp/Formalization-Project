/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FpqcOverSiteDichotomy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections

/-!
# The comparison map on global sections

Let `j : T₁ ⟶ T₂` be a morphism of schemes, `M` a module on `T₂` and `N` a module on `T₁`. A
morphism `j^* M ⟶ N` gives a map `Γ(M, ⊤) ⟶ Γ(N, ⊤)`. The restriction maps of the presheaf `T ↦ Γ(T,
T.hom^* F)` are of this form.

## Main definitions

* `DCAG.Sites.topUnitMap`: the map `Γ(M, ⊤) ⟶ Γ(N, ⊤)`.

## Main results

* `DCAG.Sites.pullbackSectionsMap_eq_topUnitMap`: the restriction maps in this form.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace DCAG.Sites

section Modules

variable {T T₁ T₂ : Scheme.{u}}

/-- The map on global sections given by `j : T₁ ⟶ T₂` and `a : j^* M ⟶ N`: the unit `M ⟶ j_* j^* M`
followed by `j_* a`. -/
noncomputable def topUnitMap (j : T₁ ⟶ T₂) {M : T₂.Modules} {N : T₁.Modules}
    (a : (Scheme.Modules.pullback j).obj M ⟶ N) : Γ(M, ⊤) ⟶ Γ(N, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
    (Scheme.Modules.pushforward j).map a).app ⊤

end Modules

section BaseChange

variable {S : Scheme.{u}} (F : S.Modules) (X : Over S)

/-- `AlgebraicGeometry.pullbackSectionsMap` is `DCAG.Sites.topUnitMap` for the canonical
isomorphism `g^* B^* F ≅ A^* F`. -/
lemma pullbackSectionsMap_eq_topUnitMap {A B : Over S} (g : A ⟶ B) :
    pullbackSectionsMap F g =
      topUnitMap g.left ((Scheme.Modules.pullbackComp g.left B.hom).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F) := by
  rw [topUnitMap, pullbackSectionsMap]
  exact congrArg _ (((Scheme.Modules.pullback A.hom).obj F).presheaf.map_id _)

end BaseChange

end DCAG.Sites
