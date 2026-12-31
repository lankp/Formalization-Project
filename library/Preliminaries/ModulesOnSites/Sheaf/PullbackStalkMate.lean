/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStalkMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.Tags.StacksAttribute

/-!
# The stalk of a pushforward and the stalk of a pullback

Let `f : X ⟶ Y` be a morphism of schemes and `x` a point of `X`.

## Main definitions

* `DCAG.ModuleSkyscraper.pushStalkMap`: the morphism `(f_*M)_{f x} ⟶ M_x`, natural in `M`, that
  corresponds under the adjunctions to the isomorphism `(f^*N)_x ≅ 𝒪_{X,x} ⊗ N_{f x}`.

## Main results

* `DCAG.ModuleSkyscraper.pushStalkMap_germ`: it sends the germ of a section at `f x` to its germ at
  `x`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public section

universe u

namespace DCAG.ModuleSkyscraper

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- `pullbackStalkIso` is the conjugate of `pushSkyIso` across the two composite adjunctions,
which is how it is defined; stated so that the mate lemma can rewrite with it. -/
theorem pullbackStalkIso_hom_eq_conjugateEquiv_symm :
    (pullbackStalkIso f x).hom =
      (conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (modulesStalkSkyAdjunction X x))
        ((modulesStalkSkyAdjunction Y (f x)).comp
          (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))).symm
        (pushSkyIso f x).hom := rfl

/-- The morphism `(f_*M)_{f x} ⟶ M_x`, natural in `M`, the mate of the isomorphism `(f^*N)_x ≅
𝒪_{X,x} ⊗ N_{f x}` under pullback and pushforward and under extension and restriction of scalars. -/
noncomputable def pushStalkMap :
    Scheme.Modules.pushforward f ⋙ modulesStalkFunctor Y (f x) ⟶
      modulesStalkFunctor X x ⋙ ModuleCat.restrictScalars (f.stalkMap x).hom :=
  mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)
    (TwoSquare.mk _ _ _ _ (pullbackStalkIso f x).hom)

/-- The morphism `pushStalkMap` is the mate of `pushSkyIso` under the two adjunctions of stalk and
skyscraper sheaf. -/
theorem pushStalkMap_eq_mateEquiv_symm_pushSkyIso :
    pushStalkMap f x =
      (mateEquiv (modulesStalkSkyAdjunction X x)
        (modulesStalkSkyAdjunction Y (f x))).symm
        (TwoSquare.mk _ _ _ _ (pushSkyIso f x).hom) := by
  have h := iterated_mateEquiv_conjugateEquiv_symm
    (adj₁ := Scheme.Modules.pullbackPushforwardAdjunction f)
    (adj₂ := ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)
    (adj₃ := modulesStalkSkyAdjunction Y (f x))
    (adj₄ := modulesStalkSkyAdjunction X x)
    (TwoSquare.mk _ _ _ _ (pushSkyIso f x).hom)
  simp only at h
  rw [pushStalkMap, pullbackStalkIso_hom_eq_conjugateEquiv_symm, ← h]
  exact Equiv.apply_symm_apply _ _

/-- Under the adjunction of stalk and skyscraper sheaf at `f x`, the morphism `(f_*M)_{f x} ⟶ M_x`
corresponds to the image under `f_*` of the unit `M ⟶ sky_x(M_x)`, composed with `f_*(sky_x A) ≅
sky_{f x}(A)`. -/
theorem pushStalkMap_transpose (M : X.Modules) :
    (modulesStalkSkyAdjunction Y (f x)).homEquiv
        ((Scheme.Modules.pushforward f).obj M)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
          ((modulesStalkFunctor X x).obj M)) ((pushStalkMap f x).app M) =
      (Scheme.Modules.pushforward f).map ((modulesStalkSkyAdjunction X x).unit.app M) ≫
        (pushSkyIso f x).hom.app ((modulesStalkFunctor X x).obj M) := by
  have hfac : ((mateEquiv (modulesStalkSkyAdjunction X x)
        (modulesStalkSkyAdjunction Y (f x))).symm
        (TwoSquare.mk _ _ _ _ (pushSkyIso f x).hom)).app M =
      (modulesStalkFunctor Y (f x)).map ((Scheme.Modules.pushforward f).map
          ((modulesStalkSkyAdjunction X x).unit.app M)) ≫
        (modulesStalkFunctor Y (f x)).map
          ((pushSkyIso f x).hom.app ((modulesStalkFunctor X x).obj M)) ≫
        (modulesStalkSkyAdjunction Y (f x)).counit.app
          ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
            ((modulesStalkFunctor X x).obj M)) := by
    simp [mateEquiv]
  rw [pushStalkMap_eq_mateEquiv_symm_pushSkyIso, hfac, ← Category.assoc, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_left]
  simp [Adjunction.homEquiv_unit]

/-- `pushStalkMap` is the germ map. A section `s` of `M` over `f⁻¹V` is a section of `f_*M` over
`V`; its germ at `f x` is sent to its germ at `x`. -/
theorem pushStalkMap_germ (M : X.Modules) (V : Y.Opens) (hx : f.base x ∈ V)
    (s : Γ(M, f ⁻¹ᵁ V)) :
    ((pushStalkMap f x).app M)
        ((((Scheme.Modules.pushforward f).obj M).presheaf.germ V (f x) hx) s)
      = (M.presheaf.germ (f ⁻¹ᵁ V) x hx) s :=
  congrArg (fun u ↦ (u.val.app (Opposite.op V)) s ⟨hx⟩) (pushStalkMap_transpose f x M)

end DCAG.ModuleSkyscraper
