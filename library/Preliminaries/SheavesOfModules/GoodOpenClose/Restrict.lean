/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GoodOpenClose/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SheafDescent.Basic
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Invertibility of a module on an open subscheme from a trivializing cover

## Main definitions

* `DCAG.AlgebraicGeometry.GoodOpenClose.trivRestrictEquiv`: One component of the transported
  trivialization: the given isomorphism of sections over the image open, read as an isomorphism over
  the open of the subscheme.
* `DCAG.AlgebraicGeometry.GoodOpenClose.trivRestrict`: a sectionwise trivialization of `M` over an
  open `V` of `X` transports to a sectionwise trivialization of the restriction of `M` to `U` over
  the preimage of `V`.

## Main results

* `DCAG.AlgebraicGeometry.GoodOpenClose.moduleRestrictSections`: the module structure on the
  sections of a restriction.
* `DCAG.AlgebraicGeometry.GoodOpenClose.isInvertible_restrictFunctor_of_trivialization`:
  Invertibility of the restriction of a module to an open subscheme, from a family of sectionwise
  trivializations over a cover of the subscheme.
* `DCAG.AlgebraicGeometry.GoodOpenClose.isInvertible_pullback_of_trivializing_cover`: if a family
  `Y` of opens covers the open subscheme `U` and `M` is sectionwise trivial over each image open
  `U.ι ''ᵁ Y i`, then the pullback of `M` along `U.ι` is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open DCAG (ringPresheaf)
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.GoodOpenClose

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-! ### Transporting a trivialization along an open immersion -/

/-- The module structure on the sections of a restriction. -/
local instance moduleRestrictSections {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (W : U.toScheme.Opens) :
    Module ((ringPresheaf
      U.toScheme.presheaf).obj (op W) : Type u)
      ((((Scheme.Modules.restrictFunctor U.ι).obj M).val.obj (op W)) : Type u) :=
  (((Scheme.Modules.restrictFunctor U.ι).obj M).val.obj (op W)).isModule

/-- One component of the transported trivialization: the given isomorphism of sections over the
image open, read as an isomorphism over the open of the subscheme. -/
def trivRestrictEquiv {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) {V : X.Opens}
    (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V)
    (W : U.toScheme.Opens) (hW : U.ι ''ᵁ W ≤ V) :
    (((Scheme.Modules.restrictFunctor U.ι).obj M).val.obj (op W) : Type u) ≃ₗ[
      ((ringPresheaf U.toScheme.presheaf).obj
        (op W) : Type u)]
      ((ringPresheaf U.toScheme.presheaf).obj
        (op W) : Type u) where
  toFun m := t.θ (U.ι ''ᵁ W) (homOfLE hW) m
  map_add' m m' := (t.θ (U.ι ''ᵁ W) (homOfLE hW)).map_add m m'
  map_smul' r m := by
    have hsm := Scheme.Modules.smul_restrictAppIso_hom_apply U.ι M W r m
    rw [Scheme.Opens.ι_appIso] at hsm
    exact (congrArg (t.θ (U.ι ''ᵁ W) (homOfLE hW)) hsm).trans
      ((t.θ (U.ι ''ᵁ W) (homOfLE hW)).map_smul _ _)
  invFun s := (t.θ (U.ι ''ᵁ W) (homOfLE hW)).symm s
  left_inv m := (t.θ (U.ι ''ᵁ W) (homOfLE hW)).left_inv m
  right_inv s := (t.θ (U.ι ''ᵁ W) (homOfLE hW)).right_inv s

/-- A sectionwise trivialization of `M` over an open `V` of `X` transports to a sectionwise
trivialization of the restriction of `M` to `U` over the preimage of `V`. -/
def trivRestrict {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) {V : X.Opens}
    (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V) :
    DCAG.SheafDescent.Trivialization U.toScheme.presheaf
      ((Scheme.Modules.restrictFunctor U.ι).obj M).val (U.ι ⁻¹ᵁ V) where
  θ W h := trivRestrictEquiv U M t W
    ((U.ι.image_mono (leOfHom h)).trans (U.ι.image_preimage_le V))
  θ_naturality {_ _} h h' m :=
    t.θ_naturality (homOfLE ((U.ι.image_mono (leOfHom h)).trans (U.ι.image_preimage_le V)))
      (homOfLE (U.ι.image_mono (leOfHom h'))) m

/-! ### Invertibility -/

/-- Invertibility of the restriction of a module to an open subscheme, from a family of sectionwise
trivializations over a cover of the subscheme. -/
theorem isInvertible_restrictFunctor_of_trivialization {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) {I : Type u} (Y : I → U.toScheme.Opens) (hY : iSup Y = ⊤)
    (t : ∀ i, DCAG.SheafDescent.Trivialization U.toScheme.presheaf
      ((Scheme.Modules.restrictFunctor U.ι).obj M).val (Y i)) :
    DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
  DCAG.SheafDescent.isInvertible_of_trivialization U.toScheme.presheaf
    U.toScheme.ringCatSheaf.2 _ ((Opens.coversTop_iff _ Y).mpr
      (TopologicalSpace.IsOpenCover.mk hY)) t

/-- If a family `Y` of opens covers the open subscheme `U` and `M` is sectionwise trivial over each
image open `U.ι ''ᵁ Y i`, then the pullback of `M` along `U.ι` is invertible. -/
theorem isInvertible_pullback_of_trivializing_cover {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) {I : Type u} (Y : I → U.toScheme.Opens) (hY : iSup Y = ⊤)
    (V : I → X.Opens) (hV : ∀ i, Y i ≤ U.ι ⁻¹ᵁ V i)
    (t : ∀ i, DCAG.SheafDescent.Trivialization X.presheaf M.val (V i)) :
    DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.ι).obj M) :=
  have := isInvertible_restrictFunctor_of_trivialization U M Y hY
    fun i ↦ (trivRestrict U M (t i)).comp (homOfLE (hV i))
  DCAG.SheafOfModules.isInvertible_of_iso U.toScheme.presheaf U.toScheme.ringCatSheaf.2
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M)

end DCAG.AlgebraicGeometry.GoodOpenClose

end
