/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ReductionMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# The morphism of reductions

The composite `X_red ⟶ X ⟶ Y` has reduced source, so it factors through `Y_red ⟶ Y` in one way. The
reduction of `X` is `X.nilradical.subscheme`.

## Main definitions

* `AlgebraicGeometry.reductionMap`: the morphism `X_red ⟶ Y_red` of a morphism `X ⟶ Y`.
* `AlgebraicGeometry.reductionIso`: the isomorphism `X_red ≅ Y_red` of an isomorphism `X ≅ Y`.

## Main results

* `AlgebraicGeometry.reductionMap_comp_subschemeι`: the square that characterizes `reductionMap`.
* `AlgebraicGeometry.reductionMap_comp`: functoriality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The kernel of a morphism from a reduced scheme contains the nilradical of the target. -/
theorem nilradical_le_ker_of_isReduced {X Y : Scheme.{u}}
    [IsReduced X] (f : X ⟶ Y) : Y.nilradical ≤ f.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U x hx
  change x ∈ nilradical Γ(Y, U) at hx
  exact (IsNilpotent.map (mem_nilradical.mp hx) (f.app U).hom).eq_zero

/-- The morphism `X_red ⟶ Y_red` of reductions of a morphism `f : X ⟶ Y`. -/
@[ega "I 5.1.5"]
def reductionMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    X.nilradical.subscheme ⟶ Y.nilradical.subscheme :=
  have : IsReduced X.nilradical.subscheme := by
    rw [Scheme.nilradical]; infer_instance
  IsClosedImmersion.lift Y.nilradical.subschemeι (X.nilradical.subschemeι ≫ f)
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact nilradical_le_ker_of_isReduced _)

/-- The morphism of reductions commutes with the closed immersions `X_red ⟶ X` and `Y_red ⟶ Y`.
Since the second is a monomorphism, this determines it. -/
theorem reductionMap_comp_subschemeι {X Y : Scheme.{u}} (f : X ⟶ Y) :
    reductionMap f ≫ Y.nilradical.subschemeι = X.nilradical.subschemeι ≫ f :=
  IsClosedImmersion.lift_fac _ _ _

/-- Taking reductions is functorial. -/
theorem reductionMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reductionMap f ≫ reductionMap g = reductionMap (f ≫ g) := by
  apply (cancel_mono Z.nilradical.subschemeι).mp
  simp only [Category.assoc, reductionMap_comp_subschemeι]
  rw [← Category.assoc, reductionMap_comp_subschemeι, Category.assoc]

/-- A section of `f` induces a section of the morphism of reductions. -/
theorem reductionMap_section {X Y : Scheme.{u}}
    (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    reductionMap s ≫ reductionMap f = 𝟙 Y.nilradical.subscheme := by
  rw [reductionMap_comp, hs]
  apply (cancel_mono Y.nilradical.subschemeι).mp
  rw [reductionMap_comp_subschemeι, Category.id_comp, Category.comp_id]

/-- Isomorphic schemes have isomorphic reductions. -/
def reductionIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    X.nilradical.subscheme ≅ Y.nilradical.subscheme where
  hom := reductionMap e.hom
  inv := reductionMap e.inv
  hom_inv_id := reductionMap_section e.inv e.hom e.hom_inv_id
  inv_hom_id := reductionMap_section e.hom e.inv e.inv_hom_id

/-- The isomorphism of reductions commutes with the closed immersions `X_red ⟶ X` and `Y_red ⟶
Y`. -/
theorem reductionIso_hom_comp_subschemeι {X Y : Scheme.{u}} (e : X ≅ Y) :
    (reductionIso e).hom ≫ Y.nilradical.subschemeι =
      X.nilradical.subschemeι ≫ e.hom :=
  reductionMap_comp_subschemeι e.hom

end AlgebraicGeometry
