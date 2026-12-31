/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/ObjectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The big fppf site over an object

For an object `T` of the big fppf site over `S`, with scheme `X` and structure morphism `f : X ⟶ S`,
the big fppf site over `X` is the localization of the big fppf site over `S` at `T`. Pulling back
functions along a morphism of schemes is compatible with the identification of the functions on an
open with the global functions on the open subscheme.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.objScheme`: the scheme `X` of an object `T`.

## Main results

* `AlgebraicGeometry.Scheme.Opens.topIso_inv_appTop_of_comp`: pullback of functions is compatible
  with `Γ(Y, V) ≅ Γ(V, 𝒪_V)`.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a morphism of schemes and `V` an open of `Y`. Under `Γ(Y, V) ≅ Γ(V, 𝒪_V)`
and `Γ(X, f⁻¹ V) ≅ Γ(f⁻¹ V, 𝒪)`, the pullback of functions along `f` is that along the
restriction `f⁻¹ V ⟶ V`. -/
theorem Scheme.Opens.topIso_inv_appTop_of_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (l : (f ⁻¹ᵁ V).toScheme ⟶ V.toScheme)
    (hl : l ≫ V.ι = (f ⁻¹ᵁ V).ι ≫ f) :
    (V.topIso).inv ≫ l.appTop = f.app V ≫ ((f ⁻¹ᵁ V).topIso).inv := by
  have hres : l = f.resLE V (f ⁻¹ᵁ V) le_rfl := by
    rw [← cancel_mono V.ι, hl, Scheme.Hom.resLE_comp_ι]
  rw [hres, show Scheme.Hom.appTop (Scheme.Hom.resLE f V (f ⁻¹ᵁ V) le_rfl)
      = Scheme.Hom.app (Scheme.Hom.resLE f V (f ⁻¹ᵁ V) le_rfl) ⊤ from rfl,
    Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app, Iso.inv_hom_id_assoc]

end AlgebraicGeometry

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)

/-- The scheme of an object of the big fppf category over `S`. It is an abbreviation, so that
instances for schemes apply. -/
abbrev objScheme : Scheme.{u} := (toScheme B S hS).obj T

/-- The scheme of an object of the big fppf category over `S` is a scheme of the site. -/
theorem contains_objScheme : B.Contains (objScheme B S hS T) := T.left.2

/-- The functor from the big fppf site over the scheme of `T` to the localization at `T` of the
big fppf site over `S` is continuous. -/
instance isContinuous_iteratedSliceBackward :
    (Over.iteratedSliceBackward T).IsContinuous
      (topology B (objScheme B S hS T) (contains_objScheme B S hS T))
      ((topology B S hS).over T) :=
  inferInstanceAs ((Over.iteratedSliceBackward T).IsContinuous (B.topology.over T.left)
    ((B.topology.over (B.obj hS)).over T))

end AlgebraicGeometry.BigFppfOver

end
