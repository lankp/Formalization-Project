/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.DualShortExact
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic

/-!
# Surjective endomorphisms of coherent sheaves

## Main results

* `DCAG.AlgebraicGeometry.isIso_of_epi_of_isCoherent`: an epimorphism between isomorphic coherent
  sheaves is an isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry

open ReflexiveModules

/-- An epimorphism between isomorphic coherent sheaves is an isomorphism, since a surjective
endomorphism of a finite module over the stalk of the structure sheaf is injective. -/
theorem isIso_of_epi_of_isCoherent {X : Scheme.{u}} {F G : X.Modules} [F.IsCoherent] (e : F ≅ G)
    (f : F ⟶ G) [Epi f] : IsIso f := by
  suffices IsIso (f ≫ e.inv) from IsIso.of_isIso_comp_right f e.inv
  refine isIso_of_bijective_stalkHom _ fun x ↦ ?_
  have : F.IsFiniteType := ‹F.IsCoherent›.isFiniteType
  have := _root_.SheafOfModules.finite_stalk X.sheaf F x
  have h := surjective_stalkHom (f ≫ e.inv) inferInstance x
  have : Module.Finite (SheafOfModules.SheafHomStalk.ringStalk X.sheaf x)
    (SheafOfModules.SheafHomStalk.modStalk F x) := this
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism _ h, h⟩

end DCAG.AlgebraicGeometry
