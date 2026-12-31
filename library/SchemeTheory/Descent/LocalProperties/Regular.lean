/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent
public import SchemeTheory.Descent.LocalProperties.Nagata
public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# Being regular is local in the smooth topology

`AlgebraicGeometry.isRegular_isLocal_smooth`, `AlgebraicGeometry.isRegular_isLocal_etale`: being
regular is local in the smooth and in the étale topology.

## References

* [Stacks Project, Tag 036D](https://stacks.math.columbia.edu/tag/036D)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The ring of global sections of an affine regular scheme is a regular ring. -/
private theorem isRegularRing_of_isRegular {X : Scheme.{u}} [IsAffine X] (h : IsRegular X) :
    IsRegularRing Γ(X, ⊤) :=
  (isLocally_iff_forall_affineOpens CommRing.isRegularRing_propertyIsLocal X).mp h
    ⟨⊤, isAffineOpen_top X⟩

/-- An affine scheme whose ring of global sections is regular is regular. -/
private theorem isRegular_of_isRegularRing {X : Scheme.{u}} [IsAffine X]
    (h : IsRegularRing Γ(X, ⊤)) : IsRegular X := fun _ ↦
  ⟨⟨⊤, isAffineOpen_top X⟩, trivial, h⟩

/-- Regularity of schemes is local for the smooth
precoverage. -/
@[stacks 036D]
instance isRegular_isLocal_smooth :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsRegular X)
      (Scheme.precoverage @Smooth) := by
  have : ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsRegular X)
      Scheme.zariskiPrecoverage :=
    isLocally_isLocal_zariski CommRing.isRegularRing_propertyIsLocal
  refine isLocal_smoothPrecoverage_of_affine (fun X : Scheme.{u} ↦ IsRegular X) ?_ ?_
  · intro X S hX hS f hsm hSreg
    let : IsAffine X := hX
    let : IsAffine S := hS
    have hmap : (f.appTop).hom.Smooth := by
      simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
        hsm.smooth_appLE (isAffineOpen_top S) (isAffineOpen_top X) le_rfl
    let : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appTop).hom.toAlgebra
    let : Algebra.Smooth Γ(S, ⊤) Γ(X, ⊤) := RingHom.smooth_algebraMap.mp hmap
    let : IsRegularRing Γ(S, ⊤) := isRegularRing_of_isRegular hSreg
    exact isRegular_of_isRegularRing (Algebra.isRegularRing_of_smooth Γ(S, ⊤) Γ(X, ⊤))
  · intro X S hX hS f hsm hsurj hXreg
    let : IsAffine X := hX
    let : IsAffine S := hS
    let : Smooth f := hsm
    have hff : (f.appTop).hom.FaithfullyFlat :=
      (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp ⟨inferInstance, hsurj⟩
    let : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appTop).hom.toAlgebra
    have : Module.FaithfullyFlat Γ(S, ⊤) Γ(X, ⊤) := hff
    let : IsRegularRing Γ(X, ⊤) := isRegularRing_of_isRegular hXreg
    exact isRegular_of_isRegularRing (IsRegularRing.of_faithfullyFlat Γ(X, ⊤))

/-- Regularity of schemes is local for the étale precoverage. -/
instance isRegular_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsRegular X) Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le (Scheme.precoverage_mono etale_le_smooth)

end AlgebraicGeometry
