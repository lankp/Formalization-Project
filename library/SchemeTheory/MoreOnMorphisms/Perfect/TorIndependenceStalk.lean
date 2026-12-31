/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BaseChangeTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: a part of the file; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Tor independence on local rings

Tor independent morphisms of schemes have Tor independent local rings.
-/
@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude CategoryTheory.MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u

namespace AlgebraicGeometry.BaseChangeTorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-- If morphisms of schemes `f : X ⟶ S` and `g : Y ⟶ S` are Tor independent, then for points
`x ∈ X` and `y ∈ Y` with `f x = g y` the local rings `𝒪_{X,x}` and `𝒪_{Y,y}` are Tor independent
over `𝒪_{S,f x}`. -/
public theorem ringTorIndependent_of_schemeTorIndependent_stalks
    {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (htor : AlgebraicGeometry.TorIndependent f g)
    (x : X) (y : Y) (hxy : f.base x = g.base y) :
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
      (eqToHom (congrArg (fun z => S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
    RingTheory.TorIndependence.TorIndependent (S.presheaf.stalk (f.base x))
      (X.presheaf.stalk x) (Y.presheaf.stalk y) := by
  let : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
    (eqToHom (congrArg (fun z => S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
  exact (RingTheory.TorIndependence.torIndependent_iff_isZero_tor
    (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) (Y.presheaf.stalk y)).2
      (htor.at_stalks x y hxy)
end AlgebraicGeometry.BaseChangeTorAmplitude

end
