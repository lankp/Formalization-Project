/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSheafScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The sheaf of relative differentials of a morphism of schemes

## Main definitions

* `DCAG.Smooth.ringedSpaceHom`: the morphism of ringed spaces of a morphism of schemes.
* `DCAG.Smooth.cotangentSheaf`: the sheaf of relative differentials `Ω_{X/S}`.
* `DCAG.Smooth.pullbackCotangentSheaf`: its pullback `a^* Ω_{X/S}` along a morphism `a : T ⟶ X`.
* `DCAG.Smooth.pullbackCotangentSheafHomEquiv`: morphisms `a^* Ω_{X/S} ⟶ N` are morphisms `Ω_{X/S} ⟶
  a_* N`.

## References

* [Stacks Project, Tag 01UQ](https://stacks.math.columbia.edu/tag/01UQ)
* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Smooth

/-- The morphism of ringed spaces underlying a morphism of schemes. -/
noncomputable def ringedSpaceHom {X S : Scheme.{u}} (f : X ⟶ S) :
    X.toRingedSpace ⟶ S.toRingedSpace :=
  LocallyRingedSpace.forgetToSheafedSpace.map f.toLRSHom

/-- **Stacks 01UQ.** The sheaf of relative differentials `Ω_{X/S}` of a morphism of schemes `f : X ⟶
S`: the module of differentials of the morphism of sheaves of rings `f⁻¹𝒪_S ⟶ 𝒪_X`. Its universal
derivation is `DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation` for the morphism of ringed
spaces `ringedSpaceHom f`. -/
@[stacks 01UQ "the sheaf of differentials", sga "6 0 2.1"]
noncomputable def cotangentSheaf {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  DCAG.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials (ringedSpaceHom f)

/-- The pullback `a^* Ω_{X/S}` of the sheaf of relative differentials along a morphism `a : T ⟶ X`.
-/
noncomputable def pullbackCotangentSheaf {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) :
    T.Modules :=
  (Scheme.Modules.pullback a).obj (cotangentSheaf f)

/-- Morphisms `a^* Ω_{X/S} ⟶ N` are morphisms `Ω_{X/S} ⟶ a_* N`. -/
noncomputable def pullbackCotangentSheafHomEquiv {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X)
    (N : T.Modules) :
    (pullbackCotangentSheaf f a ⟶ N) ≃ (cotangentSheaf f ⟶ (Scheme.Modules.pushforward a).obj N) :=
  (Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _

end DCAG.Smooth

end
