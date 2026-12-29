/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionAssociatedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.ZeroSchemeData
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import SchemeTheory.Divisors.EmbeddedPoints.SupportStalk
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Regular sections of an invertible module and the associated points of the scheme

Let `X` be a locally Noetherian scheme, let `L` be an invertible `𝒪_X`-module and let
`s ∈ Γ(X, L)`. Then `s` is a regular section — multiplication by `s` is a monomorphism
`𝒪_X ⟶ L` — exactly when `s` does not vanish at any associated point of `X`, that is, when the
germ of `s` at every associated point avoids `𝔪_x L_x`.

## Main results

* `DCAG.Divisors.nonempty_stalk_linearEquiv_of_isInvertible`: the stalk of an invertible
  module is free of rank one.

## Implementation notes

Non-vanishing of `s` at `x` is expressed intrinsically, as `s_x ∉ 𝔪_x L_x`
(`DCAG.ModuleStalk.maximalSmul`), rather than through a local trivialization of `L`. This is
the same condition that [Stacks, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY) uses to
define the nonvanishing locus of a section.

The two implications use different inputs. For "regular implies non-vanishing" a
monomorphism of sheaves is injective on stalks, so the stalk map `r ↦ r · s_x` is injective, and
the algebraic core turns that into `s_x ∉ 𝔪_x L_x` — this is where the associated-point
hypothesis is used, as it supplies the element of `𝒪_{X,x}` annihilated by exactly `𝔪_x`. For the
converse, [Stacks, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)
(`DCAG.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints`)
says that a morphism of quasi-coherent modules on a locally Noetherian scheme is a monomorphism
as soon as it is injective on the stalks at the associated points of its source; the source here
is the structure sheaf, whose associated points are by definition those of `X`.

The stalk of `L` carries two equal but not definitionally equal `𝒪_{X,x}`-module structures in
this library. Statements here use `DCAG.ModuleStalk.stalkModule`, which is the one
`DCAG.Divisors.associatedPoints` and Tag 0AVL are phrased over;
`DCAG.NonvanishingPullback.stalkModule_eq_scheme` transports the rank-one freeness of the
stalk of an invertible module, which is proved over the other.

## References

* [Stacks Project, Tag 0AYL](https://stacks.math.columbia.edu/tag/0AYL)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk)
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- The structure sheaf of a scheme, regarded as a module over itself. The associated points of
`X` are by definition the associated points of this module. -/
noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf is quasi-coherent as a module over itself. This is
`DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit`, restated at the
`DCAG.Divisors.structureModule` spelling so that instance search finds it. -/
instance isQuasicoherent_structureModule (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-- The stalk at a point of an invertible `𝒪_X`-module is free of rank one over the local ring
of `X` at that point. This is the converse half of
[Stacks, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M) at a single stalk, transported to
the module structure `DCAG.ModuleStalk.stalkModule`. -/
theorem nonempty_stalk_linearEquiv_of_isInvertible (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (x : X) :
    Nonempty (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x ≃ₗ[X.presheaf.stalk x]
      X.presheaf.stalk x) := by
  have hinv : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf
      (structureSheafRing X.toRingedSpace).property L).2 ‹_›
  rw [← DCAG.NonvanishingPullback.stalkModule_eq_scheme L x]
  exact DCAG.SheafOfModules.nonempty_grpStalk_linearEquiv X.toRingedSpace L x

/-- The germ at `x` of the unit section of the structure sheaf, read as a section of `𝒪_X`
regarded as a module over itself. -/
noncomputable abbrev unitStalkGerm (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (structureModule X).presheaf x :=
  DCAG.SheafOfModules.unitGerm X.toRingedSpace x

/-- The stalk of `𝒪_X`, regarded as an `𝒪_X`-module, is free of rank one on the germ of the
unit section. -/
theorem bijective_smul_unitStalkGerm (x : X) :
    Function.Bijective fun r : X.presheaf.stalk x => r • unitStalkGerm x := by
  have hb := (DCAG.SheafOfModules.unitStalkLinearEquiv X.toRingedSpace x).bijective
  have he : ⇑(DCAG.SheafOfModules.unitStalkLinearEquiv X.toRingedSpace x) =
      fun r : X.presheaf.stalk x => r • unitStalkGerm x := by
    rw [← DCAG.NonvanishingPullback.stalkModule_eq_scheme (structureModule X) x]
    funext r
    simp only [DCAG.SheafOfModules.unitStalkLinearEquiv, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply, unitStalkGerm]
    rfl
  rw [← he]
  exact hb

/-- The germ of the unit section is a basis of the stalk of `𝒪_X` as a module over itself: the
stalk of the structure sheaf as an `𝒪_X`-module is free of rank one. -/
noncomputable def unitStalkLinearEquiv (x : X) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) (structureModule X).presheaf x :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (X.presheaf.stalk x) _ (unitStalkGerm x))
    (bijective_smul_unitStalkGerm x)

/-- The isomorphism `unitStalkLinearEquiv x` sends `r` to `r` times the germ of the unit
section. -/
@[simp]
theorem unitStalkLinearEquiv_apply (x : X) (r : X.presheaf.stalk x) :
    unitStalkLinearEquiv x r = r • unitStalkGerm x := rfl

end DCAG.Divisors

end
