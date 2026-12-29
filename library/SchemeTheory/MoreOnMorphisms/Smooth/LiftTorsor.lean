/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/LiftTorsor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Thickenings
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The torsor of lifts along a first-order thickening

Let `f : X ⟶ S` be a morphism of schemes and let `i : T ⟶ T'` be a first-order thickening with
`T'` affine, presenting a lifting problem
```
T  --a--→ X
|         |
i         f
↓         ↓
T' --h--→ S
```
`DCAG.Smooth.exists_lift_of_range_subset` produces a solution as soon as `a` maps into a single
pair of affine charts `W ⊆ X`, `V ⊆ S`. Step (II) of the proof of [Stacks Project, Tag 02H6]
needs more than existence: it needs the *difference* of two solutions and the *action* of the
conormal module on solutions, because the local solutions of step (I) have to be corrected before
they can be glued. This file supplies that structure.

The ring-theoretic content is the torsor structure on the lifts of a ring map into a square-zero
extension. Mathlib's `derivationToSquareZeroEquivLift` already describes it, but only once an
`Algebra B A'` instance has been chosen, that is once a lift is fixed and installed as the
algebra structure. The version here keeps the reduction `β : B →+* A` as the datum and quantifies
over the lifts of `β`, which is what the geometric application needs: the two lifts coming from
two charts are on an equal footing, and the module structure on the conormal module must be the
one of `DCAG.Smooth.thickeningKerModule`, which is read off `β` alone.

## Main definitions

* `DCAG.Smooth.homEquivOfIsAffine`: morphisms into an affine scheme are the ring maps on global
  sections.

## Implementation notes

`DCAG.Smooth.homEquivOfIsAffine` is the unit-counit computation for `Γ ⊣ Spec`: the inverse of
`b ↦ b.appTop` sends `φ` to `X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv`, and the two round trips
are `AlgebraicGeometry.Scheme.toSpecΓ_naturality` and
`AlgebraicGeometry.Scheme.ΓSpecIso_naturality`. The chart version is obtained by factoring a
morphism with image in `W` through the open immersion `W.ι` and comparing
`AlgebraicGeometry.Scheme.Hom.appLE` with `AlgebraicGeometry.Scheme.Opens.topIso`; the comparison
is an equality of restriction maps of the structure sheaf along two inclusions of opens, which
agree because the hom-sets of a poset are subsingletons.

The derivation `DCAG.Smooth.diffDerivation` is built by hand rather than transported from
`derivationToSquareZeroEquivLift` precisely so that its module structure is
`DCAG.Smooth.kerModuleOfRingHom`, the restriction of scalars of
`DCAG.Smooth.kerModule` along `β`. At the geometric end `β` is instantiated to
`a.appLE W ⊤`, and then that module structure is literally
`DCAG.Smooth.moduleOfAppLE a hUW (RingHom.ker i.appTop.hom)`, so no comparison of instances is
needed when the derivation is handed to
`DCAG.Smooth.existsUnique_linearMap_comp_pullbackD_of_module`. The two computations the
construction turns on are that `ψ b` is a preimage under `π` of `β b`, so that the action of `b`
on the kernel is multiplication by `ψ b`, and that `(φ b - ψ b) * (φ c - ψ c)` lies in the square
of the kernel and so vanishes.

## References

* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Smooth

/-! ### Morphisms into an affine scheme -/

/-- **Morphisms into an affine scheme are the ring maps on global sections.** For `Y` affine the
map `b ↦ b.appTop` is a bijection from `X ⟶ Y` onto `Γ(Y, ⊤) ⟶ Γ(X, ⊤)`. -/
noncomputable def homEquivOfIsAffine {X Y : Scheme.{u}} [IsAffine Y] :
    (X ⟶ Y) ≃ (Γ(Y, (⊤ : Y.Opens)) ⟶ Γ(X, (⊤ : X.Opens))) where
  toFun b := b.appTop
  invFun φ := X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv
  left_inv b := by
    change X.toSpecΓ ≫ Spec.map b.appTop ≫ Y.isoSpec.inv = b
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, ← Scheme.isoSpec_hom,
      Iso.hom_inv_id, Category.comp_id]
  right_inv φ := by
    change (X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv).appTop = φ
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, DCAG.Modules.isoSpec_inv_appTop,
      Scheme.toSpecΓ_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

end DCAG.Smooth

end
