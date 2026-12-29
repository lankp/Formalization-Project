/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# A free sheaf of modules is the sheafification of the free presheaf of modules

Let `R : Sheaf J RingCat` be a sheaf of rings on a site and `I` a type. Mathlib defines
`SheafOfModules.free I` as the coproduct `∐ (fun _ : I ↦ SheafOfModules.unit R)` taken *in the
category of sheaves of modules*. For infinite `I` that coproduct is not computed objectwise, so
nothing about the sections of `free I` can be read off from the definition.

This file supplies the missing description. The coproduct
`freePres R I = ∐ (fun _ : I ↦ PresheafOfModules.unit R.obj)` taken in presheaves of modules
*is* computed objectwise, and sheafification is a left adjoint, so it carries that coproduct to
the coproduct in sheaves of modules. Hence `free I` is the sheafification of `freePres R I`
(`freeIso`), and the canonical morphism `toFree R I : freePres R I ⟶ (free I).val` is locally
surjective (`isLocallySurjective_toFree`): every section of `free I` is, after restriction along
the arrows of a covering sieve, a section of the objectwise coproduct.

## Implementation notes

The identification is obtained from the universal properties, not from a computation. The
cocone on `shf.obj (freePres R I)` whose legs are `shf.map (Sigma.ι _ i)` is colimiting because
`shf` is a left adjoint, and the counit of the sheafification adjunction identifies its vertices
`shf.obj (PresheafOfModules.unit R.obj)` with `SheafOfModules.unit R`; comparing the two
colimiting cocones gives `freeIso`. Local surjectivity then follows exactly as in
`Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective`: the composite of `shf`
with `SheafOfModules.toSheaf` is definitionally the abelian-group sheafification of the
underlying presheaf, so an isomorphism after `shf` is local surjectivity before it.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u u'

namespace DCAG.SheafOfModules.FreeSheafification

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafification functor from presheaves of `R.obj`-modules to sheaves of `R`-modules.
This is `PresheafOfModules.sheafification (𝟙 R.obj)`. -/
noncomputable abbrev shf : PresheafOfModules.{u} R.obj ⥤ SheafOfModules.{u} R :=
  PresheafOfModules.sheafification (J := J) (𝟙 R.obj)

end DCAG.SheafOfModules.FreeSheafification

end
