/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModulesHomEq.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The two readings of a morphism of ringed topoi as the datum of the modules development agree

A morphism of ringed topoi in the sense of Stacks 01D3 part (2) is an
`AlgebraicGeometry.RingedToposHom`: a morphism of the underlying topoi together with the
direct-image form `f♯ : O_D ⟶ f_*O_C` of the structure map, at the level of sheaves of
*commutative* rings. Pullback and pushforward of sheaves of modules are built over a different
structure, `DCAG.Sheaves.RingedToposModules.RingedToposHom`, which works at the level of
sheaves of rings and carries both forms of the structure map together with the equation making
them adjunct. The development reads the first as the second in two ways:

* `AlgebraicGeometry.RingedToposHom.toModulesHom` takes the inverse-image form to be the adjunct
  of `f♯`, read at the level of sheaves of rings, under `f⁻¹ ⊣ f_*` for sheaves of rings;
* `AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom` takes it to be the adjunct of `f♯`
  under the adjunction for sheaves of *commutative* rings, read at the level of sheaves of rings
  afterwards.

This file proves that the two readings are the **same morphism**, so that a result proved for
one applies to the other without a comparison isomorphism. Both pullbacks of sheaves of modules
are then literally the same functor, which is
`AlgebraicGeometry.RingedToposHom.pullbackModules_toRingedToposModulesHom`.

## Main results

* `AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom_eq_toModulesHom`: the two readings
  of a morphism of ringed topoi as the four-field datum of the modules development are equal.
* `AlgebraicGeometry.RingedToposHom.pullbackModules_toRingedToposModulesHom`: consequently the
  pullback of sheaves of modules taken through the first reading is
  `AlgebraicGeometry.RingedToposHom.pullbackModules`.

## Implementation notes

Only the two forms of the structure map have to be compared; the morphism of topoi is the same
in both readings, and the adjunctness field is a proposition.

For the direct-image form that comparison is
`AlgebraicGeometry.RingedToposHom.ringFsharp_eq_structureRingMap`, where the mathematical
content sits: forgetting commutativity carries the adjunction for sheaves of commutative rings
to the one for sheaves of rings. The inverse-image forms then agree because each reading's
direct-image form is the adjunct of its own inverse-image form, so applying the inverse of the
ring-level hom-set bijection to that comparison identifies them.

`AlgebraicGeometry.RingedToposHom.forgetCommRingSheaf_map_fSharpInverseImage` of
`library/Preliminaries/ModulesOnSites/Sheaf/PullbackModulesOfIsoStructureMap.lean` is that
same comparison of inverse-image forms, proved there by a longer route through sheaves of sets
which asks the two sites for `CategoryTheory.GrothendieckTopology.HasSheafCompose` of
`CategoryTheory.forget CommRingCat` as well. Those hypotheses are not available here, so the
comparison is taken from the direct-image form instead; the two statements should be merged into
the unconditional one by whoever owns that file.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe v u w v' u' w'

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- **The two readings of a morphism of ringed topoi as the four-field datum of the modules
development are the same morphism.** The underlying morphism of topoi is the same in both and
the adjunctness field is a proposition, so what has to be compared are the two forms of the
structure map: the direct-image forms agree by
`AlgebraicGeometry.RingedToposHom.ringFsharp_eq_structureRingMap`, and the inverse-image forms
are their adjuncts under `f⁻¹ ⊣ f_*` for sheaves of rings. -/
theorem toRingedToposModulesHom_eq_toModulesHom (f : RingedToposHom X Y) :
    f.toRingedToposModulesHom = f.toModulesHom := by
  have hinv : f.ringFsharpInverseImage = f.fSharpInverseImageRing :=
    ((((ringImageAdjunction f.toToposHom).homEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm_apply_apply
              f.ringFsharpInverseImage).symm).trans
      (congrArg ((ringImageAdjunction f.toToposHom).homEquiv
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm f.ringFsharp_eq_structureRingMap)
  have hdir : f.ringFsharp = f.fSharpRing := f.ringFsharp_eq_structureRingMap
  unfold toRingedToposModulesHom toModulesHom
  congr 1

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [X.J.HasSheafCompose (forget AddCommGrpCat)] in
/-- The pullback of sheaves of modules taken through
`AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom` is
`AlgebraicGeometry.RingedToposHom.pullbackModules`: the two readings of the morphism are equal,
and the second pullback is the pullback of the other reading by definition. -/
theorem pullbackModules_toRingedToposModulesHom (f : RingedToposHom X Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules f.toRingedToposModulesHom =
      f.toModulesHom.pullbackModules := by
  rw [f.toRingedToposModulesHom_eq_toModulesHom]

end AlgebraicGeometry.RingedToposHom

end
