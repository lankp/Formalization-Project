/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import SchemeTheory.ConstructionsOfSchemes.SymmetricFree.Presentation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `f^*Sym(F) = Sym(f^*F)` for a morphism of schemes

`DCAG.RingedSpace.pullbackSymmetricPieceIso` proves Stacks 01CI for the symmetric algebra for
an arbitrary morphism of **ringed spaces**, at symmetric algebras given by their universal
property. The projective-bundle development works instead with a morphism of **schemes** and
with one particular symmetric algebra, `SheafOfModules.sheafifiedSymmetricAlgebra`, because
that is the algebra of `DCAG.RelativeProj.symmetricSituationOfQuasicoherent`. This file is
the instantiation that joins the two.

## Why it is only an instantiation

Three identifications hold by `rfl` at default transparency, and they are what makes this file
short:

* `AlgebraicGeometry.Scheme.Modules X = SheafOfModules (DCAG.RingedSpace.structureRingSheaf
  X.toRingedSpace)`;
* `X.ringCatSheaf = DCAG.RingedSpace.structureRingSheaf X.toRingedSpace`;
* `AlgebraicGeometry.Scheme.Modules.pullback g = DCAG.RingedSpace.pullbackFunctor
  g.toLRSHom.toShHom`.

So a morphism of schemes *is* a morphism of ringed spaces as far as sheaves of modules and their
pullback are concerned, and `SheafOfModules.sheafifiedSymmetricAlgebra` *is* a symmetric algebra
by `SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra`. Every result below is the
corresponding result of `SymmetricPullback.Iso` applied to those two facts.

## Main definitions

* `DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso`: the same, presented for a module
  `E'` on the source together with an isomorphism `E' ≅ g^*E`. This is the shape in which a
  base-change hypothesis is usually given.
* `DCAG.RelativeProj.symmetricSituationPullbackPieceIso`: the same again, read on the graded
  algebra of `DCAG.RelativeProj.symmetricSituationOfQuasicoherent`, which is the algebra whose
  relative `Proj` is the projective bundle of Tag 01OB.

## Main results

* `DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso_generator`: the generator
  compatibility in the presence of an isomorphism `E' ≅ g^*E`, where the comparison of the
  degree-one pieces acquires `hE.inv`.

## Implementation notes

**The binders of `pullbackSheafifiedPieceIso_mul` name the pullback as
`DCAG.RingedSpace.pullbackFunctor g.toLRSHom.toShHom`, not as
`AlgebraicGeometry.Scheme.Modules.pullback g`.** The two are `rfl`-equal, but with the scheme
spelling in the types of the two homogeneous sections the statement does not elaborate inside
the default heartbeat budget: unifying them has to unfold the scheme-level pullback through its
chain of abbreviations once for each of the two arguments and once more under the degree
transport `i + j`. Naming the ringed-space spelling — the one the lemma being applied uses —
removes the unification entirely. The other statements are unaffected, since they mention a
single piece and no degree transport.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite SheafOfModules
universe u

namespace DCAG.SymmetricAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules)

/-- **The pullback of the symmetric powers, given an isomorphism `E' ≅ g^*E`.** The symmetric
powers of a module on the source identified with a pullback are the pullbacks of the symmetric
powers. The universal property transports along `hE` by
`SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso`, so `Sym(E')` is a symmetric algebra of
`g^*E` as well as of `E'`, and the isomorphism is the one between the two symmetric algebras of
`g^*E`. -/
noncomputable def pullbackSheafifiedPieceIsoOfIso (E : Y.Modules) (E' : X.Modules)
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) (n : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E).piece n) ≅
      (sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) E').piece n :=
  DCAG.RingedSpace.pullbackSymmetricPieceIso g.toLRSHom.toShHom
    (isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E)
    (GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) E')) n

/-- The generator compatibility of `pullbackSheafifiedPieceIsoOfIso`: in degree one the
comparison is the given isomorphism `hE` followed by the degree-one generator of `Sym(E')`. -/
theorem pullbackSheafifiedPieceIsoOfIso_generator (E : Y.Modules) (E' : X.Modules)
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) :
    DCAG.RingedSpace.pullbackGen g.toLRSHom.toShHom
        (sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E)
        (sheafifiedSymmetricGenerator (Opens.grothendieckTopology ↥Y) E) ≫
      (pullbackSheafifiedPieceIsoOfIso g E E' hE 1).hom =
      hE.inv ≫ sheafifiedSymmetricGenerator (Opens.grothendieckTopology ↥X) E' :=
  DCAG.RingedSpace.pullbackSymmetricPieceIso_generator _ _ _

end DCAG.SymmetricAlgebra

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- **The graded algebra of the projective-bundle situation base-changes.** The homogeneous
pieces of the algebra of `DCAG.RelativeProj.symmetricSituationOfQuasicoherent` on the source
are the pullbacks of those on the target.

The statement is literally `DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso`: the
`algebra` field of `DCAG.RelativeProj.symmetricSituation` is
`SheafOfModules.sheafifiedSymmetricAlgebra` by `rfl`
(`DCAG.RelativeProj.symmetricSituation_algebra`). -/
@[ega "II 4.1.3" "(E)"]
noncomputable def symmetricSituationPullbackPieceIso (E : Y.Modules) [E.IsQuasicoherent]
    (E' : X.Modules) [E'.IsQuasicoherent]
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) (n : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((symmetricSituationOfQuasicoherent Y E).algebra.piece n) ≅
      (symmetricSituationOfQuasicoherent X E').algebra.piece n :=
  DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso g E E' hE n

end DCAG.RelativeProj

end
