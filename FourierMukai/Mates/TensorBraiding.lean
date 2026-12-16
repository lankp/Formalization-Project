/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Inputs
import FourierMukai.BaseChange.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward

/-!
# The commutativity constraint of the derived tensor product on an algebraic space

For an algebraic space `X`, the commutativity constraint `K ⊗^L L ≅ L ⊗^L K` of the derived tensor
product on `D(𝒪_X)` (Stacks 0FPT), in the form in which the monoidal and braided compatibilities of
derived pullback (GL26 Lemma 2.13, `FourierMukai/Mates/MonoidalPull.lean` and
`FourierMukai/Mates/BraidedPull.lean`) state it.

## Main definitions

* `RelativeFM.Spaces.Mates.derivedTensorBraiding`: the commutativity constraint of `⊗^L` on
  `D(𝒪_X)`.

## Implementation notes

`derivedTensorBraiding` is the body of AxiomMath's
`Stacks.SheafOfModules.DerivedTensorProduct.braiding` at `smallEtaleDerivedTensorProduct B S hS X`;
the module of that declaration is outside `scripts/axiommath/spaces-imports.txt`, and this module
is in `FourierMukaiSpaces`.

## References

* [GL26]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The commutativity constraint `K ⊗^L L ≅ L ⊗^L K`** on `D(𝒪_X)`: the body of AxiomMath's
`Stacks.SheafOfModules.DerivedTensorProduct.braiding` at `smallEtaleDerivedTensorProduct B S hS X`
(`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Braiding.lean`, whose import
closure is outside that of `FourierMukaiSpaces`): the braiding of the symmetric monoidal structure
of Stacks 0FPT, conjugated by the comparison `monoidalTensorIso` of its tensor product with `⊗^L`.
-/
abbrev derivedTensorBraiding (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensor B S hS X).obj K).obj L ≅
      ((smallEtaleDerivedTensor B S hS X).obj L).obj K :=
  (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app K).app L).symm ≪≫
    @BraidedCategory.braiding _ _
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
        (smallEtaleRingedSite B S hS X.1 X.2).O)
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
        (smallEtaleRingedSite B S hS X.1 X.2).O).toBraidedCategory K L ≪≫
    ((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app L).app K

end RelativeFM.Spaces.Mates
