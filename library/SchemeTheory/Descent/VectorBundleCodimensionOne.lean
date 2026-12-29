/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/VectorBundleCodimensionOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# Descending a vector bundle along a proper flat family with normal base: the depth argument

Let `f : X ⟶ S` be flat and proper with `𝒪_S = f_*𝒪_X`, let `S` be normal and Noetherian, and
let `ℰ` be a finite locally free `𝒪_X`-module. This file proves that the canonical map
`f^*f_*ℰ → ℰ` is an isomorphism as soon as it is one on stalks over the points of codimension at
most one, and that `ℰ` is then pulled back from a finite locally free `𝒪_S`-module. Over a point
of codimension at least two the source stalk has depth at least two while the point is not
associated to `ℰ`, which is the criterion of Tag 0AVM. The descent statement of Tag 0EXG itself,
which obtains the condition in codimension at most one by flat base change, is
`AlgebraicGeometry.VectorBundleCodimensionOne.exists_isFiniteLocallyFree_pullback_iso` in
`StacksFrontier/AlgebraicGeometry/Descent/VectorBundleCodimensionOne/FreeOverLocalBase.lean`.

## Main results

* `AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree`: a finite
  locally free module on a flat family is flat over the base.

## Implementation notes

The hypothesis `𝒪_S = f_*𝒪_X` is recorded as invertibility of the canonical comparison map
`f.toLRSHom.toHom.c` rather than as an equality of sheaves, and codimension of a point is read
off as the Krull dimension of its local ring. Depth is `Module.depth` along the maximal ideal.

The stalk of a sheaf of modules carries two module structures that are equal but not
syntactically so, one coming from the tensor description of a pullback stalk; the offending
instance is removed locally where the tensor description is the one in play.

The depth estimate needs the stalks of `f_*ℰ` to be finite and `f^*f_*ℰ` to be coherent, which
`isIso_counit_of_isIso_stalk_of_codim_le_one` takes as arguments. Both follow from coherence of
`f_*ℰ`, Tag 02O5, which is proved by dévissage over Chow's lemma; that development is imported
only by `VectorBundleCodimensionOne/FreeOverLocalBase.lean`, because its import cone contributes
a second `HasDerivedCategory` instance that would change the elaboration of the modules importing
this one.

## References

* [Stacks Project, Tag 0EXG](https://stacks.math.columbia.edu/tag/0EXG)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 0AVM](https://stacks.math.columbia.edu/tag/0AVM)
* [Stacks Project, Tag 0EY0](https://stacks.math.columbia.edu/tag/0EY0)
* [Stacks Project, Tag 0337](https://stacks.math.columbia.edu/tag/0337)
* [Stacks Project, Tag 0345](https://stacks.math.columbia.edu/tag/0345)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.VectorBundleCodimensionOne

/-- A finite locally free module on a scheme flat over a base is flat over that base. -/
public theorem isFlatOver_of_isFiniteLocallyFree {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (E : X.Modules) [E.IsQuasicoherent]
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    IsFlatOver f.toLRSHom.toShHom E := by
  have hpair : SheafOfModules.IsFlat (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) E ∧
      E.IsFinitePresentation :=
    ((DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E).out 4 1).mp
      (inferInstance : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
  intro x
  let R := X.toRingedSpace.presheaf.stalk x
  let N := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) E.val.presheaf x
  let _ : Module R N :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier E.val x
  have hEflatAt := (SheafOfModules.isFlat_iff_stalk_flat X.sheaf E).mp hpair.1 x
  have hId : IsFlatOverAt (𝟙 X.toRingedSpace) E x := by
    change @Module.Flat R N _ _
      (Module.compHom N (PresheafedSpace.Hom.stalkMap
        (𝟙 X.toRingedSpace.toPresheafedSpace) x).hom)
    have hmod : (Module.compHom N (RingHom.id R) : Module R N) =
        (inferInstance : Module R N) := by
      apply Module.ext
      funext r n
      rfl
    have hmap : (PresheafedSpace.Hom.stalkMap
        (𝟙 X.toRingedSpace.toPresheafedSpace) x).hom = RingHom.id R := by
      change ((𝟙 X : X ⟶ X).stalkMap x).hom = _
      exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_id X x)
    rw [hmap, hmod]
    exact hEflatAt
  have hf : IsFlatAt f.toLRSHom.toShHom x := (Flat.iff_flat_stalkMap f).mp inferInstance x
  have hcomp := IsFlatOverAt.comp (𝟙 X.toRingedSpace) f.toLRSHom.toShHom E x hId hf
  change IsFlatOverAt f.toLRSHom.toShHom E x
  simpa using hcomp

end AlgebraicGeometry.VectorBundleCodimensionOne

end
