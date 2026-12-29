/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.EffectiveCartier
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOfModules.PullbackTensor.Basic
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The normal sheaf of an effective Cartier divisor

Let `S` be a scheme and `D ⊆ S` an effective Cartier divisor, so that the ideal sheaf `ℐ_D`
is an invertible `𝒪_S`-module and `𝒪_S(D) = SheafHom(ℐ_D, 𝒪_S)`. Tag 0B3P asserts that the
conormal sheaf of `D` in `S` is `ℐ_D|_D = 𝒪_S(-D)|_D` and that the normal sheaf is
`𝒪_S(D)|_D`.

The conormal sheaf of an immersion `i : Z ⟶ X` is, by Tag 01R2, the pullback along the
closed immersion `i.liftCoborder : Z ⟶ i.coborderRange` of the ideal sheaf of that closed
immersion; the normal sheaf is its dual. The conormal clause of Tag 0B3P is therefore the
independence of that construction from the open through which the immersion factors, which
for a *closed* immersion is proved here in full: the open is the whole target and its open
immersion is an isomorphism, so `DCAG.ClosedImmersion.pullbackIdealSheafIso` applies. The
normal clause is the further statement that the dual commutes with the pullback of an
invertible module sheaf, which is Tag 01CD at one pair; that tag is now available outright
(`DCAG.RingedSpace.isIso_comparison`), so the normal clause too is proved here with no
hypothesis.

## Main definitions

* `DCAG.SheafOfModules.internalHomIsoLeft`, `DCAG.SheafOfModules.sheafHomIsoLeft` and
  `DCAG.SheafOfModules.dualSheafIso`: the sheaf-hom, and in particular the dual, of a
  sheaf of modules transports along an isomorphism of its first argument.
* `DCAG.Divisors.normalSheaf`: the normal sheaf of an immersion, the dual of its conormal
  sheaf.

## Main results

* `DCAG.Divisors.coborderRange_eq_top` and `DCAG.Divisors.isIso_coborderRange_ι`: for a
  closed immersion the canonical open through which Tag 01R2 factors it is the whole target,
  and the open immersion of that open is an isomorphism. This is the geometric half of
  Tag 01R3 (1) in the case of a closed immersion.

## Implementation notes

**The conormal clause.** `DCAG.Divisors.coborderRange_eq_top` says the canonical open of
Tag 01R2 is the whole target when the immersion is closed, so its open immersion is an
isomorphism of schemes, hence of ringed spaces. The transport of the ideal sheaf and of the
pullback along such an isomorphism is
`library/Preliminaries/SheavesOnSpaces/PullbackPseudofunctor/Basic.lean`, and nothing else is
needed: the sheaf `𝒪_X(-D)` of Tag 01WX *is* the ideal sheaf, so the right-hand side states
both of Tag 0B3P's descriptions of the conormal sheaf at once.

**The normal clause, and what is unconditional in it.** The dual transports along an
isomorphism of its argument, and the dual of `f^* ℐ_D` is identified with the pullback
`f^* (ℐ_D^∨)` by the two being tensor inverses of one and the same invertible module sheaf.
The first is new: the internal hom of Tag 03EM is contravariantly functorial in its first
argument by `DCAG.PresheafOfModules.InternalHom.internalHomFunctor`, and
`DCAG.SheafOfModules.sheafHom` has that presheaf as its underlying presheaf, so the
transport is obtained by packaging the image of an isomorphism under that functor as a
morphism of sheaves of modules. The second is `DCAG.SheafOfModules.isoOfTensorIsoUnit`,
which reads off the autoequivalence that invertibility provides and is therefore determined
by the two pairings, not an arbitrary isomorphism of the two sheaves. That `f^* ℐ_D` *is*
invertible, and that its dual is one of the two tensor inverses, are not hypotheses either:
the first is Tag 0B8K (2) ⟹ (1) applied to the pairing
(`DCAG.SheafOfModules.isInvertible_of_tensorIsoUnit`) and the second is the evaluation
pairing of `library/Preliminaries/SheavesOfModules/InvertibleDual/Evaluation.lean`, which is an
isomorphism for an invertible module sheaf on a scheme.

**Tag 01CD, which used to be the one hypothesis.** `DCAG.RingedSpace.PullbackStalkFormula`
for the closed immersion of `D` — that is Tag 0098 for `modulePullback` at universe `u` — was
carried here as a named hypothesis for as long as it was unproved. It is now a theorem,
`DCAG.RingedSpace.pullbackStalkFormula`, so Tag 01CD is available outright as
`DCAG.RingedSpace.isIso_comparison`, and that is what turns the evaluation pairing of `ℐ_D`
into the pairing of `f^* (ℐ_D^∨)` against `f^* ℐ_D` through
`DCAG.RingedSpace.tensorIsoUnitPullback`. `dualPullbackIsoOfPullbackStalkFormula` keeps the
predicate as an explicit argument, because it is the general statement for an arbitrary
morphism of ringed spaces with local stalks; `normalSheafIsoInvertibleSheaf` supplies it.

**Which `IsInvertible`.** `DCAG.SheafOfModules.IsInvertible` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorInvertible.lean`, which is
the class in
which Tags 0B8K and 0B8M are stated and the one the evaluation pairing and the tensor-inverse
uniqueness used below are stated for. The statement of `normalSheafIsoInvertibleSheaf` names
neither copy: its only occurrence of either is the statement's own
`[IsEffectiveCartierDivisor D]` binder, which is stated in terms of
`AlgebraicGeometry.SheafOfModules.IsInvertible`. Inside the proof the witness is moved across
by `DCAG.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible`, the
canonical bridge, because the evaluation pairing of `ℐ_D` on `X` is now needed and that is
stated for the other copy.

**Naming.** `DCAG.Divisors.normalSheaf` is stated for an arbitrary immersion, as the
Stacks Project states it, rather than only for an effective Cartier divisor. Its conormal
argument is written out rather than abbreviated, and so is `𝒪_X(D)` in the statement of
`normalSheafIsoInvertibleSheaf`; both do have names, in modules this one does not import.
The conormal sheaf of Tag 01R2 is `DCAG.Conormal.conormalSheaf` of
`library/SchemeTheory/MorphismsOfSchemes/ConormalComparison/IdealSheafComparison.lean`, where that
tag's
construction clause is registered, and it is the same construction written out here; `𝒪_X(D)` is
`DCAG.Divisors.invertibleSheaf` of
`library/SchemeTheory/Divisors/InvertibleSheaf.lean`, where part (1) of Tag 01WX is
registered, and again the same term.

## References

* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite RingedSpaceModuleAdjunction
open DCAG.PresheafOfModules.InternalHom
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))

/-- The internal hom presheaf of Tag 03EM transports along an isomorphism of its first
argument: it is the image of that isomorphism under the contravariant functoriality
`internalHomFunctor` in the first variable. -/
noncomputable def internalHomIsoLeft
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (e : F ≅ F') :
    internalHom 𝒪 F.val G.val ≅ internalHom 𝒪 F'.val G.val :=
  ((internalHomFunctor 𝒪 G.val).mapIso
    ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).mapIso
      e.symm)).unop

/-- The sheaf-hom transports along an isomorphism of its first argument. -/
noncomputable def sheafHomIsoLeft
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (e : F ≅ F') :
    sheafHom 𝒪 h𝒪 F G ≅ sheafHom 𝒪 h𝒪 F' G where
  hom := { val := (internalHomIsoLeft 𝒪 h𝒪 G e).hom }
  inv := { val := (internalHomIsoLeft 𝒪 h𝒪 G e).inv }
  hom_inv_id := SheafOfModules.Hom.ext (internalHomIsoLeft 𝒪 h𝒪 G e).hom_inv_id
  inv_hom_id := SheafOfModules.Hom.ext (internalHomIsoLeft 𝒪 h𝒪 G e).inv_hom_id

/-- The dual of a sheaf of modules transports along an isomorphism. -/
noncomputable def dualSheafIso
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)} (e : F ≅ F') :
    dualSheaf 𝒪 h𝒪 F ≅ dualSheaf 𝒪 h𝒪 F' :=
  sheafHomIsoLeft 𝒪 h𝒪 _ e

end DCAG.SheafOfModules

namespace DCAG.Divisors

/-- The canonical open through which an immersion factors as a closed immersion is the whole
target, when the immersion is already closed. -/
alias coborderRange_eq_top := DCAG.Conormal.coborderRange_eq_top

/-- For a closed immersion the open immersion of `Scheme.Hom.coborderRange` is an
isomorphism, so the closed-immersion factorization of Tag 01R2 is the immersion itself up to
that isomorphism. -/
instance isIso_coborderRange_ι {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    IsIso i.coborderRange.ι := by
  rw [coborderRange_eq_top i, ← Scheme.topIso_hom]
  infer_instance

/-- **The normal sheaf of an immersion** `i : Z ⟶ X`: the dual of the conormal sheaf
`𝒞_{Z/X}`, which by Tag 01R2 is the pullback along `i.liftCoborder` of the ideal sheaf of
that closed immersion. -/
noncomputable abbrev normalSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    SheafOfModules.{u} (structureSheafRing Z.toRingedSpace) :=
  DCAG.SheafOfModules.dualSheaf Z.sheaf.obj (structureSheafRing Z.toRingedSpace).property
    ((modulePullback i.liftCoborder.toLRSHom.toShHom).obj
      (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom))

end DCAG.Divisors

end
