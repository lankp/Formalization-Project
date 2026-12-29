/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeUnitTensorFactor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorUnitFactor
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# The interchange morphism at a single-degree trivialised tensor factor

Let `X` be a ringed site, let `A` be a cochain complex of `O`-modules vanishing outside a single
degree `k` and with `A^k ≅ O`, and let `I` and `N` be arbitrary cochain complexes of `O`-modules.
The interchange morphism of Stacks 0BYR

`Tot(A ⊗_O SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗_O I))`

is then an isomorphism. That is
`AlgebraicGeometry.RingedSite.tensorHomInterchange_isIso_of_unitTensorFactor`, and it is the base
case of the dévissage of Stacks 0ATN part (2) on the tensor factor — the counterpart of
`tensorHomInterchange_single_quasiIso_of_unitPower`, which is the same step for part (1), where
the single-degree complex is the source of the internal Hom instead.

The argument is componentwise, and that is what keeps it free of signs: the interchange morphism
is already a morphism of complexes, so it is an isomorphism as soon as each of its components is,
and the Koszul signs of the total complex only ever enter in commuting with differentials. Each
component is shown bijective on sections. The source is first collapsed by
`tensorTotalUnitFactorIso`, after which both sides are degree terms of internal Hom complexes,
whose sections are cochains by `SheafHomComplex.sectionsEquiv` — a plain family of components,
with no cocycle condition, so a cochain may be built from an arbitrary family. Injectivity and
surjectivity then both come from the evaluation formula
`applyHomSectionOver_interchange_collAt_inv`, which says that the comparison acts on evaluations
as the collapse applied componentwise.

## Implementation notes

The proofs are in term mode, against explicitly applied equations, rather than by rewriting. The
reason is documented at
`library/Preliminaries/ModulesOnSites/InternalHomAndFlatness/ExtensionByZeroTensor.lean`,
lines 47-58: several reducible abbreviations for the structure sheaf of rings are in circulation,
and a reducible abbreviation does not unfold at `implicit` transparency, so a goal mixing two of
them is not type-correct there and `rw` refuses to build a motive for it. Term-mode application
checks at default transparency and is unaffected.

## References

* [Stacks Project, Lemma 36.10.11 (Tag 0ATN)](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Lemma 20.49.10 (Tag 0BYR)](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Lemma 20.49.11 (Tag 0BYT)](https://stacks.math.columbia.edu/tag/0BYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]

variable {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
  (k : ℤ) (e : A.X k ≅ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  (hA : ∀ p, p ≠ k → IsZero (A.X p))

omit [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)] in
/-- **The section of `A^k` corresponding to `1` restricts to the section corresponding to `1`.**
The trivialisation is a morphism of sheaves, so it commutes with restriction, and the restriction
maps of the structure sheaf preserve `1`. -/
public lemma restrictSection_unitSection {V W : X.C} (i : W ⟶ V) :
    restrictSection X i
        (e.inv.val.app (op V) (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op V))) =
      e.inv.val.app (op W) (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)) :=
  (restrictSection_natural X e.inv i
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op V))).trans
    (congrArg (fun z => e.inv.val.app (op W) z)
      (map_one (RingCat.Hom.hom ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map i.op))))

end AlgebraicGeometry.RingedSite

end
