/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjectsClauseTwoToOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Limits.CoproductOffDiagonal
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsClauseThree
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsFactorCoproduct
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsFactorFlatness
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsOrthogonality
import Preliminaries.Tags.StacksAttribute

/-!
# Sums of shifted invertible modules are invertible

Let `(C, O)` be a ringed site and `M` an object of `D(O)`. If there is a locally finite direct
product decomposition `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf and for each `n` an invertible
`O_n`-module `ℋ^n` with `M = ⨁_n ℋ^n[-n]` in `D(O)`, then `M` is an invertible object of `D(O)` for
the derived tensor product.

For the proof, tensor `M` against `N = ⨁_m (ℋ^m)^{-1}[m]`, distribute `⊗^𝐋` over
the two direct sums, kill every off-diagonal term by the orthogonality of the factors, cancel the
shifts in the diagonal terms and identify them with the factors, and sum to `⨁_n O_n = O`.

## Main results

* `...InvertibleDerived.ProductDecomposition.exists_derivedTensor_iso_of_isInvertibleModule`: the
  diagonal identification — an invertible `O_n`-module has a partner whose derived tensor product
  with it over `O`, both in degree zero, is `O_n` in degree zero.
* `...InvertibleDerived.isInvertibleObject_sigma_of_diagonalIso`: the assembly, for two families
  of modules over the factors whose diagonal terms are identified with the factors.
* `...InvertibleDerived.isInvertibleObject_of_hasInvertibleModuleDecomposition`: the statement.

The three dots abbreviate the namespace `AlgebraicGeometry.RingedSite`.

## Implementation notes

The steps are

* the distribution of `⊗^𝐋` over the two coproducts,
  `DCAG.SheafOfModules.DerivedMonoidal.sigmaDerivedTensorLeftIso` and `sigmaDerivedTensorRightIso`;
* the vanishing of the off-diagonal terms, `ProductDecomposition.isZero_derivedTensor_toOMod_of_ne`,
  read through the shifts by `DCAG.SheafOfModules.DerivedMonoidal.isZero_derivedTensorSingle_shift`;
* the collapse of the double coproduct onto its diagonal,
  `CategoryTheory.Limits.sigmaIsoOfIsZeroOffDiagonal`;
* the cancellation of the shifts in the diagonal term,
  `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorSingleShiftCancelIso`;
* the diagonal identification, which is that of the tensor product of modules, carried into `D(O)`
  by `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorSingleIso`; the modules are flat by
  `ProductDecomposition.isFlat_toOMod_of_isInvertibleModule`;
* the identification `⨁_n O_n ≅ O` of `ProductDecomposition.sigmaIsoUnit`, carried into `D(O)` by
  `DCAG.SheafOfModules.DerivedMonoidal.sigmaSingleIso`, and the identification of `O[0]` with the
  monoidal unit of `D(O)`, `DCAG.SheafOfModules.DerivedMonoidal.derivedUnitIsoSingle`;
* the second isomorphism `N ⊗^𝐋 M ≅ O` of invertibility, which comes from the first by the
  commutativity of the tensor product.

The object `⨁_n ℋ^n[-n]` is represented by the complex with `ℋ^n` in degree `n` and zero
differentials; `InvertibleDerived.iso_coproduct_zeroDifferentialComplex` identifies it with the
coproduct `∐_n ℋ^n[-n]`, since `D(O)` has direct sums and `Q` preserves them.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY) — the implication
  `(2) ⟹ (1)`.
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT) — the symmetric monoidal
  structure of `D(O)`.
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN) — invertibility in a
  monoidal category.
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K) — invertible modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite
open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod X.O)]

/-! ### The diagonal identification -/

namespace ProductDecomposition

open DCAG.SheafOfModules.RingSheafProductFactor in
/-- **An invertible module over a factor is invertible in `D(O)` up to the factor.**  An invertible
`O_n`-module `H` has a partner `H'` over the same factor with

`(H as an O-module)[0] ⊗^𝐋_O (H' as an O-module)[0] ≅ (O_n as an O-module)[0]`

in `D(O)`.

Take `H'` with `H ⊗_{O_n} H' ≅ O_n`. The tensor product over `O` is the same, and it is the derived
one, since `H` is flat over `O` by `isFlat_toOMod_of_isInvertibleModule`. -/
theorem exists_derivedTensor_iso_of_isInvertibleModule (D : ProductDecomposition X) (n : ℤ)
    (H : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (hH : DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) H) :
    ∃ H' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)),
      letI := derivedMonoidal X.O
      Nonempty (MonoidalCategory.tensorObj
        ((DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj H))
        ((DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj H')) ≅
          (DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj
            (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))))) := by
  let := SheafOfModules.monoidalCategorySheafTensor X.O
  let := SheafOfModules.monoidalCategorySheafTensor (D.factor n)
  obtain ⟨H', ⟨e⟩⟩ :=
    exists_tensorObj_iso_factorModule_of_isInvertibleModule D.presentation n H hH
  refine ⟨H', ⟨derivedTensorSingleIso.{u, d} X.O _ _
    (D.isFlat_toOMod_of_isInvertibleModule n H hH) ≪≫ ?_⟩⟩
  exact (DerivedCategory.singleFunctor (Mod X.O) 0).mapIso e

end ProductDecomposition

/-! ### The assembly -/

/-- The derived tensor product of two `ℤ`-indexed coproducts is the coproduct of the diagonal terms
if the other terms vanish. -/
def sigmaTensorSigmaIso [HasCoproducts.{u} (DerivedCategory (Mod X.O))]
    (S T : ℤ → DerivedCategory (Mod X.O))
    (hoff : letI := derivedMonoidal X.O
      ∀ n m : ℤ, m ≠ n → IsZero (MonoidalCategory.tensorObj (S n) (T m))) :
    letI := derivedMonoidal X.O
    MonoidalCategory.tensorObj (∐ S) (∐ T) ≅
      ∐ fun n : ℤ => MonoidalCategory.tensorObj (S n) (T n) :=
  letI := derivedMonoidal X.O
  sigmaDerivedTensorRightIso.{u, d} X.O (∐ T) S ≪≫
    HasColimit.isoOfNatIso
      (G := Discrete.functor fun n : ℤ => ∐ fun m : ℤ => MonoidalCategory.tensorObj (S n) (T m))
      (Discrete.natIso fun n =>
        sigmaDerivedTensorLeftIso.{u, d} X.O (S n.as) T) ≪≫
    (sigmaSigmaIso (fun _ : ℤ => ℤ)
      (fun n m => MonoidalCategory.tensorObj (S n) (T m))) ≪≫
    Sigma.whiskerEquiv
      (f := fun p : (_ : ℤ) × ℤ => MonoidalCategory.tensorObj (S p.1) (T p.2))
      (g := fun p : ℤ × ℤ => MonoidalCategory.tensorObj (S p.1) (T p.2))
      (Equiv.sigmaEquivProd ℤ ℤ) (fun _ => Iso.refl _) ≪≫
    sigmaIsoOfIsZeroOffDiagonal
      (fun n m => MonoidalCategory.tensorObj (S n) (T m)) hoff

/-- **A sum of shifted modules with invertible factors is invertible** (a step of
[Stacks, Tag 0FPY], (2) implies (1)). Let `O = ∏_n O_n` be a locally finite direct product
decomposition of the structure sheaf of a ringed site, let `L n` and `L' n` be `O_n`-modules for
each `n`, and suppose that for each `n` the `n`-th diagonal term is identified with the factor,

`(L n)[0] ⊗^𝐋_O (L' n)[0] ≅ O_n[0]`,

all three modules being read as `O`-modules along the projection `O ⟶ O_n`.  Then `⨁_n (L n)[-n]`
is an invertible object of `D(O)`, with inverse `⨁_m (L' m)[m]`. -/
theorem isInvertibleObject_sigma_of_diagonalIso (D : ProductDecomposition X)
    (L L' : (n : ℤ) → SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (hdiag : ∀ n : ℤ,
      letI := derivedMonoidal X.O
      Nonempty (MonoidalCategory.tensorObj
        ((DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj (L n)))
        ((DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj (L' n))) ≅
          (DerivedCategory.singleFunctor (Mod X.O) 0).obj ((D.toOMod n).obj
            (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))))) :
    letI : HasCoproducts.{u} (DerivedCategory (Mod X.O)) :=
      DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
    IsInvertibleObject X (∐ fun n : ℤ =>
      (DerivedCategory.singleFunctor (Mod X.O) n).obj ((D.toOMod n).obj (L n))) := by
  let := derivedMonoidal X.O
  let := derivedSymmetric X.O
  let : HasCoproducts.{u} (DerivedCategory (Mod X.O)) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  set S : ℤ → DerivedCategory (Mod X.O) := fun n =>
    (DerivedCategory.singleFunctor (Mod X.O) n).obj ((D.toOMod n).obj (L n)) with hS
  set T : ℤ → DerivedCategory (Mod X.O) := fun m =>
    (DerivedCategory.singleFunctor (Mod X.O) (-m)).obj ((D.toOMod m).obj (L' m)) with hT
  -- the off-diagonal terms vanish
  have hoff : ∀ n m : ℤ, m ≠ n → IsZero (MonoidalCategory.tensorObj (S n) (T m)) := by
    intro n m hmn
    exact isZero_derivedTensorSingle_shift.{u, d} X.O _ _ n (-m)
      (D.isZero_derivedTensor_toOMod_of_ne.{u, d} hmn (L n) (L' m))
  -- the chain of identifications
  have e : MonoidalCategory.tensorObj (∐ S) (∐ T) ≅ 𝟙_ (DerivedCategory (Mod X.O)) :=
    sigmaTensorSigmaIso.{u, d} S T hoff ≪≫ HasColimit.isoOfNatIso
        (G := Discrete.functor fun n : ℤ => (DerivedCategory.singleFunctor (Mod X.O) 0).obj
          ((D.toOMod n).obj
            (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))))
        (Discrete.natIso fun n =>
          derivedTensorSingleShiftCancelIso.{u, d} X.O
            ((D.toOMod n.as).obj (L n.as)) ((D.toOMod n.as).obj (L' n.as)) n.as ≪≫
            (hdiag n.as).some) ≪≫
      (sigmaSingleIso.{u, d} X.O (fun n : ℤ => (D.toOMod n).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))))).symm ≪≫
      (DerivedCategory.singleFunctor (Mod X.O) 0).mapIso D.sigmaIsoUnit ≪≫
      (derivedUnitIsoSingle.{u, d} X.O).symm
  exact ⟨{ inv := ∐ T
           isoLeft := e
           isoRight := BraidedCategory.braiding (∐ T) (∐ S) ≪≫ e }⟩

/-! ### The implication -/

/-- **A sum of shifted invertible modules is invertible** ([Stacks, Tag 0FPY], (2) implies (1)). Let
`(C, O)` be a ringed site and `M` an object of `D(O)`. If there is a locally finite direct product
decomposition `O = ∏_{n ∈ ℤ} O_n` of the structure sheaf and for each `n` an invertible `O_n`-module
`ℋ^n` with `M = ⨁_n ℋ^n[-n]` in `D(O)`, then `M` is an invertible object of `D(O)` for the derived
tensor product. -/
theorem isInvertibleObject_of_hasInvertibleModuleDecomposition (M : DerivedCategory (Mod X.O))
    (hM : HasInvertibleModuleDecomposition X M) : IsInvertibleObject X M := by
  let := derivedMonoidal X.O
  let : HasCoproducts.{u} (DerivedCategory (Mod X.O)) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  let : PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := Mod X.O)) := by
    let : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
        (DerivedCategory.Q (C := Mod X.O)) :=
      DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (Mod X.O) _
    exact preservesColimitsOfShape_discrete_shrink.{u} _ _
  obtain ⟨D, H, hinv, ⟨eM⟩⟩ := hM
  choose H' hH' using fun n : ℤ =>
    D.exists_derivedTensor_iso_of_isInvertibleModule.{u, d} n (H n) (hinv n)
  obtain ⟨hv⟩ := isInvertibleObject_sigma_of_diagonalIso.{u, d} D H H' hH'
  obtain ⟨eQ⟩ := iso_coproduct_zeroDifferentialComplex X D H
  refine ⟨{ inv := hv.inv
            isoLeft := MonoidalCategory.tensorIso (eM ≪≫ eQ.symm) (Iso.refl hv.inv) ≪≫ hv.isoLeft
            isoRight :=
              MonoidalCategory.tensorIso (Iso.refl hv.inv) (eM ≪≫ eQ.symm) ≪≫ hv.isoRight }⟩

end AlgebraicGeometry.RingedSite.InvertibleDerived

end
