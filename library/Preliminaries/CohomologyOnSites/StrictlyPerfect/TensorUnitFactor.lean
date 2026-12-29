/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/TensorUnitFactor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.DerivedCategories.ReindexCochainComplex
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Tensoring with a complex concentrated in one degree and trivialised there

Let `X` be a ringed site, let `A` be a cochain complex of `O`-modules which vanishes outside the
single degree `k` and whose term there is isomorphic to the structure sheaf, and let `Y` be any
cochain complex of `O`-modules. In each total degree `n` the total tensor complex
`Tot(A ⊗_O Y)` is then just `Y^{n - k}`:

`(Tot(A ⊗_O Y))^n ≅ Y^{n - k}`

That is `AlgebraicGeometry.RingedSite.tensorTotalUnitFactorIso`, and it is the tensor-side
analogue of `AlgebraicGeometry.RingedSite.homUnitEvaluationIso`, which collapses the internal
Hom complex out of such an `A` and from which the single-degree base case of Stacks 0ATN part (1)
was built. This file supplies what the corresponding base case of part (2) needs, where the
complex concentrated in one degree is the tensor factor rather than the source of the internal
Hom.

The statement is **degreewise only, and deliberately so.** The morphism it is used on — the
interchange morphism of Stacks 0BYR — is already a morphism of complexes, so showing it is an
isomorphism needs only that each of its components is one, and the Koszul sign that makes the
chain-level collapse awkward never has to be computed.

Degreewise the total complex is the coproduct of the `A^p ⊗_O Y^q` over `p + q = n`, and all of
its terms but the one with `p = k` vanish, because tensoring with a zero module gives zero. So
the inclusion of that one term is an isomorphism, which is
`AlgebraicGeometry.RingedSite.isIso_ιTotal_of_unitFactor`; composing with the trivialisation of
`A^k` and the left unit constraint `O ⊗_O Y^q ≅ Y^q` gives the collapse.

The **left** unit constraint `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft` is used, not
the right one together with a braiding, because the surviving summand is `A^k ⊗_O Y^q` with the
trivialised factor on the left, and because only the left constraint has a description on local
sections — which is what the consumer of this collapse needs.

## References

* [Stacks Project, Lemma 36.10.11 (Tag 0ATN)](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Lemma 20.49.10 (Tag 0BYR)](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Section 20.48 (Tag 06YM)](https://stacks.math.columbia.edu/tag/06YM)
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

variable {A Y : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- **The inclusion of a single possibly-nonzero term of a colimit cofan is an isomorphism.**
The inverse is the morphism out of the colimit which is the identity on that term and zero on
the others, which are zero objects. -/
private theorem isIso_cofan_inj_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} {F : ι → C} (c : Cofan F) (hc : IsColimit c) (j : ι)
    (hz : ∀ i, i ≠ j → IsZero (F i)) : IsIso (c.inj j) := by
  classical
  let f (i : ι) : F i ⟶ F j := if h : i = j then eqToHom (congrArg F h) else 0
  refine ⟨⟨Cofan.IsColimit.desc hc f, ?_, ?_⟩⟩
  · rw [Cofan.IsColimit.fac]
    simp [f]
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    rw [← Category.assoc, Cofan.IsColimit.fac]
    by_cases hi : i = j
    · subst i; simp [f]
    · exact (hz i hi).eq_of_src _ _

/-- The inclusion of the summand `(a, b)` of `Tot(K ⊗_O L)` in total degree `n` is an isomorphism
if all the summands `(p, q)` with `p ≠ a` are zero. -/
private theorem isIso_ιTotal_of_isZero_of_ne {K L : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ} (a b n : ℤ) (h : a + b = n)
    (hz : ∀ p q, p + q = n → p ≠ a → IsZero (((sheafTensor.{u, u, u, u, u} X.O).obj (K.X p)).obj
      (L.X q))) :
    IsIso ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O K L).ιTotal
      (ComplexShape.up ℤ) a b n h) := by
  refine isIso_cofan_inj_of_isZero _
    ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O K L).toGradedObject.isColimitCofanMapObj
      _ n) _ ?_
  rintro ⟨⟨p, q⟩, hpq⟩ hb
  refine hz p q hpq ?_
  rintro rfl
  obtain rfl : q = b := by
    have hs : p + q = n := hpq
    omega
  exact hb rfl

/-! ### The unit as the second tensor factor -/

section Right

variable {Z : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- **The summand of the total tensor complex at a single-degree second factor exhausts it.**
If `Z` vanishes outside degree `k`, then in total degree `n` the only possibly-nonzero summand of
`Tot(Y ⊗_O Z)` is the one of bidegree `(-k + n, k)`, so its inclusion is an isomorphism. This is
the companion of `isIso_ιTotal_of_unitFactor` with the single-degree complex in the other tensor
variable. -/
theorem isIso_ιTotal_of_unitFactorRight (k n : ℤ) (hZ : ∀ q, q ≠ k → IsZero (Z.X q)) :
    IsIso ((DCAG.SheafOfModules.Tensor.tensorBicomplex X.O Y Z).ιTotal (ComplexShape.up ℤ)
      (-k + n) k n (by simp)) :=
  isIso_ιTotal_of_isZero_of_ne X _ _ n _ fun p q hpq hp =>
    ((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X p)).map_isZero (hZ q (by omega))

/-- The trivialisation of the surviving tensor factor, as an isomorphism
`Y^{-k+n} ≅ Y^{-k+n} ⊗_O Z^k`: the right unit constraint followed by the trivialisation of
`Z^k`. -/
def unitFactorRightIso (k : ℤ)
    (e : Z.X k ≅ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (n : ℤ) :
    Y.X (-k + n) ≅ ((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X (-k + n))).obj (Z.X k) :=
  (sheafTensorUnitIsoRight.{u, u, u} X.O (Y.X (-k + n))).symm ≪≫
    (((sheafTensor.{u, u, u, u, u} X.O).obj (Y.X (-k + n))).mapIso e).symm

end Right

end AlgebraicGeometry.RingedSite

end
