/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TermwiseSplitShortExact.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/InternalHomTermwiseSplit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# The internal Hom complex of a termwise split short exact sequence

Let `(C, O)` be a ringed site, `B` a complex of `O`-modules and `E₁ ⟶ E₂ ⟶ E₃` a short complex of
complexes of `O`-modules that splits in every degree. Then

`SheafHom(E₃, B) ⟶ SheafHom(E₂, B) ⟶ SheafHom(E₁, B)`

splits in every degree; in particular it is short exact.

## Main definitions

* `AlgebraicGeometry.RingedSite.internalHomShortComplex`: the short complex of internal Hom
  complexes.
* `AlgebraicGeometry.RingedSite.internalHomTermwiseSplitting`: its splitting in each degree.

## Main results

* `AlgebraicGeometry.RingedSite.internalHomShortComplex_shortExact`: it is short exact.

## References

* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor

universe m u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  (S : ShortComplex (CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ))
  (B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)

/-- The short complex `SheafHom(E₃, B) ⟶ SheafHom(E₂, B) ⟶ SheafHom(E₁, B)` of a short complex
`E₁ ⟶ E₂ ⟶ E₃`. -/
@[reducible]
def internalHomShortComplex :
    ShortComplex (CochainComplex (SheafOfModules.{max u v m} (ringSheaf X.O)) ℤ) :=
  ShortComplex.mk (homMap X S.g (𝟙 B)) (homMap X S.f (𝟙 B)) <| by
    rw [homMap_comp, S.zero]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ homDegreeMap_zero_left X _ n

/-- The splitting of `internalHomShortComplex` in degree `n`: precomposition with the splittings of
`E₁ ⟶ E₂ ⟶ E₃`. -/
def internalHomTermwiseSplitting
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval _ _ p)).Splitting) (n : ℤ) :
    ((internalHomShortComplex X S B).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := homDegreeMap X (fun p ↦ show S.X₃.X p ⟶ S.X₂.X p from (σ p).s) (fun q ↦ 𝟙 (B.X q)) n
  s := homDegreeMap X (fun p ↦ show S.X₂.X p ⟶ S.X₁.X p from (σ p).r) (fun q ↦ 𝟙 (B.X q)) n
  f_r := (homDegreeMap_comp X _ _ _ _ n).trans <| (homDegreeMap_congr X
    (fun p ↦ (σ p).s_g) (fun q ↦ Category.comp_id _) n).trans (homDegreeMap_id X n)
  s_g := (homDegreeMap_comp X _ _ _ _ n).trans <| (homDegreeMap_congr X
    (fun p ↦ (σ p).f_r) (fun q ↦ Category.comp_id _) n).trans (homDegreeMap_id X n)
  id := by
    refine (congrArg₂ (· + ·) (homDegreeMap_comp X _ _ _ _ n)
      (homDegreeMap_comp X _ _ _ _ n)).trans <| (homDegreeMap_add_left X _ _ _ n).symm.trans <|
        (homDegreeMap_congr X (fun p ↦ ?_) (fun q ↦ Category.comp_id _) n).trans
          (homDegreeMap_id X n)
    exact (add_comm _ _).trans (σ p).id

/-- `internalHomShortComplex` is short exact if `E₁ ⟶ E₂ ⟶ E₃` splits in every degree. -/
theorem internalHomShortComplex_shortExact
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval _ _ p)).Splitting) :
    (internalHomShortComplex X S B).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n ↦ (internalHomTermwiseSplitting X S B σ n).shortExact

end AlgebraicGeometry.RingedSite

end
