/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/LocalPureTensorSections.lean and
LocalPureTensorSectionsOfTensorComplex.lean in the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.ModulesOnSites.Sheaf.CoproductSheafification
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Sections of a total tensor product are locally finite sums of sections `a ⊗ b`

Let `(C, O)` be a ringed site and let `A`, `B` be complexes of `O`-modules. Every section of
`Tot(A ⊗_O B)^n` is, on a covering sieve, a finite sum `∑ⱼ aⱼ ⊗ bⱼ` with sections `aⱼ` of `A^(tⱼ)`
and `bⱼ` of `B^(rⱼ)`, where `tⱼ + rⱼ = n`.

## Main definitions

* `HomologicalComplex.isColimitCofanιMapBifunctor`: the term of degree `n` of `Tot(F(K₁, K₂))` is
  the coproduct of the objects `F(K₁^t, K₂^r)` with `t + r = n`.

## Main results

* `DCAG.SheafOfModules.CoproductSheafification.exists_finset_eq_sum_inj`: an element of a coproduct
  of modules is a finite sum of elements of the summands.
* `AlgebraicGeometry.RingedSite.exists_sum_tmul_tensorTotalPresheaf`: the sections of the total
  complex of presheaf tensor products are finite sums `∑ⱼ aⱼ ⊗ bⱼ`.
* `AlgebraicGeometry.RingedSite.exists_sieve_sum_tensorTotalSection`,
  `AlgebraicGeometry.RingedSite.exists_sieve_sum_tensorComplexSection`: the statement for the two
  constructions `tensorTotal` and `tensorComplex` of `Tot(A ⊗_O B)`.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite DirectSum HomologicalComplex
open DCAG.SheafOfModules.Tensor

namespace DCAG.SheafOfModules.CoproductSheafification

universe v u u'

variable {A : Type u} [Ring A] {I : Type v} {Z : I → ModuleCat.{max v u'} A}

/-- An element of a coproduct of modules is a finite sum of elements of the summands. -/
theorem exists_finset_eq_sum_inj {c : Cofan Z} (hc : IsColimit c) (t : c.pt) :
    ∃ (S : Finset I) (y : ∀ i, Z i), t = S.sum (fun i ↦ (c.inj i).hom (y i)) := by
  classical
  let e : c.pt ≅ ModuleCat.of A (⨁ i, Z i) :=
    hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit Z)
  have hinj (j : I) (y : Z j) : (c.inj j).hom y = e.inv.hom (DirectSum.lof A I (fun i ↦ Z i) j y) :=
    congrArg (fun f : Z j ⟶ c.pt ↦ f.hom y) ((Iso.eq_comp_inv e).mpr
      (hc.comp_coconePointUniqueUpToIso_hom (ModuleCat.coproductCoconeIsColimit Z) ⟨j⟩))
  refine ⟨(e.hom.hom t).support, fun i ↦ e.hom.hom t i, ?_⟩
  calc t = e.inv.hom (e.hom.hom t) := (congrArg (fun f : c.pt ⟶ c.pt ↦ f.hom t) e.hom_inv_id).symm
    _ = e.inv.hom ((e.hom.hom t).support.sum
          (fun i ↦ DirectSum.lof A I (fun k ↦ Z k) i (e.hom.hom t i))) :=
        congrArg _ DFinsupp.sum_single.symm
    _ = _ := (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ (hinj i _).symm)

end DCAG.SheafOfModules.CoproductSheafification

namespace HomologicalComplex

universe w₁ w₂ w₃ w₄ w₅ w₆

variable {C₁ : Type w₁} [Category.{w₂} C₁] {C₂ : Type w₃} [Category.{w₄} C₂]
  {D : Type w₅} [Category.{w₆} D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D)
  [F.PreservesZeroMorphisms] [∀ Y, (F.obj Y).PreservesZeroMorphisms]
  [HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] (n : ℤ)

/-- The term of degree `n` of the total complex of `F(K₁, K₂)` is the coproduct of the objects
`F(K₁^t, K₂^r)` with `t + r = n`. -/
def isColimitCofanιMapBifunctor :
    IsColimit (Cofan.mk ((mapBifunctor K₁ K₂ F (ComplexShape.up ℤ)).X n)
      (fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n} ↦
        ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) ij.1.1 ij.1.2 n (by simpa using ij.2))) := by
  refine Cofan.IsColimit.mk _
    (fun s ↦ mapBifunctorDesc (fun i j h ↦ s.inj ⟨(i, j), by simpa using h⟩))
    (fun s ij ↦ ι_mapBifunctorDesc _ ij.1.1 ij.1.2 (by simpa using ij.2))
    (fun s m hm ↦ mapBifunctor.hom_ext fun i j h ↦ ?_)
  rw [ι_mapBifunctorDesc]
  exact hm ⟨(i, j), by simpa using h⟩

end HomologicalComplex

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ) (W : X.C)

/-- The inclusion of `A^t(W) ⊗ B^r(W)` into the sections over `W` of the total complex of presheaf
tensor products. -/
abbrev ιTensorTotalPresheafSections (t r : ℤ) (h : t + r = n) :
    (tensorTotalPresheafTerm X A B t r).obj (op W) ⟶
      ((tensorTotalPresheaf X A B).X n).obj (op W) :=
  (PresheafOfModules.evaluation (ringSheaf X.O).obj (op W)).map (ιTensorTotalPresheaf X A B t r n h)

/-- The sections over `W` of the total complex of presheaf tensor products are, in degree `n`, the
coproduct of the modules `A^t(W) ⊗ B^r(W)` with `t + r = n`. -/
def isColimitCofanTensorTotalPresheafSections :
    IsColimit (Cofan.mk (((tensorTotalPresheaf X A B).X n).obj (op W))
      (fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n} ↦
        ιTensorTotalPresheafSections X A B n W ij.1.1 ij.1.2 ij.2)) :=
  isColimitCofanMkObjOfIsColimit (PresheafOfModules.evaluation (ringSheaf X.O).obj (op W)) _ _
    (isColimitCofanιMapBifunctor (underlyingPresheafComplex X A) (underlyingPresheafComplex X B)
      (curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)) n)

/-- Every section over `W` of the total complex of presheaf tensor products is a finite sum
`∑ⱼ aⱼ ⊗ bⱼ`. -/
theorem exists_sum_tmul_tensorTotalPresheaf (u : ((tensorTotalPresheaf X A B).X n).obj (op W)) :
    ∃ (κ : Type) (_ : Fintype κ) (t r : κ → ℤ) (h : ∀ j, t j + r j = n)
      (a : ∀ j, (A.X (t j)).val.obj (op W)) (b : ∀ j, (B.X (r j)).val.obj (op W)),
      u = ∑ j, (ιTensorTotalPresheafSections X A B n W (t j) (r j) (h j)).hom
        (a j ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] b j) := by
  classical
  obtain ⟨S, y, hy⟩ := DCAG.SheafOfModules.CoproductSheafification.exists_finset_eq_sum_inj
    (isColimitCofanTensorTotalPresheafSections X A B n W) u
  choose m a b hab using fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n} ↦
    TensorProduct.exists_sum_tmul_eq (y ij)
  refine ⟨(ij : {x // x ∈ S}) × Fin (m ij.1), inferInstance, fun j ↦ j.1.1.1.1, fun j ↦ j.1.1.1.2,
    fun j ↦ j.1.1.2, fun j ↦ a j.1.1 j.2, fun j ↦ b j.1.1 j.2, ?_⟩
  rw [Fintype.sum_sigma, hy, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun ij _ ↦
    (congrArg (ιTensorTotalPresheafSections X A B n W ij.1.1.1 ij.1.1.2 ij.1.2).hom (hab ij)).trans
      (map_sum (ιTensorTotalPresheafSections X A B n W ij.1.1.1 ij.1.1.2 ij.1.2).hom _ Finset.univ)

/-- Every section of `Tot(A ⊗_O B)^n` is, on a covering sieve, a finite sum `∑ⱼ aⱼ ⊗ bⱼ`. -/
theorem exists_sieve_sum_tensorTotalSection (U : X.C)
    (s : ((tensorTotal X A B).X n).val.obj (op U)) :
    ∃ T : Sieve U, T ∈ X.J U ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ U), T.arrows g →
      ∃ (κ : Type) (_ : Fintype κ) (t r : κ → ℤ) (h : ∀ j, t j + r j = n)
        (a : ∀ j, (A.X (t j)).val.obj (op W)) (b : ∀ j, (B.X (r j)).val.obj (op W)),
        ((tensorTotal X A B).X n).val.map g.op s =
          ∑ j, tensorTotalSectionAt X A B W (t j) (r j) n (h j) (a j) (b j) := by
  refine ⟨_, (PresheafOfModules.isLocallySurjective_sheafificationAdjunction_unit_app
    (𝟙 (ringSheaf X.O).obj) ((tensorTotalPresheaf X A B).X n)).imageSieve_mem s, ?_⟩
  rintro W g ⟨u, hu⟩
  obtain ⟨κ, hκ, t, r, h, a, b, hab⟩ := exists_sum_tmul_tensorTotalPresheaf X A B n W u
  refine ⟨κ, hκ, t, r, h, a, b, hu.symm.trans ?_⟩
  rw [hab]
  exact map_sum (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf X.O).obj)).unit.app
    ((tensorTotalPresheaf X A B).X n)).app (op W)).hom _ Finset.univ

/-- Every section of `Tot(A ⊗_O B)^n` is, on a covering sieve, a finite sum `∑ⱼ aⱼ ⊗ bⱼ`. -/
theorem exists_sieve_sum_tensorComplexSection
    [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(sheafTensor.{u, u, u} X.O).Additive] [∀ M, ((sheafTensor.{u, u, u} X.O).obj M).Additive]
    [∀ (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] (U : X.C)
    (s : ((((tensorComplex X.O).obj A).obj B).X n).val.obj (op U)) :
    ∃ T : Sieve U, T ∈ X.J U ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ U), T.arrows g →
      ∃ (κ : Type) (_ : Fintype κ) (t r : κ → ℤ) (h : ∀ j, t j + r j = n)
        (a : ∀ j, (A.X (t j)).val.obj (op W)) (b : ∀ j, (B.X (r j)).val.obj (op W)),
        ((((tensorComplex X.O).obj A).obj B).X n).val.map g.op s =
          ∑ j, tensorComplexSection X (t j) (r j) n (h j) (a j) (b j) := by
  let e := (HomologicalComplex.eval _ _ n).mapIso (tensorTotalIsoTensorComplex X A B).symm
  obtain ⟨T, hT, hs⟩ := exists_sieve_sum_tensorTotalSection X A B n U (e.hom.val.app (op U) s)
  refine ⟨T, hT, fun W g hg ↦ ?_⟩
  obtain ⟨κ, hκ, t, r, h, a, b, hsum⟩ := hs g hg
  refine ⟨κ, hκ, t, r, h, a, b, (bijective_val_app_of_iso X e (op W)).injective ?_⟩
  refine (PresheafOfModules.naturality_apply e.hom.val g.op s).trans (hsum.trans ?_)
  exact (Finset.sum_congr rfl fun j _ ↦
    (tensorTotalIsoTensorComplex_inv_tensorComplexSection X A B W (t j) (r j) n (h j)
      (a j) (b j)).symm).trans (map_sum (e.hom.val.app (op W)).hom _ _).symm

end AlgebraicGeometry.RingedSite

end
