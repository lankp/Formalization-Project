/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/BoundedAboveFlatComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.Tags.StacksAttribute

/-!
# A bounded above complex of flat sheaves of modules is K-flat

Let `R` be a sheaf of commutative rings on a site. No universe of the site is related to that of the
sections of `R`.

## Main results

* `DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat`: a bounded above complex of flat `R`-modules
  is K-flat.
* `DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat`: so is a flat module in one degree.
* `DCAG.SheafOfModules.KFlatResolution.hasTotal`: double complexes of `R`-modules have total
  complexes.
* `DCAG.SheafOfModules.KFlatResolution.acyclic_of_isColimit_nat`: a sequential colimit of acyclic
  complexes of `R`-modules is acyclic.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

namespace KFlatResolution

/-- Sheaves of modules on a site have the colimits indexed by a category in `Type 0`. -/
lemma hasColimitsOfSize_zero :
    HasColimitsOfSize.{0, 0} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) := by
  have : HasColimitsOfSize.{0, 0} (PresheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R).obj) :=
    inferInstance
  infer_instance

/-- Sheaves of modules on a site have sequential colimits. -/
lemma hasColimitsOfShape_nat :
    HasColimitsOfShape ℕ (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
  (hasColimitsOfSize_zero R).has_colimits_of_shape ℕ

/-- Double complexes of sheaves of modules on a site have total complexes. -/
lemma hasTotal (K : HomologicalComplex₂ (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R))
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)) : K.HasTotal (ComplexShape.up ℤ) :=
  fun _ ↦ ((hasColimitsOfSize_zero R).has_colimits_of_shape _).has_colimit _

/-- Filtered colimits of sheaves of modules on a site, indexed by a category in `Type 0`, are
exact. -/
lemma ab5OfSize_zero :
    have := hasColimitsOfSize_zero R
    AB5OfSize.{0, 0} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) := by
  have : AB5OfSize.{w, w} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
    AlgebraicGeometry.SheafOfModules.instAB5SheafOfModules _
  exact AB5OfSize_shrink _

/-- Sequential colimits of sheaves of modules on a site are exact. -/
lemma hasExactColimitsOfShape_nat :
    have := hasColimitsOfShape_nat R
    HasExactColimitsOfShape ℕ (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
  have := hasColimitsOfSize_zero R
  have := ab5OfSize_zero R
  AB5OfSize.ofShape ℕ

/-- Sheaves of modules on a site have the coproducts indexed by a type in `Type 0`. -/
lemma hasColimitsOfShape_discrete (β : Type) :
    HasColimitsOfShape (Discrete β) (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
  (hasColimitsOfSize_zero R).has_colimits_of_shape _

/-- Coproducts of sheaves of modules on a site, indexed by a type in `Type 0`, are exact. -/
lemma hasExactColimitsOfShape_discrete (β : Type) :
    have := hasColimitsOfShape_discrete R β
    HasExactColimitsOfShape (Discrete β) (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) := by
  have (α : Type) := hasColimitsOfShape_discrete R α
  have := hasColimitsOfSize_zero R
  have := ab5OfSize_zero R
  have : HasFiniteBiproducts (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : HasCoproducts.{0} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
    hasColimitsOfShape_discrete R
  have : AB4OfSize.{0} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) := AB4.of_AB5 _
  exact AB4OfSize.ofShape β

/-- The functor `X ⊗_R -` preserves sequential colimits. -/
lemma preservesColimitsOfShape_nat_sheafTensor_obj
    (X : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :
    PreservesColimitsOfShape ℕ ((Tensor.sheafTensor.{u, v, w, w, w} R).obj X) :=
  have := preservesColimits_sheafTensorObj R X
  have : PreservesColimitsOfSize.{0, 0} ((Tensor.sheafTensor.{u, v, w, w, w} R).obj X) :=
    preservesSmallestColimits_of_preservesColimits _
  inferInstance

/-- A sequential colimit of acyclic complexes of sheaves of modules on a site is acyclic. -/
lemma acyclic_of_isColimit_nat
    (E : ℕ ⥤ CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ) (s : Cocone E)
    (hs : IsColimit s) (hE : ∀ i, (E.obj i).Acyclic) : s.pt.Acyclic := by
  have := hasColimitsOfShape_nat R
  have := hasExactColimitsOfShape_nat R
  exact fun n ↦ (CochainComplex.KFlat.acyclic_colimit E hE n).of_iso
    ((colimit.isColimit E).coconePointUniqueUpToIso hs)

end KFlatResolution

variable [(Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Tensor.sheafTensor.{u, v, w, w, w} R)
      (ComplexShape.up ℤ)]

/-- A flat sheaf of modules placed in one degree is a K-flat complex. -/
theorem KFlatResolution.kFlat_single_of_isFlat
    (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R))
    (hM : IsFlat.{v, u, w, w} (O := R) M) (q : ℤ) :
    CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) q).obj M) := by
  obtain ⟨_, _⟩ := (exactFunctor_iff _).1
    ((FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor R M).1 hM)
  exact CochainComplex.KFlatBifunctor.kFlat_single_of_exact _ M q fun G hG ↦
    HomologicalComplex.Acyclic.map ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj M) hG

/-- A bounded above cochain complex of flat sheaves of modules is K-flat. -/
@[stacks 06YQ,
  stacks 06YD "ringed space case of the ringed site statement"]
theorem kFlat_of_boundedAbove_of_flat
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (K.X i)) :
    IsKFlat R K := by
  obtain ⟨b, _⟩ := hbound
  have := KFlatResolution.hasTotal R
  exact CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE _ K b
    (KFlatResolution.preservesColimitsOfShape_nat_sheafTensor_obj R)
    (KFlatResolution.acyclic_of_isColimit_nat R)
    fun q ↦ KFlatResolution.kFlat_single_of_isFlat R _ (hflat q) q

end DCAG.SheafOfModules

end
