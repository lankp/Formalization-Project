/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionsOfSize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.Tags.StacksAttribute

/-!
# K-flat resolutions on a ringed site

Let `R` be a sheaf of commutative rings on a site. Every complex of `R`-modules has a termwise
surjective quasi-isomorphism from a K-flat complex with flat terms, the colimit of a sequence of
bounded above complexes of flat modules. No universe of the site is related to that of the sections
of `R`.

## Main results

* `DCAG.SheafOfModules.KFlatResolution.exists_resolution_colimit`: the resolution as a sequential
  colimit.
* `DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution`: the resolution, K-flat with flat
  terms.
* `DCAG.SheafOfModules.exists_kFlat_quasiIso`: a quasi-isomorphism from a K-flat complex.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 077J](https://stacks.math.columbia.edu/tag/077J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

universe v u w

namespace DCAG.SheafOfModules

namespace KFlatResolution

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

/-- The terms of a sequential colimit of complexes of flat sheaves of modules are flat. -/
theorem isFlat_colimit_X
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
    (hflat : ∀ (n : ℕ) (i : ℤ), IsFlat.{v, u, w, w} (O := R) ((D.obj n).X i)) (i : ℤ) :
    have := hasColimitsOfShape_nat R
    IsFlat.{v, u, w, w} (O := R) ((colimit D).X i) := by
  have := hasColimitsOfShape_nat R
  have := hasExactColimitsOfShape_nat R
  exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso R
    (preservesColimitIso (HomologicalComplex.eval _ (ComplexShape.up ℤ) i) D).symm
    (FlatCoproduct.isFlat_colimit_ofSize R (D ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
      fun n ↦ hflat n i)

/-- Every complex of sheaves of modules has a termwise surjective quasi-isomorphism from the colimit
of a sequence of bounded above complexes of flat modules. -/
theorem exists_resolution_colimit
    (G : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ) :
    have := hasColimitsOfShape_nat R
    ∃ (D : ℕ ⥤ CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
      (f : colimit D ⟶ G),
      (∀ n : ℕ, ∃ b : ℤ, (D.obj n).IsStrictlyLE b) ∧
      (∀ (n : ℕ) (i : ℤ), IsFlat.{v, u, w, w} (O := R) ((D.obj n).X i)) ∧
      QuasiIso f ∧ ∀ i : ℤ, Epi (f.f i) := by
  have := hasColimitsOfShape_nat R
  have := hasExactColimitsOfShape_nat R
  let P : ObjectProperty (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
    fun X ↦ IsFlat.{v, u, w, w} (O := R) X
  have : P.ContainsZero := FlatCoproduct.containsZero_isFlat_ofSize R
  obtain ⟨Q, q, g, hq, hepi, hle, hflat, -, hg⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE P
      (fun X Y hX hY ↦ FlatCoproduct.isFlat_biprod_ofSize R X Y hX hY)
      (fun X ↦ have ⟨N, p, hN, hp⟩ := FlatCover.exists_epi_from_isFlat_ofSize R X
        ⟨N, hN, p, hp⟩) G
  let s : Cocone (Functor.ofSequence g) := Cocone.mk G
    (NatTrans.ofSequence (fun n ↦ q n ≫ G.ιTruncLE (n : ℤ)) fun n ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hg n).trans (Category.comp_id _).symm)
  have hs (n : ℕ) : colimit.ι (Functor.ofSequence g) n ≫ colimit.desc _ s =
      q n ≫ G.ιTruncLE (n : ℤ) := colimit.ι_desc s n
  have hepi' (i : ℤ) : Epi ((colimit.desc _ s).f i) := by
    have := hepi (i.toNat + 1) i
    have := G.epi_ιTruncLE_f_of_lt ((i.toNat + 1 : ℕ) : ℤ) i (by lia)
    have h := congrArg (HomologicalComplex.Hom.f · i) (hs (i.toNat + 1))
    simp only [HomologicalComplex.comp_f] at h
    have h' := epi_comp ((q (i.toNat + 1)).f i) ((G.ιTruncLE ((i.toNat + 1 : ℕ) : ℤ)).f i)
    exact epi_of_epi_fac (h := (q (i.toNat + 1)).f i ≫ (G.ιTruncLE _).f i) h
  exact ⟨_, colimit.desc _ s, fun n ↦ ⟨n, hle n⟩, hflat,
    DCAG.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE q hq
      (colimit.isColimit _) _ hs, hepi'⟩

variable [(Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Tensor.sheafTensor.{u, v, w, w, w} R)
      (ComplexShape.up ℤ)]

/-- A sequential colimit of bounded above complexes of flat sheaves of modules is K-flat. -/
theorem kFlat_colimit_of_isStrictlyLE_of_isFlat
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
    (hLE : ∀ n : ℕ, ∃ b : ℤ, (D.obj n).IsStrictlyLE b)
    (hflat : ∀ (n : ℕ) (i : ℤ), IsFlat.{v, u, w, w} (O := R) ((D.obj n).X i)) :
    have := hasColimitsOfShape_nat R
    CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) (colimit D) := by
  have := hasColimitsOfShape_nat R
  have := hasTotal R
  exact CochainComplex.KFlatBifunctor.kFlat_of_isColimit _ (colimit.cocone D)
    (colimit.isColimit _) (preservesColimitsOfShape_nat_sheafTensor_obj R)
    (acyclic_of_isColimit_nat R) fun n ↦ kFlat_of_boundedAbove_of_flat R _ (hLE n) (hflat n)

/-- Every complex of sheaves of modules on a ringed site has a termwise surjective
quasi-isomorphism from a K-flat complex with flat terms. -/
@[stacks 06YS]
theorem exists_kFlatResolution
    (G : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ) :
    ∃ (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ) (f : K ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) K ∧
      (∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (K.X i)) ∧
      QuasiIso f ∧ ∀ i : ℤ, Epi (f.f i) := by
  have := hasColimitsOfShape_nat R
  obtain ⟨D, f, hLE, hflat, hf, hepi⟩ := exists_resolution_colimit R G
  exact ⟨colimit D, f, kFlat_colimit_of_isStrictlyLE_of_isFlat R D hLE hflat,
    isFlat_colimit_X R D hflat, hf, hepi⟩

end KFlatResolution

/-- Every complex of sheaves of modules on a ringed site has a quasi-isomorphism from a K-flat
complex. -/
theorem exists_kFlat_quasiIso (X : AlgebraicGeometry.RingedSite.{u, v, w})
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
    [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
    [∀ (K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} X.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K L (Tensor.sheafTensor.{u, v, w, w, w} X.O)
        (ComplexShape.up ℤ)]
    (G : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf X.O)) ℤ) :
    ∃ (P : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf X.O)) ℤ) (p : P ⟶ G),
      IsKFlat X.O P ∧ QuasiIso p := by
  obtain ⟨K, f, hK, -, hf, -⟩ := KFlatResolution.exists_kFlatResolution X.O G
  exact ⟨K, f, hK, hf⟩

end DCAG.SheafOfModules

end
