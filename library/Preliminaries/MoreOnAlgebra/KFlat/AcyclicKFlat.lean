/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/AcyclicKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatInBothVariables
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite

/-!
# An acyclic K-flat complex annihilates the total complex against every argument

If `K` is K-flat for `F` and acyclic, then `Tot(F(G, K))` is acyclic for every `G` that has a
quasi-isomorphism from a complex K-flat in the first variable.

## Main results

* `HomologicalComplex.acyclic_iff_of_quasiIso`: a quasi-isomorphism of cochain complexes in an
  abelian category has acyclic source exactly when it has acyclic target.
* `CochainComplex.KFlatBifunctor.acyclic_totalComplex_of_kFlat_of_acyclic`: the statement above,
  for an arbitrary additive bifunctor, with a left K-flat resolution of `G` supplied.
* `DCAG.DerivedTensor.RingedSite.acyclic_tensorComplex_of_kFlat_of_acyclic`: the same on a ringed
  site, with the
  resolution discharged, so that the only hypotheses left are K-flatness and acyclicity of `K`.

## References

* [The Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace HomologicalComplex

/-- Acyclicity is invariant under quasi-isomorphism. A morphism of cochain complexes which
is a quasi-isomorphism induces an isomorphism on homology in every degree, and a complex is
acyclic exactly when all of its homology vanishes, so either of the two complexes is acyclic
exactly when the other is. -/
theorem acyclic_iff_of_quasiIso {E : Type*} [Category E] [Abelian E]
    {K L : CochainComplex E ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    K.Acyclic ↔ L.Acyclic :=
  forall_congr' fun n ↦ by
    simpa only [exactAt_iff_isZero_homology] using (asIso (homologyMap f n)).isZero_iff

end HomologicalComplex

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- An acyclic K-flat complex makes the total complex acyclic against an arbitrary second
argument, given a left K-flat resolution of that argument. -/
theorem acyclic_totalComplex_of_kFlat_of_acyclic
    {K : CochainComplex B ℤ} (hK : KFlat F K) (hKac : K.Acyclic)
    {G P : CochainComplex A ℤ} (q : P ⟶ G) (hq : QuasiIso q) (hP : KFlatLeft F P) :
    (totalComplex F G K).Acyclic :=
  (HomologicalComplex.acyclic_iff_of_quasiIso _
    (quasiIso_of_kFlat F K hK q hq)).1 (hP K hKac)

end CochainComplex.KFlatBifunctor

namespace DCAG.DerivedTensor.RingedSite

universe v u w

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
      (ComplexShape.up ℤ)]

/-- An acyclic K-flat complex of `O`-modules makes `Tot(G ⊗_O K)` acyclic for every complex
`G` of `O`-modules. -/
theorem acyclic_tensorComplex_of_kFlat_of_acyclic
    {K : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ}
    (hK : CochainComplex.KFlatBifunctor.KFlat
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) K)
    (hKac : K.Acyclic)
    (G : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ) :
    (CochainComplex.KFlatBifunctor.totalComplex
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) G K).Acyclic := by
  obtain ⟨P, q, hP, -, hq, -⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R G
  exact CochainComplex.KFlatBifunctor.acyclic_totalComplex_of_kFlat_of_acyclic
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) hK hKac q hq
      (kFlatLeft_of_kFlat R hP)

end DCAG.DerivedTensor.RingedSite

end
