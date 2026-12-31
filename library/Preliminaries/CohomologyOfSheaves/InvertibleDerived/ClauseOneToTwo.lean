/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedClauseOneToTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalCohomology
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Objects
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualLocalCoevaluation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictDerivedMonoidal
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModulesOfLE
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalGenerators
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalPairing
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalTransport
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualIsPerfect
import Preliminaries.Tags.StacksAttribute

/-!
# Invertible objects of $D(\mathcal O_X)$ have an invertible module decomposition

Let $M$ be an invertible object of $D(\mathcal O_X)$ with inverse $N$.  Both are perfect.  So near
every point they are represented by strictly perfect complexes $P$, $P'$ with $\mathrm{Tot}(P
\otimes P') \cong \mathcal O_X[0]$ in the derived category, and the cohomology of $M$ splits there
by idempotents.  The local splittings glue.

## Main results

* `DCAG.Cohomology.InvertibleDerived.hasInvertibleModuleDecomposition_of_isInvertibleObject`:
  $M \cong \bigoplus_n \mathcal H^n[-n]$ for a locally finite product decomposition
  $\mathcal O_X = \prod_n \mathcal O_n$ and invertible $\mathcal O_n$-modules $\mathcal H^n$.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

-- The derived category of sheaves of modules on a small site is an instance in this file only.
attribute [local instance] SheafOfModules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal
open DCAG.Cohomology.MonoidalDerived

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable (X : RingedSpace.{u, u})

attribute [local instance] HasDerivedCategory.standard in
/-- Let $M \otimes N \cong \mathcal O_X$ in $D(\mathcal O_X)$, and let $P$, $P'$ be strictly perfect
complexes on $W$ which represent $M|_W$, $N|_W$. Then
$\mathrm{Tot}(P \otimes P') \cong \mathcal O_W[0]$ in $D(\mathcal O_W)$. -/
def localDerivedPairing [HasDerivedCategory.{d} (Mod X.sheaf)] (W : Opens X.carrier)
    (M N : DerivedModules X.sheaf)
    (e : letI := derivedCategoryMonoidalCategory X; M ⊗ N ≅ 𝟙_ (DerivedModules X.sheaf))
    (P P' : CochainComplex (Mod (X.restrict W.isOpenEmbedding).sheaf) ℤ)
    (hP : IsStrictlyPerfect P) (hP' : IsStrictlyPerfect P')
    (φ : DerivedCategory.Q.obj P ≅
      (LeftDualPerfect.restrictMod X W).mapDerivedCategory.obj M)
    (φ' : DerivedCategory.Q.obj P' ≅
      (LeftDualPerfect.restrictMod X W).mapDerivedCategory.obj N) :
    DerivedCategory.Q.obj
        (((DCAG.SheafOfModules.Tensor.tensorComplex (X.restrict W.isOpenEmbedding).sheaf).obj
          P).obj P') ≅
      DerivedCategory.Q.obj (LeftDualPerfect.unitComplex (X.restrict W.isOpenEmbedding)) :=
  letI := derivedCategoryMonoidalCategory X
  letI := derivedCategoryMonoidalCategory (X.restrict W.isOpenEmbedding)
  letI := LeftDualPerfect.restrictDerivedMonoidal X W
  ((symmetricMonoidalDerivedCategory (X.restrict W.isOpenEmbedding)).comparison P P'
      (RingedSpace.KFlatDerivedPullback.kFlat_of_isStrictlyPerfect P hP)
      (RingedSpace.KFlatDerivedPullback.kFlat_of_isStrictlyPerfect P' hP')).symm ≪≫
    tensorIso φ φ' ≪≫ Functor.Monoidal.μIso _ M N ≪≫
    (LeftDualPerfect.restrictMod X W).mapDerivedCategory.mapIso e ≪≫
    (Functor.Monoidal.εIso _).symm ≪≫
    (symmetricMonoidalDerivedCategory (X.restrict W.isOpenEmbedding)).unitIso

/-- A complex of $\mathcal O_Y$-modules, as a complex of modules over the ring sheaf of $Y$. It is
reducible, being the complex with its type written in another way. -/
abbrev modComplex {Y : RingedSpace.{u, u}} (K : CochainComplex (OXMod.{u} Y) ℤ) :
    CochainComplex (Mod.{u} Y.sheaf) ℤ :=
  K

variable {X} in
/-- If $P \to E|_U$ is a quasi-isomorphism and $W \subseteq U$, then $P|_W \cong E|_W$ in the
derived category. -/
def localFactorIso {U W : Opens X.carrier} (h : W ≤ U)
    (E : CochainComplex (OXMod.{u} X) ℤ)
    (P : CochainComplex (OXMod.{u} (X.restrict U.isOpenEmbedding)) ℤ)
    (f : P ⟶ ((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    (hf : QuasiIso f) :
    DerivedCategory.Q.obj
        (modComplex.{u} (((X.restrictModulesOfLE h).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)) ≅
      DerivedCategory.Q.obj
        (((LeftDualPerfect.restrictMod X W).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E) :=
  (_root_.CochainComplex.derivedIsoOfQuasiIso
      (((X.restrictModulesOfLE h).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      (@HomologicalComplex.quasiIso_map_of_preservesHomology _ _ _ _ _ _ _ _ _ _ f
        (X.restrictModulesOfLE h) _ _ _ _ _ _ hf) ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (X.restrictModulesOfLECompIso h)
        (ComplexShape.up ℤ)).app E) :)

variable {X} in
/-- If $P \cong E|_W$ in the derived category, then $H^k(E)|_W \cong H^k(P)$. -/
def homologyIsoOfDerivedIso {W : Opens X.carrier}
    (E : CochainComplex (OXMod.{u} X) ℤ)
    (P : CochainComplex (OXMod.{u} (X.restrict W.isOpenEmbedding)) ℤ)
    (ψ : DerivedCategory.Q.obj (modComplex.{u} P) ≅
      DerivedCategory.Q.obj (((LeftDualPerfect.restrictMod X W).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E)) (k : ℤ) :
    (X.restrictModules W).obj (E.homology k) ≅ (modComplex.{u} P).homology k :=
  (restrictModulesHomologyIso E W k).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (Mod (X.restrict W.isOpenEmbedding).sheaf) k).app
      _).symm ≪≫
    (DerivedCategory.homologyFunctor (Mod (X.restrict W.isOpenEmbedding).sheaf) k).mapIso ψ.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (Mod (X.restrict W.isOpenEmbedding).sheaf) k).app
      (modComplex.{u} P)

variable {X} in
/-- Let $M \otimes N \cong \mathcal O_X$ in $D(\mathcal O_X)$, and let $E$, $E'$ be complexes which
represent $M$, $N$ and have strictly perfect models on $U$, $U'$. Then $E$ and $E'$ have a local
splitting near every point of $U \cap U'$. -/
private theorem exists_localSplitting_of_representatives
    [HasDerivedCategory.{d} (Mod X.sheaf)] {M N : DerivedModules X.sheaf}
    (e : letI := derivedCategoryMonoidalCategory X; M ⊗ N ≅ 𝟙_ (DerivedModules X.sheaf))
    {E E' : CochainComplex (OXMod.{u} X) ℤ} (eM : DerivedCategory.Q.obj (modComplex.{u} E) ≅ M)
    (eN : DerivedCategory.Q.obj (modComplex.{u} E') ≅ N) {U U' : Opens X.carrier}
    {P : CochainComplex (OXMod.{u} (X.restrict U.isOpenEmbedding)) ℤ} (hP : IsStrictlyPerfect P)
    (f : P ⟶ ((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    (hf : QuasiIso f)
    {P' : CochainComplex (OXMod.{u} (X.restrict U'.isOpenEmbedding)) ℤ}
    (hP' : IsStrictlyPerfect P')
    (f' : P' ⟶ ((X.restrictModules U').mapHomologicalComplex (ComplexShape.up ℤ)).obj E')
    (hf' : QuasiIso f') {x : X.carrier} (hx : x ∈ U) (hx' : x ∈ U') :
    ∃ V : Opens X.carrier, x ∈ V ∧ Nonempty (LocalSplitting E E' V) := by
  let W := U ⊓ U'
  let ψ := localFactorIso (inf_le_left : W ≤ U) E P f hf
  let ψ' := localFactorIso (inf_le_right : W ≤ U') E' P' f' hf'
  have hPw := RingedSpace.isStrictlyPerfect_restrictModulesOfLE (inf_le_left : W ≤ U) hP
  have hPw' := RingedSpace.isStrictlyPerfect_restrictModulesOfLE (inf_le_right : W ≤ U') hP'
  let ρ := LeftDualPerfect.restrictMod X W
  let γ := localDerivedPairing X W M N e _ _ hPw hPw'
    (ψ ≪≫ (ρ.mapDerivedCategoryFactors.app E).symm ≪≫ ρ.mapDerivedCategory.mapIso eM)
    (ψ' ≪≫ (ρ.mapDerivedCategoryFactors.app E').symm ≪≫ ρ.mapDerivedCategory.mapIso eN)
  obtain ⟨V, hxV, ⟨A⟩⟩ := exists_localSplitting_of_derivedPairing (X.restrict W.isOpenEmbedding)
    _ _ hPw hPw' γ ⟨x, hx, hx'⟩
  exact ⟨W.isOpenEmbedding.functor.obj V, ⟨⟨x, hx, hx'⟩, hxV, rfl⟩,
    ⟨LocalSplitting.transport W (homologyIsoOfDerivedIso E _ ψ)
      (homologyIsoOfDerivedIso E' _ ψ') A⟩⟩

/-- If $M$ is an invertible object of $D(\mathcal O_X)$, then there are a locally finite product
decomposition $\mathcal O_X = \prod_n \mathcal O_n$ and invertible $\mathcal O_n$-modules
$\mathcal H^n$ such that $M \cong \bigoplus_n \mathcal H^n[-n]$ in $D(\mathcal O_X)$. -/
@[stacks 0FPG "(1) implies (2)"]
theorem hasInvertibleModuleDecomposition_of_isInvertibleObject
    [inst : HasDerivedCategory.{d} (Mod X.sheaf)] (M : DerivedModules X.sheaf)
    (hM : IsInvertibleObject M) : HasInvertibleModuleDecomposition X M := by
  classical
  let := derivedCategoryMonoidalCategory X
  obtain ⟨H⟩ := hM
  have hN : IsInvertibleObject H.inv := ⟨⟨M, H.isoRight, H.isoLeft⟩⟩
  obtain ⟨N₁, ⟨p₁⟩⟩ := exists_exactPairing_of_isInvertibleObject M ⟨H⟩
  obtain ⟨N₂, ⟨p₂⟩⟩ := exists_exactPairing_of_isInvertibleObject H.inv hN
  let instO : HasDerivedCategory.{d} (OXMod.{u} X) := inst
  have hMp : @DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, d} X instO M :=
    LeftDualPerfect.isPerfect_of_exactPairing X M N₁ p₁
  have hNp : @DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, d} X instO H.inv :=
    LeftDualPerfect.isPerfect_of_exactPairing X H.inv N₂ p₂
  obtain ⟨E, ⟨I, U, hU, hE⟩, ⟨eM⟩⟩ := hMp
  obtain ⟨E', ⟨I', U', hU', hE'⟩, ⟨eN⟩⟩ := hNp
  choose P hP f hf using hE
  choose P' hP' f' hf' using hE'
  have key : ∀ x : X.carrier, ∃ V : Opens X.carrier, x ∈ V ∧
      Nonempty (LocalSplitting E E' V) := fun x ↦ by
    obtain ⟨i, hi⟩ := exists_mem_of_iSup_eq_top U hU x
    obtain ⟨j, hj⟩ := exists_mem_of_iSup_eq_top U' hU' x
    exact exists_localSplitting_of_representatives H.isoLeft eM eN (hP i) (f i) (hf i) (hP' j)
      (f' j) (hf' j) hi hj
  choose V hxV A using key
  obtain ⟨D, H', hH', ⟨e⟩⟩ :=
    hasInvertibleModuleDecomposition_of_localSplitting V hxV (fun x ↦ (A x).some)
  exact ⟨D, H', hH', ⟨eM.symm ≪≫ e⟩⟩

end DCAG.Cohomology.InvertibleDerived

end
