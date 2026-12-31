/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BeilinsonTwistProbes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.BeilinsonCoherentCharacterization
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.Extensions.ExtFromStructureSheaf
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatSingleTensor
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DerivedCategories.ProbeKilling
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.InvertibleTwistDerived
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion

/-!
# Twisting by `𝒪(d)` on `D(𝒪_{ℙⁿ_k})`, and the twists as probes

Let `k` be a field and `X = ℙⁿ_k`. Tensoring with `𝒪(d)[0]` is an autoequivalence of `D(𝒪_X)`, with
inverse tensoring with `𝒪(-d)[0]`. Hence the morphisms from `𝒪(-a)[0]` are measured by those from
`𝒪_X[0]` after the twist by `𝒪(a)`, as in condition (4) of [Stacks, Tag 0FYB].

## Main definitions

* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.twistSingle`: `𝒪(d)` in degree
  zero.
* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.tensorTwist`: `- ⊗^𝐋 𝒪(d)[0]`.
* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.tensorTwistEquiv`: the
  autoequivalence it is.
* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.twistProbe`: the probe of `𝒪(-a)`.

## References

* [Stacks Project, Tag 0FYB](https://stacks.math.columbia.edu/tag/0FYB)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open DCAG.Triangulated.ProbeKilling

namespace DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization

universe u

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local instance] opensSheafTensorAdditive opensSheafTensorObjAdditive
  opensHasMapBifunctorSheafTensor

variable (k : Type u) [Field k] (n : ℕ)

/-- The standard model of `D(𝒪_X)`, for the modules on the ringed site of `ℙⁿ_k`. -/
local instance hasDerivedCategoryProjSiteModules :
    HasDerivedCategory (DCAG.DerivedTensor.RingedSite.Modules (projSpaceSite k n).O) :=
  HasDerivedCategory.standard _

/-- The standard model of `D(𝒪_X)`, for the monoidal category of modules on the ringed site. -/
local instance hasDerivedCategoryProjSiteMod :
    HasDerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (projSpaceSite k n).O) :=
  HasDerivedCategory.standard _

/-! ### The twists in degree zero -/

/-- The twist `𝒪(d)` of `ℙⁿ_k`, placed in cohomological degree zero. -/
abbrev twistSingle (d : ℤ) :
    DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj (twistOver n (Spec (CommRingCat.of k)) d)

/-- Each twist is flat, being invertible. -/
theorem isFlat_twistOver (d : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat (O := (projSpaceSite k n).O)
      (twistOver n (Spec (CommRingCat.of k)) d) :=
  DCAG.AmpleNonvanishing.isFlat_of_isInvertibleModule _ _

/-- The single complex of a twist is K-flat. -/
theorem kFlat_single_twistOver (d : ℤ) :
    DCAG.SheafOfModules.KFlat (projSpaceSite k n).O
      ((CochainComplex.singleFunctor _ 0).obj (twistOver n (Spec (CommRingCat.of k)) d)) :=
  DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.kFlat_single _ _ (isFlat_twistOver k n d)

/-- `𝒪(a)[0] ⊗^𝐋 𝒪(b)[0] ≅ 𝒪(a + b)[0]`. Both factors are K-flat, so the derived tensor
product is the total tensor complex, which for two single complexes is the single complex of the
tensor product, and `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` is [Stacks, Tag 01MU]. -/
def twistSingleTensorIso (a b : ℤ) :
    ((projDerivedTensor k n).tensor.obj (twistSingle k n a)).obj (twistSingle k n b) ≅
      twistSingle k n (a + b) :=
  ((projDerivedTensor k n).tensor.mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _)).app _ ≪≫
    ((projDerivedTensor k n).tensor.obj _).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
    (projDerivedTensor k n).comparison _ _ (kFlat_single_twistOver k n a)
      (kFlat_single_twistOver k n b) ≪≫
    DerivedCategory.Q.mapIso (DCAG.Duality.tensorComplexSingleSingleIso _ _ _ 0) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ
      (projectiveSpaceOverRing n (CommRingCat.of k)).Modules 0).app _).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (ProjTwistTensorPow.twistOverMulIso n (Spec (CommRingCat.of k)) a b)

/-- `𝒪(0)[0]` is the unit of the derived tensor product, `𝒪_X[0]`. -/
def twistSingleZeroIso :
    twistSingle k n 0 ≅ DCAG.DerivedTensor.RingedSite.unitObject (projSpaceSite k n) :=
  (DerivedCategory.singleFunctor _ 0).mapIso
    (ProjTwistTensorPow.twistZeroIsoUnit n (Spec (CommRingCat.of k)))

/-- Equal degrees give isomorphic twists. -/
def twistSingleCongr {a b : ℤ} (h : a = b) : twistSingle k n a ≅ twistSingle k n b :=
  eqToIso (by rw [h])

/-! ### Tensoring with a twist -/

/-- `K ↦ K ⊗^𝐋 𝒪(d)[0]`, the derived tensor product of [Stacks, Tag 06YU] with the twist
`𝒪(d)` on the right. -/
abbrev tensorTwist (d : ℤ) :
    DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules ⥤
      DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules :=
  (projDerivedTensor k n).tensor.flip.obj (twistSingle k n d)

/-- Tensoring with a fixed object on the right commutes with the shifts: the `commShift_left`
datum of the derived tensor product, stated at the ringed site of `ℙⁿ_k` so that instance search
does not have to recover that site from its structure sheaf. -/
instance tensorTwist_commShift (d : ℤ) : (tensorTwist k n d).CommShift ℤ :=
  (projDerivedTensor k n).commShift_left (twistSingle k n d)

/-- Tensoring with a fixed object on the right is exact ([Stacks, Tag 06YU]). -/
instance tensorTwist_isTriangulated (d : ℤ) : (tensorTwist k n d).IsTriangulated :=
  (projDerivedTensor k n).exact_left (twistSingle k n d)

/-- Twisting twice is twisting once: `(K ⊗ 𝒪(a)) ⊗ 𝒪(b) ≅ K ⊗ 𝒪(a + b)`, naturally in `K`,
by the associativity constraint and `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)`. -/
def tensorTwistCompIso (a b : ℤ) :
    tensorTwist k n a ⋙ tensorTwist k n b ≅ tensorTwist k n (a + b) :=
  NatIso.ofComponents
    (fun K ↦ DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator
        (projSpaceSite k n).O (projDerivedTensor k n) K (twistSingle k n a) (twistSingle k n b) ≪≫
      ((projDerivedTensor k n).tensor.obj K).mapIso (twistSingleTensorIso k n a b))
    (fun {K K'} f ↦ by
      have h1 := DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator_naturality_left
        (projSpaceSite k n).O (projDerivedTensor k n) f (twistSingle k n a) (twistSingle k n b)
      have h2 := ((projDerivedTensor k n).tensor.map f).naturality
        (twistSingleTensorIso k n a b).hom
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) h1).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) h2.symm).trans ?_
      exact (Category.assoc _ _ _).symm)

/-- Twisting by `𝒪(0)` is the identity, by the unit constraint. -/
def tensorTwistZeroIso : tensorTwist k n 0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun K ↦ ((projDerivedTensor k n).tensor.obj K).mapIso (twistSingleZeroIso k n) ≪≫
      DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso (projSpaceSite k n)
        (projDerivedTensor k n) K)
    (fun {K K'} f ↦ by
      have h1 := ((projDerivedTensor k n).tensor.map f).naturality (twistSingleZeroIso k n).hom
      have h2 := DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso_hom_naturality
        (projSpaceSite k n) (projDerivedTensor k n) f
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) h1.symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) h2).trans ?_
      exact (Category.assoc _ _ _).symm)

/-- Equal degrees give isomorphic twisting functors. -/
def tensorTwistCongr {a b : ℤ} (h : a = b) : tensorTwist k n a ≅ tensorTwist k n b :=
  eqToIso (by rw [h])

/-- Tensoring with `𝒪(d)[0]` is an autoequivalence of `D(𝒪_X)`, with quasi-inverse tensoring
with `𝒪(-d)[0]`. -/
def tensorTwistEquiv (d : ℤ) :
    DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules ≌
      DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules :=
  CategoryTheory.Equivalence.mk (tensorTwist k n d) (tensorTwist k n (-d))
    ((tensorTwistZeroIso k n).symm ≪≫ tensorTwistCongr k n (by ring) ≪≫
      (tensorTwistCompIso k n d (-d)).symm)
    (tensorTwistCompIso k n (-d) d ≪≫ tensorTwistCongr k n (by ring) ≪≫ tensorTwistZeroIso k n)

/-! ### The twists as probes -/

/-- The probe of `𝒪(-a)[0]`: it is measured through `- ⊗^𝐋 𝒪(a)[0]` from `𝒪_X[0]`, which it
is carried to. -/
def twistProbe (a : ℤ) :
    Probe (DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules) where
  P := twistSingle k n (-a)
  U := DCAG.DerivedTensor.RingedSite.unitObject (projSpaceSite k n)
  G := tensorTwist k n a
  ff := (tensorTwistEquiv k n a).fullyFaithfulFunctor
  ι := twistSingleTensorIso k n (-a) a ≪≫ twistSingleCongr k n (by ring) ≪≫ twistSingleZeroIso k n

end DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization
