/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/HomComplexAlgebraOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyProduct
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionPushforward
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraOpenSubspace
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence

/-!
# The algebra on the cohomology of `SheafHom^•(P, P)` on an open subspace

Let `U` be an open of a ringed space `X`. The slice site over `U` and the open subspace `X|_U` have
the same modules. For a complex `Q` of modules on `X`, the graded algebra of the cohomology sheaves
of `SheafHom^•(Q, Q)` restricts to the one of the restriction of `Q` to `X|_U`.

## Main definitions

* `DCAG.SheafOfModules.openSubspaceHomologyGradedAlgebraHom`: the comparison for a complex on the
  slice site.
* `DCAG.SheafOfModules.openSubspaceHomologyGradedAlgebraOfSpaceHom`: the comparison for a complex on
  `X`.

## Main results

* `DCAG.SheafOfModules.isIso_openSubspaceHomologyGradedAlgebraOfSpaceHom_app`: the comparison is an
  isomorphism in every degree.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

namespace DCAG.SheafOfModules

universe u

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The functor from the opens of `U` to the slice site over `U` is continuous. -/
instance openSubspaceEquivalenceFunctorIsContinuous :
    U.overEquivalence.symm.functor.IsContinuous
      (ringedSite (openSubspace U).sheaf).J ((ringedSite X.sheaf).over U).J :=
  inferInstanceAs (U.overEquivalence.inverse.IsContinuous
    (Opens.grothendieckTopology ↥U) ((Opens.grothendieckTopology X.carrier).over U))

/-- The functor from the slice site over `U` to the opens of `U` is continuous. -/
instance openSubspaceEquivalenceInverseIsContinuous :
    U.overEquivalence.symm.inverse.IsContinuous
      ((ringedSite X.sheaf).over U).J (ringedSite (openSubspace U).sheaf).J :=
  inferInstanceAs (U.overEquivalence.functor.IsContinuous
    ((Opens.grothendieckTopology X.carrier).over U) (Opens.grothendieckTopology ↥U))

/-- The morphism of structure sheaves of the equivalence between the slice site over `U` and the
open subspace. It is reducible since it only abbreviates the identity. -/
abbrev openSubspacePhi :
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O) ⟶
      (U.overEquivalence.symm.functor.sheafPushforwardContinuous RingCat.{u}
        (ringedSite (openSubspace U).sheaf).J ((ringedSite X.sheaf).over U).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O) :=
  openSubspaceStructureMap U

/-- The structure map of the open subspace is invertible: it is an identity. -/
instance isIso_openSubspacePhi : IsIso (openSubspacePhi U) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- The complex on the open subspace `U` that corresponds to a complex on the slice site over `U`.
It is reducible since it only abbreviates the image under a functor. -/
abbrev openSubspacePushComplex :
    CochainComplex (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ ⥤
      CochainComplex
        (_root_.SheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O)) ℤ :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  RingedSite.pushforwardComplex (X := (ringedSite X.sheaf).over U)
    (Y := ringedSite (openSubspace U).sheaf) U.overEquivalence.symm.functor (openSubspacePhi U)

/-- The transport of complexes is the degreewise image under
`DCAG.SheafOfModules.openSubspaceEquiv`. -/
theorem openSubspacePushComplex_eq :
    openSubspacePushComplex U =
      ((openSubspaceEquiv U).functor).mapHomologicalComplex (ComplexShape.up ℤ) :=
  rfl

/-- `SheafHom(A, B)` on the slice site over `U`, as a complex on `X|_U`, is `SheafHom` of the
complexes on `X|_U` that correspond to `A` and `B`. -/
def sheafHomComplexOpenSubspaceIso
    (A B : CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ) :
    (openSubspacePushComplex U).obj
        (RingedSite.sheafHomComplex ((ringedSite X.sheaf).over U) A B).obj ≅
      (RingedSite.sheafHomComplex (ringedSite (openSubspace U).sheaf)
        ((openSubspacePushComplex U).obj A) ((openSubspacePushComplex U).obj B)).obj :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := isIso_openSubspacePhi U
  RingedSite.pushforwardSheafHomComplexIso (X := (ringedSite X.sheaf).over U)
    (Y := ringedSite (openSubspace U).sheaf) U.overEquivalence.symm.functor (openSubspacePhi U) A B

/-- The chain-level comparison is natural in both variables: it intertwines the maps
`AlgebraicGeometry.RingedSite.homMap` of internal Hom complexes. -/
theorem sheafHomComplexOpenSubspaceIso_natural
    {A A' B B' : CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ}
    (f : A' ⟶ A) (g : B ⟶ B') :
    (openSubspacePushComplex U).map
          (RingedSite.homMap ((ringedSite X.sheaf).over U) f g) ≫
        (sheafHomComplexOpenSubspaceIso U A' B').hom =
      (sheafHomComplexOpenSubspaceIso U A B).hom ≫
        RingedSite.homMap (ringedSite (openSubspace U).sheaf)
          ((openSubspacePushComplex U).map f) ((openSubspacePushComplex U).map g) :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := isIso_openSubspacePhi U
  RingedSite.pushforwardSheafHomComplexIso_natural (X := (ringedSite X.sheaf).over U)
    (Y := ringedSite (openSubspace U).sheaf) U.overEquivalence.symm.functor (openSubspacePhi U) f g

section Algebra

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X.carrier).over U) AddCommGrpCat.{u}]
  [((Opens.grothendieckTopology X.carrier).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `P` be a complex of modules on the slice site over `U`. The homomorphism from the graded
algebra of the cohomology sheaves of `SheafHom^•(P, P)`, as an algebra on `X|_U`, to the one of the
complex on `X|_U` that corresponds to `P`. -/
def openSubspaceHomologyGradedAlgebraHom
    (P : CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ) :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (_root_.SheafOfModules.GradedAlgebra.pushforward (openSubspacePhi U)
        (RingedSite.homologyGradedAlgebra ((ringedSite X.sheaf).over U) P))
      (RingedSite.homologyGradedAlgebra (ringedSite (openSubspace U).sheaf)
        ((openSubspacePushComplex U).obj P)) :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := openSubspaceEquivalenceInverseIsContinuous U
  have := isIso_openSubspacePhi U
  have := RingedSite.preservesFiniteLimits_pushforward_of_equivalence.{u}
    (X := (ringedSite X.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U)
  have := RingedSite.preservesFiniteColimits_pushforward_of_equivalence.{u}
    (X := (ringedSite X.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U)
  RingedSite.pushforwardHomologyGradedAlgebraHom (X := (ringedSite X.sheaf).over U)
    (Y := ringedSite (openSubspace U).sheaf) U.overEquivalence.symm.functor (openSubspacePhi U) P

/-- The homomorphism `openSubspaceHomologyGradedAlgebraHom` is an isomorphism in every degree. -/
instance isIso_openSubspaceHomologyGradedAlgebraHom_app
    (P : CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ) (n : ℤ) :
    IsIso ((openSubspaceHomologyGradedAlgebraHom U P).app n) :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := openSubspaceEquivalenceInverseIsContinuous U
  have := isIso_openSubspacePhi U
  have := RingedSite.preservesFiniteLimits_pushforward_of_equivalence.{u}
    (X := (ringedSite X.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U)
  have := RingedSite.preservesFiniteColimits_pushforward_of_equivalence.{u}
    (X := (ringedSite X.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U)
  RingedSite.isIso_pushforwardHomologyGradedAlgebraHom_app (X := (ringedSite X.sheaf).over U)
    (Y := ringedSite (openSubspace U).sheaf) U.overEquivalence.symm.functor (openSubspacePhi U) P n

/-- The restriction of a complex of `O_X`-modules to the open subspace `U`. It is reducible since it
only abbreviates the image under two functors. -/
abbrev openSubspaceRestrictComplex
    (Q : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O)) ℤ :=
  (openSubspacePushComplex U).obj (RingedSite.restrictComplex (ringedSite X.sheaf) Q U)

/-- Let `Q` be a complex of `O_X`-modules. The homomorphism from the restriction to `X|_U` of the
graded algebra of the cohomology sheaves of `SheafHom^•(Q, Q)` to the one of `Q|_U`. -/
def openSubspaceHomologyGradedAlgebraOfSpaceHom
    (Q : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (openSubspaceGradedAlgebra U
        ((RingedSite.homologyGradedAlgebra (ringedSite X.sheaf) Q).over U))
      (RingedSite.homologyGradedAlgebra (ringedSite (openSubspace U).sheaf)
        (openSubspaceRestrictComplex U Q)) :=
  ((RingedSite.homologyGradedAlgebraOverHom (ringedSite X.sheaf) U Q).sitePushforward
      (openSubspacePhi U)).comp
    (openSubspaceHomologyGradedAlgebraHom U
      (RingedSite.restrictComplex (ringedSite X.sheaf) Q U))

/-- The homomorphism `openSubspaceHomologyGradedAlgebraOfSpaceHom` is an isomorphism in every
degree. -/
instance isIso_openSubspaceHomologyGradedAlgebraOfSpaceHom_app
    (Q : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ) (n : ℤ) :
    IsIso ((openSubspaceHomologyGradedAlgebraOfSpaceHom U Q).app n) := by
  have h1 : IsIso ((RingedSite.homologyGradedAlgebraOverHom (ringedSite X.sheaf) U Q).app n) :=
    RingedSite.isIso_homologyGradedAlgebraOverHom_app (ringedSite X.sheaf) U Q n
  have h2 : IsIso ((openSubspaceHomologyGradedAlgebraHom U
      (RingedSite.restrictComplex (ringedSite X.sheaf) Q U)).app n) :=
    isIso_openSubspaceHomologyGradedAlgebraHom_app U _ n
  have h3 : IsIso
      (((RingedSite.homologyGradedAlgebraOverHom (ringedSite X.sheaf) U Q).sitePushforward
        (openSubspacePhi U)).app n) :=
    ((_root_.SheafOfModules.pushforward.{u} (openSubspacePhi U)).mapIso
      (@asIso _ _ _ _ _ h1)).isIso_hom
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h2

end Algebra

end DCAG.SheafOfModules

end
