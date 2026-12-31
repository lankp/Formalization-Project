/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionSupportDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The support of the direct image along a closed immersion of algebraic spaces

Let $i \colon Z \to X$ be a closed immersion of algebraic spaces and $G$ a module on $Z$. The stalk
of $i_*G$ at $i(\bar z)$ is the stalk of $G$ at $\bar z$, so the supports of $i_*G$ and $G$ agree on
$|Z|$.

## Main results

* `AlgebraicGeometry.Space.nontrivial_geometricModuleStalk_chartDirectImage_iff`: the stalk of
  $i_*G$ at $i(\bar z)$ is nonzero if and only if that of $G$ at $\bar z$ is.
* `AlgebraicGeometry.Space.mem_supportOfSheaf_chartDirectImage_iff`: $i(\bar z)$ lies in the support
  of $i_*G$ if and only if $\bar z$ lies in the support of $G$.
* `AlgebraicGeometry.Space.image_supportOfSheaf_subset_supportOfSheaf_chartDirectImage`:
  $|i|(\operatorname{Supp} G) \subseteq \operatorname{Supp}(i_*G)$.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {Z X : AlgebraicSpaces B S hS}

/-- For a closed immersion $i \colon Z \to X$, a module $G$ on $Z$ and a geometric point $\bar z$ of
$Z$, the stalk of $i_*G$ at $i(\bar z)$ is nonzero if and only if the stalk of $G$ at $\bar z$ is.
-/
theorem nontrivial_geometricModuleStalk_chartDirectImage_iff (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, m} B S hS Z.1 Z.2)
    (zbar : GeometricPoint B S hS Z.1) :
    Nontrivial (geometricModuleStalk B S hS X (geometricPointMap i.hom zbar)
        (chartDirectImage B S hS i hi G)) ↔
      Nontrivial (geometricModuleStalk B S hS Z zbar G) :=
  (geometricStalkPushforwardAddEquiv B S hS i hi zbar G).toEquiv.nontrivial_congr

/-- For a closed immersion $i \colon Z \to X$ and a quasi-coherent module $G$ on $Z$ with
quasi-coherent direct image, $i(\bar z)$ lies in the support of $i_*G$ if and only if $\bar z$ lies
in the support of $G$. -/
theorem mem_supportOfSheaf_chartDirectImage_iff (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, u} B S hS Z.1 Z.2)
    [G.IsQuasicoherentOnSite]
    [(chartDirectImage B S hS i hi G).IsQuasicoherentOnSite]
    (zbar : GeometricPoint B S hS Z.1) :
    (geometricPointMap i.hom zbar).image ∈ supportOfSheaf B S hS X.1
        ((SheafOfModules.toSheaf _).obj (chartDirectImage B S hS i hi G)) ↔
      zbar.image ∈ supportOfSheaf B S hS Z.1 ((SheafOfModules.toSheaf _).obj G) := by
  rw [mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS X
      (chartDirectImage B S hS i hi G) (geometricPointMap i.hom zbar) _ rfl,
    mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS Z G zbar _ rfl]
  exact nontrivial_geometricModuleStalk_chartDirectImage_iff B S hS i hi G zbar

/-- For a closed immersion $i \colon Z \to X$ and a quasi-coherent module $G$ on $Z$ with
quasi-coherent direct image, $|i|(\operatorname{Supp} G) \subseteq \operatorname{Supp}(i_*G)$. -/
theorem image_supportOfSheaf_subset_supportOfSheaf_chartDirectImage (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, u} B S hS Z.1 Z.2)
    [G.IsQuasicoherentOnSite]
    [(chartDirectImage B S hS i hi G).IsQuasicoherentOnSite] :
    pointsMap B S hS Z.1 i.hom '' supportOfSheaf B S hS Z.1
        ((SheafOfModules.toSheaf _).obj G) ⊆
      supportOfSheaf B S hS X.1
        ((SheafOfModules.toSheaf _).obj (chartDirectImage B S hS i hi G)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨zbar, hzbar⟩ := exists_geometricRepresentative B S hS Z.1 x
  subst hzbar
  exact (mem_supportOfSheaf_chartDirectImage_iff B S hS i hi G zbar).2 hx

end AlgebraicGeometry.Space
