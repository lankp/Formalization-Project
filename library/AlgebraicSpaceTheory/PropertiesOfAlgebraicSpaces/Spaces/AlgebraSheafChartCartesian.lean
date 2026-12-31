/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafChartCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartLocalRingSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Adjunction

/-!
# Sections of quasi-coherent algebras over affine étale charts

Let $\mathcal A$ be a sheaf of $\mathcal O_F$-algebras on the small étale site of an algebraic space
$F$, and $V \to U$ a morphism of étale charts. The comparison $\mathcal O(V) \otimes_{\mathcal O(U)}
\mathcal A(U) \to \mathcal A(V)$ is multiplicative, and bijective if $\mathcal A$ is quasi-coherent
and the charts are affine.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.sectionsBaseChange_tmul_mul_tmul`: the comparison is
  multiplicative.
* `AlgebraicGeometry.Space.AlgebraSheaf.bijective_sectionsBaseChange_of_isQuasicoherent`: it is
  bijective for a quasi-coherent algebra and affine charts.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace AlgebraSheaf

/-- The comparison $\mathcal O(V) \otimes_{\mathcal O(U)} \mathcal A(U) \to \mathcal A(V)$ sends $b
\otimes x$ to $b \cdot x|_V$. -/
theorem sectionsBaseChange_tmul_eq (A : AlgebraSheaf.{u, m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (b : (structureSheaf B S hS F hF).obj.obj (op V)) (x : A.right.obj.obj (op U)) :
    letI := chartAlgebra (hF := hF) f
    A.algebraMap (op V) b * A.right.obj.map f.op x =
      sectionsBaseChange A.underlyingModule f (TensorProduct.tmul _ b x) :=
  rfl

/-- The comparison $\mathcal O(V) \otimes_{\mathcal O(U)} \mathcal A(U) \to \mathcal A(V)$ sends
$bb' \otimes xx'$ to the product of the images of $b \otimes x$ and $b' \otimes x'$. -/
theorem sectionsBaseChange_tmul_mul_tmul (A : AlgebraSheaf.{u, m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (b b' : (structureSheaf B S hS F hF).obj.obj (op V))
    (x x' : A.right.obj.obj (op U)) :
    letI := chartAlgebra (hF := hF) f
    A.algebraMap (op V) b * A.right.obj.map f.op x *
        (A.algebraMap (op V) b' * A.right.obj.map f.op x') =
      sectionsBaseChange A.underlyingModule f (TensorProduct.tmul _ (b * b') (x * x')) := by
  let := chartAlgebra (hF := hF) f
  rw [← sectionsBaseChange_tmul_eq A f (b * b') (x * x'), map_mul, map_mul]
  ring

/-- For a quasi-coherent algebra $\mathcal A$ and a morphism $V \to U$ of affine étale charts,
$\mathcal O(V) \otimes_{\mathcal O(U)} \mathcal A(U) \to \mathcal A(V)$ is bijective ([Stacks, Tag
03DX]). -/
theorem bijective_sectionsBaseChange_of_isQuasicoherent
    (A : AlgebraSheaf.{u, m} B S hS F hF) (hA : A.IsQuasicoherent)
    {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    Function.Bijective (sectionsBaseChange A.underlyingModule f) :=
  bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS F hF
    A.underlyingModule hA hU hV f

end AlgebraSheaf

end AlgebraicGeometry.Space
