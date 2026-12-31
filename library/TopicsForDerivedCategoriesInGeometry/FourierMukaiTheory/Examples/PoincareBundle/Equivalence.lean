/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TrivialDualizingSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Composition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.CubeKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.FibreVanishing

/-!
# The transform of the Poincaré bundle of an elliptic curve is an equivalence

Let `A` be an abelian variety of dimension one over an algebraically closed field `k` and `𝒫` the
Poincaré sheaf on `A ×_k A`. The convolution of `𝒫` with itself is the structure sheaf of the graph
of `-1`, shifted by `-1`; so `Φ_𝒫 ∘ Φ_𝒫 ≅ (-1)^*[-1]`, and `Φ_𝒫` is an equivalence of `D^b_coh(A)`
[Muk81, Theorem 2.2]. As an algebraic space over `k`, `A` is an elliptic fibration: `A ⟶ Spec k` is
proper and Gorenstein, and its fibres over points are geometrically integral curves of genus one
(`DCAG.Examples.Elliptic.IsEllipticFibration`, [GL26, Reminder 11.2]).

## Main results

* `DCAG.Examples.isEllipticFibration_of_isAbelianVariety`: `A ⟶ Spec k` is an elliptic
  fibration.
* `DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel`: `Φ_𝒫` is an equivalence.

## References

* [GL26], [Lan26k, Example 5.3]
* [Muk81] S. Mukai, *Duality between `D(X)` and `D(X̂)` with its application to Picard sheaves*

## Tags

elliptic curve, Poincaré bundle, Fourier–Mukai transform
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] BigFppfSite.hasPullbacks_schemes
  Space.preservesLimitsOfShape_walkingCospan_toScheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

variable (hA : topologicalKrullDim A.left = 1)

include hA in
/-- **An abelian variety of dimension one over a field is an elliptic fibration** over the spectrum
of the field ([GL26, Reminder 11.2]). -/
theorem isEllipticFibration_of_isAbelianVariety :
    IsEllipticFibration (schemeSpaceMap (overHom hS hk σ A)) :=
  have := smooth_of_isAbelianVariety k A
  have : AlgebraicGeometry.IsGorenstein
      ((BigFppfOver.toScheme B S hS).obj (overObject hS hk σ A)) :=
    isGorenstein_of_isRegular _ (isRegular_of_smooth_over_field A.hom)
  have : IsProper ((BigFppfOver.toScheme B S hS).map (overHom hS hk σ A)) :=
    inferInstanceAs (IsProper A.hom)
  isEllipticFibration_schemeSpaceMap (overHom hS hk σ A)
    (isGenusOneCurve_iff.2 ⟨inferInstanceAs (GeometricallyIntegral A.hom), hA,
      genus_eq_one_of_isAbelianVariety A hA⟩)

include hA in
/-- **[Lan26k, Example 5.3]** (`exm:poincare`), the equivalence: for an elliptic curve `A` over an
algebraically closed field and the Poincaré bundle `𝒫` on `A ×_k A`, the transform `Φ_𝒫` maps
`D^b_coh(A)` into itself and is an equivalence there.

Source statement: "Let $k$ be an algebraically closed field. Suppose $A$ is an elliptic curve over
$k$. Identify $A$ with its dual abelian variety via the principal polarization given by the origin.
Denote by $\mathcal{P}$ the normalized Poincar\'{e} bundle on $A\times_kA$. By \cite{Mukai:1981},
$\Phi_{\mathcal{P}}\colon D^b_{\operatorname{coh}}(A)\to D^b_{\operatorname{coh}}(A)$ is an
equivalence".

An elliptic curve is an abelian variety `A` (AxiomMath's `IsAbelianVariety`, Stacks, Tag 03RO) with
`dim A = 1`; its genus is one by `genus_eq_one_of_isAbelianVariety`. The dual abelian variety does
not occur: `𝒫` is given on `A ×_k A` as `m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)`
(`DCAG.Groupoids.poincareSheaf`), the inverse image of the normalized Poincaré bundle under the
identification by the principal polarization. The spectrum of `k` lies in the site over a base
scheme `S` by `hk`, with structure morphism `σ`. -/
@[paper Lan26k "exm:poincare"]
theorem isEquivalenceOn_transformOver_poincareKernel [IsAlgClosed k] :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))
        (poincareKernel hS hk σ A)) := by
  obtain ⟨b⟩ := nonempty_poincareSheaf_kernel_iso A hA
  obtain ⟨d⟩ := nonempty_directImagePoincare_iso A hA
  exact isEquivalenceOn_transformOver_poincareKernel_of_isos hS hk σ A hA b d

end DCAG.Examples
