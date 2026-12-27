/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.ZariskiSite.Supported
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift

/-!
# The direct image on a Verdier quotient, on the Zariski sites: the functor

Let `f : Y ⟶ X` be a proper morphism of Noetherian schemes and `T` a closed subset of `X`.  This
file defines the functor which `Rf_{Zar,*}` induces on the Verdier quotient, by its kernel, of the
bounded complexes with coherent cohomology sheaves on `Y_Zar` that vanish on `Y ∖ |f|⁻¹(T)`.

## Main definitions

* `FourierMukai.DirectImageLocalization.schemeSupportedPush`: the direct image between the
  categories with supports.
* `FourierMukai.DirectImageLocalization.schemeSupportedKernel`: its kernel.
* `FourierMukai.DirectImageLocalization.schemeQuotientPush`,
  `FourierMukai.DirectImageLocalization.schemeQuotientPushIso`: the functor on the quotient, whose
  composite with the quotient functor is the direct image.

## References

* [Lan26m] P. Lank, Lemma 2.14.

## Tags

Zariski site, derived direct image, Verdier quotient
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver TopologicalSpace
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform.Elliptic
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.Mates

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [IsNoetherian ((toScheme B S hS).obj Y)] [IsNoetherian ((toScheme B S hS).obj X)]
  [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : Closeds ((toScheme B S hS).obj X))

/-- The direct image `Rf_{Zar,*}` on the bounded complexes with coherent cohomology sheaves and
supports. An abbreviation, so that what holds for the restriction of a functor to full subcategories
applies. -/
abbrev schemeSupportedPush :
    (SchemeDbCohSupported _ (T.preimage ((toScheme B S hS).map f).continuous)).FullSubcategory ⥤
      (SchemeDbCohSupported ((toScheme B S hS).obj X) T).FullSubcategory :=
  (SchemeDbCohSupported _ T).lift ((SchemeDbCohSupported _ _).ι ⋙
    schemePush ((toScheme B S hS).map f)) fun E ↦
      schemeDbCohSupported_derivedPushforward f T _ E.property

instance instCommShiftSchemeSupportedPush : (schemeSupportedPush f T).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_schemeSupportedPush : (schemeSupportedPush f T).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- The kernel of `Rf_{Zar,*}` on the bounded complexes with coherent cohomology sheaves that vanish
on `Y ∖ |f|⁻¹(T)`. An abbreviation, so that what holds for the kernel of a functor applies. -/
abbrev schemeSupportedKernel : ObjectProperty (SchemeDbCohSupported _
    (T.preimage ((toScheme B S hS).map f).continuous)).FullSubcategory :=
  (schemeSupportedPush f T).kernel

instance isTriangulated_schemeSupportedKernel : (schemeSupportedKernel f T).IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- **Lemma 2.14** (`lem:spaces-unit-sites`), the functor: the functor from the Verdier quotient of
`𝒜_Zar` by the kernel of `Rf_{Zar,*}` to `ℬ_Zar`, for a proper morphism `f : Y ⟶ X` of Noetherian
schemes. It is exact (`isTriangulated_schemeQuotientPush`), and its composite with the quotient
functor is `Rf_{Zar,*}` (`schemeQuotientPushIso`).

Source statement: "Let $p\colon S^\prime \to S$ be a proper morphism of Noetherian schemes and
$T \subseteq |S|$ a closed subset. Denote by $\mathcal{A}_{\textrm{Zar}}$ the full subcategory of
$D_{\operatorname{qc}}(S^\prime_{\textrm{Zar}})$ of bounded complexes with coherent cohomology
sheaves which vanish on $S^\prime \setminus |p|^{-1}(T)$. Likewise, denote by
$\mathcal{B}_{\textrm{Zar}}$ the full subcategory of $D_{\operatorname{qc}}(S_{\textrm{Zar}})$ of
bounded complexes with coherent cohomology sheaves which vanish on $S \setminus T$. Then
$\mathbf{R}p_{\textrm{Zar},\ast}$ induces an exact functor from the Verdier quotient of
$\mathcal{A}_{\textrm{Zar}}$ by its objects $B$ with $\mathbf{R}p_{\textrm{Zar},\ast}B = 0$ to
$\mathcal{B}_{\textrm{Zar}}$." -/
@[paper Lan26m "lem:spaces-unit-sites" "(functor)"]
def schemeQuotientPush : (schemeSupportedKernel f T).verdierQuotient ⥤
    (SchemeDbCohSupported ((toScheme B S hS).obj X) T).FullSubcategory :=
  (schemeSupportedPush f T).liftVerdierQuotient (A := schemeSupportedKernel f T) le_rfl
    (schemeSupportedKernel f T).trW.Q

/-- The composite of the quotient functor and `schemeQuotientPush` is `Rf_{Zar,*}`. -/
def schemeQuotientPushIso : (schemeSupportedKernel f T).trW.Q ⋙ schemeQuotientPush f T ≅
    schemeSupportedPush f T :=
  (schemeSupportedPush f T).liftVerdierQuotientIso _ _

instance instCommShiftSchemeQuotientPush : (schemeQuotientPush f T).CommShift ℤ :=
  Functor.instCommShiftLiftVerdierQuotient _ _ _

/-- The functor `schemeQuotientPush` is exact. -/
instance isTriangulated_schemeQuotientPush : (schemeQuotientPush f T).IsTriangulated :=
  Functor.isTriangulated_liftVerdierQuotient _ _ _

end FourierMukai.DirectImageLocalization
