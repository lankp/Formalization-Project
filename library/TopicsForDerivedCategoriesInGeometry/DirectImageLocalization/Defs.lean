/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.EssSurj
public import Preliminaries.Categories.ObjectProperty.Kernel
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.ResidueCube
public import TriangulatedCategories.VerdierLocalization.VerdierQuotientLift

/-!
# The functor on the quotient by the kernel of a direct image

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `T ⊆ |X|` a closed subset.
The direct image `Rf_*` sends the bounded coherent complexes on `Y` supported on `|f|⁻¹(T)` to those
on `X` supported on `T`.  Those that it sends to zero form a thick subcategory, and `Rf_*` induces
an exact functor `Φ^T_f` from the Verdier quotient by it to `D^b_{coh,T}(X)`.  The two conditions on
`f` under which `Φ^T_f` is studied are `𝒪_X ≅ Rf_*𝒪_Y` and a bound on the dimension of the fibres.

## Main definitions

* `DCAG.DirectImageLocalization.IsStructureUnitIso`: the unit `𝒪_X ⟶ Rf_*𝒪_Y` is an
  isomorphism.
* `DCAG.DirectImageLocalization.FibreDimensionLE`: the fibres of `f` have dimension at most
  a given number.
* `DCAG.DirectImageLocalization.supportedKernel`: the kernel of `Rf_*` on
  `D^b_{coh,|f|⁻¹(T)}(Y)`.
* `DCAG.DirectImageLocalization.SupportedQuotient`, `…toSupportedQuotient`: the Verdier
  quotient and the quotient functor.
* `DCAG.DirectImageLocalization.supportedPush`: the direct image
  `D^b_{coh,|f|⁻¹(T)}(Y) ⥤ D^b_{coh,T}(X)`.
* `DCAG.DirectImageLocalization.quotientPush`: the functor `Φ^T_f`.
* `DCAG.DirectImageLocalization.quotientPushIso`: its composite with the quotient functor is
  the direct image.
* `DCAG.DirectImageLocalization.supportedInclusion`: the inclusion of
  `D^b_{coh,T'}(X)` into `D^b_{coh,T}(X)`.
* `DCAG.DirectImageLocalization.supportedPull`: the functor `Lg^*` of a flat morphism `g`
  between the categories with supports.
* `DCAG.DirectImageLocalization.supportedPushComp`: the direct image `Ra_*` for a composite
  `b ∘ a`, from `D^b_{coh,|b ∘ a|⁻¹(T)}(V)` to `D^b_{coh,|b|⁻¹(T)}(W)`.

## References

* [Lan26m] P. Lank, Definitions 2.7 and 2.12.
* [Stacks] The Stacks Project, Tags 05RI and 05RJ.

## Tags

derived direct image, Verdier quotient, support, proper morphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

attribute [instance] isTriangulated_dbCohSupported

/-! ### Conditions on a morphism -/

/-- **Definition 2.7** (`def:unit-condition`): the morphism `f : Y ⟶ X` satisfies `𝒪_X ≅ Rf_*𝒪_Y`,
that is, the unit `𝒪_X ⟶ Rf_*𝒪_Y` is an isomorphism.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  We
say that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ if the unit
$\mathcal{O}_X \to \mathbf{R}f_\ast\mathcal{O}_Y$ is an isomorphism, i.e. if
$\mathcal{O}_X \to f_\ast\mathcal{O}_Y$ is an isomorphism and
$\mathbf{R}^i f_\ast\mathcal{O}_Y = 0$ for all $i > 0$."

It is defined for every morphism of algebraic spaces.  The second form is
`isStructureUnitIso_iff`. -/
@[paper Lan26m "def:unit-condition"]
def IsStructureUnitIso (f : Y ⟶ X) : Prop :=
  IsIso (structureUnit f)

/-- The fibre `Y ×_X Spec κ(x)` of `f : Y ⟶ X` has dimension at most `e` for every `x ∈ |X|`, where
`X` is quasi-separated.  The empty fibre has dimension `⊥`, so it satisfies the bound. -/
def FibreDimensionLE (f : Y ⟶ X) (hX : IsQuasiSeparatedSpace X) (e : ℕ) : Prop :=
  ∀ x : Pts X, dimension B S hS (pullback f (Openness.residueRepresentative hX x).hom).1
    (pullback f (Openness.residueRepresentative hX x).hom).2 ≤ e

/-! ### The kernel and the quotient -/

section Quotient

variable (f : Y ⟶ X) (T : Set (Pts X))

/-- **Definition 2.12** (`def:supported-functor`), (1), the kernel: the objects `B` of
`D^b_{coh,|f|⁻¹(T)}(Y)` with `Rf_* B ≅ 0`.  They form a thick subcategory
(`isTriangulated_supportedKernel` and `isStableUnderRetracts_supportedKernel`).  An abbreviation, so
that what holds for the kernel of a functor applies.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose $T \subseteq |X|$ is a closed subset. [...] The objects $B$ of
$D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ satisfying $\mathbf{R}f_\ast B \cong 0$ form a thick
subcategory $\ker(\mathbf{R}f_\ast) \cap D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$."  It is defined
for every morphism and every set `T`. -/
@[paper Lan26m "def:supported-functor-kernel" "(kernel)"]
abbrev supportedKernel : ObjectProperty (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory :=
  ((DbCohSupported Y (ptsMap f ⁻¹' T)).ι ⋙ push f).kernel

/-- The kernel of `Rf_*` on `D^b_{coh,|f|⁻¹(T)}(Y)` is a triangulated subcategory (Stacks, Tag 05RC,
AxiomMath's `Functor.isTriangulated_and_isSaturated_kernel`). -/
instance isTriangulated_supportedKernel : (supportedKernel f T).IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- The kernel of `Rf_*` on `D^b_{coh,|f|⁻¹(T)}(Y)` is closed under direct summands. -/
instance isStableUnderRetracts_supportedKernel :
    (supportedKernel f T).IsStableUnderRetracts := inferInstance

/-- **Definition 2.12** (`def:supported-functor`), (1), the Verdier quotient of
`D^b_{coh,|f|⁻¹(T)}(Y)` by the kernel of `Rf_*` (AxiomMath's `ObjectProperty.verdierQuotient`).  An
abbreviation, so that the triangulated structure of a Verdier quotient applies.

Source statement: "Denote by $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)/\ker(\mathbf{R}f_\ast) :=
D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)/(\ker(\mathbf{R}f_\ast) \cap
D^b_{\operatorname{coh},|f|^{-1}(T)}(Y))$ the Verdier quotient." -/
@[paper Lan26m "def:supported-functor-kernel" "(quotient)"]
abbrev SupportedQuotient : Type _ := (supportedKernel f T).verdierQuotient

/-- The quotient functor from `D^b_{coh,|f|⁻¹(T)}(Y)` to its Verdier quotient by the kernel of
`Rf_*`.  An abbreviation, so that its exactness and its universal property apply. -/
abbrev toSupportedQuotient :
    (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory ⥤ SupportedQuotient f T :=
  (supportedKernel f T).trW.Q

end Quotient

/-! ### The functor on the quotient -/

section Functor

variable (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)}
  (hT : IsClosed T)

/-- The direct image `Rf_* : D^b_{coh,|f|⁻¹(T)}(Y) ⥤ D^b_{coh,T}(X)` for a proper morphism `f` to a
Noetherian algebraic space.  An abbreviation, so that what holds for the restriction of a functor to
full subcategories applies. -/
abbrev supportedPush : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory ⥤
    (DbCohSupported X T).FullSubcategory :=
  (DbCohSupported X T).lift ((DbCohSupported Y (ptsMap f ⁻¹' T)).ι ⋙ push f)
    fun A ↦ dbCohSupported_push f hX hf hT _ A.property

/-- The direct image on the supported categories commutes with the shifts. -/
instance instCommShiftSupportedPush : (supportedPush f hX hf hT).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- The direct image on the supported categories is exact. -/
instance isTriangulated_supportedPush : (supportedPush f hX hf hT).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- **Definition 2.12** (`def:supported-functor`), (2): the functor
`Φ^T_f : D^b_{coh,|f|⁻¹(T)}(Y)/ker(Rf_*) ⥤ D^b_{coh,T}(X)` induced by `Rf_*`, for a proper morphism
`f` to a Noetherian algebraic space and a closed subset `T`.  It is exact
(`isTriangulated_quotientPush`), and its composite with the quotient functor is `Rf_*`
(`quotientPushIso`).

Source statement: "By [Lemma 2.9 (2) and Lemma 2.1 (3)], $\mathbf{R}f_\ast$ induces an exact functor
$\Phi^T_f\colon D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)/\ker(\mathbf{R}f_\ast) \to
D^b_{\operatorname{coh},T}(X)$ whose composite with the quotient functor is $\mathbf{R}f_\ast$." -/
@[paper Lan26m "def:supported-functor-phi" "(functor)"]
def quotientPush : SupportedQuotient f T ⥤ (DbCohSupported X T).FullSubcategory :=
  (supportedPush f hX hf hT).liftVerdierQuotient (A := supportedKernel f T)
    (fun A hA ↦ IsZero.of_full_of_faithful_of_isZero (DbCohSupported X T).ι
      ((supportedPush f hX hf hT).obj A) hA)
    (toSupportedQuotient f T)

/-- The composite of `Φ^T_f` with the quotient functor is `Rf_*`. -/
def quotientPushIso : toSupportedQuotient f T ⋙ quotientPush f hX hf hT ≅
    supportedPush f hX hf hT :=
  (supportedPush f hX hf hT).liftVerdierQuotientIso _ _

/-- The functor `Φ^T_f` commutes with the shifts. -/
instance instCommShiftQuotientPush : (quotientPush f hX hf hT).CommShift ℤ :=
  Functor.instCommShiftLiftVerdierQuotient _ _ _

instance commShift_quotientPushIso_hom : NatTrans.CommShift (quotientPushIso f hX hf hT).hom ℤ :=
  Functor.commShift_liftVerdierQuotientIso_hom _ _ _

/-- The functor `Φ^T_f` is exact. -/
instance isTriangulated_quotientPush : (quotientPush f hX hf hT).IsTriangulated :=
  Functor.isTriangulated_liftVerdierQuotient _ _ _

/-- **Definition 2.12** (`def:supported-functor`), (2), the functor `Φ_f`: the functor `Φ^T_f` for
`T = |X|`.  An abbreviation: it is the notation for this case.

Source statement: "Set $\Phi_f := \Phi^{|X|}_f$." -/
@[paper Lan26m "def:supported-functor-phi" "(without supports)"]
abbrev quotientPushTop : SupportedQuotient f Set.univ ⥤
    (DbCohSupported X Set.univ).FullSubcategory :=
  quotientPush f hX hf isClosed_univ

end Functor

/-! ### Change of the support and flat inverse image -/

section Pull

/-- The inclusion of `D^b_{coh,T'}(X)` into `D^b_{coh,T}(X)` for `T' ⊆ T`.  An abbreviation, so that
what holds for the restriction of a functor to full subcategories applies. -/
abbrev supportedInclusion {T' T : Set (Pts X)} (h : T' ⊆ T) :
    (DbCohSupported X T').FullSubcategory ⥤ (DbCohSupported X T).FullSubcategory :=
  (DbCohSupported X T).lift (DbCohSupported X T').ι fun E ↦ ⟨E.property.1, E.property.2.trans h⟩

instance instCommShiftSupportedInclusion {T' T : Set (Pts X)} (h : T' ⊆ T) :
    (supportedInclusion h).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_supportedInclusion {T' T : Set (Pts X)} (h : T' ⊆ T) :
    (supportedInclusion h).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

variable {X' : AlgebraicSpaces B S hS}

/-- The functor `Lg^* : D^b_{coh,T}(X) ⥤ D^b_{coh,T'}(X')` of a flat morphism `g : X' ⟶ X`, for a
subset `T'` of `|X'|` that contains `|g|⁻¹(T)`.  An abbreviation, so that what holds for the
restriction of a functor to full subcategories applies. -/
abbrev supportedPull (g : X' ⟶ X) (hg : IsFlatHom g) {T : Set (Pts X)} {T' : Set (Pts X')}
    (h : ptsMap g ⁻¹' T ⊆ T') :
    (DbCohSupported X T).FullSubcategory ⥤ (DbCohSupported X' T').FullSubcategory :=
  (DbCohSupported X' T').lift ((DbCohSupported X T).ι ⋙ pull g) fun E ↦
    ⟨dbCoh_pull_of_isFlat g hg E.property.1,
      (supp_pull_subset g E.property.2).trans h⟩

instance instCommShiftSupportedPull (g : X' ⟶ X) (hg : IsFlatHom g) {T : Set (Pts X)}
    {T' : Set (Pts X')} (h : ptsMap g ⁻¹' T ⊆ T') : (supportedPull g hg h).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_supportedPull (g : X' ⟶ X) (hg : IsFlatHom g) {T : Set (Pts X)}
    {T' : Set (Pts X')} (h : ptsMap g ⁻¹' T ⊆ T') : (supportedPull g hg h).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

end Pull

/-! ### The direct image along the first factor of a composite -/

section Composite

variable {V W : AlgebraicSpaces B S hS} (a : V ⟶ W) (b : W ⟶ X) (hW : IsNoetherianSpace W)
  (ha : IsProperHom a) {T : Set (Pts X)} (hT : IsClosed (ptsMap b ⁻¹' T))

/-- The direct image `Ra_* : D^b_{coh,|b ∘ a|⁻¹(T)}(V) ⥤ D^b_{coh,|b|⁻¹(T)}(W)`.  An abbreviation,
so that what holds for the restriction of a functor to full subcategories applies. -/
abbrev supportedPushComp : (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).FullSubcategory ⥤
    (DbCohSupported W (ptsMap b ⁻¹' T)).FullSubcategory :=
  (DbCohSupported W (ptsMap b ⁻¹' T)).lift ((DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).ι ⋙ push a)
    fun A ↦ dbCohSupported_push a hW ha hT _ (ptsMap_comp_preimage a b T ▸ A.property)

instance instCommShiftSupportedPushComp : (supportedPushComp a b hW ha hT).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_supportedPushComp : (supportedPushComp a b hW ha hT).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

end Composite

end DCAG.DirectImageLocalization
