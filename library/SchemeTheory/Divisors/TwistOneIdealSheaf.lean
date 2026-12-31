/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistOneIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# The twisting sheaf `𝒪(1)` of an affine blowup

Let `I` be an ideal of a ring `R`. On the blowup `Proj (⨁ I ^ n)` of `Spec R` the twisting sheaf
`𝒪(1)` is the ideal sheaf of the exceptional divisor. On the chart given by `b` in `I`, a section of
`𝒪(1)` is divided by `b t` and multiplied by `b`.

## Main definitions

* `DCAG.Blowup.baseSection`: the function on the blowup given by an element of `R`.
* `DCAG.Blowup.chartEquiv`: the isomorphism on a chart.
* `DCAG.Blowup.twistOneIsoExceptionalIdealSheaf`: the isomorphism of `𝒪(1)` and the exceptional
  ideal sheaf.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Polynomial
open HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (moduleSections twistGrading twistingSheaf)

universe u

namespace DCAG.SheafOfModules.OModuleLocalPresheaf.LocalEquiv

attribute [local implicit_reducible] TopCat.Sheaf

variable {X : TopCat.{u}} {O : TopCat.Sheaf RingCat.{u} X}

/-- Compatible isomorphisms of two sheaves of modules on the members of an open cover glue. -/
def gluedIso {M N : _root_.SheafOfModules.{u} O} {ι : Type u}
    (E : LocalEquiv (ofSheafOfModules M ⊤) (ofSheafOfModules N ⊤) ι) : M ≅ N :=
  (_root_.SheafOfModules.fullyFaithfulForget O).preimageIso
    (PresheafOfModules.isoMk
      (fun V ↦ (E.glueLinearEquiv (isSheaf_ofSheafOfModules M ⊤)
        (isSheaf_ofSheafOfModules N ⊤) (le_top (a := V.unop))).toModuleIso)
      (fun {_ _} f ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
        exact E.glueLinearEquiv_map (isSheaf_ofSheafOfModules M ⊤)
          (isSheaf_ofSheafOfModules N ⊤) le_top (leOfHom f.unop) m))

end DCAG.SheafOfModules.OModuleLocalPresheaf.LocalEquiv

namespace DCAG.Blowup

attribute [local implicit_reducible] blowUpSpec chartImage
attribute [local instance] ProjectiveSpectrum.isPrime

variable {R : Type u} [CommRing R] (I : Ideal R)

/-! ### The two ways an open immersion acts on global sections -/

/-- The restriction to the image of an open immersion, followed by the isomorphism with the
functions on the source. -/
theorem appTop_eq_appIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    f.appTop = Y.presheaf.map (homOfLE (le_top (a := f ''ᵁ (⊤ : X.Opens)))).op ≫
      (f.appIso ⊤).hom := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE, ← Category.assoc, Scheme.Hom.naturality,
    Category.assoc, ← Functor.map_comp]
  refine Eq.trans ?_ (congrArg (fun g ↦ Scheme.Hom.app f ⊤ ≫ X.presheaf.map g)
    (Subsingleton.elim (𝟙 (op (f ⁻¹ᵁ (⊤ : Y.Opens)))) _))
  change Scheme.Hom.app f ⊤ = _
  exact (Category.comp_id _).symm.trans
    (congrArg (Scheme.Hom.app f ⊤ ≫ ·) (X.presheaf.map_id _).symm)

/-! ### Pulling a base element back to the blowup -/

/-- The function on the blowup given by an element of `R`. -/
def baseSection (r : R) : Γ(blowUpSpec I, ⊤) :=
  (toSpec I).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

/-- A homomorphism `g` sends `baseSection I r` to the value at `r` of its composite with the map
from `R`. -/
private theorem hom_baseSection_eq {S : CommRingCat.{u}} (g : Γ(blowUpSpec I, ⊤) ⟶ S)
    (φ : CommRingCat.of R ⟶ S)
    (h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (toSpec I).appTop ≫ g = φ) (r : R) :
    g.hom (baseSection I r) = φ.hom r :=
  congrArg (fun k : CommRingCat.of R ⟶ S ↦ k.hom r) h

/-- The value of `baseSection I r` at a point is the fraction `r / 1`. -/
theorem baseSection_val (r : R) (x : ProjectiveSpectrum.top (reesGrading I)) :
    HomogeneousLocalization.val ((baseSection I r).1 ⟨x, trivial⟩) =
      algebraMap (reesAlgebra I) (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
        ((reesGradingZeroEquiv I r : reesGrading I 0) : reesAlgebra I) := by
  have hb : baseSection I r =
      (Proj.toSpecZero (reesGrading I)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (reesGrading I 0))).inv
          (reesGradingZeroEquiv I r)) :=
    hom_baseSection_eq I (𝟙 _) _ (by
      rw [Category.comp_id, toSpec, Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality]) r
  rw [hb]
  exact DCAG.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val (reesGrading I)
    (reesGradingZeroEquiv I r) x

/-- On the chart given by `b`, the function `b` is the generator of the exceptional ideal. -/
theorem chartSections_baseSection {b : R} (hb : b ∈ I) :
    (chartSections I hb).hom.hom
        (((blowUpSpec I).presheaf.map (homOfLE (le_top (a := chartImage I hb))).op).hom
          (baseSection I b))
      = (chartGamma I hb).inv.hom (chartAwayMap I hb b) := by
  have h3 : ((awayChartι I hb).appTop).hom (baseSection I b) =
      (chartGamma I hb).inv.hom (chartAwayMap I hb b) :=
    hom_baseSection_eq I _ (CommRingCat.ofHom (chartAwayMap I hb) ≫ (chartGamma I hb).inv)
      (by rw [← Scheme.Hom.comp_appTop, awayι_comp_toSpec, ← Scheme.ΓSpecIso_inv_naturality]) b
  rw [← h3, appTop_eq_appIso, CommRingCat.hom_comp, RingHom.comp_apply]

/-- The generator of the exceptional ideal on the chart given by `b` is the restriction of `b`. -/
theorem chartGenerator_eq_baseSection {b : R} (hb : b ∈ I) :
    chartGenerator I hb =
      ((blowUpSpec I).presheaf.map (homOfLE (le_top (a := chartImage I hb))).op).hom
        (baseSection I b) := by
  rw [chartGenerator, ← chartSections_baseSection I hb, ← CommRingCat.comp_apply,
    Iso.hom_inv_id, CommRingCat.id_apply]

/-- On the chart given by `b`, the inverse image of the center is generated by `b`. -/
theorem ideal_comap_toSpec_eq_span_baseSection
    (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I) :
    (J.comap (toSpec I)).ideal ⟨chartImage I hb, isAffineOpen_chartImage I hb⟩ =
      Ideal.span {((blowUpSpec I).presheaf.map
        (homOfLE (le_top (a := chartImage I hb))).op).hom (baseSection I b)} := by
  rw [← chartGenerator_eq_baseSection]
  exact ideal_comap_toSpec_eq_span_chartGenerator I J hJ hb

/-- On the chart given by `b`, the function `b` is not a zero divisor. -/
theorem baseSection_mem_nonZeroDivisors {b : R} (hb : b ∈ I) :
    ((blowUpSpec I).presheaf.map (homOfLE (le_top (a := chartImage I hb))).op).hom
        (baseSection I b) ∈ nonZeroDivisors Γ(blowUpSpec I, chartImage I hb) := by
  rw [← chartGenerator_eq_baseSection]
  exact isRegular_iff_mem_nonZeroDivisors.mp (isRegular_chartGenerator I hb)

/-! ### The comparisons over two charts agree -/

/-- In the Rees algebra, `a * (b t) = b * (a t)`. -/
theorem reesGradingZero_mul_reesDegOne_comm {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    ((reesGradingZeroEquiv I a : reesGrading I 0) : reesAlgebra I) * reesDegOne I hb
      = ((reesGradingZeroEquiv I b : reesGrading I 0) : reesAlgebra I) * reesDegOne I ha := by
  refine Subtype.ext ?_
  have h : ∀ {c d : R} (hd : d ∈ I),
      ((((reesGradingZeroEquiv I c : reesGrading I 0) : reesAlgebra I) * reesDegOne I hd :
        reesAlgebra I) : R[X]) = monomial 1 (c * d) := by
    intro c d hd
    rw [Subalgebra.coe_mul, coe_coe_reesGradingZeroEquiv, coe_reesDegOne_eq_C_mul_X,
      ← C_mul_X_pow_eq_monomial, pow_one, C_mul]
    ring
  rw [h hb, h ha, mul_comm]

/-- On the intersection of the charts given by `a` and `b`, the product of `a` and the generator `b
t` of `𝒪(1)` is the product of `b` and `a t`. -/
theorem baseSection_mul_trivializingFun_comm {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    {W : Opens (ProjectiveSpectrum.top (reesGrading I))}
    (hWa : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I ha))
    (hWb : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb)) (x : W) :
    HomogeneousLocalization.val ((baseSection I a).1 ⟨x.1, trivial⟩) *
        DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun (reesGrading I) 1 hWb x
      = HomogeneousLocalization.val ((baseSection I b).1 ⟨x.1, trivial⟩) *
        DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun (reesGrading I) 1 hWa x := by
  rw [baseSection_val, baseSection_val,
    DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun,
    DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun,
    ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Int.toNat_one, pow_one,
    show ((-1 : ℤ)).toNat = 0 from rfl, pow_zero, one_mul]
  rw [reesGradingZero_mul_reesDegOne_comm I ha hb]

/-! ### The chartwise comparison of `𝒪(1)` with the exceptional ideal sheaf -/

/-- The function on an open of the blowup given by an element of `R`. -/
def baseSectionRes (r : R) (W : (blowUpSpec I).Opens) : Γ(blowUpSpec I, W) :=
  ((blowUpSpec I).presheaf.map (homOfLE (le_top (a := W))).op).hom (baseSection I r)

/-- The quotient of a section of `𝒪(1)` by the generator `b t` on the chart given by `b`. -/
def chartCoeff {b : R} (hb : b ∈ I) {W : (blowUpSpec I).Opens}
    (hW : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb))
    (t : moduleSections (reesGrading I) (twistGrading (reesGrading I) 1) W) :
    Γ(blowUpSpec I, W) :=
  (trivializingEquiv (reesGrading I) (reesDegOne_mem_reesGrading I hb) 1 hW).symm t

/-- The product of `chartCoeff` and `b t` is the section. -/
theorem chartCoeff_val_mul {b : R} (hb : b ∈ I) {W : (blowUpSpec I).Opens}
    (hW : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb))
    (t : moduleSections (reesGrading I) (twistGrading (reesGrading I) 1) W) (x : W) :
    HomogeneousLocalization.val ((chartCoeff I hb hW t).1 x) *
      trivializingFun (reesGrading I) 1 hW x = t.1 x := by
  have h : (trivializingEquiv (reesGrading I) (reesDegOne_mem_reesGrading I hb) 1 hW)
      (chartCoeff I hb hW t) = t :=
    (trivializingEquiv (reesGrading I) (reesDegOne_mem_reesGrading I hb) 1 hW).apply_symm_apply t
  conv_rhs => rw [← h]
  rfl

/-- On the intersection of the charts given by `a` and `b`, the products of `chartCoeff` with `a`
and with `b` agree. -/
theorem chartCoeff_mul_baseSectionRes_comm {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    {W : (blowUpSpec I).Opens}
    (hWa : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I ha))
    (hWb : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb))
    (t : moduleSections (reesGrading I) (twistGrading (reesGrading I) 1) W) :
    chartCoeff I ha hWa t * baseSectionRes I a W
      = chartCoeff I hb hWb t * baseSectionRes I b W := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  have hA := chartCoeff_val_mul I ha hWa t x
  have hB := chartCoeff_val_mul I hb hWb t x
  have hc : HomogeneousLocalization.val ((baseSectionRes I a W).1 x) *
        trivializingFun (reesGrading I) 1 hWb x
      = HomogeneousLocalization.val ((baseSectionRes I b W).1 x) *
        trivializingFun (reesGrading I) 1 hWa x :=
    baseSection_mul_trivializingFun_comm I ha hb hWa hWb x
  change HomogeneousLocalization.val ((chartCoeff I ha hWa t).1 x * (baseSectionRes I a W).1 x)
      = HomogeneousLocalization.val ((chartCoeff I hb hWb t).1 x * (baseSectionRes I b W).1 x)
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul]
  refine ((isUnit_trivializingFun (reesGrading I) 1 hWa x).mul
    (isUnit_trivializingFun (reesGrading I) 1 hWb x)).mul_right_cancel ?_
  linear_combination
    (HomogeneousLocalization.val ((baseSectionRes I a W).1 x) *
        trivializingFun (reesGrading I) 1 hWb x) * hA -
      (HomogeneousLocalization.val ((baseSectionRes I b W).1 x) *
        trivializingFun (reesGrading I) 1 hWa x) * hB + t.1 x * hc

/-- `chartCoeff` commutes with restriction. -/
theorem chartCoeff_map {b : R} (hb : b ∈ I) {V W : (blowUpSpec I).Opens}
    (hV : V ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb))
    (hW : W ≤ ProjectiveSpectrum.basicOpen (reesGrading I) (reesDegOne I hb)) (hWV : W ≤ V)
    (t : moduleSections (reesGrading I) (twistGrading (reesGrading I) 1) V) :
    chartCoeff I hb hW ((twistingSheaf (reesGrading I) 1).val.restrictₛₗ (homOfLE hWV).op t)
      = ((blowUpSpec I).presheaf.map (homOfLE hWV).op).hom (chartCoeff I hb hV t) :=
  Subtype.ext (funext fun x ↦ eq_of_val_mul_eq (reesGrading I) 1 hW x
    ((chartCoeff_val_mul I hb hW _ x).trans
      (chartCoeff_val_mul I hb hV t ⟨x.1, hWV x.2⟩).symm))

/-! ### The comparison glued over the charts -/

/-- The charts given by the elements of `I` cover the blowup. -/
theorem iSup_chartImage_eq_top : ⨆ b : I, chartImage I b.2 = ⊤ := by
  refine top_unique fun y _ ↦ ?_
  obtain ⟨f, hyf⟩ : ∃ f : reesGrading I 1,
      y ∈ Proj.basicOpen (reesGrading I) ((f : reesAlgebra I)) := by
    have hy : y ∈ (⊤ : (AlgebraicGeometry.Proj (reesGrading I)).Opens) := trivial
    rw [← iSup_basicOpen_reesGrading_one_eq_top I] at hy
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  obtain ⟨b, hb, hfeq⟩ : ∃ (b : R) (hb : b ∈ I), (f : reesAlgebra I) = reesDegOne I hb := by
    refine ⟨((f : reesAlgebra I) : R[X]).coeff 1,
      by simpa [pow_one] using (f : reesAlgebra I).2 1, ?_⟩
    exact Subtype.ext (coe_eq_monomial I f.2)
  rw [hfeq] at hyf
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, hb⟩, by rwa [chartImage_eq_basicOpen]⟩

/-- The ideal sheaf of the exceptional divisor, as a sheaf of modules on `Proj`. -/
abbrev exceptionalIdealSheaf (J : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.SheafOfModules.{u} (projRingSheaf (reesGrading I)) :=
  DCAG.ClosedImmersion.idealSheaf (J.comap (toSpec I)).subschemeι.toLRSHom.toShHom

/-- The trivialization of the exceptional ideal sheaf on the chart given by `b`, with generator `b`.
-/
def chartTrivialization (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I) :
    DCAG.SheafDescent.Trivialization (blowUpSpec I).presheaf
      (exceptionalIdealSheaf I J).val (chartImage I hb) :=
  DCAG.CartierAffineLocalConverse.trivialization (J.comap (toSpec I))
    ⟨chartImage I hb, isAffineOpen_chartImage I hb⟩ (baseSectionRes I b (chartImage I hb))
    (baseSection_mem_nonZeroDivisors I hb) (ideal_comap_toSpec_eq_span_baseSection I J hJ hb)

/-- `baseSectionRes` commutes with restriction. -/
theorem map_baseSectionRes {V W : (blowUpSpec I).Opens} (hWV : W ≤ V) (r : R) :
    ((blowUpSpec I).presheaf.map (homOfLE hWV).op).hom (baseSectionRes I r V)
      = baseSectionRes I r W :=
  (congrArg (fun k : Γ(blowUpSpec I, ⊤) ⟶ Γ(blowUpSpec I, W) ↦ k.hom (baseSection I r))
    ((blowUpSpec I).presheaf.map_comp (homOfLE (le_top (a := V))).op (homOfLE hWV).op)).symm

/-- The trivialization of `𝒪(1)` on the chart given by `b`, with generator `b t`. -/
def chartTwistEquiv {b : R} (hb : b ∈ I) {V : (blowUpSpec I).Opens}
    (hV : V ≤ chartImage I hb) :
    ToType ((projRingSheaf (reesGrading I)).obj.obj (op V))
      ≃ₗ[ToType ((projRingSheaf (reesGrading I)).obj.obj (op V))]
        ((twistingSheaf (reesGrading I) 1).val.obj (op V)) :=
  trivializingEquiv (reesGrading I) (reesDegOne_mem_reesGrading I hb) 1
    (hV.trans (chartImage_eq_basicOpen I hb).le)

/-- The trivialization of the exceptional ideal sheaf on an open of the chart given by `b`. -/
def chartIdealEquiv (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I)
    {V : (blowUpSpec I).Opens} (hV : V ≤ chartImage I hb) :
    ((exceptionalIdealSheaf I J).val.obj (op V))
      ≃ₗ[ToType ((projRingSheaf (reesGrading I)).obj.obj (op V))]
        ToType ((projRingSheaf (reesGrading I)).obj.obj (op V)) :=
  (chartTrivialization I J hJ hb).θ V (homOfLE hV)

/-- The isomorphism from `𝒪(1)` to the exceptional ideal sheaf on an open of the chart given by `b`:
the generator `b t` is sent to `b`. -/
def chartEquiv (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I)
    {V : (blowUpSpec I).Opens} (hV : V ≤ chartImage I hb) :
    ((twistingSheaf (reesGrading I) 1).val.obj (op V))
      ≃ₗ[ToType ((projRingSheaf (reesGrading I)).obj.obj (op V))]
        ((exceptionalIdealSheaf I J).val.obj (op V)) :=
  (chartTwistEquiv I hb hV).symm.trans (chartIdealEquiv I J hJ hb hV).symm

/-- The function given by `chartEquiv` at a section `t` is the product of `chartCoeff` and `b`. -/
theorem incl_app_chartEquiv (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I)
    {V : (blowUpSpec I).Opens} (hV : V ≤ chartImage I hb)
    (t : (twistingSheaf (reesGrading I) 1).val.obj (op V)) :
    ((DCAG.CartierAffineLocal.incl (J.comap (toSpec I))).val.app (op V)).hom
        (chartEquiv I J hJ hb hV t)
      = chartCoeff I hb (hV.trans (chartImage_eq_basicOpen I hb).le) t *
        baseSectionRes I b V := by
  have ha : (chartTrivialization I J hJ hb).θ V (homOfLE hV) (chartEquiv I J hJ hb hV t)
      = chartCoeff I hb (hV.trans (chartImage_eq_basicOpen I hb).le) t :=
    (chartIdealEquiv I J hJ hb hV).apply_symm_apply _
  refine Eq.trans (DCAG.CartierAffineLocalConverse.incl_app_eq_θ_mul (J.comap (toSpec I))
    ⟨chartImage I hb, isAffineOpen_chartImage I hb⟩ (baseSectionRes I b (chartImage I hb))
    (baseSection_mem_nonZeroDivisors I hb) (ideal_comap_toSpec_eq_span_baseSection I J hJ hb)
    (homOfLE hV) (chartEquiv I J hJ hb hV t) _ ha) ?_
  exact congrArg _ (map_baseSectionRes I hV b)

/-- The isomorphisms `chartEquiv` on two charts agree on the intersection. -/
theorem chartEquiv_agree (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    {V : (blowUpSpec I).Opens} (hVa : V ≤ chartImage I ha) (hVb : V ≤ chartImage I hb)
    (t : (twistingSheaf (reesGrading I) 1).val.obj (op V)) :
    chartEquiv I J hJ ha hVa t = chartEquiv I J hJ hb hVb t :=
  DCAG.CartierAffineLocal.injective_incl_app (J.comap (toSpec I)) V
    ((incl_app_chartEquiv I J hJ ha hVa t).trans
      ((chartCoeff_mul_baseSectionRes_comm I ha hb _ _ t).trans
        (incl_app_chartEquiv I J hJ hb hVb t).symm))

/-- `chartEquiv` commutes with restriction. -/
theorem chartEquiv_map (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) {b : R} (hb : b ∈ I)
    {V W : (blowUpSpec I).Opens} (hV : V ≤ chartImage I hb) (hWV : W ≤ V)
    (t : (twistingSheaf (reesGrading I) 1).val.obj (op V)) :
    chartEquiv I J hJ hb (hWV.trans hV)
        ((twistingSheaf (reesGrading I) 1).val.restrictₛₗ (homOfLE hWV).op t)
      = (exceptionalIdealSheaf I J).val.restrictₛₗ (homOfLE hWV).op
          (chartEquiv I J hJ hb hV t) := by
  refine DCAG.CartierAffineLocal.injective_incl_app (J.comap (toSpec I)) W ?_
  have hL := incl_app_chartEquiv I J hJ hb (hWV.trans hV)
    ((twistingSheaf (reesGrading I) 1).val.restrictₛₗ (homOfLE hWV).op t)
  have hnat := PresheafOfModules.naturality_apply
    (DCAG.CartierAffineLocal.incl (J.comap (toSpec I))).val (homOfLE hWV).op
    (chartEquiv I J hJ hb hV t)
  have hR := incl_app_chartEquiv I J hJ hb hV t
  have hc := chartCoeff_map I hb (hV.trans (chartImage_eq_basicOpen I hb).le)
    ((hWV.trans hV).trans (chartImage_eq_basicOpen I hb).le) hWV t
  refine hL.trans (Eq.symm (hnat.trans ?_))
  refine (congrArg ((blowUpSpec I).presheaf.map (homOfLE hWV).op).hom hR).trans ?_
  refine (map_mul ((blowUpSpec I).presheaf.map (homOfLE hWV).op).hom _ _).trans ?_
  refine (congrArg (fun y ↦ y * ((blowUpSpec I).presheaf.map (homOfLE hWV).op).hom
    (baseSectionRes I b V)) hc.symm).trans ?_
  exact congrArg (fun z ↦ chartCoeff I hb
    ((hWV.trans hV).trans (chartImage_eq_basicOpen I hb).le)
    ((twistingSheaf (reesGrading I) 1).val.restrictₛₗ (homOfLE hWV).op t) * z)
    (map_baseSectionRes I hWV b)

/-- The isomorphisms `chartEquiv` on the charts given by the elements of `I`, as a gluing datum. -/
def twistOneLocalEquiv (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) :
    DCAG.SheafOfModules.OModuleLocalPresheaf.LocalEquiv
      (DCAG.SheafOfModules.OModuleLocalPresheaf.ofSheafOfModules
        (twistingSheaf (reesGrading I) 1) ⊤)
      (DCAG.SheafOfModules.OModuleLocalPresheaf.ofSheafOfModules
        (exceptionalIdealSheaf I J) ⊤) I where
  cover k := chartImage I k.2
  cover_le _ := le_top
  le_iSup_cover := (iSup_chartImage_eq_top I).ge
  equiv k _ hV := chartEquiv I J hJ k.2 hV
  equiv_map k _ _ hV hWV t := chartEquiv_map I J hJ k.2 hV hWV t
  equiv_agree k l _ hk hl t := chartEquiv_agree I J hJ k.2 l.2 hk hl t

/-- On the blowup of `Spec R` in `I`, the twisting sheaf `𝒪(1)` is the ideal sheaf of the
exceptional divisor. -/
def twistOneIsoExceptionalIdealSheaf (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hJ : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (J.ideal ⟨⊤, isAffineOpen_top _⟩) = I) :
    twistingSheaf (reesGrading I) 1 ≅ exceptionalIdealSheaf I J :=
  (twistOneLocalEquiv I J hJ).gluedIso

/-- The isomorphism `twistOneIsoExceptionalIdealSheaf` for the ideal sheaf given by `I`. -/
def twistOneIsoExceptionalIdealSheafOfIdealTop :
    twistingSheaf (reesGrading I) 1 ≅
      exceptionalIdealSheaf I (Scheme.IdealSheafData.ofIdealTop
        (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)) :=
  twistOneIsoExceptionalIdealSheaf I _ (map_ideal_ofIdealTop_comap_eq I)

end DCAG.Blowup

end
