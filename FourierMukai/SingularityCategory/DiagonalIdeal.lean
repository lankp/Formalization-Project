/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Examples.EllipticFibration.IdealSheafResults
import FourierMukai.Examples.EllipticFibration.StructureTransform
import FourierMukai.IntegralTransform.Kernels.KernelTriangle
import FourierMukai.Perfectness.Locality.FlatDescent
import FourierMukai.Perfectness.Regular
import FourierMukai.SingularityCategory.AdjointPair
import FourierMukai.SingularityCategory.NaturalTransformation
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# The transform of the ideal sheaf of the diagonal and the counit

Let `f : Y ⟶ S'` be a proper flat morphism of algebraic spaces and `𝓘` the ideal sheaf of its
diagonal.  The integral transform `Φ_𝓘` is the fibre of the counit of `Lf^* ⊣ Rf_*`.  If
`𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism, then `Φ_𝓘` vanishes on the image of `Lf^*`.  If `S'` is
regular, then the cone of `A ⟶ Φ_𝓘(A)[1]` is perfect for `A ∈ D^b_coh(Y)`, and `Φ_𝓘` induces `[-1]`
on `D_sg(Y)`.

## Main results

* `FourierMukai.SingularityCategory.exists_distinguished_counit_idealSheaf`: Lemma 7.4 (1).
* `FourierMukai.SingularityCategory.isZero_transformOver_idealSheaf_pull`: Lemma 7.4 (2).
* `FourierMukai.SingularityCategory.nonempty_transformSg_idealSheaf_iso`: `Φ_𝓘^sg ≅ [-1]` over a
  regular base.
* `FourierMukai.SingularityCategory.isEquivalence_transformSg_idealSheaf`: Proposition 1.9.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Proposition 1.9 and
  Lemma 7.4.

## Tags

diagonal, ideal sheaf, integral transform, counit, projection formula
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.SingularityCategory

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.Examples.Elliptic
  FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic
  FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The unit is invertible if it is at the structure sheaf**: let `g : X' ⟶ X` be quasi-compact
and quasi-separated such that `𝒪_X ⟶ Rg_*𝒪_{X'}` is an isomorphism.  Then the unit
`A ⟶ Rg_*Lg^*A` is an isomorphism for `A ∈ D_qc(X)`, by the projection formula. -/
theorem isIso_pullPushAdj_unit_app {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (hqc : IsQuasiCompact B S hS g.hom) (hqs : IsQuasiSeparated B S hS g.hom)
    (h : IsIso (structureUnit g)) {A : D B S hS X} (hA : Dqc X A) :
    IsIso ((pullPushAdj g).unit.app A) := by
  have hp : IsIso (smallEtaleProjectionFormulaMap B S hS g (structureObj X') A) :=
    isIso_smallEtaleProjectionFormulaMap B S hS _ hqc hqs _ (Dqc_structureObj X') _ hA
  have h₁ : IsIso ((pullPushAdj g).unit.app (tensorObj A (structureObj X))) := by
    have key := structureUnit_projectionFormulaMap g A
    have : IsIso (((tensor X).obj A).map (structureUnit g) ≫
        ((tensorBraiding X).inv.app ((push g).obj (structureObj X'))).app A ≫
          smallEtaleProjectionFormulaMap B S hS g (structureObj X') A) := inferInstance
    exact IsIso.of_isIso_fac_right key.symm
  have hn := (pullPushAdj g).unit.naturality ((tensorUnitRightIso X).hom.app A)
  have h₂ : IsIso ((pullPushAdj g).unit.app A ≫
      (pull g ⋙ push g).map ((tensorUnitRightIso X).hom.app A)) :=
    hn ▸ IsIso.comp_isIso' inferInstance h₁
  exact IsIso.of_isIso_comp_right _ ((pull g ⋙ push g).map ((tensorUnitRightIso X).hom.app A))

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- **The triangle of the counit, naturally**: let `f : Y ⟶ S'` be proper and flat, `𝓘` the ideal
sheaf of its diagonal and `ε` the counit of `Lf^* ⊣ Rf_*`.  There is a natural transformation
`h : 1 ⟶ Φ_𝓘[1]` on `D_qc(Y)`, induced by the boundary morphism `(Δ_f)_*𝒪_Y ⟶ 𝓘[1]`, such that for
every `A ∈ D_qc(Y)` there is a distinguished triangle
`Φ_𝓘(A) ⟶ Lf^*Rf_*A ⟶ A ⟶ Φ_𝓘(A)[1]` with second morphism `ε_A` and third morphism `h_A`. -/
theorem exists_natTrans_distinguished_counit_idealSheaf (hf : IsProperHom f) (hfl : IsFlatHom f) :
    ∃ h : (Dqc Y).ι ⟶
        (Dqc Y).ι ⋙ transformOver f f (idealSheaf f) ⋙ shiftFunctor (D B S hS Y) (1 : ℤ),
      ∀ A : (Dqc Y).FullSubcategory,
        ∃ a : (transformOver f f (idealSheaf f)).obj A.obj ⟶ (pull f).obj ((push f).obj A.obj),
          Triangle.mk a ((pullPushAdj f).counit.app A.obj) (h.app A) ∈ distTriang (D B S hS Y) := by
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  have hd (A : (Dqc Y).FullSubcategory) :
      IsIso ((Functor.whiskerLeft (Dqc Y).ι (diagTrans f)).app A) :=
    isIso_diagTrans_app f hf A.property
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (Dqc Y).ι (diagTrans f))
  let d := asIso (Functor.whiskerLeft (Dqc Y).ι (diagTrans f))
  let δ : transformOver f f (diagKernel f) ⟶
      transformOver f f (idealSheaf f) ⋙ shiftFunctor (D B S hS Y) (1 : ℤ) :=
    (spanTransformMap _ _ (diagIdealTriangle f).mor₃ ≫
      (spanTransformShiftIso _ _ (diagIdeal f) 1).hom) ≫
        Functor.whiskerRight (transformOverMap f f e.hom) _
  refine ⟨d.inv ≫ Functor.whiskerLeft (Dqc Y).ι δ, fun A ↦ ?_⟩
  let e₁ : (transformOver f f (diagIdeal f)).obj A.obj ≅
      (transformOver f f (idealSheaf f)).obj A.obj :=
    (kernelFunctor (pullback.fst f f) (pullback.snd f f) A.obj).mapIso e
  have := isIso_structureBaseChange_app f hf.2.1.2 (isQuasiSeparated_of_isProper hf) hfl A.property
  let T := spanTransform_distinguished (pullback.fst f f) (pullback.snd f f) (diagIdealTriangle f)
    (diagIdealTriangle_distinguished f) A.obj
  let e₂ := asIso ((structureBaseChange f).app A.obj)
  let e₃ : (transformOver f f (diagKernel f)).obj A.obj ≅ A.obj := d.app A
  have hc : (pullPushAdj f).counit.app A.obj =
      e₂.hom ≫ (spanTransformMap (pullback.fst f f) (pullback.snd f f)
        (structureUnit (pullback.diagonal f))).app A.obj ≫ e₃.hom :=
    (congrArg (·.app A.obj) (structureBaseChange_comp_structureEval f)).symm
  refine ⟨e₁.inv ≫ (spanTransformMap _ _ (diagIdealTriangle f).mor₁).app A.obj ≫ e₂.inv,
    isomorphic_distinguished _ T _ (Triangle.isoMk _ _ e₁.symm e₂ e₃.symm ?_ ?_ ?_)⟩
  · exact (Category.assoc _ _ _).trans (congrArg (e₁.inv ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂.inv_hom_id).trans
        (Category.comp_id _))))
  · refine (congrArg (· ≫ e₃.inv) hc).trans ((Category.assoc _ _ _).trans
      (congrArg (e₂.hom ≫ ·) ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃.hom_inv_id).trans
      (Category.comp_id _))
  · have he : e₁.hom⟦(1 : ℤ)⟧' ≫ e₁.inv⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← Functor.map_comp, e₁.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (Category.assoc _ _ _).trans (congrArg (e₃.inv ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))))

/-- **Lemma 7.4** (`lem:diagonal_ideal_kills_pullbacks`) (1): let `f : Y ⟶ S'` be proper and flat,
`𝓘` the ideal sheaf of its diagonal and `ε` the counit of `Lf^* ⊣ Rf_*`.  For every `A ∈ D_qc(Y)`
there is a distinguished triangle `Φ_𝓘(A) ⟶ Lf^*Rf_*A ⟶ A ⟶ Φ_𝓘(A)[1]` whose second morphism is
`ε_A`.

Source statement: "Let $f\colon Y \to S$ be a proper flat morphism of Noetherian algebraic spaces.
Denote by $\mathcal{I}_{\Delta_f}$ the ideal sheaf of the diagonal $\Delta_f \colon Y \to Y\times_S
Y$. Set $\epsilon$ to be the counit of $\mathbf{L}f^\ast \dashv \mathbf{R}f_\ast$. (1) For every
$B\in D_{\operatorname{qc}}(Y)$, there exists a distinguished triangle
$\Phi_{\mathcal{I}_{\Delta_f}}(B) \to \mathbf{L}f^\ast \mathbf{R}f_\ast B
\xrightarrow{\epsilon_B} B \to \Phi_{\mathcal{I}_{\Delta_f}}(B)[1]$."  The spaces need not be
Noetherian. -/
@[paper Lan26g "lem:diagonal_ideal_kills_pullbacks1"]
theorem exists_distinguished_counit_idealSheaf (hf : IsProperHom f) (hfl : IsFlatHom f)
    {A : D B S hS Y} (hA : Dqc Y A) :
    ∃ (a : (transformOver f f (idealSheaf f)).obj A ⟶ (pull f).obj ((push f).obj A))
      (b : A ⟶ ((transformOver f f (idealSheaf f)).obj A)⟦(1 : ℤ)⟧),
      Triangle.mk a ((pullPushAdj f).counit.app A) b ∈ distTriang (D B S hS Y) := by
  obtain ⟨h, hT⟩ := exists_natTrans_distinguished_counit_idealSheaf f hf hfl
  obtain ⟨a, ha⟩ := hT ⟨A, hA⟩
  exact ⟨a, h.app ⟨A, hA⟩, ha⟩

/-- **Lemma 7.4** (`lem:diagonal_ideal_kills_pullbacks`) (2): let `f : Y ⟶ S'` be proper and flat
such that `𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism, and `𝓘` the ideal sheaf of its diagonal.  Then
`Φ_𝓘(Lf^*A) = 0` for `A ∈ D_qc(S')`.

Source statement: "Let $f\colon Y \to S$ be a proper flat morphism of Noetherian algebraic spaces.
Denote by $\mathcal{I}_{\Delta_f}$ the ideal sheaf of the diagonal $\Delta_f \colon Y \to Y\times_S
Y$. Set $\epsilon$ to be the counit of $\mathbf{L}f^\ast \dashv \mathbf{R}f_\ast$. [...] (2) If the
canonical morphism $\mathcal{O}_S \to \mathbf{R}f_\ast \mathcal{O}_Y$ is an isomorphism, then for
all $A\in D_{\operatorname{qc}}(S)$, we have $\Phi_{\mathcal{I}_{\Delta_f}}(\mathbf{L}f^\ast A)
\cong 0$." -/
@[paper Lan26g "lem:diagonal_ideal_kills_pullbacks2"]
theorem isZero_transformOver_idealSheaf_pull (hf : IsProperHom f) (hfl : IsFlatHom f)
    (h : IsIso (structureUnit f)) {A : D B S hS S'} (hA : Dqc S' A) :
    IsZero ((transformOver f f (idealSheaf f)).obj ((pull f).obj A)) := by
  have hu := isIso_pullPushAdj_unit_app f hf.2.1.2 (isQuasiSeparated_of_isProper hf) h hA
  have hε : IsIso ((pullPushAdj f).counit.app ((pull f).obj A)) := by
    have := (pullPushAdj f).left_triangle_components A
    exact IsIso.of_isIso_fac_left this
  obtain ⟨a, b, hT⟩ := exists_distinguished_counit_idealSheaf f hf hfl
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f A hA)
  exact (Triangle.isZero₁_iff_isIso₂ _ hT).2 hε

/-! ### The induced functor on the singularity category -/

section Regular

variable {hZ : B.Contains (⊤_ Scheme.{u})} (hS' : IsNoetherianSpace hZ S') (hf : IsProperHom f)

include hS' hf in
/-- The ideal sheaf of the diagonal of a proper morphism to a Noetherian algebraic space lies in
`D^b_coh(Y ×_{S'} Y)`. -/
theorem dbCoh_idealSheaf : DbCoh _ (idealSheaf f) := by
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  exact (DbCoh _).prop_of_iso e (dbCoh_diagIdeal hZ f hS' hf)

variable (hI : DbCoh _ (idealSheaf f)) (h₁ : IsRelPerfOverFst f f (idealSheaf f))
  (h₂ : IsRelPerfOverSnd f f (idealSheaf f))

/-- Let `f : Y ⟶ S'` be proper and flat with `S'` Noetherian and regular, and `𝓘` the ideal sheaf of
its diagonal.  Then `Φ_𝓘^sg ≅ [-1]` on `D_sg(Y)`. -/
theorem nonempty_transformSg_idealSheaf_iso (hfl : IsFlatHom f) (hreg : IsRegularSpace S') :
    Nonempty (transformSg f f hS' hf hf hI h₁ h₂ ≅ shiftFunctor (Dsg Y) (-1 : ℤ)) := by
  obtain ⟨h, hT⟩ := exists_natTrans_distinguished_counit_idealSheaf f hf hfl
  refine nonempty_dsgMap_iso_shiftFunctor _ _ _
    (Functor.whiskerLeft (ObjectProperty.ιOfLE dbCoh_le_dqc) h) fun A ↦ ?_
  obtain ⟨a, ha⟩ := hT ⟨A.obj, dbCoh_le_dqc _ A.property⟩
  have hp : Perf Y ((pull f).obj ((push f).obj A.obj)) :=
    FourierMukai.Perfectness.perf_pull f (Perfectness.dbCoh_le_perf_of_isRegularSpace hS'.1 hreg _
      (BaseChange.dbCoh_push_of_isProper hZ f hS' hf A.property))
  have : (Perf Y).IsTriangulated := perfectProperty_isTriangulated Y
  exact ObjectProperty.trW.mk' (Perf Y) (rot_of_distTriang _ ha) hp

/-- **Proposition 1.9** (`prop:ideal_sheaf_diagonal`): let `f : Y ⟶ S'` be a proper flat morphism of
Noetherian algebraic spaces with `S'` regular, and `𝓘` the ideal sheaf of its diagonal.  Then `Φ_𝓘`
induces an autoequivalence of `D_sg(Y)`.

Source statement: "Let $f\colon Y \to S$ be a proper flat morphism of Noetherian algebraic spaces
where $S$ is regular. Denote by $\Delta_f \colon Y \to Y\times_S Y$ the diagonal morphism of $f$
with associated ideal sheaf $\mathcal{I}_{\Delta_f}\subseteq \mathcal{O}_{Y\times_S Y}$. Then
$\Phi_{\mathcal{I}_{\Delta_f}}$ induces an autoequivalence on $D_{\operatorname{sg}}(Y)$."  The
three properties of `𝓘` that define `Φ_𝓘^sg` hold by `dbCoh_idealSheaf` and
`isRelativelyPerfect_fst_snd_idealSheaf`. -/
@[paper Lan26g "prop:ideal_sheaf_diagonal"]
theorem isEquivalence_transformSg_idealSheaf (hfl : IsFlatHom f) (hreg : IsRegularSpace S') :
    (transformSg f f hS' hf hf hI h₁ h₂).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_transformSg_idealSheaf_iso f hS' hf hI h₁ h₂ hfl hreg
  exact Functor.isEquivalence_of_iso e.symm

end Regular

end FourierMukai.SingularityCategory
