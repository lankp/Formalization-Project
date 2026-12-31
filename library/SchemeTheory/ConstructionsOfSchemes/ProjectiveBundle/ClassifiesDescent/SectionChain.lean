/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/ClassifiesDescent/SectionChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Descent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a projective bundle over an affine open: the twisting sheaf

Let `ℱ` be a quasi-coherent sheaf on a scheme `X`, `π : ℙ(ℱ) ⟶ X` its projective bundle and `V` an
affine open of `X`. A morphism to `ℙ(ℱ)` over `V` factors through the chart `Proj Γ(V, Sym ℱ)`, and
the inverse image of `𝒪(1)` is then that of the twisting sheaf of the chart. This isomorphism
carries the section that the tautological map gives for `m ∈ Γ(V, ℱ)` to the inverse image of the
section `m` of degree one.

## Main definitions

* `DCAG.RelativeProj.sectionChartMap`: the morphism `V ⟶ Proj Γ(V, Sym ℱ)` given by a section of
  `π`.

## Main results

* `DCAG.RelativeProj.chartFactorisationPullbackTwistIso_hom_pullbackSection`: the isomorphism of the
  twisting sheaves on the tautological section, for a morphism `Y ⟶ ℙ(ℱ)`.
* `DCAG.RelativeProj.restrictChartFactorisationPullbackTwistIso_hom_pullbackSection`: the same for
  the restriction to `V` of a section of `π`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-! ### The chain of sections joining the object comparison to the pinning match -/

section ChainOfSections

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjTwistPinnedChart
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)
open DCAG.ProjGlobalSectionsAppTop (resTop)
open DCAG.ProjectiveFromSections (resT)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (V : X.Opens)

/-- The restrictions of functions from `V` to `V.ι ⁻¹ᵁ V` and back, two equal opens of `V`, are
inverse to each other. -/
theorem resTop_preimageSelfTopRingHom
    (z : V.toScheme.ringCatSheaf.obj.obj (op (V.ι ⁻¹ᵁ V))) :
    resTop (V.ι ⁻¹ᵁ V) (preimageSelfTopRingHom V z) = z := by
  have h : V.toScheme.presheaf.map (homOfLE V.ι_preimage_self.ge).op ≫
      V.toScheme.presheaf.map (homOfLE (le_top (a := V.ι ⁻¹ᵁ V))).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp,
      show homOfLE (le_top (a := V.ι ⁻¹ᵁ V)) ≫ homOfLE V.ι_preimage_self.ge = 𝟙 _ from
        Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  exact CategoryTheory.ConcreteCategory.congr_hom h z

/-- Let `c ≫ σ = τ` be morphisms of schemes and `ψ : τ^* M ≅ N`. The isomorphism
`c^* σ^* M ≅ τ^* M ≅ N` carries the inverse image under `c` of the inverse image under `σ` of a
section `a` to `ψ (τ^* a)`. -/
theorem pullbackSection_compCongrTrans_map {S P T : Scheme.{u}} (c : T ⟶ S) (σ : S ⟶ P)
    (τ : T ⟶ P) (hcs : c ≫ σ = τ) (M : P.Modules) {N : T.Modules}
    (ψ : (Scheme.Modules.pullback τ).obj M ≅ N)
    (U : P.Opens) (W : S.Opens) (V' : T.Opens) (hW : W ≤ σ ⁻¹ᵁ U) (hV : V' ≤ c ⁻¹ᵁ W)
    (hτ : V' ≤ τ ⁻¹ᵁ U) (a : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp c σ).app M ≪≫
        (Scheme.Modules.pullbackCongr hcs).app M ≪≫ ψ).hom.val.app (op V')
        (Scheme.Modules.pullbackSection c ((Scheme.Modules.pullback σ).obj M) W V' hV
          (Scheme.Modules.pullbackSection σ M U W hW a))
      = ψ.hom.val.app (op V') (Scheme.Modules.pullbackSection τ M U V' hτ a) := by
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op V') _) ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op V') _) ?_
  exact congrArg (fun z ↦ ψ.hom.val.app (op V') z)
    ((SheafOfModules.comp_val_app_apply _ _ (op V') _).symm.trans
      (pullbackSection_compCongr_map c σ τ hcs M U W V' hW hV hτ a))

/-- Let `c ≫ b = cm ≫ ch` be morphisms of schemes, `M` a module on the target and `ti : ch^* M ≅ N`.
The isomorphism `c^* b^* M ≅ cm^* ch^* M ≅ cm^* N` carries the inverse image under `c` of the
inverse image under `b` of a section `a` of `M` to the inverse image under `cm` of `ti (ch^* a)`. -/
theorem pullbackSection_fourComparisons_map {Y P Q C : Scheme.{u}} (c : Y ⟶ P)
    (b : P ⟶ Q) (cm : Y ⟶ C) (ch : C ⟶ Q) (hcs : c ≫ b = cm ≫ ch) (M : Q.Modules)
    {N : C.Modules} (ti : (Scheme.Modules.pullback ch).obj M ≅ N)
    (U : Q.Opens) (T : P.Opens) (Tc : C.Opens) (W : Y.Opens)
    (hb : T ≤ b ⁻¹ᵁ U) (hτ : W ≤ c ⁻¹ᵁ T) (hc : Tc ≤ ch ⁻¹ᵁ U) (hf : W ≤ cm ⁻¹ᵁ Tc)
    (a : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp c b).app M ≪≫
        (Scheme.Modules.pullbackCongr hcs).app M ≪≫
          ((Scheme.Modules.pullbackComp cm ch).app M).symm ≪≫
            (Scheme.Modules.pullback cm).mapIso ti).hom.val.app (op W)
        (Scheme.Modules.pullbackSection c ((Scheme.Modules.pullback b).obj M) T W hτ
          (Scheme.Modules.pullbackSection b M U T hb a))
      = Scheme.Modules.pullbackSection cm N Tc W hf
          (ti.hom.val.app (op Tc) (Scheme.Modules.pullbackSection ch M U Tc hc a)) := by
  have hcc : W ≤ (cm ≫ ch) ⁻¹ᵁ U := hf.trans (cm.preimage_mono hc)
  refine (pullbackSection_compCongrTrans_map c b (cm ≫ ch) hcs M
    (((Scheme.Modules.pullbackComp cm ch).app M).symm ≪≫ (Scheme.Modules.pullback cm).mapIso ti)
    U T W hb hτ hcc a).trans ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op W) _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((Scheme.Modules.pullback cm).map ti.hom).val.app (op W) z)
    (pullbackComp_inv_pullbackSection cm ch M U Tc W hc hf hcc a)) ?_
  exact Scheme.Modules.pullbackSection_naturality cm ti.hom Tc W hf _

/-- The isomorphism of twisting sheaves for a morphism to a standard open of the chart is the one
for the chart, followed by the transport along the equality of the two morphisms to the chart. -/
theorem chartFactorisationPullbackTwistIso_hom {Y : Scheme.{u}} (hV : IsAffineOpen V)
    (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) :
    (chartFactorisationPullbackTwistIso V hV g h hgh hg).hom =
      (chartFactorisationTwistIso V hV g h hgh).hom ≫
        ((Scheme.Modules.pullbackCongr
            (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).app
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1)).hom :=
  rfl

/-- The isomorphism of twisting sheaves for a morphism `g` to `ℙ(ℱ)` that factors as `h` through a
chart is the composite of the comparisons of the inverse images under the two composites, and the
inverse image under `h` of the isomorphism on the chart. -/
theorem chartFactorisationTwistIso_hom {Y : Scheme.{u}} (hV : IsAffineOpen V)
    (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV) :
    (chartFactorisationTwistIso V hV g h hgh).hom =
      ((Scheme.Modules.pullbackComp g (bundlePresentationIso F).inv).app
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F)) ≪≫
          (Scheme.Modules.pullbackCongr hgh).app _ ≪≫
          ((Scheme.Modules.pullbackComp h ((symGradedBundle F).chart V hV)).app _).symm ≪≫
          (Scheme.Modules.pullback h).mapIso
            (DCAG.ProjectiveBundle.chartTwistIso F
              (isQuasicoherentPieces_of_isQuasicoherent F) hV)).hom :=
  rfl

/-- Let `g : Y ⟶ ℙ(ℱ)` factor as `h` through the chart over `V`. The isomorphism of `g^* 𝒪(1)` with
the inverse image under `h` of the twisting sheaf of the chart carries the section that the
tautological map gives for `m ∈ Γ(V, ℱ)` to the inverse image under `h` of the section `m` of degree
one. -/
@[ega "II 4.2.1" "partial"]
theorem chartFactorisationTwistIso_hom_pullbackSection {Y : Scheme.{u}}
    (hV : IsAffineOpen V) (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    (W : Y.Opens) (hτ : W ≤ g ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V))
    (hf : W ≤ h ⁻¹ᵁ ⊤) (m : Γ(F, V)) :
    (chartFactorisationTwistIso V hV g h hgh).hom.val.app (op W)
        (Scheme.Modules.pullbackSection g
          ((Scheme.Modules.pullback (bundlePresentationIso F).inv).obj
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F)))
          (projectiveBundleToBase X F ⁻¹ᵁ V) W hτ
          (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F))
            ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
            (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
            ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
              (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
              (unitSection (symGradedBundle F).toBase F V m))))
      = Scheme.Modules.pullbackSection h
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ W hf
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV m) := by
  refine Eq.trans (DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
    (chartFactorisationTwistIso_hom V hV g h hgh) (op W) _) ?_
  refine Eq.trans (pullbackSection_fourComparisons_map g
    (bundlePresentationIso F).inv h ((symGradedBundle F).chart V hV) hgh
    (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
      (isQuasicoherentPieces_of_isQuasicoherent F))
    (DCAG.ProjectiveBundle.chartTwistIso F
      (isQuasicoherentPieces_of_isQuasicoherent F) hV)
    ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V) ⊤ W
    (preimage_bundlePresentationIso_inv_preimage_toBase V).ge hτ
    (DCAG.ProjectiveBundleConormal.top_le_chart_preimage F
      (isQuasicoherentPieces_of_isQuasicoherent F) hV) hf
    ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
        (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
      (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
      (unitSection (symGradedBundle F).toBase F V m))) ?_
  exact congrArg
    (Scheme.Modules.pullbackSection h
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ W hf)
    (DCAG.ProjectiveBundleConormal.projectiveBundle_chartTwistIso_hom_pullbackSection F
      (isQuasicoherentPieces_of_isQuasicoherent F) hV m)

/-- The isomorphism of twisting sheaves for a morphism to a standard open of the chart, on the
section that the tautological map gives for `m ∈ Γ(V, ℱ)`, as the value of a composite. -/
theorem chartFactorisationPullbackTwistIso_hom_val_app {Y : Scheme.{u}}
    (hV : IsAffineOpen V) (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) (W : Y.Opens)
    (hτ : W ≤ g ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V)) (m : Γ(F, V)) :
    (chartFactorisationPullbackTwistIso V hV g h hgh hg).hom.val.app (op W)
        (Scheme.Modules.pullbackSection g
          ((Scheme.Modules.pullback (bundlePresentationIso F).inv).obj
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F)))
          (projectiveBundleToBase X F ⁻¹ᵁ V) W hτ
          (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F))
            ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
            (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
            ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
              (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
              (unitSection (symGradedBundle F).toBase F V m))))
      = ((chartFactorisationTwistIso V hV g h hgh).hom ≫
          ((Scheme.Modules.pullbackCongr
              (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).app
            (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
              ((schemeSheafGradedAlgebra F
                (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1)).hom).val.app (op W)
        (Scheme.Modules.pullbackSection g
          ((Scheme.Modules.pullback (bundlePresentationIso F).inv).obj
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F)))
          (projectiveBundleToBase X F ⁻¹ᵁ V) W hτ
          (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F))
            ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
            (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
            ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
              (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
              (unitSection (symGradedBundle F).toBase F V m)))) :=
  DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
    (chartFactorisationPullbackTwistIso_hom V hV g h hgh hg) (op W) _

/-- The transport along the equality of the two morphisms to the chart carries the inverse image of
the section `m` of degree one to the restriction of the section of degree one that the factorisation
through the standard open gives for `m`. -/
theorem pullbackCongr_hom_pullbackSection_chartDegreeOneSection_resT {Y : Scheme.{u}}
    (hV : IsAffineOpen V)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) (W : Y.Opens)
    (hf : W ≤ h ⁻¹ᵁ ⊤) (m : Γ(F, V)) :
    ((Scheme.Modules.pullbackCongr
          (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).app
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1)).hom.val.app (op W)
        (Scheme.Modules.pullbackSection h
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ W hf
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV m))
      = resT W (pullbackDegreeSection _
          (chartFactor _ (localDegreeOne V m₀).2 h hg) (localDegreeOne V m)) :=
  have hW' : W ≤ toProj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
      (chartFactor _ (localDegreeOne V m₀).2 h hg) ⁻¹ᵁ ⊤ :=
    le_top.trans (Scheme.Hom.preimage_top _).ge
  have ht : (⊤ : Y.Opens) ≤ toProj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
      (chartFactor _ (localDegreeOne V m₀).2 h hg) ⁻¹ᵁ ⊤ :=
    (Scheme.Hom.preimage_top _).ge
  (pullbackCongr_hom_pullbackSection_chartDegreeOneSection V hV h hg m W hf hW').trans
    ((pullbackSection_top_eq_resT _ _ W hW' ht _).trans
      (congrArg (resT W)
        (pullbackDegreeSection_eq_pullbackSection _ _ (localDegreeOne V m) ht).symm))

/-- Let `g : Y ⟶ ℙ(ℱ)` factor as `h` through the standard open of `m₀` in the chart over `V`. The
isomorphism of `g^* 𝒪(1)` with the inverse image of the twisting sheaf of the chart carries the
section that the tautological map gives for `m ∈ Γ(V, ℱ)` to the restriction of the section of
degree one that `h` gives for `m`. -/
theorem chartFactorisationPullbackTwistIso_hom_pullbackSection {Y : Scheme.{u}}
    (hV : IsAffineOpen V) (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) (W : Y.Opens)
    (hτ : W ≤ g ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V)) (m : Γ(F, V)) :
    (chartFactorisationPullbackTwistIso V hV g h hgh hg).hom.val.app (op W)
        (Scheme.Modules.pullbackSection g
          ((Scheme.Modules.pullback (bundlePresentationIso F).inv).obj
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F)))
          (projectiveBundleToBase X F ⁻¹ᵁ V) W hτ
          (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
              (isQuasicoherentPieces_of_isQuasicoherent F))
            ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
            (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
            ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
              (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
              (unitSection (symGradedBundle F).toBase F V m))))
      = resT W (pullbackDegreeSection _
          (chartFactor _ (localDegreeOne V m₀).2 h hg) (localDegreeOne V m)) :=
  have hf : W ≤ h ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top h).ge
  (chartFactorisationPullbackTwistIso_hom_val_app V hV g h hgh hg W hτ m).trans
    ((congrArg
        (fun z ↦ ((Scheme.Modules.pullbackCongr
              (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).app
            (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1)).hom.val.app (op W) z)
        (chartFactorisationTwistIso_hom_pullbackSection V hV g h hgh W hτ hf m)).trans
      (pullbackCongr_hom_pullbackSection_chartDegreeOneSection_resT V hV h hg W hf m))

/-- If `f` carries the section `z` to `w`, then `f ≫ g` carries `z` to the value of `g` at `w`. -/
theorem comp_val_app_apply_eq {Y : Scheme.{u}} {A B C : Y.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (W : Y.Opens) {z : Γ(A, W)} {w : Γ(B, W)} (h : f.val.app (op W) z = w) :
    (f ≫ g).val.app (op W) z = g.val.app (op W) w :=
  (SheafOfModules.comp_val_app_apply f g (op W) z).trans
    (congrArg (fun y ↦ g.val.app (op W) y) h)

end ChainOfSections

/-! ### The object comparison over an affine open, at an arbitrary section of `π` -/

section RestrictChain

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjTwistPinnedChart
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)
open DCAG.ProjectiveFromSections (resT)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (V : X.Opens) (hV : IsAffineOpen V) (σ : X ⟶ projectiveBundle X F)
  (τ : V.toScheme ⟶ projectiveBundle X F) (hcs : V.ι ≫ σ = τ)
  (h : V.toScheme ⟶ AlgebraicGeometry.Proj
    ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
  (hgh : τ ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)

/-- The isomorphism of twisting sheaves for the restriction to `V` of a section `σ` of `π` is the
comparison of the inverse images under `V.ι ≫ σ`, followed by the isomorphism for the factorisation
through the chart. -/
theorem restrictChartFactorisationTwistIso_hom :
    (restrictChartFactorisationTwistIso V hV σ τ hcs h hgh).hom =
      ((Scheme.Modules.pullbackComp V.ι σ).app (tautologicalDatumTwist F) ≪≫
        (Scheme.Modules.pullbackCongr hcs).app (tautologicalDatumTwist F) ≪≫
        chartFactorisationTwistIso V hV τ h hgh).hom :=
  rfl

/-- Let the restriction to `V` of a morphism `σ : X ⟶ ℙ(ℱ)` factor as `h` through the chart over
`V`. The isomorphism of the restriction of `σ^* 𝒪(1)` with the inverse image under `h` of the
twisting sheaf of the chart carries the section that the tautological map gives for `x ∈ Γ(V, ℱ)` to
the inverse image under `h` of the section `x` of degree one. -/
theorem restrictChartFactorisationTwistIso_hom_pullbackSection (W : V.toScheme.Opens)
    (hWV : W ≤ V.ι ⁻¹ᵁ V) (hσV : V ≤ σ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V))
    (hτ : W ≤ τ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V)) (hf : W ≤ h ⁻¹ᵁ ⊤) (x : Γ(F, V)) :
    (restrictChartFactorisationTwistIso V hV σ τ hcs h hgh).hom.val.app (op W)
        (Scheme.Modules.pullbackSection V.ι
          ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F)) V W hWV
          (Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
            (projectiveBundleToBase X F ⁻¹ᵁ V) V hσV
            (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
              (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
                (isQuasicoherentPieces_of_isQuasicoherent F))
              ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
              (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
              ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                  (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
                (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
                (unitSection (symGradedBundle F).toBase F V x)))))
      = Scheme.Modules.pullbackSection h
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ W hf
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV x) :=
  (DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
      (restrictChartFactorisationTwistIso_hom V hV σ τ hcs h hgh) (op W) _).trans
    ((pullbackSection_compCongrTrans_map V.ι σ τ hcs (tautologicalDatumTwist F)
          (chartFactorisationTwistIso V hV τ h hgh)
          (projectiveBundleToBase X F ⁻¹ᵁ V) V W hσV hWV hτ _).trans
      (chartFactorisationTwistIso_hom_pullbackSection V hV τ h hgh W hτ hf x))

/-- The isomorphism of twisting sheaves for the restriction to `V` of a morphism `σ : X ⟶ ℙ(ℱ)`,
with values in a standard open of the chart, is the comparison of the inverse images under
`V.ι ≫ σ`, followed by the isomorphism for the factorisation. -/
theorem restrictChartFactorisationPullbackTwistIso_hom {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) :
    (restrictChartFactorisationPullbackTwistIso V hV σ τ hcs h hgh hg).hom =
      ((Scheme.Modules.pullbackComp V.ι σ).app (tautologicalDatumTwist F) ≪≫
        (Scheme.Modules.pullbackCongr hcs).app (tautologicalDatumTwist F) ≪≫
        chartFactorisationPullbackTwistIso V hV τ h hgh hg).hom :=
  rfl

/-- Let the restriction to `V` of a morphism `σ : X ⟶ ℙ(ℱ)` factor as `h` through the standard open
of `m₀` in the chart over `V`. The isomorphism of the restriction of `σ^* 𝒪(1)` with the inverse
image of the twisting sheaf of the chart carries the section that the tautological map gives for
`x ∈ Γ(V, ℱ)` to the restriction of the section of degree one that `h` gives for `x`. -/
theorem restrictChartFactorisationPullbackTwistIso_hom_pullbackSection {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) (W : V.toScheme.Opens) (hWV : W ≤ V.ι ⁻¹ᵁ V)
    (hσV : V ≤ σ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V))
    (hτ : W ≤ τ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V)) (x : Γ(F, V)) :
    (restrictChartFactorisationPullbackTwistIso V hV σ τ hcs h hgh hg).hom.val.app (op W)
        (Scheme.Modules.pullbackSection V.ι
          ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F)) V W hWV
          (Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
            (projectiveBundleToBase X F ⁻¹ᵁ V) V hσV
            (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
              (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
                (isQuasicoherentPieces_of_isQuasicoherent F))
              ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V)
              (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
              ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                  (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
                (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
                (unitSection (symGradedBundle F).toBase F V x)))))
      = resT W (pullbackDegreeSection _
          (chartFactor _ (localDegreeOne V m₀).2 h hg) (localDegreeOne V x)) :=
  (DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
      (restrictChartFactorisationPullbackTwistIso_hom V hV σ τ hcs h hgh hg) (op W) _).trans
    ((pullbackSection_compCongrTrans_map V.ι σ τ hcs (tautologicalDatumTwist F)
          (chartFactorisationPullbackTwistIso V hV τ h hgh hg)
          (projectiveBundleToBase X F ⁻¹ᵁ V) V W hσV hWV hτ _).trans
      (chartFactorisationPullbackTwistIso_hom_pullbackSection V hV τ h hgh hg W hτ x))

end RestrictChain

/-! ### The chart factorisation of an arbitrary section of `π` -/

section SectionChart

open Opposite
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (V : X.Opens) (σ : X ⟶ projectiveBundle X F)

/-- The restriction to `V` of a section of `π`, composed with the isomorphism of the two
presentations of `ℙ(ℱ)`, is a morphism over `V`. -/
theorem comp_bundlePresentationIso_inv_comp_toBase
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) :
    (V.ι ≫ σ ≫ (bundlePresentationIso F).inv) ≫ (symGradedBundle F).toBase
      = 𝟙 V.toScheme ≫ V.ι := by
  rw [Category.assoc, Category.assoc, bundlePresentationIso_inv_comp_toBase F, hσ,
    Category.comp_id, Category.id_comp]

/-- The morphism `V ⟶ Proj Γ(V, Sym ℱ)` through which the restriction to the affine open `V` of a
section of `π : ℙ(ℱ) ⟶ X` factors. -/
def sectionChartMap (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (hV : IsAffineOpen V) :
    V.toScheme ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) :=
  ((DCAG.AlgebraicGeometry.RelativeProj.chartHomEquivOver
      (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)) hV
      (symGradedBundle F) (𝟙 V.toScheme)).symm
    ⟨V.ι ≫ σ ≫ (bundlePresentationIso F).inv,
      comp_bundlePresentationIso_inv_comp_toBase V σ hσ⟩).1

/-- The restriction to an affine open `V` of a section of `π : ℙ(ℱ) ⟶ X` is the composite of
`DCAG.RelativeProj.sectionChartMap` and the chart over `V`. -/
theorem sectionChartMap_comp_chart (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (hV : IsAffineOpen V) :
    (V.ι ≫ σ) ≫ (bundlePresentationIso F).inv =
      sectionChartMap V σ hσ hV ≫ (symGradedBundle F).chart V hV :=
  (Category.assoc _ _ _).trans
    (DCAG.AlgebraicGeometry.RelativeProj.chartHomEquivOver_symm_apply_comp_chart
      (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)) hV
      (symGradedBundle F) (𝟙 V.toScheme)
      ⟨V.ι ≫ σ ≫ (bundlePresentationIso F).inv,
        comp_bundlePresentationIso_inv_comp_toBase V σ hσ⟩).symm

end SectionChart

end DCAG.RelativeProj

end
