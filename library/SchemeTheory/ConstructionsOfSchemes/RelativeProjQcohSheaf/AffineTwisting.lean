/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTwisting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStrictUnit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineGeneration
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTensorGeneral
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Basic

/-!
# Graded maps over an affine base from maps of global sections

Let `S` be an affine scheme, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces,
`f : T ⟶ S` a morphism and `L` an invertible module on `T`.  A family of linear maps from the global
sections of `𝒜_{id}` to those of `L^{⊗ i}`, multiplicative and unital, gives a homomorphism
`f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras.  If its values in degree one generate `L`, it is part
of a quadruple.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineTwisting.ofSections`: the homomorphism of graded algebras.
* `DCAG.AlgebraicGeometry.AffineTwisting.quadrupleOfTwisting`: the quadruple.

## Main results

* `DCAG.AlgebraicGeometry.AffineTwisting.ofSections_app_pullbackUnit`: the values on the pullbacks
  of global sections.
* `DCAG.AlgebraicGeometry.AffineTwisting.epi_app_one`: surjectivity in degree one.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineTwisting

open DCAG.RingedSpace (structureRingSheaf pullbackFunctor pullbackUnit)
open DCAG.PullbackTensorCoherence (tmul oneSec inv_val_app_apply tensorHom_tmul mulHom_tmul
  pullbackTensorComparison pullbackTensorComparison_pullbackUnit pullbackUnitComparison
  pullbackUnitComparison_oneSec)
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom isSheafStruct laurent Twisting)
open RingedSpaceModuleAdjunction (opensMap)

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {T S : Scheme.{u}} (f : T ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The piece of degree `i` of `𝒜`, as a module on the scheme `S`. -/
abbrev pieceMod (i : ℤ) : S.Modules := A.piece i

/-- The global sections of `L^{⊗ i}`, as those of its direct image on `S`. -/
abbrev laurentSections (i : ℤ) : Type u :=
  Γ(AffineHomRecovery.pushforward f ((laurent L).piece i), ⊤)

/-- The product of global sections of tensor powers of `L`. -/
def laurentMul (i j : ℤ) (x : laurentSections f L i) (y : laurentSections f L j) :
    laurentSections f L (i + j) :=
  ((laurent L).mul i j).app ((opensMap (ringedSpaceHom f)).op.obj (op ⊤)) x y

/-- The unit section of `L^{⊗ 0}`. -/
def laurentOne : laurentSections f L 0 :=
  (laurent L).one.eval ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))

/-- The product of global sections of `𝒜_{id}` and `𝒜_{jd}`, in `𝒜_{(i + j)d}`. -/
def algebraMul (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)) :
    Γ(pieceMod A ((i + j) * d), ⊤) :=
  (eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))).val.app (op ⊤)
    ((A.mul (i * d) (j * d)).app (op ⊤) s t)

/-- The unit section of `𝒜_{0 * d}`. -/
def algebraOne : Γ(pieceMod A (0 * d), ⊤) :=
  (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))).val.app (op ⊤) (A.one.eval (op ⊤))

/-- The product `laurentMul` of `0` and a section is `0`. -/
theorem laurentMul_zero_left (i j : ℤ) (y : laurentSections f L j) :
    laurentMul f L i j 0 y = 0 :=
  DFunLike.congr_fun (map_zero (((laurent L).mul i j).app
    ((opensMap (ringedSpaceHom f)).op.obj (op ⊤)))) y

/-- The product `laurentMul` of a section and `0` is `0`. -/
theorem laurentMul_zero_right (i j : ℤ) (x : laurentSections f L i) :
    laurentMul f L i j x 0 = 0 := by
  change ((laurent L).mul i j).app ((opensMap (ringedSpaceHom f)).op.obj (op ⊤)) x 0 = 0
  rw [map_zero]

/-- The product `algebraMul` of `0` and a section is `0`. -/
theorem algebraMul_zero_left (i j : ℤ) (t : Γ(pieceMod A (j * d), ⊤)) :
    algebraMul A d i j 0 t = 0 := by
  change (eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))).val.app (op ⊤)
    ((A.mul (i * d) (j * d)).app (op ⊤) 0 t) = 0
  rw [map_zero]
  exact map_zero _

/-- The product `algebraMul` of a section and `0` is `0`. -/
theorem algebraMul_zero_right (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) :
    algebraMul A d i j s 0 = 0 := by
  change (eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))).val.app (op ⊤)
    ((A.mul (i * d) (j * d)).app (op ⊤) s 0) = 0
  rw [map_zero, map_zero]

variable (hqc : ∀ i : ℤ, (pieceMod A i).IsQuasicoherent)
  (φ : ∀ i : ℤ, Γ(pieceMod A (i * d), ⊤) →ₗ[Γ(S, ⊤)] laurentSections f L i)

/-- The morphism `f^*𝒜_{id} ⟶ L^{⊗ i}` given by the linear map `φ i` on global sections. -/
def app [IsAffine S] (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i :=
  letI := hqc (i * d)
  (AffineHomRecovery.homEquiv f (pieceMod A (i * d)) ((laurent L).piece i)).symm (φ i)

/-- The morphism `app` sends the pullback of a global section `x` to `φ i x`. -/
theorem app_pullbackUnit [IsAffine S] (i : ℤ) (x : Γ(pieceMod A (i * d), ⊤)) :
    (app f A d L hqc φ i).val.app ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
        (pullbackUnit (ringedSpaceHom f) (A.piece (i * d)) (op ⊤) x) =
      φ i x := by
  have := hqc (i * d)
  have h : AffineHomRecovery.sectionsMap f (pieceMod A (i * d)) ((laurent L).piece i)
      (app f A d L hqc φ i) = φ i :=
    (AffineHomRecovery.homEquiv f (pieceMod A (i * d)) ((laurent L).piece i)).apply_symm_apply _
  exact (SheafOfModules.GradedAlgebra.homEquiv_val_app (ringedSpaceHom f)
    (app f A d L hqc φ i) (op ⊤) x).symm.trans (DFunLike.congr_fun h x)

/-- If an isomorphism of sheaves of modules sends `x` to `y`, its inverse sends `y` to `x`. -/
private theorem inv_val_app_eq_of_val_app_eq
    {M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)} (θ : M ⟶ N) [IsIso θ]
    (U : (TopologicalSpace.Opens T.toRingedSpace.carrier)ᵒᵖ)
    {x : M.val.obj U} {y : N.val.obj U} (h : θ.val.app U x = y) : (inv θ).val.app U y = x :=
  (congrArg _ h.symm).trans (inv_val_app_apply _ _ _)

/-- The value of `(ψ_i ⊗ ψ_j) ≫ mul` on the pure tensor of the pullbacks of `s` and `t` is the
product of `φ i s` and `φ j t`. -/
private theorem tensorHom_mulSheaf_pullbackTmul [IsAffine S] (i j : ℤ)
    (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)) :
    (MonoidalCategoryStruct.tensorHom (app f A d L hqc φ i) (app f A d L hqc φ j) ≫
          (laurent L).mulSheaf i j).val.app
        ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
        (AffineTensorGeneral.pullbackTmul f (pieceMod A (i * d)) (pieceMod A (j * d)) s t) =
      laurentMul f L i j (φ i s) (φ j t) := by
  have h : (MonoidalCategoryStruct.tensorHom (app f A d L hqc φ i)
          (app f A d L hqc φ j)).val.app ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
        (AffineTensorGeneral.pullbackTmul f (pieceMod A (i * d)) (pieceMod A (j * d)) s t) =
      tmul T.toRingedSpace ((laurent L).piece i) ((laurent L).piece j)
        ((opensMap (ringedSpaceHom f)).op.obj (op ⊤)) (φ i s) (φ j t) := by
    refine (tensorHom_tmul (app f A d L hqc φ i) (app f A d L hqc φ j)
      ((opensMap (ringedSpaceHom f)).op.obj (op ⊤)) _ _).trans ?_
    rw [app_pullbackUnit, app_pullbackUnit]
  refine (SheafOfModules.comp_val_app_apply _ _ _ _).trans ?_
  rw [h]
  exact mulHom_tmul (laurent L) i j ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
    (φ i s) (φ j t)

/-- The value of the pullback of the multiplication followed by `ψ_{i + j}` on the pure tensor of
the pullbacks of `s` and `t` is `φ (i + j)` of the product of `s` and `t`. -/
private theorem comparison_map_app_pullbackTmul [IsAffine S] (i j : ℤ)
    (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)) :
    (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (A.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
              app f A d L hqc φ (i + j)).val.app
        ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
        (AffineTensorGeneral.pullbackTmul f (pieceMod A (i * d)) (pieceMod A (j * d)) s t) =
      φ (i + j) (algebraMul A d i j s t) := by
  have hc : (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d))
            (A.piece (j * d)))).val.app ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
          (AffineTensorGeneral.pullbackTmul f (pieceMod A (i * d)) (pieceMod A (j * d)) s t) =
        pullbackUnit (ringedSpaceHom f) (A.piece (i * d) ⊗ A.piece (j * d)) (op ⊤)
          (tmul S.toRingedSpace (A.piece (i * d)) (A.piece (j * d)) (op ⊤) s t) :=
    inv_val_app_eq_of_val_app_eq _ _ (pullbackTensorComparison_pullbackUnit (ringedSpaceHom f)
      (A.piece (i * d)) (A.piece (j * d)) (op ⊤) s t)
  have hm : ((pullbackFunctor (ringedSpaceHom f)).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece
                (by ring : i * d + j * d = (i + j) * d)))).val.app
          ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
          (pullbackUnit (ringedSpaceHom f) (A.piece (i * d) ⊗ A.piece (j * d)) (op ⊤)
            (tmul S.toRingedSpace (A.piece (i * d)) (A.piece (j * d)) (op ⊤) s t)) =
        pullbackUnit (ringedSpaceHom f) (A.piece ((i + j) * d)) (op ⊤)
          (algebraMul A d i j s t) :=
    (DCAG.RingedSpace.pullbackUnit_naturality (ringedSpaceHom f) _ (op ⊤) _).trans
      (congrArg (pullbackUnit (ringedSpaceHom f) (A.piece ((i + j) * d)) (op ⊤))
        ((SheafOfModules.comp_val_app_apply _ _ _ _).trans
          (congrArg ((eqToHom (congrArg A.piece
              (by ring : i * d + j * d = (i + j) * d))).val.app (op ⊤))
            (mulHom_tmul A (i * d) (j * d) (op ⊤) s t))))
  refine (SheafOfModules.comp_val_app_apply _ _ _ _).trans ?_
  rw [hc, SheafOfModules.comp_val_app_apply]
  exact (congrArg ((app f A d L hqc φ (i + j)).val.app
    ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))) hm).trans
      (app_pullbackUnit f A d L hqc φ (i + j) _)

/-- If the maps `φ` are multiplicative, so are the morphisms `app`. -/
theorem app_mul [IsAffine S]
    (hmul : ∀ (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)),
      laurentMul f L i j (φ i s) (φ j t) = φ (i + j) (algebraMul A d i j s t))
    (i j : ℤ) :
    MonoidalCategoryStruct.tensorHom (app f A d L hqc φ i) (app f A d L hqc φ j) ≫
        (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        app f A d L hqc φ (i + j) := by
  have := hqc (i * d)
  have := hqc (j * d)
  refine AffineTensorGeneral.tensor_hom_ext_of_sections f (pieceMod A (i * d))
    (pieceMod A (j * d)) ((laurent L).piece (i + j)) fun s t ↦ ?_
  refine (tensorHom_mulSheaf_pullbackTmul f A d L hqc φ i j s t).trans ?_
  exact (hmul i j s t).trans (comparison_map_app_pullbackTmul f A d L hqc φ i j s t).symm

/-- A global section of a sheaf of modules is determined by its value over the whole space. -/
theorem sections_eq_of_eval_top (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    (σ τ : M.sections) (h : σ.eval (op ⊤) = τ.eval (op ⊤)) : σ = τ := by
  refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
  have hσ := σ.property (homOfLE (le_top (a := U.unop))).op
  have hτ := τ.property (homOfLE (le_top (a := U.unop))).op
  rw [← hσ, ← hτ]
  exact congrArg _ h

/-- The unit of `f^*𝒜` is the pullback of the unit of `𝒜`, on sections. -/
theorem pullbackOne_val_app_oneSec :
    (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A).val.app (op ⊤)
        (oneSec T.toRingedSpace (op ⊤)) =
      pullbackUnit (ringedSpaceHom f) (A.piece 0) (op ⊤) (A.one.eval (op ⊤)) := by
  have hinv : (inv (pullbackUnitComparison (ringedSpaceHom f))).val.app (op ⊤)
        (oneSec T.toRingedSpace (op ⊤)) =
      pullbackUnit (ringedSpaceHom f)
        (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))) (op ⊤)
        (oneSec S.toRingedSpace (op ⊤)) :=
    inv_val_app_eq_of_val_app_eq _ _ (pullbackUnitComparison_oneSec (ringedSpaceHom f) (op ⊤))
  rw [DCAG.PullbackStrictUnit.pullbackOne_eq, SheafOfModules.comp_val_app_apply, hinv]
  exact (DCAG.RingedSpace.pullbackUnit_naturality (ringedSpaceHom f)
    (SheafOfModules.GradedAlgebra.oneHom A) (op ⊤) _).trans
      (congrArg (pullbackUnit (ringedSpaceHom f) (A.piece 0) (op ⊤))
        (DCAG.PullbackTensorCoherence.oneMorphism_val_app_oneSec A (op ⊤)))

/-- If `φ 0` preserves the unit, so does the morphism `app` of degree `0`. -/
theorem app_one [IsAffine S] (hone : φ 0 (algebraOne A d) = laurentOne f L) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app f A d L hqc φ 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L) := by
  have h2 : ((pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d)))).val.app (op ⊤)
          (pullbackUnit (ringedSpaceHom f) (A.piece 0) (op ⊤) (A.one.eval (op ⊤))) =
        pullbackUnit (ringedSpaceHom f) (A.piece (0 * d)) (op ⊤) (algebraOne A d) :=
    DCAG.RingedSpace.pullbackUnit_naturality (ringedSpaceHom f) _ (op ⊤) _
  refine (SheafOfModules.unitHomEquiv ((laurent L).piece 0)).injective
    (sections_eq_of_eval_top ((laurent L).piece 0) _ _ ?_)
  rw [DCAG.PullbackTensorCoherence.unitHomEquiv_eval,
    DCAG.PullbackTensorCoherence.unitHomEquiv_eval, SheafOfModules.comp_val_app_apply,
    pullbackOne_val_app_oneSec]
  refine (SheafOfModules.comp_val_app_apply _ _ _ _).trans ?_
  refine Eq.trans (congrArg ((app f A d L hqc φ 0).val.app (op ⊤)) h2) ?_
  exact ((app_pullbackUnit f A d L hqc φ 0 (algebraOne A d)).trans hone).trans
    (DCAG.PullbackTensorCoherence.oneMorphism_val_app_oneSec (laurent L) (op ⊤)).symm

/-- The homomorphism `f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras given by a multiplicative and
unital family of linear maps on global sections. -/
def ofSections [IsAffine S]
    (hmul : ∀ (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)),
      laurentMul f L i j (φ i s) (φ j t) = φ (i + j) (algebraMul A d i j s t))
    (hone : φ 0 (algebraOne A d) = laurentOne f L) :
    Twisting f A d L where
  app i := app f A d L hqc φ i
  app_mul i j := app_mul f A d L hqc φ hmul i j
  app_one := app_one f A d L hqc φ hone

/-- The components of `ofSections` are the morphisms `app`. -/
@[simp]
theorem ofSections_app [IsAffine S]
    (hmul : ∀ (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)),
      laurentMul f L i j (φ i s) (φ j t) = φ (i + j) (algebraMul A d i j s t))
    (hone : φ 0 (algebraOne A d) = laurentOne f L) (i : ℤ) :
    (ofSections f A d L hqc φ hmul hone).app i = app f A d L hqc φ i :=
  rfl

/-- The value of `ofSections` on the pullback of a global section `x` is `φ i x`. -/
theorem ofSections_app_pullbackUnit [IsAffine S]
    (hmul : ∀ (i j : ℤ) (s : Γ(pieceMod A (i * d), ⊤)) (t : Γ(pieceMod A (j * d), ⊤)),
      laurentMul f L i j (φ i s) (φ j t) = φ (i + j) (algebraMul A d i j s t))
    (hone : φ 0 (algebraOne A d) = laurentOne f L) (i : ℤ)
    (x : Γ(pieceMod A (i * d), ⊤)) :
    ((ofSections f A d L hqc φ hmul hone).app i).val.app
        ((opensMap (ringedSpaceHom f)).op.obj (op ⊤))
        (pullbackUnit (ringedSpaceHom f) (A.piece (i * d)) (op ⊤) x) =
      φ i x :=
  app_pullbackUnit f A d L hqc φ i x

/-- For a global section `b` of `𝒜_d`, the section that `freeHom` gives for `b`, read in degree
`1 * d`, is `ψ(b)`. -/
private theorem eval_freeHomEquiv_sectionsEquiv_symm (ψ : Twisting f A d L)
    (b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier))) :
    (L.freeHomEquiv (RelativeProjQcohSheaf.Twisting.freeHom ψ)
          ((DCAG.NonvanishingSpelling.sectionsEquiv S (pieceMod A (1 * d))).symm
            ((eqToHom (congrArg A.piece (one_mul d).symm) :
                A.piece d ⟶ A.piece (1 * d)).val.app
              (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) b))).eval
        (op (⊤ : TopologicalSpace.Opens T.toRingedSpace.carrier)) =
      RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b := by
  have hsec : ((DCAG.NonvanishingSpelling.sectionsEquiv S (pieceMod A (1 * d))).symm
        ((eqToHom (congrArg A.piece (one_mul d).symm) :
            A.piece d ⟶ A.piece (1 * d)).val.app
          (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) b)).eval
        (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) =
      (eqToHom (congrArg A.piece (one_mul d).symm) :
          A.piece d ⟶ A.piece (1 * d)).val.app
        (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) b :=
    (DCAG.NonvanishingSpelling.sectionsEquiv S (pieceMod A (1 * d))).apply_symm_apply _
  exact ((RelativeProjQcohSheaf.Twisting.eval_freeHomEquiv ψ _).trans
      (congrArg (fun y : (A.piece (1 * d)).val.obj
            (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) ↦
          RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ
            ((eqToHom (congrArg A.piece (one_mul d)) :
                A.piece (1 * d) ⟶ A.piece d).val.app
              (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) y))
        hsec)).trans
      (congrArg (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ)
      (RelativeProjQcohSheaf.val_app_eqToHom_eqToHom _ _ _ b))

/-- If the opens on which the sections `ψ(b)` do not vanish cover `T`, the morphism `freeHom` given
by these sections is an epimorphism. -/
theorem epi_twistingFreeHom (ψ : Twisting f A d L)
    (hgen : (⨆ b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
        DCAG.NonvanishingOpen.nonvanishingOpen T L
          (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) = ⊤) :
    Epi (RelativeProjQcohSheaf.Twisting.freeHom ψ) := by
  have : DCAG.Ample.IsInvertibleModule T L := ‹_›
  have hcov : ∀ x : T, ∃ a : (A.piece (1 * d)).sections,
      x ∈ DCAG.Ample.nonvanishingLocus (X := T) L
        ((L.freeHomEquiv (RelativeProjQcohSheaf.Twisting.freeHom ψ) a).eval
          (op (⊤ : TopologicalSpace.Opens T.toRingedSpace.carrier))) := by
    intro x
    have hx : x ∈ (⨆ b : (A.piece d).val.obj
        (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
          DCAG.NonvanishingOpen.nonvanishingOpen T L
            (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) := by
      rw [hgen]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    refine ⟨(DCAG.NonvanishingSpelling.sectionsEquiv S (pieceMod A (1 * d))).symm
      ((eqToHom (congrArg A.piece (one_mul d).symm) : A.piece d ⟶ A.piece (1 * d)).val.app
        (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)) b), ?_⟩
    have hb' : x ∈ DCAG.Ample.nonvanishingLocus (X := T) L
        (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b) := hb
    exact Eq.mpr (congrArg (fun z : L.val.obj
        (op (⊤ : TopologicalSpace.Opens T.toRingedSpace.carrier)) ↦
      x ∈ DCAG.Ample.nonvanishingLocus (X := T) L z)
      (eval_freeHomEquiv_sectionsEquiv_symm f A d L ψ b)) hb'
  have hepi : Epi (L.freeHomEquiv.symm
      (L.freeHomEquiv (RelativeProjQcohSheaf.Twisting.freeHom ψ))) := by
    refine (AlgebraicGeometry.generates_iff_stalkwise_generates T.ringCatSheaf L _).mpr fun x ↦ ?_
    obtain ⟨a, ha⟩ := hcov x
    exact DCAG.FinGenFromCover.span_eq_top_of_mem_nonvanishingLocus L
      (fun a' ↦ (L.freeHomEquiv (RelativeProjQcohSheaf.Twisting.freeHom ψ) a').eval (op ⊤)) ha
  rwa [Equiv.symm_apply_apply] at hepi

/-- If the opens on which the sections `ψ(b)` do not vanish cover `T`, the component
`f^*𝒜_{1 * d} ⟶ L^{⊗ 1}` of `ψ` is an epimorphism. -/
theorem epi_app_one (ψ : Twisting f A d L)
    (hgen : (⨆ b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
        DCAG.NonvanishingOpen.nonvanishingOpen T L
          (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) = ⊤) :
    Epi (ψ.app 1) := by
  have h1 : Epi (RelativeProjQcohSheaf.pullbackGenHom f (A.piece (1 * d)) ≫
      ψ.app 1 ≫ (RelativeProjQcohSheaf.Twisting.laurentOneIso L).hom) :=
    epi_twistingFreeHom f A d L ψ hgen
  have h2 : Epi (ψ.app 1 ≫ (RelativeProjQcohSheaf.Twisting.laurentOneIso L).hom) :=
    epi_of_epi (RelativeProjQcohSheaf.pullbackGenHom f (A.piece (1 * d))) _
  have h3 : ψ.app 1 =
      (ψ.app 1 ≫ (RelativeProjQcohSheaf.Twisting.laurentOneIso L).hom) ≫
        (RelativeProjQcohSheaf.Twisting.laurentOneIso L).inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h3]
  exact epi_comp _ _

/-- The quadruple with module `L` and graded map `ψ`, if the sections `ψ(b)` generate `L`. -/
def quadrupleOfTwisting (ψ : Twisting f A d L)
    (hgen : (⨆ b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
        DCAG.NonvanishingOpen.nonvanishingOpen T L
          (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) = ⊤) :
    RelativeProjQcohSheaf.Quadruple f A d where
  L := L
  isInvertible := inferInstance
  twisting := ψ
  epi_app_one := epi_app_one f A d L ψ hgen

/-- The invertible module of `quadrupleOfTwisting` is `L`. -/
@[simp]
theorem quadrupleOfTwisting_L (ψ : Twisting f A d L)
    (hgen : (⨆ b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
        DCAG.NonvanishingOpen.nonvanishingOpen T L
          (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) = ⊤) :
    (quadrupleOfTwisting f A d L ψ hgen).L = L :=
  rfl

/-- The graded map of `quadrupleOfTwisting` is `ψ`. -/
@[simp]
theorem quadrupleOfTwisting_twisting (ψ : Twisting f A d L)
    (hgen : (⨆ b : (A.piece d).val.obj (op (⊤ : TopologicalSpace.Opens S.toRingedSpace.carrier)),
        DCAG.NonvanishingOpen.nonvanishingOpen T L
          (RelativeProjQcohSheaf.Twisting.degreeOneSectionHom ψ b)) = ⊤) :
    (quadrupleOfTwisting f A d L ψ hgen).twisting = ψ :=
  rfl

end DCAG.AlgebraicGeometry.AffineTwisting
