/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SymmetricAlgebraSheafQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartAffineOpenCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SymmetricAlgebraSheafAffineSections
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The symmetric algebra of a quasi-coherent module on an algebraic space is quasi-coherent

Let `W` be an algebraic space and `𝒢` a quasi-coherent `𝒪_W`-module.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_symmetricAlgebraSheaf`: `Sym(𝒢)` is quasi-coherent.
* `AlgebraicGeometry.Space.isFinitePresentation_symmetricAlgebraSheaf`: `Sym(𝒢)` is of finite
  presentation when `𝒢` is.
* `AlgebraicGeometry.Space.sectionsBelowCutoff_symmetricAlgebraSheaf`: for `𝒢` quasi-coherent of
  finite presentation, `Sym(𝒢)` has fewer than `B.cutoff` sections over every étale chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.PresheafOfModules Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The comparison morphism from the objectwise direct sum of the homogeneous pieces of a sheaf of
graded `𝒪_W`-algebras to the module underlying its ungraded realization: the sheafification unit of
the ungraded realization on sections. -/
def gradedDirectSumHom (W : AlgebraicSpaces B S hS)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS W))
    (hc : ∀ (i j : ℤ) (V : (SmallEtale B S hS W.1)ᵒᵖ) (a : (A.piece i).val.obj V)
      (b : (A.piece j).val.obj V), HEq ((A.mul i j).app V a b) ((A.mul j i).app V b a)) :
    DCAG.directSum (R := (structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat RingCat)
        (fun n : ℤ ↦ (A.piece n).val) ⟶
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf B S hS W A hc)).val where
  app X :=
    letI : Module (((structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat RingCat).obj X)
        ((AlgebraSheaf.underlyingModule (gradedAlgebraSheaf B S hS W A hc)).val.obj X) :=
      ((AlgebraSheaf.underlyingModule (gradedAlgebraSheaf B S hS W A hc)).val.obj X).isModule
    ModuleCat.ofHom
      (X := (DCAG.directSum
        (R := (structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat RingCat)
        (fun n : ℤ ↦ (A.piece n).val)).obj X)
      (Y := (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf B S hS W A hc)).val.obj X)
    { toFun := fun z ↦ A.toPresheafGradedAlgebra.totalUnit (SmallEtale.topology B S hS W.1) X z
      map_add' := fun z z' ↦ map_add _ z z'
      map_smul' := fun r z ↦ A.toPresheafGradedAlgebra.map_smul_totalPresheaf
        A.ungradedStructureMap (A.toPresheafGradedAlgebra.toTotalSheaf _) rfl X r z }
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact CategoryTheory.congr_fun
      ((A.toPresheafGradedAlgebra.toTotalSheaf (SmallEtale.topology B S hS W.1)).naturality f) z

variable (W : AlgebraicSpaces B S hS) (G : SheafOfModules.{u} (structureRingSheaf B S hS W))

/-- The homogeneous pieces of `Sym(𝒢)` are cartesian between affine charts, for `𝒢`
quasi-coherent. -/
theorem isIso_restrictionBaseChange_symmetricAlgebra_piece (hG : G.IsQuasicoherentOnSite) (n : ℤ)
    (U V : SmallEtale B S hS W.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    IsIso (restrictionBaseChange.{u + 1, u, u, u} (R := structurePresheaf B S hS W.1)
      ((symmetricAlgebra B S hS W G).piece n).val f.op) := by
  have := isIso_restrictionBaseChange_val_of_isQuasicoherentOnSite B S hS W G hG U V hU hV f
  exact (isIso_restrictionBaseChange_iff_of_bijective_app
    (PresheafOfModules.sheafifyUnit.{u, u + 1, u, u} (R := structureRingSheaf B S hS W)
      (𝟙 (structureRingSheaf B S hS W).obj) (PresheafOfModules.symPowInt n G.val)) f.op
    (bijective_symmetricAlgebra_sheafifyUnit_of_isAffine B S hS W G hG n U hU)
    (bijective_symmetricAlgebra_sheafifyUnit_of_isAffine B S hS W G hG n V hV)).1
    (isIso_restrictionBaseChange_symPowInt (O := structurePresheaf B S hS W.1) n G.val f.op)

/-- `Sym(𝒢)` is a quasi-coherent sheaf of `𝒪_W`-algebras for `𝒢` quasi-coherent. -/
@[ega "II 1.7.7" "more general"]
theorem isQuasicoherent_symmetricAlgebraSheaf (hG : G.IsQuasicoherentOnSite) :
    (symmetricAlgebraSheaf B S hS W G).IsQuasicoherent := by
  refine (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS W.1 W.2 _).2
    fun U V hU hV f ↦ ?_
  refine (bijective_sectionsBaseChange_iff_isIso_restrictionBaseChange B S hS W.1 W.2 _ f).2 ?_
  have hD : IsIso (restrictionBaseChange.{u + 1, u, u, u} (R := structurePresheaf B S hS W.1)
      (DCAG.directSum (fun n : ℤ ↦ ((symmetricAlgebra B S hS W G).piece n).val)) f.op) :=
    isIso_restrictionBaseChange_colimit (structurePresheaf B S hS W.1)
      (Discrete.functor fun n : ℤ ↦ ((symmetricAlgebra B S hS W G).piece n).val)
      (DCAG.directSumCofan _) (DCAG.directSumIsColimit _) f.op
      (fun ⟨n⟩ ↦ isIso_restrictionBaseChange_symmetricAlgebra_piece B S hS W G hG n U V hU hV f)
  exact (isIso_restrictionBaseChange_iff_of_bijective_app
    (gradedDirectSumHom B S hS W (symmetricAlgebra B S hS W G)
      (symmetricAlgebra_mul_comm B S hS W G)) f.op
    (bijective_totalUnit_of_isAffine B S hS W (symmetricAlgebra B S hS W G) U hU)
    (bijective_totalUnit_of_isAffine B S hS W (symmetricAlgebra B S hS W G) V hV)).1 hD

/-- `Sym(𝒢)` is of finite presentation for `𝒢` quasi-coherent of finite presentation. -/
theorem isFinitePresentation_symmetricAlgebraSheaf (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) :
    (symmetricAlgebraSheaf B S hS W G).IsFinitePresentation := fun V hV ↦
  finitePresentation_symmetricAlgebraSheaf_algebraMap B S hS W G hG V hV
    (module_finitePresentation_sections_of_isFinitePresentationOnSite G hG hfp V hV)

/-! ### The size of the sections -/

/-- The inclusion of an open of the scheme of an étale chart, as a morphism of charts. -/
def chartOpensInclusion (V : SmallEtale B S hS W.1) (O : (chartScheme V).Opens) :
    (chartOpens B S hS V).obj O ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk (chartOpenOverι B S hS V O) rfl)

/-- The affine opens of an étale chart cover it. -/
theorem ofArrows_chartOpensInclusion_mem_topology (V : SmallEtale B S hS W.1) :
    Sieve.ofArrows (fun O : (chartScheme V).affineOpens ↦
        (chartOpens B S hS V).obj (O : (chartScheme V).Opens))
      (fun O ↦ chartOpensInclusion B S hS W V O) ∈ SmallEtale.topology B S hS W.1 V := by
  refine SmallEtale.ofArrows_mem_topology B S hS W.1 _ _
    (_root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.2
      ⟨fun x ↦ ?_, fun O ↦ inferInstanceAs
      (_root_.AlgebraicGeometry.Etale (O : (chartScheme V).Opens).ι)⟩)
  obtain ⟨O, hO, hxO, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (chartScheme V).isBasis_affineOpens) (show x ∈ (⊤ : (chartScheme V).Opens) from trivial)
  refine ⟨⟨O, hO⟩, ?_⟩
  change x ∈ Set.range (Scheme.Opens.ι (X := chartScheme V) O)
  rwa [Scheme.Opens.range_ι]

/-- The sections of a sheaf of algebras over an étale chart inject into the product of its sections
over the affine opens of the chart. -/
theorem AlgebraSheaf.mk_sections_le_mk_pi_affineOpens (A : AlgebraSheaf.{u, u} B S hS W.1 W.2)
    (V : SmallEtale B S hS W.1) :
    #(A.right.obj.obj (op V)) ≤
      #(∀ W' : (chartScheme V).affineOpens,
        A.right.obj.obj (op ((chartOpens B S hS V).obj (W' : (chartScheme V).Opens)))) := by
  have hsheaf : Presieve.IsSheaf (SmallEtale.topology B S hS W.1)
      (A.right.obj ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf _ A.right.property)
  refine Cardinal.mk_le_of_injective
    (f := fun x O ↦ A.right.obj.map (chartOpensInclusion B S hS W V O).op x)
    fun x y hxy ↦ ?_
  refine (hsheaf.isSeparated _
    (ofArrows_chartOpensInclusion_mem_topology B S hS W V)).ext fun Z g hg ↦ ?_
  obtain ⟨Y, h, k, ⟨W'⟩, rfl⟩ := hg
  rw [op_comp, Functor.map_comp]
  exact congrArg ((A.right.obj ⋙ CategoryTheory.forget CommRingCat.{u}).map h.op)
    (congrFun hxy W')

/-- The symmetric algebra of a module has at most `max (#R) (#M) ℵ₀` elements. -/
theorem mk_symmetricAlgebra_le {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    #(SymmetricAlgebra R M) ≤ #R ⊔ #M ⊔ ℵ₀ := by
  have hsurj : Function.Surjective (FreeAlgebra.lift R (SymmetricAlgebra.ι R M)) := by
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
    | ι m => exact ⟨FreeAlgebra.ι R m, FreeAlgebra.lift_ι_apply _ m⟩
    | mul x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ a b⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ a b⟩
  exact (Cardinal.mk_le_of_surjective hsurj).trans (FreeAlgebra.cardinalMk_le_max R M)

/-- A finitely generated module has at most `max (#R) ℵ₀` elements. -/
theorem mk_le_of_module_finite {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : #M ≤ #R ⊔ ℵ₀ := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  refine (Cardinal.mk_le_of_surjective hf).trans ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
  exact Cardinal.power_nat_le_max

/-- For `𝒢` quasi-coherent of finite presentation, the sections of `Sym(𝒢)` over an affine open of
an étale chart `V` number at most `max (2 ^ size V) ℵ₀`. -/
theorem mk_sections_symmetricAlgebraSheaf_chartOpens_le (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) (V : SmallEtale B S hS W.1)
    (W' : (chartScheme V).affineOpens) :
    #((symmetricAlgebraSheaf B S hS W G).right.obj.obj
      (op ((chartOpens B S hS V).obj (W' : (chartScheme V).Opens)))) ≤
        2 ^ (chartScheme V).size ⊔ ℵ₀ := by
  let O := (chartOpens B S hS V).obj (W' : (chartScheme V).Opens)
  have hW' : IsAffine ((SmallEtale.toOver B S hS W.1 ⋙ BigFppfOver.toScheme B S hS).obj O) :=
    W'.2
  have hR : #(((structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat RingCat).obj
      (op O)) ≤ 2 ^ (chartScheme V).size ⊔ ℵ₀ :=
    ((Scheme.mk_sections_le_two_pow_size _ ⊤).trans
      (Cardinal.power_le_power_left two_ne_zero
        (Scheme.size_coe_opens_le (chartScheme V) (W' : (chartScheme V).Opens)))).trans le_sup_left
  have hfin : Module.Finite
      (((structureSheaf B S hS W.1 W.2).obj ⋙ forget₂ CommRingCat RingCat).obj (op O))
      ((commStructureVal B S hS G).obj (op O)) :=
    have hfp' := module_finitePresentation_sections_of_isFinitePresentationOnSite G hG hfp _ hW'
    ⟨have ⟨s, hs, _⟩ := hfp'.out; ⟨s, hs⟩⟩
  rw [← Cardinal.mk_congr (symmetricAlgebraSheafSectionsRingEquiv B S hS W G hG _ hW').toEquiv]
  exact mk_symmetricAlgebra_le.trans (max_le (max_le hR
    (mk_le_of_module_finite.trans (max_le hR le_sup_right))) le_sup_right)

/-- `Sym(𝒢)` has fewer than `B.cutoff` sections over every étale chart, for `𝒢` quasi-coherent of
finite presentation. -/
theorem sectionsBelowCutoff_symmetricAlgebraSheaf (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) :
    AlgebraSheaf.SectionsBelowCutoff B S hS (symmetricAlgebraSheaf B S hS W G) := by
  intro V
  have hκlt : 2 ^ (chartScheme V).size ⊔ ℵ₀ < B.cutoff :=
    max_lt (B.cutoff_isStrongPrelimit V.obj.left.left.property) B.aleph0_lt_cutoff
  have hbound := mk_sections_symmetricAlgebraSheaf_chartOpens_le B S hS W G hG hfp V
  set κ : Cardinal.{u} := 2 ^ (chartScheme V).size ⊔ ℵ₀ with hκ
  have hκ0 : ℵ₀ ≤ κ := le_sup_right
  refine (AlgebraSheaf.mk_sections_le_mk_pi_affineOpens B S hS W _ V).trans_lt ?_
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ _ hbound).trans_lt ?_
  rw [Cardinal.prod_const']
  calc κ ^ #(chartScheme V).affineOpens ≤ κ ^ κ :=
        Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hκ0).ne'
          ((chartScheme V).mk_affineOpens_le_size.trans ((Cardinal.cantor _).le.trans le_sup_left))
    _ = 2 ^ κ := Cardinal.power_self_eq hκ0
    _ < B.cutoff := B.cutoff_isStrongPrelimit hκlt

end AlgebraicGeometry.Space
