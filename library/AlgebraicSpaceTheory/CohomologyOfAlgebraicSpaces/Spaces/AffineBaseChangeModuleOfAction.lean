/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseChangeModuleOfAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ModuleFinitenessDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctionsPushforward
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionChartValue
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleCounitFork
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.RingTheory.TensorProduct.PushoutAction
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.TopologiesOnSchemes.BaseIdealMultiple

/-!
# Modules with an action of an algebra, and modules on the base change

Let `q : W ⟶ V` be a morphism of affine schemes, `X' = X ×_V W` with the projections `pr : X' ⟶ X`
and `pr' : X' ⟶ W`, and `F` a quasi-coherent module on `X` with an action `ρ` of `Γ(W)` that extends
the action of `Γ(V)`. The quotient `F'` of `pr^* F` by the relations `pr^*(ρ r) = pr'^♯ r` is a
quasi-coherent module on `X'` with `pr_* F' ≅ F`.

## References

* [Stacks Project, Tag 08AT](https://stacks.math.columbia.edu/tag/08AT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {V W : BigFppfOver B S hS} {X X' : AlgebraicSpaces B S hS}
  (p : X ⟶ schemeSpace V) (q : W ⟶ V) (pr' : X' ⟶ schemeSpace W) (pr : X' ⟶ X)

/-- The pullback along `pr' : X' ⟶ W` of a function on `W`. -/
abbrev pullbackFunction (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    ↥(GlobalSectionRing ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X'.1 X'.2).O))) :=
  pullbackToGlobalFunctions B S hS X' W pr' r

variable (F : Modules.{u, u} B S hS X.1 X.2)
  (ρ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+* End F)

/-- The sum over `r` of the morphisms `pr^*(ρ r) - pr'^♯ r` of `pr^* F`. -/
def moduleOfActionRelations :
    (∐ fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦ (modulePullback B S hS pr).obj F) ⟶
      (modulePullback B S hS pr).obj F :=
  Sigma.desc fun r ↦ (modulePullback B S hS pr).map (ρ r).asHom -
    globalSmul _ (pullbackFunction B S hS pr' r) ((modulePullback B S hS pr).obj F)

/-- The quotient `F'` of `pr^* F` by the relations `pr^*(ρ r) = pr'^♯ r`. -/
def moduleOfAction : Modules.{u, u} B S hS X'.1 X'.2 :=
  cokernel (moduleOfActionRelations B S hS pr' pr F ρ)

/-- The projection `pr^* F ⟶ F'`. -/
def moduleOfActionπ : (modulePullback B S hS pr).obj F ⟶ moduleOfAction B S hS pr' pr F ρ :=
  cokernel.π _

/-- The endomorphisms `pr^*(ρ r)` and `pr'^♯ r` of `pr^* F` agree after the projection to `F'`. -/
theorem ι_moduleOfActionRelations_moduleOfActionπ (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    (modulePullback B S hS pr).map (ρ r).asHom ≫ moduleOfActionπ B S hS pr' pr F ρ =
      globalSmul _ (pullbackFunction B S hS pr' r) _ ≫ moduleOfActionπ B S hS pr' pr F ρ := by
  have h := Sigma.ι _ r ≫= cokernel.condition (moduleOfActionRelations B S hS pr' pr F ρ)
  rw [comp_zero, ← Category.assoc, moduleOfActionRelations, Sigma.ι_comp_desc, Preadditive.sub_comp,
    sub_eq_zero] at h
  exact h

/-- Multiplication by `pr'^♯ r` on `F'` is induced by `pr^*(ρ r)`. -/
theorem moduleOfActionπ_globalSmul (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    moduleOfActionπ B S hS pr' pr F ρ ≫
        globalSmul _ (pullbackFunction B S hS pr' r) (moduleOfAction B S hS pr' pr F ρ) =
      (modulePullback B S hS pr).map (ρ r).asHom ≫ moduleOfActionπ B S hS pr' pr F ρ := by
  rw [comp_globalSmul, ι_moduleOfActionRelations_moduleOfActionπ]

/-- The coproduct of the copies of `pr^* F` indexed by `Γ(W)` is quasi-coherent if `F` is. -/
private theorem isQuasicoherentOnSite_coproduct_modulePullback (hF : F.IsQuasicoherentOnSite) :
    (∐ fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
      (modulePullback B S hS pr).obj F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_coproduct_of_isCartesian B S hS X'.1 X'.2 _
    (coproductIsCoproduct fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
      (modulePullback B S hS pr).obj F)
    fun _ ↦ isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X'.1 X'.2 _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS pr F hF)

/-- The module `F'` is quasi-coherent if `F` is. -/
theorem isQuasicoherentOnSite_moduleOfAction (hF : F.IsQuasicoherentOnSite) :
    (moduleOfAction B S hS pr' pr F ρ).IsQuasicoherentOnSite :=
  have := isQuasicoherentOnSite_coproduct_modulePullback B S hS (W := W) pr F hF
  have := isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS pr F hF
  isQuasicoherentOnSite_cokernel B S hS X'.1 X'.2 _

variable (hrep : yoneda.relativelyRepresentable pr.hom)

/-- The section `[1 ⊗ s]` of `F'` over `U ×_X X'`, for a section `s` of `F` over `U`. -/
def toModuleOfActionApp (U : SmallEtale B S hS X.1) (s : F.val.obj (op U)) :
    (moduleOfAction B S hS pr' pr F ρ).val.obj (op (baseChangeChart B S hS pr hrep U)) :=
  (moduleOfActionπ B S hS pr' pr F ρ).val.app (op (baseChangeChart B S hS pr hrep U))
    (modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U) s)

/-- The map `s ↦ [1 ⊗ s]` is additive. -/
theorem toModuleOfActionApp_add (U : SmallEtale B S hS X.1) (s t : F.val.obj (op U)) :
    toModuleOfActionApp B S hS pr' pr F ρ hrep U (s + t) =
      toModuleOfActionApp B S hS pr' pr F ρ hrep U s +
        toModuleOfActionApp B S hS pr' pr F ρ hrep U t :=
  (congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app
    (op (baseChangeChart B S hS pr hrep U))).hom
    (modulePullbackChartSection_add B S hS pr F (baseChangeChartDiagram B S hS pr hrep U) s
      t)).trans (map_add _ _ _)

/-- The map `s ↦ [1 ⊗ s]` is linear along `Γ(U) ⟶ Γ(U ×_X X')`. -/
theorem toModuleOfActionApp_smul (U : SmallEtale B S hS X.1)
    (a : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj (op U))
    (s : F.val.obj (op U)) :
    toModuleOfActionApp B S hS pr' pr F ρ hrep U (a • s) =
      (show ((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS X'.1 X'.2).O)).obj.obj
            (op (baseChangeChart B S hS pr hrep U)) from
        chartDiagramRestrict B S hS pr (baseChangeChartDiagram B S hS pr hrep U) a) •
        toModuleOfActionApp B S hS pr' pr F ρ hrep U s :=
  (congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app
    (op (baseChangeChart B S hS pr hrep U))).hom
    (modulePullbackChartSection_smul B S hS pr F (baseChangeChartDiagram B S hS pr hrep U) a
      s)).trans (((moduleOfActionπ B S hS pr' pr F ρ).val.app
        (op (baseChangeChart B S hS pr hrep U))).hom.map_smul
        (show ((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS X'.1 X'.2).O)).obj.obj
            (op (baseChangeChart B S hS pr hrep U)) from
          chartDiagramRestrict B S hS pr (baseChangeChartDiagram B S hS pr hrep U) a) _)

/-- The map `s ↦ [1 ⊗ s]` commutes with the restriction along a morphism of charts. -/
theorem toModuleOfActionApp_naturality {U₁ U₂ : SmallEtale B S hS X.1} (g : U₁ ⟶ U₂)
    (s : F.val.obj (op U₂)) :
    (moduleOfAction B S hS pr' pr F ρ).val.map ((smallBaseChange B S hS pr hrep).map g).op
        (toModuleOfActionApp B S hS pr' pr F ρ hrep U₂ s) =
      toModuleOfActionApp B S hS pr' pr F ρ hrep U₁ (F.val.map g.op s) := by
  have h := (modulePullbackChartFMap B S hS pr F).naturality
    (baseChangeChartDiagram B S hS pr hrep U₂) (baseChangeChartDiagram B S hS pr hrep U₁)
    ((smallBaseChange B S hS pr hrep).map g) g (smallBaseChange_map_snd B S hS pr hrep g) s
  have h' : modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₁)
      (F.val.map g.op s) = ((modulePullback B S hS pr).obj F).val.map
        ((smallBaseChange B S hS pr hrep).map g).op
        (modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₂) s) :=
    (modulePullbackChartFMap_app B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₁)
      (F.val.map g.op s)).symm.trans
      (h.trans (congrArg (((modulePullback B S hS pr).obj F).val.map
        ((smallBaseChange B S hS pr hrep).map g).op).hom
        (modulePullbackChartFMap_app B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₂) s)))
  refine (PresheafOfModules.naturality_apply (moduleOfActionπ B S hS pr' pr F ρ).val
    ((smallBaseChange B S hS pr hrep).map g).op
    (modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₂)
      s)).symm.trans
    ?_
  exact congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app
    (op (baseChangeChart B S hS pr hrep U₁))).hom h'.symm

/-- The morphism `F ⟶ pr_* F'` that takes `s` to `[1 ⊗ s]`, with `pr_*` computed on the charts
`U ×_X X'`. -/
def toPushforwardModuleOfAction :
    F ⟶ (smallBaseChangeModulePushforward B S hS pr hrep).obj
      (moduleOfAction B S hS pr' pr F ρ) where
  val := PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := toModuleOfActionApp B S hS pr' pr F ρ hrep U.unop
          map_zero' := by
            have := toModuleOfActionApp_add B S hS pr' pr F ρ hrep U.unop 0 0
            rw [add_zero] at this
            exact left_eq_add.mp this
          map_add' := toModuleOfActionApp_add B S hS pr' pr F ρ hrep U.unop }
      naturality := fun {U₁ U₂} g ↦ by
        ext s
        exact (toModuleOfActionApp_naturality B S hS pr' pr F ρ hrep g.unop s).symm }
    (fun U a s ↦ toModuleOfActionApp_smul B S hS pr' pr F ρ hrep U.unop a s)

/-! ### Affine charts -/

/-- The action of `Γ(W)` on `F(U)` by `Γ(U)`-linear endomorphisms. -/
def moduleOfActionChartAction (U : SmallEtale B S hS X.1) :
    Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+*
      Module.End (chartRing B S hS X.1 X.2 U) (F.val.obj (op U)) where
  toFun r := ((ρ r).asHom.val.app (op U)).hom
  map_one' := congrArg (fun φ : End F ↦ (φ.asHom.val.app (op U)).hom) (map_one ρ)
  map_mul' r r' :=
    congrArg (fun φ : End F ↦ (φ.asHom.val.app (op U)).hom) (map_mul ρ r r')
  map_zero' := congrArg (fun φ : End F ↦ (φ.asHom.val.app (op U)).hom) (map_zero ρ)
  map_add' r r' :=
    congrArg (fun φ : End F ↦ (φ.asHom.val.app (op U)).hom) (map_add ρ r r')

/-- The endomorphism `pr^*(ρ r) - pr'^♯ r` of `pr^* F`. -/
abbrev moduleOfActionRelation (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    (modulePullback B S hS pr).obj F ⟶ (modulePullback B S hS pr).obj F :=
  (modulePullback B S hS pr).map (ρ r).asHom -
    globalSmul _ (pullbackFunction B S hS pr' r) ((modulePullback B S hS pr).obj F)

/-- The component of `moduleOfActionRelations` at `r` is `moduleOfActionRelation r`. -/
theorem ι_moduleOfActionRelations (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    Sigma.ι _ r ≫ moduleOfActionRelations B S hS pr' pr F ρ =
      moduleOfActionRelation B S hS pr' pr F ρ r :=
  Sigma.ι_comp_desc _ r

/-- The relation `pr^*(ρ r) - pr'^♯ r` is zero in `F'`. -/
theorem moduleOfActionRelation_moduleOfActionπ (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    moduleOfActionRelation B S hS pr' pr F ρ r ≫ moduleOfActionπ B S hS pr' pr F ρ = 0 := by
  rw [Preadditive.sub_comp, ι_moduleOfActionRelations_moduleOfActionπ, sub_self]

/-- Over an affine chart, the image of `moduleOfActionRelations` lies in every subgroup that
contains the images of the relations `pr^*(ρ r) - pr'^♯ r`. -/
theorem moduleOfActionRelations_app_mem (Z : SmallEtale B S hS X'.1)
    (hZ : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj Z))
    (N : AddSubgroup (((modulePullback B S hS pr).obj F).val.obj (op Z)))
    (hN : ∀ r x, (moduleOfActionRelation B S hS pr' pr F ρ r).val.app (op Z) x ∈ N)
    (x : (∐ fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
      (modulePullback B S hS pr).obj F).val.obj (op Z)) :
    (moduleOfActionRelations B S hS pr' pr F ρ).val.app (op Z) x ∈ N := by
  classical
  obtain ⟨y, rfl⟩ := (DCAG.Sites.bijective_coproductSectionsMap _
    (coproductIsCoproduct fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
      (modulePullback B S hS pr).obj F) Z
    (isQuasiCompactObject_of_isAffine B S hS X'.1 Z hZ)).2 x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact N.zero_mem
  | of r v =>
    have h := DCAG.Sites.coproductSectionsMap_lof
      (Cofan.mk _ (Sigma.ι fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
        (modulePullback B S hS pr).obj F)) (op Z) r v
    rw [← DirectSum.lof_eq_of (R := ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X'.1 X'.2).O)).obj.obj (op Z)), h]
    have h2 := congrArg (fun φ ↦ φ.val.app (op Z) v)
      (ι_moduleOfActionRelations B S hS pr' pr F ρ r)
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.coe_comp, Function.comp_apply] at h2
    change (moduleOfActionRelations B S hS pr' pr F ρ).val.app (op Z)
      ((Sigma.ι (fun _ : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ↦
        (modulePullback B S hS pr).obj F) r).val.app (op Z) v) ∈ N
    rw [h2]
    exact hN r v
  | add y y' hy hy' => rw [map_add, map_add]; exact N.add_mem hy hy'

section Algebra

variable {A S R T : Type*} [CommRing A] [CommRing S] [CommRing R] [CommRing T]
  [Algebra A S] [Algebra A R] [Algebra A T] [Algebra S T] [Algebra R T]
  [IsScalarTower A S T] [IsScalarTower A R T] [Algebra.IsPushout A S R T]
  {M P Q : Type*} [AddCommGroup M] [Module S M] [AddCommGroup P] [Module T P] [AddCommGroup Q]
  (ρ : R →+* Module.End S M)
  (hρ : ∀ a : A, ρ (algebraMap A R a) = algebraMap S (Module.End S M) (algebraMap A S a))

include hρ in
/-- Let `T = S ⊗_A R` and let `R` act on the `S`-module `M`. If `c` is a surjection from
`P ≅ T ⊗_S M` whose kernel is generated by the relations `r ⊗ m - 1 ⊗ r m`, then
`m ↦ c (1 ⊗ m)` is a bijection from `M`. -/
private theorem bijective_comp_tmul_of_relations (bc : T ⊗[S] M →ₗ[T] P)
    (hbc : Function.Bijective bc) (c : P →+ Q) (hc : Function.Surjective c)
    (hrel : ∀ r z, c (bc (Algebra.IsPushout.relationMap T ρ r z)) = 0)
    (hker : ∀ N : AddSubgroup P, (∀ r z, bc (Algebra.IsPushout.relationMap T ρ r z) ∈ N) →
      ∀ p, c p = 0 → p ∈ N) :
    Function.Bijective fun m : M ↦ c (bc (1 ⊗ₜ[S] m)) := by
  have hcrel : ∀ n ∈ Algebra.IsPushout.relations T ρ, c (bc n) = 0 := fun n hn ↦
    Submodule.iSup_induction (motive := fun x : T ⊗[S] M ↦ c (bc x) = 0) _ hn
      (by rintro r _ ⟨z, rfl⟩; exact hrel r z) (by rw [map_zero, map_zero])
      (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
  constructor
  · intro m m' hm
    have h0 : c (bc (1 ⊗ₜ[S] (m - m'))) = 0 := by
      rw [TensorProduct.tmul_sub, map_sub, map_sub, sub_eq_zero]
      exact hm
    obtain ⟨n, hn, hn'⟩ := hker ((Algebra.IsPushout.relations T ρ).map
      (bc : _ →ₗ[T] _)).toAddSubgroup (fun r z ↦
        ⟨_, Algebra.IsPushout.relationMap_mem_relations _ ρ r z, rfl⟩) _ h0
    obtain rfl : n = 1 ⊗ₜ (m - m') := hbc.1 hn'
    exact sub_eq_zero.1 ((Algebra.IsPushout.actionLift_tmul_one ρ hρ _).symm.trans
      (Algebra.IsPushout.relations_le_ker_actionLift ρ hρ hn))
  · intro w
    obtain ⟨x, rfl⟩ := hc w
    obtain ⟨z, rfl⟩ := hbc.2 x
    have h := hcrel _ (Algebra.IsPushout.sub_tmul_actionLift_mem ρ hρ z)
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact ⟨_, h.symm⟩

end Algebra

section Bijective

variable {pr' pr} (sq : IsPullback pr' pr (schemeSpaceMap q) p)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]

/-- The ring of functions on `V`. -/
local macro "ringV" : term => `(Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))

/-- The ring of functions on `W`. -/
local macro "ringW" : term => `(Γ((BigFppfOver.toScheme B S hS).obj W, ⊤))

/-- The ring of functions on the chart `U`. -/
local macro "ringU" U:term:max : term => `(chartRing B S hS X.1 X.2 $U)

/-- The ring of functions on the chart `U ×_X X'`. -/
local macro "ringU'" U:term:max : term =>
  `(chartRing B S hS X'.1 X'.2 (baseChangeChart B S hS pr hrep $U))

/-- The functions on `U ×_X X'` are an algebra over those on `U`. -/
private abbrev algebraChart (U : SmallEtale B S hS X.1) : Algebra (ringU U) (ringU' U) :=
  chartDiagramAlgebra B S hS pr (baseChangeChartDiagram B S hS pr hrep U)

/-- The functions on `U ×_X X'` are an algebra over those on `W`. -/
private abbrev algebraChartOfBase (U : SmallEtale B S hS X.1) : Algebra ringW (ringU' U) :=
  ((BigFppfOver.toScheme B S hS).map
    (yoneda.preimage (hrep.fst U.1.hom ≫ pr'.hom))).appTop.hom.toAlgebra

include sq in
/-- For an affine chart `U`, the ring of `U ×_X X'` is `𝒪(U) ⊗ Γ(W)` over `Γ(V)`, so a quotient of
`𝒪(U ×_X X') ⊗ F(U)` by the relations of the action is in bijection with `F(U)`. -/
private theorem bijective_comp_tmul_chart
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F) (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    letI := algebraChart B S hS hrep U
    letI := algebraChartOfBase B S hS (pr' := pr') hrep U
    ∀ {P Q : Type*} [AddCommGroup P] [Module (ringU' U) P] [AddCommGroup Q]
      (bc : ringU' U ⊗[ringU U] F.val.obj (op U) →ₗ[ringU' U] P) (_ : Function.Bijective bc)
      (c : P →+ Q) (_ : Function.Surjective c)
      (_ : ∀ r z, c (bc (Algebra.IsPushout.relationMap (ringU' U)
        (moduleOfActionChartAction B S hS F ρ U) r z)) = 0)
      (_ : ∀ N : AddSubgroup P, (∀ r z, bc (Algebra.IsPushout.relationMap (ringU' U)
        (moduleOfActionChartAction B S hS F ρ U) r z) ∈ N) → ∀ x, c x = 0 → x ∈ N),
      Function.Bijective fun m : F.val.obj (op U) ↦ c (bc (1 ⊗ₜ[ringU U] m)) := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := hU
  have hpo := isPushout_appTop_of_isPullback
    ((isPullback_smallBaseChange_of_isPullback B S hS p q sq hrep U).map
      (BigFppfOver.toScheme B S hS))
  let := algebraChart B S hS hrep U
  let := algebraChartOfBase B S hS (pr' := pr') hrep U
  let : Algebra ringV ringW := ((BigFppfOver.toScheme B S hS).map q).appTop.hom.toAlgebra
  let : Algebra ringV (ringU U) :=
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (U.1.hom ≫ p.hom))).appTop.hom.toAlgebra
  let : Algebra ringV (ringU' U) :=
    ((algebraMap (ringU U) (ringU' U)).comp (algebraMap ringV (ringU U))).toAlgebra
  have : IsScalarTower ringV (ringU U) (ringU' U) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ringV ringW (ringU' U) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ConcreteCategory.congr_hom hpo.w x).symm
  have : Algebra.IsPushout ringV ringW (ringU U) (ringU' U) :=
    CommRingCat.isPushout_iff_isPushout.1 hpo
  have : Algebra.IsPushout ringV (ringU U) ringW (ringU' U) := Algebra.IsPushout.symm inferInstance
  intro P Q _ _ _ bc hbc c hc hrel hker
  refine bijective_comp_tmul_of_relations (A := ringV) _ (fun a ↦ ?_) bc hbc c hc hrel hker
  ext m
  exact congrArg (fun φ : F ⟶ F ↦ φ.val.app (op U) m) (hρ a)

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] in
/-- The comparison `𝒪(U ×_X X') ⊗ F(U) ⟶ (pr^* F)(U ×_X X')` carries the relations of the action
to the endomorphisms `pr^*(ρ r) - pr'^♯ r`. -/
private theorem modulePullbackChartBaseChange_relationMap (U : SmallEtale B S hS X.1) (r : ringW) :
    letI := algebraChart B S hS hrep U
    letI := algebraChartOfBase B S hS (pr' := pr') hrep U
    ∀ z : ringU' U ⊗[ringU U] F.val.obj (op U),
      modulePullbackChartBaseChange B S hS pr F (baseChangeChartDiagram B S hS pr hrep U)
        (Algebra.IsPushout.relationMap (ringU' U) (moduleOfActionChartAction B S hS F ρ U) r z) =
      (moduleOfActionRelation B S hS pr' pr F ρ r).val.app (op (baseChangeChart B S hS pr hrep U))
        (modulePullbackChartBaseChange B S hS pr F
          (baseChangeChartDiagram B S hS pr hrep U) z) := by
  let := algebraChart B S hS hrep U
  let := algebraChartOfBase B S hS (pr' := pr') hrep U
  intro z
  let ρU := moduleOfActionChartAction B S hS F ρ U
  let d := baseChangeChartDiagram B S hS pr hrep U
  have h1 := modulePullbackChartBaseChange_map B S hS pr (ρ r).asHom d z
  let bc : ringU' U ⊗[ringU U] F.val.obj (op U) →ₗ[ringU' U]
      ((modulePullback B S hS pr).obj F).val.obj (op (baseChangeChart B S hS pr hrep U)) :=
    modulePullbackChartBaseChange B S hS pr F d
  have e1 : bc ((ρU r).baseChange (ringU' U) z) =
      ((modulePullback B S hS pr).map (ρ r).asHom).val.app
        (op (baseChangeChart B S hS pr hrep U)) (bc z) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact h1.symm
  have e2 : bc (algebraMap ringW (ringU' U) r • z) =
      (globalSmul _ (pullbackFunction B S hS pr' r)
        ((modulePullback B S hS pr).obj F)).val.app (op (baseChangeChart B S hS pr hrep U))
        (bc z) :=
    bc.map_smul (algebraMap ringW (ringU' U) r) z
  change bc ((ρU r).baseChange (ringU' U) z - algebraMap ringW (ringU' U) r • z) = _
  refine (bc.map_sub _ _).trans ?_
  rw [e1]
  exact congrArg _ e2

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] in
/-- Over an affine chart of `X'` the projection `pr^* F ⟶ F'` is surjective, and its kernel lies in
every subgroup that contains the images of the relations. -/
private theorem surjective_moduleOfActionπ_app_and_mem (hF : F.IsQuasicoherentOnSite)
    (Z : SmallEtale B S hS X'.1)
    (hZ : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj Z)) :
    Function.Surjective ((moduleOfActionπ B S hS pr' pr F ρ).val.app (op Z)) ∧
      ∀ N : AddSubgroup (((modulePullback B S hS pr).obj F).val.obj (op Z)),
        (∀ r x, (moduleOfActionRelation B S hS pr' pr F ρ r).val.app (op Z) x ∈ N) →
        ∀ x, (moduleOfActionπ B S hS pr' pr F ρ).val.app (op Z) x = 0 → x ∈ N := by
  have hP : ((modulePullback B S hS pr).obj F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS pr F hF
  have hSig := isQuasicoherentOnSite_coproduct_modulePullback B S hS (W := W) pr F hF
  have hF' := isQuasicoherentOnSite_moduleOfAction B S hS pr' pr F ρ hF
  have hIm : (Abelian.image (moduleOfActionRelations B S hS pr' pr F ρ)).IsQuasicoherentOnSite :=
    have := isClosedUnderKernels_quasicoherentSheaves_smallEtale B S hS X'.1 X'.2
    (SheafOfModules.isQuasicoherentOnSite _).prop_kernel
      (cokernel.π (moduleOfActionRelations B S hS pr' pr F ρ)) hP hF'
  have hexact := SheafOfModules.exact_val_app_cokernel_π
    (moduleOfActionRelations B S hS pr' pr F ρ) (op Z)
    (surjective_val_app_of_epi_of_isQuasicoherentOnSite
      (Abelian.factorThruImage (moduleOfActionRelations B S hS pr' pr F ρ)) inferInstance hSig hIm
      Z hZ)
  refine ⟨surjective_val_app_of_epi_of_isQuasicoherentOnSite (moduleOfActionπ B S hS pr' pr F ρ)
    (inferInstanceAs (Epi (cokernel.π (moduleOfActionRelations B S hS pr' pr F ρ)))) hP hF' Z hZ,
    fun N hN x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (hexact x).1 hx
  exact moduleOfActionRelations_app_mem B S hS pr' pr F ρ Z hZ N hN y

/-- The map `F(U) ⟶ F'(U ×_X X')` is bijective for an affine chart `U` and a quasi-coherent `F`. -/
private theorem bijective_toModuleOfActionApp_aux (sq : IsPullback pr' pr (schemeSpaceMap q) p)
    (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Bijective (AddMonoidHom.mk' (toModuleOfActionApp B S hS pr' pr F ρ hrep U)
      (toModuleOfActionApp_add B S hS pr' pr F ρ hrep U)) := by
  have hU' := isAffine_smallBaseChange_obj B S hS pr hrep
    (IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq)
      (isAffineHom_yoneda_map B S hS q)) U hU
  let := algebraChart B S hS hrep U
  let := algebraChartOfBase B S hS (pr' := pr') hrep U
  let d := baseChangeChartDiagram B S hS pr hrep U
  have hbc : Function.Bijective (modulePullbackChartBaseChange B S hS pr F d) :=
    bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS pr F hF d hU' hU
  obtain ⟨hc, hker⟩ := surjective_moduleOfActionπ_app_and_mem B S hS (pr' := pr') (pr := pr) F ρ hF
    (baseChangeChart B S hS pr hrep U) hU'
  have key := modulePullbackChartBaseChange_relationMap B S hS (pr' := pr') F ρ hrep U
  convert bijective_comp_tmul_chart B S hS p q F ρ hrep sq hρ U hU
    (modulePullbackChartBaseChange B S hS pr F d) hbc
    ((moduleOfActionπ B S hS pr' pr F ρ).val.app
      (op (baseChangeChart B S hS pr hrep U))).hom.toAddMonoidHom hc (fun r z ↦ ?_)
    (fun N hN x hx ↦ hker N (fun r y ↦ ?_) x hx) using 1
  · ext m
    exact congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app _)
      ((modulePullbackChartBaseChange_tmul B S hS pr F d 1 m).trans (one_smul _ _)).symm
  · refine (congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app _) (key r z)).trans ?_
    exact congrArg (fun φ ↦ φ.val.app _ (modulePullbackChartBaseChange B S hS pr F d z))
      (moduleOfActionRelation_moduleOfActionπ B S hS pr' pr F ρ r)
  · obtain ⟨z, rfl⟩ := hbc.2 y
    exact key r z ▸ hN r z

include sq in
/-- The map `F(U) ⟶ F'(U ×_X X')` is injective for an affine chart `U` and a quasi-coherent `F`. -/
theorem injective_toModuleOfActionApp (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Injective (AddMonoidHom.mk' (toModuleOfActionApp B S hS pr' pr F ρ hrep U)
      (toModuleOfActionApp_add B S hS pr' pr F ρ hrep U)) :=
  (bijective_toModuleOfActionApp_aux B S hS p q F ρ hrep sq hF hρ U hU).1

include sq in
/-- The map `F(U) ⟶ F'(U ×_X X')` is surjective for an affine chart `U` and a quasi-coherent `F`. -/
theorem surjective_toModuleOfActionApp (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Surjective (AddMonoidHom.mk' (toModuleOfActionApp B S hS pr' pr F ρ hrep U)
      (toModuleOfActionApp_add B S hS pr' pr F ρ hrep U)) :=
  (bijective_toModuleOfActionApp_aux B S hS p q F ρ hrep sq hF hρ U hU).2

include sq in
/-- The map `F(U) ⟶ F'(U ×_X X')` is bijective for an affine chart `U` and a quasi-coherent `F`. -/
theorem bijective_toModuleOfActionApp (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Bijective (AddMonoidHom.mk' (toModuleOfActionApp B S hS pr' pr F ρ hrep U)
      (toModuleOfActionApp_add B S hS pr' pr F ρ hrep U)) :=
  ⟨injective_toModuleOfActionApp B S hS p q F ρ hrep sq hF hρ U hU,
    surjective_toModuleOfActionApp B S hS p q F ρ hrep sq hF hρ U hU⟩

include sq in
/-- The morphism `F ⟶ pr_* F'` is an isomorphism for a quasi-coherent `F`. -/
theorem isIso_toPushforwardModuleOfAction (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F) :
    IsIso (toPushforwardModuleOfAction B S hS pr' pr F ρ hrep) :=
  SmallEtale.isIso_of_bijective_app_of_isAffineChart B S hS X.1 X.2 _ fun U hU ↦
    bijective_toModuleOfActionApp B S hS p q F ρ hrep sq hF hρ U hU

end Bijective

/-- The morphism `F ⟶ pr_* F'` takes `ρ r` to multiplication by `pr'^♯ r`. -/
theorem toPushforwardModuleOfAction_comp_globalSmul
    (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    toPushforwardModuleOfAction B S hS pr' pr F ρ hrep ≫
        (smallBaseChangeModulePushforward B S hS pr hrep).map
          (globalSmul _ (pullbackFunction B S hS pr' r) (moduleOfAction B S hS pr' pr F ρ)) =
      (ρ r).asHom ≫ toPushforwardModuleOfAction B S hS pr' pr F ρ hrep := by
  ext U s
  have h := congrArg (fun φ ↦ φ.val.app (op (baseChangeChart B S hS pr hrep U.unop))
    (modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U.unop) s))
    (moduleOfActionπ_globalSmul B S hS pr' pr F ρ r)
  refine h.trans ?_
  exact congrArg ((moduleOfActionπ B S hS pr' pr F ρ).val.app
    (op (baseChangeChart B S hS pr hrep U.unop))).hom
    (modulePullbackChartSection_map B S hS pr F (ρ r).asHom
      (baseChangeChartDiagram B S hS pr hrep U.unop) s)

/-- The map `F(U) ⟶ F'(U ×_X X')` takes `ρ r` to multiplication by `pr'^♯ r`. -/
theorem toModuleOfActionApp_action (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤))
    (U : SmallEtale B S hS X.1) (s : F.val.obj (op U)) :
    toModuleOfActionApp B S hS pr' pr F ρ hrep U ((ρ r).asHom.val.app (op U) s) =
      (pullbackFunction B S hS pr' r).1 (op (baseChangeChart B S hS pr hrep U)) •
        toModuleOfActionApp B S hS pr' pr F ρ hrep U s :=
  (congrArg (fun φ ↦ φ.val.app (op U) s)
    (toPushforwardModuleOfAction_comp_globalSmul B S hS pr' pr F ρ hrep r)).symm

section Coherent

variable {pr' pr} (sq : IsPullback pr' pr (schemeSpaceMap q) p)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]

include sq in
/-- If finitely many sections generate `F(U)` over `Γ(U)` and `Γ(W)`, for an affine chart `U` of
`X`, then the sections of `F'` over `U ×_X X'` are a finite module. -/
theorem moduleFinite_sections_moduleOfAction (hrep : yoneda.relativelyRepresentable pr.hom)
    (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (g : Finset (F.val.obj (op U)))
    (hg : Submodule.span (chartRing B S hS X.1 X.2 U)
      {x | ∃ r, ∃ y ∈ g, x = (ρ r).asHom.val.app (op U) y} = ⊤) :
    Module.Finite (chartRing B S hS X'.1 X'.2 (baseChangeChart B S hS pr hrep U))
      ((moduleOfAction B S hS pr' pr F ρ).val.obj (op (baseChangeChart B S hS pr hrep U))) := by
  have hbij := bijective_toModuleOfActionApp B S hS p q F ρ hrep sq hF hρ U hU
  classical
  refine ⟨⟨g.image (toModuleOfActionApp B S hS pr' pr F ρ hrep U), ?_⟩⟩
  rw [eq_top_iff]
  intro y hy
  obtain ⟨m, rfl⟩ := hbij.2 y
  clear hy
  have hm : m ∈ (⊤ : Submodule (chartRing B S hS X.1 X.2 U) (F.val.obj (op U))) :=
    Submodule.mem_top
  rw [← hg] at hm
  change toModuleOfActionApp B S hS pr' pr F ρ hrep U m ∈ _
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, y, hy, rfl⟩ := hx
    rw [toModuleOfActionApp_action]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ hy)))
  | zero =>
    have := toModuleOfActionApp_add B S hS pr' pr F ρ hrep U 0 0
    rw [add_zero, left_eq_add] at this
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [toModuleOfActionApp_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [toModuleOfActionApp_smul]
    exact Submodule.smul_mem _ _ hx

include sq in
/-- Let `X'` be locally Noetherian and `U` an affine chart that covers `X`. If finitely many
sections generate `F(U)` over `Γ(U)` and `Γ(W)`, then `F'` is coherent. -/
theorem isCoherent_moduleOfAction (hF : F.IsQuasicoherentOnSite)
    (hρ : ∀ a, (ρ (((BigFppfOver.toScheme B S hS).map q).appTop a)).asHom =
      globalSmul _ (pullbackToGlobalFunctions B S hS X V p a) F)
    [Fact (HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hUsurj : IsSurjective B S hS U.1.hom) (g : Finset (F.val.obj (op U)))
    (hg : Submodule.span (chartRing B S hS X.1 X.2 U)
      {x | ∃ r, ∃ y ∈ g, x = (ρ r).asHom.val.app (op U) y} = ⊤) :
    IsCoherent B S hS X'.1 X'.2 (moduleOfAction B S hS pr' pr F ρ) := by
  have hpr : IsAffineHom B S hS pr.hom :=
    IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq)
      (isAffineHom_yoneda_map B S hS q)
  have hrep := relativelyRepresentable_of_isAffineHom B S hS pr hpr
  have hU' := isAffine_smallBaseChange_obj B S hS pr hrep hpr U hU
  have hF' := isQuasicoherentOnSite_moduleOfAction B S hS pr' pr F ρ hF
  exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X'.1 X'.2 _).2
    ⟨hF', isFiniteType_of_coversTop_affine_moduleFinite B S hS X'.1 X'.2 _
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X'.1 X'.2 _ hF')
      (fun _ : PUnit.{u + 2} ↦ baseChangeChart B S hS pr hrep U) (fun _ ↦ hU')
      (SmallEtale.coversTop_of_isSurjective B S hS X'.1 X'.2 _
        (isSurjective_smallBaseChange_obj_hom B S hS pr hrep U hUsurj))
      (fun _ ↦ moduleFinite_sections_moduleOfAction B S hS p q F ρ sq hrep hF hρ U hU g hg)⟩

end Coherent

end AlgebraicGeometry.Space
