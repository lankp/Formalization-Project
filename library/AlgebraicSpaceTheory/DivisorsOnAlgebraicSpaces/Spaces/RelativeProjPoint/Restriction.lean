/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeProjPoint.EtaleCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeProjPoint.ZariskiBaseChangeModule
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraHomUnital
public import SchemeTheory.ConstructionsOfSchemes.SymmetricPullback.TransposeHom
public import SchemeTheory.PropertiesOfSchemes.PullbackCompTranspose

/-!
# The restriction maps between the algebras at scheme points

Let `𝒜` be a graded algebra on an algebraic space `X`, `τ : T' ⟶ T` a morphism of schemes and
`f : T ⟶ X` a point.  This file constructs `f^*𝒜 ⟶ τ_*((f ∘ τ)^*𝒜)` and its transpose
`τ^*(f^*𝒜) ⟶ (f ∘ τ)^*𝒜`, and shows that both are compatible with composition.

## Main definitions

* `AlgebraicGeometry.Space.pointRestriction`: the morphism `f^*𝒜 ⟶ τ_*((f ∘ τ)^*𝒜)`.
* `AlgebraicGeometry.Space.pointComparison`: its transpose.

## Main results

* `AlgebraicGeometry.Space.pointRestriction_comp`: the restriction along a composite.
* `AlgebraicGeometry.Space.pointComparison_comp_app`: the comparison along a composite.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull gradedPush)
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom baseAlgebra)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- A morphism of test objects over `X`, as a morphism of algebraic spaces over `X`. -/
theorem pointHom_comp {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) {f : yoneda.obj T ⟶ X.1}
    {f' : yoneda.obj T' ⟶ X.1} (hf : yoneda.map τ ≫ f = f') :
    representedSpaceMap B S hS τ ≫ pointHom f = pointHom f' :=
  ObjectProperty.hom_ext _ hf

/-- The restriction `f^*𝒜 ⟶ τ_*(f'^*𝒜)` on the Zariski opens of `T`, for `f' = f ∘ τ`. -/
def pointRestriction (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (hf : yoneda.map τ ≫ f = f') :
    SheafOfModules.GradedAlgebra.Hom (zariskiReading T (etalePointAlgebra A T f))
      (DCAG.RingedSpace.pushforwardAlgebra (ringedSpaceHom ((BigFppfOver.toScheme B S hS).map τ))
        (zariskiReading T' (etalePointAlgebra A T' f'))) :=
  haveI := isContinuous_selfOpensFunctor B S hS T
  (SheafOfModules.GradedAlgebra.Hom.pushforward (selfOpensStructureMap B S hS T)
      (gradedPullRestriction (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
        (pointHom_comp τ hf) A)).comp
    (zariskiDirectImageHom τ (etalePointAlgebra A T' f')).toHom

/-- The comparison `τ^*(f^*𝒜) ⟶ f'^*𝒜`, for `f' = f ∘ τ`: the transpose of `pointRestriction`. -/
def pointComparison (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (hf : yoneda.map τ ≫ f = f') :
    SheafOfModules.GradedAlgebra.Hom
      (baseAlgebra ((BigFppfOver.toScheme B S hS).map τ)
        (zariskiReading T (etalePointAlgebra A T f)))
      (zariskiReading T' (etalePointAlgebra A T' f')) :=
  DCAG.RingedSpace.transposeHom _ (pointRestriction A τ f f' hf)

/-- The comparison of the direct images of modules along a composite is the one of the underlying
sheaves of sets. -/
theorem pushforwardModulesCompAt_hom_app_val_app {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : Modules.{u, u} B S hS X.1 X.2) (U) (x) :
    ((pushforwardModulesCompAt B S hS f g).hom.app M).val.app U x =
      ((smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj
            M)).hom.app U x := by
  have h : (Sheaf.moduleSheafFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))).map
        ((pushforwardModulesCompAt B S hS f g).hom.app M) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj
            M) := by
    simp only [pushforwardModulesCompAt, Iso.trans_hom, Iso.symm_hom,
      pushforwardModulesCompTransport, RingedToposHom.pushforwardModulesIsoOfNatIso,
      RingedToposHom.pushforwardModulesCompIso]
    exact Category.id_comp ((smallToposMorphismTypeUComp B S hS f g).hom.app _)
  exact congrArg (fun k ↦ k.hom.app U x) h

/-- The identification of the sections of a direct image over a Zariski open is compatible with
composition. -/
theorem directImageSelfOpensSection_comp {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (τ' : T'' ⟶ T') (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (F : Sheaf (SmallEtale.topology B S hS (yoneda.obj T'')) (Type u))
    (y : ((testToposHom τ).toToposHom.pushforward.obj
      ((testToposHom τ').toToposHom.pushforward.obj F)).obj.obj
        (op ((selfOpensFunctor B S hS T).obj O))) :
    directImageSelfOpensSection (τ' ≫ τ) O F
        (((smallToposMorphismTypeUComp B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).hom.app F).hom.app _ y) =
      directImageSelfOpensSection τ' (preimageOpens τ O) F
        (directImageSelfOpensSection τ O _ y) := by
  let adj := (testToposHom τ).toToposHom.adj.comp (testToposHom τ').toToposHom.adj
  have := (testToposHom τ).toToposHom.preservesFiniteLimits
  have := (testToposHom τ').toToposHom.preservesFiniteLimits
  have : Subsingleton
      ((((testToposHom τ).toToposHom.inverseImage ⋙ (testToposHom τ').toToposHom.inverseImage).obj
        ((presheafToSheaf (smallEtaleRingedTopos B S hS (yonedaSpace B S hS T)).J (Type u)).obj
          (shrinkYoneda.{u}.obj
            (unop (op ((selfOpensFunctor B S hS T).obj O)))))).obj.obj
        (op ((selfOpensFunctor B S hS T'').obj (preimageOpens (τ' ≫ τ) O)))) :=
    DCAG.Sites.SheafSection.subsingleton_obj_of_subsingleton_hom
      (L := (testToposHom τ).toToposHom.inverseImage ⋙ (testToposHom τ').toToposHom.inverseImage)
      (op ((selfOpensFunctor B S hS T).obj O))
      (fun W ↦ subsingleton_hom_selfOpensFunctor B S hS T W O) _
  refine DCAG.Sites.SheafSection.natural_family_ext adj (op ((selfOpensFunctor B S hS T).obj O))
    (fun F y ↦ directImageSelfOpensSection (τ' ≫ τ) O F
        (((smallToposMorphismTypeUComp B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).hom.app F).hom.app _ y))
    (fun F y ↦ directImageSelfOpensSection τ' (preimageOpens τ O) F
        (directImageSelfOpensSection τ O _ y))
    (fun g y ↦ ?_) (fun g y ↦ ?_) F y
  · dsimp only
    have hn := congrArg (fun k ↦ k.hom.app (op ((selfOpensFunctor B S hS T).obj O)) y)
      ((smallToposMorphismTypeUComp B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).hom.naturality g)
    exact (congrArg (directImageSelfOpensSection (τ' ≫ τ) O _) hn).trans
      (directImageSelfOpensSection_map (τ' ≫ τ) O g _)
  · exact (congrArg (directImageSelfOpensSection τ' (preimageOpens τ O) _)
      (directImageSelfOpensSection_map τ O
        ((testToposHom τ').toToposHom.pushforward.map g) y)).trans
      (directImageSelfOpensSection_map τ' (preimageOpens τ O) g _)

/-- The restriction maps on the small étale sites are compatible with composition. -/
private theorem gradedPullRestriction_comp_app
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (f'' : yoneda.obj T'' ⟶ X.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') (n : ℤ)
    (U : (SmallEtale B S hS (yoneda.obj T))ᵒᵖ)
    (x : ((etalePointAlgebra A T f).piece n).val.obj U) :
    ((gradedPullRestriction (representedSpaceMap B S hS τ' ≫ representedSpaceMap B S hS τ)
        (pointHom f) (pointHom f'') (pointHom_comp (τ' ≫ τ) hf'') A).app n).val.app U x =
      ((pushforwardModulesCompAt B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).hom.app
            ((etalePointAlgebra A T'' f'').piece n)).val.app U
        (((testToposHom τ).pushforwardModules.map
          ((gradedPullRestriction (representedSpaceMap B S hS τ') (pointHom f') (pointHom f'')
            (pointHom_comp τ' hf') A).app n)).val.app U
          (((gradedPullRestriction (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
            (pointHom_comp τ hf) A).app n).val.app U x)) := by
  have hc := congrArg (fun k ↦ (k.app n).val.app U x)
    (gradedPullRestriction_comp (representedSpaceMap B S hS τ') (representedSpaceMap B S hS τ)
      (pointHom f) (pointHom f') (pointHom f'') (pointHom_comp τ hf) (pointHom_comp τ' hf')
      (pointHom_comp (τ' ≫ τ) hf'') A)
  let E'' := etalePointAlgebra A T'' f''
  let a := ((gradedPullRestriction (representedSpaceMap B S hS τ' ≫ representedSpaceMap B S hS τ)
    (pointHom f) (pointHom f'') (pointHom_comp (τ' ≫ τ) hf'') A).app n).val.app U x
  have ha : ((pushforwardModulesCompAt B S hS (representedSpaceMap B S hS τ')
      (representedSpaceMap B S hS τ)).hom.app (E''.piece n)).val.app U
        ((((gradedAlgebraPushforwardCompIso B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).inv.app E'').app n).val.app U a) = a :=
    congrArg (fun k ↦ ((k.app E'').app n).val.app U a)
      (gradedAlgebraPushforwardCompIso B S hS (representedSpaceMap B S hS τ')
        (representedSpaceMap B S hS τ)).inv_hom_id
  exact ha.symm.trans (congrArg (((pushforwardModulesCompAt B S hS (representedSpaceMap B S hS τ')
    (representedSpaceMap B S hS τ)).hom.app (E''.piece n)).val.app U) hc)

/-- The restriction along `τ' ≫ τ`, through the comparison of the direct images along the composite
with the composite of the direct images. -/
private theorem pointRestriction_comp_app_eq
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (f'' : yoneda.obj T'' ⟶ X.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') (n : ℤ)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (x : ((zariskiReading T (etalePointAlgebra A T f)).piece n).val.obj (op O)) :
    ((pointRestriction A (τ' ≫ τ) f f'' hf'').app n).val.app (op O) x =
      directImageSelfOpensSection (τ' ≫ τ) O ((Sheaf.moduleSheafFunctor (testRing T'')).obj
        ((etalePointAlgebra A T'' f'').piece n))
        (((smallToposMorphismTypeUComp B S hS (representedSpaceMap B S hS τ')
          (representedSpaceMap B S hS τ)).hom.app ((Sheaf.moduleSheafFunctor (testRing T'')).obj
            ((etalePointAlgebra A T'' f'').piece n))).hom.app
              (op ((selfOpensFunctor B S hS T).obj O))
          (((testToposHom τ).pushforwardModules.map ((gradedPullRestriction
            (representedSpaceMap B S hS τ') (pointHom f') (pointHom f'')
              (pointHom_comp τ' hf') A).app n)).val.app (op ((selfOpensFunctor B S hS T).obj O))
            (((gradedPullRestriction (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
              (pointHom_comp τ hf) A).app n).val.app
                (op ((selfOpensFunctor B S hS T).obj O)) x))) :=
  congrArg (directImageSelfOpensSection (τ' ≫ τ) O ((Sheaf.moduleSheafFunctor (testRing T'')).obj
    ((etalePointAlgebra A T'' f'').piece n)))
    ((gradedPullRestriction_comp_app A τ τ' f f' f'' hf hf' hf'' n _ x).trans
      (pushforwardModulesCompAt_hom_app_val_app _ _ _ _ _))

/-- The restriction along `τ` on sections. -/
private theorem pointRestriction_app_apply
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1) (f' : yoneda.obj T' ⟶ X.1)
    (hf : yoneda.map τ ≫ f = f') (n : ℤ) (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (x : ((zariskiReading T (etalePointAlgebra A T f)).piece n).val.obj (op O)) :
    ((pointRestriction A τ f f' hf).app n).val.app (op O) x =
      directImageSelfOpensSection τ O ((Sheaf.moduleSheafFunctor (testRing T')).obj
        ((etalePointAlgebra A T' f').piece n))
        (((gradedPullRestriction (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
          (pointHom_comp τ hf) A).app n).val.app (op ((selfOpensFunctor B S hS T).obj O)) x) :=
  rfl

/-- The restriction along `τ' ≫ τ` is the composite of those along `τ` and `τ'`. -/
theorem pointRestriction_comp
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (f'' : yoneda.obj T'' ⟶ X.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') (n : ℤ)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (x : ((zariskiReading T (etalePointAlgebra A T f)).piece n).val.obj (op O)) :
    ((pointRestriction A (τ' ≫ τ) f f'' hf'').app n).val.app (op O) x =
      ((pointRestriction A τ' f' f'' hf').app n).val.app (op (preimageOpens τ O))
        (((pointRestriction A τ f f' hf).app n).val.app (op O) x) := by
  let F := (Sheaf.moduleSheafFunctor (testRing T'')).obj ((etalePointAlgebra A T'' f'').piece n)
  let r' := (gradedPullRestriction (representedSpaceMap B S hS τ') (pointHom f') (pointHom f'')
    (pointHom_comp τ' hf') A).app n
  refine (pointRestriction_comp_app_eq A τ τ' f f' f'' hf hf' hf'' n O x).trans
    ((directImageSelfOpensSection_comp τ τ' O F _).trans (Eq.trans ?_
      (pointRestriction_app_apply A τ' f' f'' hf' n (preimageOpens τ O) _).symm))
  refine congrArg (directImageSelfOpensSection τ' (preimageOpens τ O) F)
    ((directImageSelfOpensSection_map τ O
      ((Sheaf.moduleSheafFunctor (testRing T')).map r') _).trans ?_)
  exact congrArg (r'.val.app (op ((selfOpensFunctor B S hS T').obj (preimageOpens τ O))))
    (pointRestriction_app_apply A τ f f' hf n O x).symm

/-- The transpose of `pointComparison` is `pointRestriction`. -/
theorem homEquiv_pointComparison_app
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (hf : yoneda.map τ ≫ f = f') (n : ℤ) :
    (Scheme.Modules.pullbackPushforwardAdjunction
        ((BigFppfOver.toScheme B S hS).map τ)).homEquiv _ _
      ((pointComparison A τ f f' hf).app n) = (pointRestriction A τ f f' hf).app n :=
  Equiv.apply_symm_apply _ _

/-- The comparison along `τ' ≫ τ` is the composite of those along `τ` and `τ'`. -/
theorem pointComparison_comp_app
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (f'' : yoneda.obj T'' ⟶ X.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') (n : ℤ) :
    (pointComparison A (τ' ≫ τ) f f'' hf'').app n =
      (Scheme.Modules.pullbackComp ((BigFppfOver.toScheme B S hS).map τ')
          ((BigFppfOver.toScheme B S hS).map τ)).inv.app _ ≫
        (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map τ')).map
          ((pointComparison A τ f f' hf).app n) ≫ (pointComparison A τ' f' f'' hf').app n := by
  refine Scheme.Modules.eq_pullbackComp_inv_comp_of_sections ((BigFppfOver.toScheme B S hS).map τ')
    ((BigFppfOver.toScheme B S hS).map τ) ((pointComparison A τ f f' hf).app n)
    ((pointComparison A τ' f' f'' hf').app n) ((pointComparison A (τ' ≫ τ) f f'' hf'').app n)
    (fun O x ↦ ?_)
  refine (congrArg (fun k ↦ k.val.app (op O) x)
    (homEquiv_pointComparison_app A (τ' ≫ τ) f f'' hf'' n)).trans ?_
  simp only [homEquiv_pointComparison_app]
  exact pointRestriction_comp A τ τ' f f' f'' hf hf' hf'' n O x

end AlgebraicGeometry.Space
