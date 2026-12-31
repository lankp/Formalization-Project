/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomDegreeNaturality
public import Preliminaries.CohomologyOnSites.RightDerivedSections
public import Preliminaries.DerivedCategories.DerivedCategory.LinearStructures
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear

/-!
# The cohomology of the derived sheaf hom computes morphisms, linearly over global functions

Let $(\mathcal C, \mathcal O)$ be a ringed site with a terminal object $T$, let $R\Gamma$ be a
right derived functor of the sections over $T$ and let $K$, $L$ be objects of $D(\mathcal O)$.
The identification
$H^n(R\Gamma(R\mathcal{H}om(K, L))) \simeq \operatorname{Hom}_{D(\mathcal O)}(K, L[n])$
of [Stacks, Tag 0B6A] is an isomorphism of abelian groups.  This file shows that it is linear
over $\Gamma(T, \mathcal O)$: multiplication by $a \in \Gamma(T, \mathcal O)$ on the module
$H^n(R\Gamma(R\mathcal{H}om(K, L)))$ corresponds to multiplication by $a$ on morphisms, that is
to composition with the endomorphism $a$ of $L[n]$.

## Main definitions

* `AlgebraicGeometry.RingedSite.homologyRightDerivedSectionsDerivedSheafHomAddEquiv`: the
  identification for a ringed site with a terminal object.
* `AlgebraicGeometry.RingedSpace.linearGlobalFunctions`: the $\Gamma(X, \mathcal O_X)$-linear
  structure on the modules on a ringed space $X$.
* `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomLinearEquiv`: the
  identification for a ringed space, as a $\Gamma(X, \mathcal O_X)$-linear equivalence.

## Main results

* `AlgebraicGeometry.RingedSite.rightDerivedSections_map_smul_id`: a right derived functor of
  the sections over $T$ carries multiplication by $a$ to multiplication by $a$.
* `AlgebraicGeometry.RingedSite.homologyRightDerivedSectionsDerivedSheafHomAddEquiv_comp_map`:
  the identification is natural in $L$.
* `AlgebraicGeometry.RingedSite.homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul` and
  `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul`: the
  identification commutes with multiplication by a section over $T$.

## Implementation notes

On a ringed site the terminal object is a datum, so no linear structure over
$\Gamma(T, \mathcal O)$ is an instance there: the sheaves of modules are linear over the center
of their category (`AlgebraicGeometry.RingedSite.linearCatCenterRingSheaf`), and a section over
$T$ acts as the central element `DCAG.SheafOfModules.terminalSectionRingHom`.  On a ringed
space the terminal object is the whole space, and the structure
`AlgebraicGeometry.RingedSpace.linearGlobalFunctions` is a local instance of this file.

## References

* [Stacks, Tags 0B6A, 0B6E]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)
open scoped IsMulCommutative

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [Linear R₁ C] [Linear R₂ C]

/-- Two linear structures on an abelian category whose scalars $r_1$ and $r_2$ act in the same
way on every object act in the same way on the morphisms of its derived category. -/
theorem smul_eq_smul_of_forall (r₁ : R₁) (r₂ : R₂) (h : ∀ B : C, r₁ • 𝟙 B = r₂ • 𝟙 B)
    {M N : DerivedCategory C} (g : M ⟶ N) : r₁ • g = r₂ • g := by
  rw [← Category.comp_id g, ← Linear.comp_smul, ← Linear.comp_smul,
    smul_id_eq_smul_id_of_forall r₁ r₂ h N]

end DerivedCategory

namespace AlgebraicGeometry.RingedSite

attribute [local instance] linearCatCenterRingSheaf

variable (Y : RingedSite.{u, u, u}) {T : Y.C} (hT : IsTerminal T)
  (RΓ : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)) ⥤
    DerivedCategory (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))))
  (α : (SheafOfModules.evaluation (ringSheaf Y.O) (op T)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)
  (hα : RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)))

/-! ### Derived sections are linear over the sections of the structure sheaf -/

/-- On the modules on a ringed site with a terminal object $T$, a section
$a \in \Gamma(T, \mathcal O)$ acts on an object, for the linear structure
`DCAG.SheafOfModules.linearOfTerminalSection` over $\Gamma(T, \mathcal O)$, as the central
element `DCAG.SheafOfModules.terminalSectionRingHom` of $a$ acts for the linear structure over
the center of the category. -/
theorem smul_id_eq_terminalSectionRingHom_smul_id (a : (ringSheaf Y.O).obj.obj (op T))
    (B : SheafOfModules.{u} (ringSheaf Y.O)) :
    (letI : Linear ((ringSheaf Y.O).obj.obj (op T)) (SheafOfModules.{u} (ringSheaf Y.O)) :=
        DCAG.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT (RingHom.id _);
      a • 𝟙 B) =
      DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a • 𝟙 B :=
  rfl

/-- On the derived category of modules on a ringed site with a terminal object $T$, the central
element `DCAG.SheafOfModules.terminalSectionRingHom` of a section
$a \in \Gamma(T, \mathcal O)$ acts on morphisms as $a$ acts for the linear structure
`DCAG.SheafOfModules.linearOfTerminalSection` over $\Gamma(T, \mathcal O)$. -/
theorem terminalSectionRingHom_smul_eq_smul (a : (ringSheaf Y.O).obj.obj (op T))
    {M N : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (g : M ⟶ N) :
    DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a • g =
      (letI : Linear ((ringSheaf Y.O).obj.obj (op T)) (SheafOfModules.{u} (ringSheaf Y.O)) :=
          DCAG.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT (RingHom.id _);
        a • g) :=
  letI : Linear ((ringSheaf Y.O).obj.obj (op T)) (SheafOfModules.{u} (ringSheaf Y.O)) :=
    DCAG.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT (RingHom.id _)
  DerivedCategory.smul_eq_smul_of_forall _ a
    (fun B ↦ (smul_id_eq_terminalSectionRingHom_smul_id Y hT a B).symm) g

include α hα in
/-- A right derived functor $R\Gamma$ of the sections over a terminal object $T$ of a ringed
site carries multiplication by a section $a \in \Gamma(T, \mathcal O)$ on an object $M$ of
$D(\mathcal O)$ to multiplication by $a$ on $R\Gamma(M)$. -/
theorem rightDerivedSections_map_smul_id (a : (ringSheaf Y.O).obj.obj (op T))
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    RΓ.map (DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a • 𝟙 M) =
      a • 𝟙 (RΓ.obj M) := by
  let : Linear ((ringSheaf Y.O).obj.obj (op T)) (SheafOfModules.{u} (ringSheaf Y.O)) :=
    DCAG.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT (RingHom.id _)
  have : (SheafOfModules.evaluation (ringSheaf Y.O) (op T)).Linear
      ((ringSheaf Y.O).obj.obj (op T)) :=
    ⟨fun g b ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      DCAG.SheafOfModules.smul_val_app_terminal (ringSheaf Y.O) _ T hT (RingHom.id _) b g x)⟩
  have : RΓ.Linear ((ringSheaf Y.O).obj.obj (op T)) :=
    Functor.IsRightDerivedFunctor.linear _ RΓ α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))
  rw [← DerivedCategory.smul_id_eq_smul_id_of_forall a
    (DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a)
    (smul_id_eq_terminalSectionRingHom_smul_id Y hT a) M,
    Functor.map_smul, CategoryTheory.Functor.map_id]

variable [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)]

/-! ### The identification and its naturality in the covariant variable -/

omit [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive] in
/-- **The degree-$n$ cohomology of the global derived hom is natural in the covariant
variable**: the map induced by $\psi : L \to L'$ on the cohomology of
$R\Gamma(R\mathcal{H}om(K, -))$ corresponds to composition with $\psi[n]$.  This is
`AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv_naturality` at the identity of $K$. -/
theorem globalDerivedHomDegreeEquiv_naturality_target
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)))
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (ψ : L ⟶ L') (n : ℤ)
    (ξ : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((derivedModuleGlobalSections Y).obj
        (((derivedSheafHomBifunctor Y).obj (op K)).obj L)) : Type u)) :
    globalDerivedHomDegreeEquiv Y K L' n
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
          ((derivedModuleGlobalSections Y).map
            (((derivedSheafHomBifunctor Y).obj (op K)).map ψ)) ξ) =
      globalDerivedHomDegreeEquiv Y K L n ξ ≫
        (CategoryTheory.shiftFunctor
          (DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) n).map ψ := by
  simpa using globalDerivedHomDegreeEquiv_naturality Y (𝟙 K) ψ n ξ

/-- **The cohomology of the derived sheaf hom computes morphisms in the derived category.**  For
a right derived functor $R\Gamma$ of the sections over a terminal object $T$ of a ringed site
and objects $K$, $L$ of $D(\mathcal O)$, the group underlying
$H^n(R\Gamma(R\mathcal{H}om(K, L)))$ is $\operatorname{Hom}_{D(\mathcal O)}(K, L[n])$: the
comparison `AlgebraicGeometry.RingedSite.homologyRightDerivedSectionsForgetIso` followed by
`AlgebraicGeometry.RingedSite.globalDerivedHomModulesDegreeEquiv` ([Stacks, Tag 0B6E]). -/
def homologyRightDerivedSectionsDerivedSheafHomAddEquiv
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (n : ℤ) :
    ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) ≃+ (K ⟶ L⟦n⟧) :=
  (((homologyRightDerivedSectionsForgetIso Y RΓ α hα hT n).app
      (((derivedSheafHomBifunctor Y).obj (op K)).obj L)).addCommGroupIsoToAddEquiv).trans
    (globalDerivedHomModulesDegreeEquiv Y K L n)

omit [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
    (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
    (ComplexShape.up ℤ)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive] in
/-- The identification
$H^n(R\Gamma(R\mathcal{H}om(K, L))) \simeq \operatorname{Hom}_{D(\mathcal O)}(K, L[n])$ is
natural in $L$: the map induced by $g : L \to L'$ corresponds to composition with $g[n]$. -/
theorem homologyRightDerivedSectionsDerivedSheafHomAddEquiv_comp_map
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)))
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (g : L ⟶ L') (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) :
    homologyRightDerivedSectionsDerivedSheafHomAddEquiv Y hT RΓ α hα K L' n
        (((DerivedCategory.homologyFunctor _ n).map
          (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map g))).hom x) =
      homologyRightDerivedSectionsDerivedSheafHomAddEquiv Y hT RΓ α hα K L n x ≫
        (CategoryTheory.shiftFunctor _ n).map g := by
  have h1 := ConcreteCategory.congr_hom
    ((homologyRightDerivedSectionsForgetIso Y RΓ α hα hT n).hom.naturality
      (((derivedSheafHomBifunctor Y).obj (op K)).map g)) x
  have h2 : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        (((globalDerivedHomModules Y).obj (op K) ⋙ underlyingDerivedGroup Y).map g) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((globalDerivedHomForget Y K).hom.app L') =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((globalDerivedHomForget Y K).hom.app L) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        (((globalDerivedHom Y).obj (op K)).map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]
  exact ((congrArg (fun t ↦ globalDerivedHomDegreeEquiv Y K L' n
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((globalDerivedHomForget Y K).hom.app L') t)) h1).trans
    (congrArg (globalDerivedHomDegreeEquiv Y K L' n) (ConcreteCategory.congr_hom h2
      ((homologyRightDerivedSectionsForgetIso Y RΓ α hα hT n).hom.app
        (((derivedSheafHomBifunctor Y).obj (op K)).obj L) x)))).trans
    (globalDerivedHomDegreeEquiv_naturality_target Y K g n _)

/-! ### Linearity -/

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)] in
include α hα in
/-- The functor $L \mapsto H^n(R\Gamma(R\mathcal{H}om(K, L)))$ carries multiplication by a
section $a \in \Gamma(T, \mathcal O)$ on $L$ to multiplication by $a$. -/
theorem homology_rightDerivedSections_derivedSheafHom_map_smul_id
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (n : ℤ)
    (a : (ringSheaf Y.O).obj.obj (op T)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n).map
        (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map
          (DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a • 𝟙 L))) =
      a • 𝟙 _ :=
  (congrArg (fun m ↦ (DerivedCategory.homologyFunctor _ n).map (RΓ.map m))
    (derivedSheafHom_map_globalSectionToEnd Y
      (DCAG.SheafOfModules.terminalSection (ringSheaf Y.O) T hT a) K L)).trans <|
    (congrArg (DerivedCategory.homologyFunctor _ n).map
      (rightDerivedSections_map_smul_id Y hT RΓ α hα a _)).trans
      (((DerivedCategory.homologyFunctor_linear _ n).map_smul _ a).trans
        (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))

omit [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
    (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
    (ComplexShape.up ℤ)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive] in
/-- **The identification
$H^n(R\Gamma(R\mathcal{H}om(K, L))) \simeq \operatorname{Hom}_{D(\mathcal O)}(K, L[n])$ commutes
with multiplication by a section over the terminal object**: multiplication by
$a \in \Gamma(T, \mathcal O)$ on the left corresponds to multiplication of morphisms by the
central element of $a$. -/
theorem homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (n : ℤ)
    (a : (ringSheaf Y.O).obj.obj (op T))
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) :
    homologyRightDerivedSectionsDerivedSheafHomAddEquiv Y hT RΓ α hα K L n (a • x) =
      DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a •
        homologyRightDerivedSectionsDerivedSheafHomAddEquiv Y hT RΓ α hα K L n x := by
  have hx : a • x = ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n).map
      (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map
        (DCAG.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT a • 𝟙 L)))).hom x := by
    rw [homology_rightDerivedSections_derivedSheafHom_map_smul_id Y hT RΓ α hα K L n a,
      ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hx, homologyRightDerivedSectionsDerivedSheafHomAddEquiv_comp_map, Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.RingedSpace

open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison (homotopySections)
open scoped DCAG.Topology.SheafTensorAdditiveOnOpens

variable (X : RingedSpace.{u, u})

/-- The $\Gamma(X, \mathcal O_X)$-linear structure on the category of modules on a ringed space
$X$: a global function acts on a morphism through multiplication by its restrictions.  It is
`DCAG.SheafOfModules.linearOfTerminalSection` at the whole space. -/
@[instance_reducible]
def linearGlobalFunctions :
    Linear ((structureSheafRing X).obj.obj (op ⊤))
      (DCAG.SheafOfModules.StructureSheafModules X.sheaf) :=
  DCAG.SheafOfModules.linearOfTerminalSection
    (ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O) _ (⊤ : Opens X.carrier)
    isTerminalTop (RingHom.id _)

attribute [local instance] linearGlobalFunctions

variable
  (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
  (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
  [hα : RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]

/-- **The identification
$H^n(R\Gamma(X, R\mathcal{H}om(E, F))) \simeq \operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$ of a
ringed space $X$ is linear over $\Gamma(X, \mathcal O_X)$.** -/
theorem homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul
    (E F : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf)) (n : ℤ)
    (a : (structureSheafRing X).obj.obj (op ⊤))
    (x : (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) :
    homologyRightDerivedSectionsDerivedSheafHomAddEquiv X RΓ α E F n (a • x) =
      a • homologyRightDerivedSectionsDerivedSheafHomAddEquiv X RΓ α E F n x :=
  (RingedSite.homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul
    (DCAG.SheafOfModules.ringedSite X.sheaf) (T := (⊤ : Opens X.carrier)) isTerminalTop
    RΓ α hα E F n a x).trans
    (RingedSite.terminalSectionRingHom_smul_eq_smul (DCAG.SheafOfModules.ringedSite X.sheaf)
      isTerminalTop a _)

/-- **The cohomology of the derived sheaf hom computes morphisms in the derived category,
linearly over the global functions.**  For a right derived functor $R\Gamma$ of the global
sections functor of a ringed space $X$ and objects $E$, $F$ of $D(\mathcal O_X)$, the
$\Gamma(X, \mathcal O_X)$-module $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is
$\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$: the identification
`AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv` of
[Stacks, Tag 0B6A] as a linear equivalence. -/
def homologyRightDerivedSectionsDerivedSheafHomLinearEquiv
    (E F : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf)) (n : ℤ) :
    ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)))
      ≃ₗ[(structureSheafRing X).obj.obj (op ⊤)] (E ⟶ F⟦n⟧) :=
  (homologyRightDerivedSectionsDerivedSheafHomAddEquiv X RΓ α E F n).toLinearEquiv
    (homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul X RΓ α E F n)

/-- The linear equivalence
`AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomLinearEquiv` is the
identification `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv`
on elements. -/
@[simp]
theorem homologyRightDerivedSectionsDerivedSheafHomLinearEquiv_apply
    (E F : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf)) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) :
    homologyRightDerivedSectionsDerivedSheafHomLinearEquiv X RΓ α E F n x =
      homologyRightDerivedSectionsDerivedSheafHomAddEquiv X RΓ α E F n x :=
  rfl

end AlgebraicGeometry.RingedSpace
