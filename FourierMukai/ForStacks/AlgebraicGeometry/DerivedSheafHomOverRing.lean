/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Topology.Sheaves.Cohomology.GlobalDerivedHomLinear
public import StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsLinear

/-!
# The cohomology of the derived sheaf hom over a base ring

Let $(\mathcal C, \mathcal O)$ be a ringed site with a terminal object $T$, let
$\varphi : A \to \Gamma(T, \mathcal O)$ be a homomorphism from a commutative ring and let
$R\Gamma$ be a right derived functor, with values in $D(A)$, of the sections over $T$ regarded as
$A$-modules through $\varphi$.  For $K$ and $L$ in $D(\mathcal O)$ the $A$-module
$H^n(R\Gamma(R\mathcal{H}om(K, L)))$ is $\operatorname{Hom}_{D(\mathcal O)}(K, L[n])$
([Stacks, Tag 0B6A]).  For a scheme $X \to \operatorname{Spec}(A)$ this applies to
`AlgebraicGeometry.derivedGlobalSectionsOver`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sectionsOverRing`: the sections over $T$ as $A$-modules.
* `AlgebraicGeometry.RingedSite.homologySectionsOverRingForgetIso`: the group underlying
  $H^n(R\Gamma(M))$ is the cohomology of the derived global sections of $M$ as abelian groups.
* `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv`:
  $H^n(R\Gamma(R\mathcal{H}om(K, L))) \simeq \operatorname{Hom}(K, L[n])$.
* `AlgebraicGeometry.homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv`: the
  $A$-linear form for a scheme over $A$.

## Main results

* `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_comp_map` and
  `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_smul`: the
  identification is natural in $L$ and commutes with multiplication by an element of $A$.
* `AlgebraicGeometry.RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_naturality` and
  `AlgebraicGeometry.homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv_naturality`: the
  identification is natural in $K$ and $L$.

## Implementation notes

The identification is `AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv`, which is stated
for the derived global sections with values in abelian groups; the two derived functors are
compared by `CategoryTheory.Functor.rightDerivedNatIso` along the isomorphism of the underived
functors.  On a ringed site a scalar $a \in A$ acts on $D(\mathcal O)$ as the central element
`Stacks.SheafOfModules.terminalSectionRingHom` of $\varphi(a)$.

## References

* [Stacks, Tags 0B6A, 0B6E, 07A5]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.Localization (sectionsOverObject)
open Stacks.Cohomology.ModuleSections (derivedModuleGlobalSections derivedModuleGlobalSectionsUnit)
open Stacks.SheafOfModules.Tensor (ringSheaf)
open scoped IsMulCommutative

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.RingedSite

attribute [local instance] linearCatCenterRingSheaf

variable (Y : RingedSite.{u, u, u}) {T : Y.C} (hT : IsTerminal T)
  {A : Type u} [CommRing A] (φ : A →+* (ringSheaf Y.O).obj.obj (op T))

/-- The sections over an object $T$ of a ringed site of a sheaf of modules, as an $A$-module
through a homomorphism $\varphi : A \to \Gamma(T, \mathcal O)$.  An abbreviation, so that the
additivity of evaluation and of restriction of scalars applies. -/
abbrev sectionsOverRing : SheafOfModules.{u} (ringSheaf Y.O) ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation (ringSheaf Y.O) (op T) ⋙ ModuleCat.restrictScalars φ

variable (RΓ : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)) ⥤
    DerivedCategory (ModuleCat.{u} A))
  (α : (sectionsOverRing Y φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RΓ)

/-- The comparison from the complex of sections over $T$, as a complex of abelian groups, to a
functor $R\Gamma$ on the derived category followed by the forgetful functor: the comparison `α`
for $A$-modules, pushed through the forgetful functor. -/
def sectionsOverRingForgetUnit :
    (sectionsOverObject Y T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΓ ⋙
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso
      (F := sectionsOverRing Y φ)
      (G := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
      (H := sectionsOverObject Y T) (Iso.refl _) (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft ((sectionsOverRing Y φ).mapHomotopyCategory (ComplexShape.up ℤ))
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategoryFactorsh.inv ≫
      Functor.whiskerRight α (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory

variable (hα : RΓ.IsRightDerivedFunctor α
  (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)))

include hα in
/-- A right derived functor of the sections over $T$ as $A$-modules, followed by the forgetful
functor to abelian groups, is a right derived functor of the sections over $T$ as abelian groups:
the forgetful functor is exact, and the comparison is invertible on K-injective complexes
([Stacks, Tag 07A5]). -/
theorem isRightDerivedFunctor_sectionsOverRingForgetUnit :
    (RΓ ⋙ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory).IsRightDerivedFunctor
      (sectionsOverRingForgetUnit Y φ RΓ α)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)) := by
  apply Stacks.Cohomology.Localization.rightDerived_of_kInjectives
  intro I _
  have := Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ RΓ α I
  dsimp only [sectionsOverRingForgetUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- On a ringed site with a terminal object $T$, a right derived functor $R\Gamma$ of the sections
over $T$ as $A$-modules, followed by the forgetful functor to abelian groups, is the derived
functor of global sections with values in abelian groups. -/
def sectionsOverRingForgetIso :
    RΓ ⋙ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory ≅
      derivedModuleGlobalSections Y :=
  have := isRightDerivedFunctor_sectionsOverRingForgetUnit Y φ RΓ α hα
  Functor.rightDerivedNatIso _ _ (sectionsOverRingForgetUnit Y φ RΓ α)
    (derivedModuleGlobalSectionsUnit Y)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (Stacks.Homology.mapHomotopyCategoryIso
      (moduleGlobalSectionsIsoSectionsOverObject Y hT).symm (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- On a ringed site with a terminal object $T$, the group underlying the $A$-module
$H^n(R\Gamma(M))$ is the cohomology of the derived global sections of $M$ with values in abelian
groups, naturally in $M$. -/
def homologySectionsOverRingForgetIso (n : ℤ) :
    RΓ ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) n ⋙
        forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
      derivedModuleGlobalSections Y ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} n :=
  Functor.isoWhiskerLeft RΓ (Stacks.Homology.derivedHomologyIso
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sectionsOverRingForgetIso Y hT φ RΓ α hα)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n)

include hα in
/-- A right derived functor $R\Gamma$ of the sections over $T$ as $A$-modules carries
multiplication by $a \in A$ on an object $M$ of $D(\mathcal O)$ to multiplication by $a$ on
$R\Gamma(M)$. -/
theorem sectionsOverRing_map_smul_id (a : A)
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    RΓ.map (Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a) • 𝟙 M) =
      a • 𝟙 (RΓ.obj M) := by
  let : Linear A (SheafOfModules.{u} (ringSheaf Y.O)) :=
    Stacks.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT φ
  have : (sectionsOverRing Y φ).Linear A :=
    ⟨fun g b ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Stacks.SheafOfModules.smul_val_app_terminal (ringSheaf Y.O) _ T hT φ b g x)⟩
  have : RΓ.Linear A :=
    Functor.IsRightDerivedFunctor.linear _ RΓ α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))
  rw [← DerivedCategory.smul_id_eq_smul_id_of_forall a
    (Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a))
    (fun _ ↦ rfl) M, Functor.map_smul, CategoryTheory.Functor.map_id]

/-- On the derived category of modules on a ringed site with a terminal object $T$, the central
element `Stacks.SheafOfModules.terminalSectionRingHom` of $\varphi(a)$ acts on morphisms as
$a \in A$ acts for the linear structure `Stacks.SheafOfModules.linearOfTerminalSection` along
$\varphi$. -/
theorem terminalSectionRingHom_map_smul_eq_smul (a : A)
    {M N : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (g : M ⟶ N) :
    Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a) • g =
      (letI : Linear A (SheafOfModules.{u} (ringSheaf Y.O)) :=
          Stacks.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT φ;
        a • g) :=
  letI : Linear A (SheafOfModules.{u} (ringSheaf Y.O)) :=
    Stacks.SheafOfModules.linearOfTerminalSection (ringSheaf Y.O) _ T hT φ
  DerivedCategory.smul_eq_smul_of_forall _ a (fun _ ↦ rfl) g

variable [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ A, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} Y.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)]

/-- **The cohomology of the derived sheaf hom computes morphisms in the derived category.**  For a
right derived functor $R\Gamma$ of the sections over a terminal object $T$ as $A$-modules and
objects $K$, $L$ of $D(\mathcal O)$, the group underlying $H^n(R\Gamma(R\mathcal{H}om(K, L)))$ is
$\operatorname{Hom}_{D(\mathcal O)}(K, L[n])$: the comparison
`AlgebraicGeometry.RingedSite.homologySectionsOverRingForgetIso` followed by
`AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv` ([Stacks, Tags 0B6A, 0B6E]). -/
def homologySectionsOverRingDerivedSheafHomAddEquiv
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) ≃+ (K ⟶ L⟦n⟧) :=
  (((homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).app
      (((derivedSheafHomBifunctor Y).obj (op K)).obj L)).addCommGroupIsoToAddEquiv).trans
    (globalDerivedHomDegreeEquiv Y K L n)

/-- The identification `homologySectionsOverRingDerivedSheafHomAddEquiv` is natural in $L$: the map
induced by $\psi : L \to L'$ corresponds to composition with $\psi[n]$. -/
theorem homologySectionsOverRingDerivedSheafHomAddEquiv_comp_map
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)))
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (ψ : L ⟶ L') (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) :
    homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L' n
        (((DerivedCategory.homologyFunctor _ n).map
          (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map ψ))).hom x) =
      homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n x ≫
        (CategoryTheory.shiftFunctor _ n).map ψ := by
  have h1 := ConcreteCategory.congr_hom
    ((homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).hom.naturality
      (((derivedSheafHomBifunctor Y).obj (op K)).map ψ)) x
  exact (congrArg (globalDerivedHomDegreeEquiv Y K L' n) h1).trans
    (globalDerivedHomDegreeEquiv_naturality_target Y K ψ n _)

/-- The identification `homologySectionsOverRingDerivedSheafHomAddEquiv` commutes with
multiplication by $a \in A$, which acts on morphisms as the central element of $\varphi(a)$. -/
theorem homologySectionsOverRingDerivedSheafHomAddEquiv_smul
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (n : ℤ) (a : A)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) :
    homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n (a • x) =
      Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a) •
        homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n x := by
  have h1 : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
        (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map
          (Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a) • 𝟙 L))) =
      a • 𝟙 _ :=
    (congrArg (fun m ↦ (DerivedCategory.homologyFunctor _ n).map (RΓ.map m))
      (derivedSheafHom_map_globalSectionToEnd Y
        (Stacks.SheafOfModules.terminalSection (ringSheaf Y.O) T hT (φ a)) K L)).trans <|
      (congrArg (DerivedCategory.homologyFunctor _ n).map
        (sectionsOverRing_map_smul_id Y hT φ RΓ α hα a _)).trans
        (((DerivedCategory.homologyFunctor_linear _ n).map_smul _ a).trans
          (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
  have hx : a • x = ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map
      (RΓ.map (((derivedSheafHomBifunctor Y).obj (op K)).map
        (Stacks.SheafOfModules.terminalSectionRingHom (ringSheaf Y.O) T hT (φ a) • 𝟙 L)))).hom
          x := by
    rw [h1, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hx, homologySectionsOverRingDerivedSheafHomAddEquiv_comp_map, Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]

/-- The identification $H^n(R\Gamma(R\mathcal{H}om(K, L))) \cong \operatorname{Hom}(K, L[n])$ of
[Stacks, Tag 0B6A] is natural in $K$ and $L$. -/
theorem homologySectionsOverRingDerivedSheafHomAddEquiv_naturality
    {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (k : K' ⟶ K) (l : L ⟶ L')
    (n : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        (RΓ.obj (((derivedSheafHomBifunctor Y).obj (op K)).obj L))) :
    homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K' L' n
        (((DerivedCategory.homologyFunctor _ n).map
          (RΓ.map (((derivedSheafHomBifunctor Y).map k.op).app L ≫
            ((derivedSheafHomBifunctor Y).obj (op K')).map l))).hom x) =
      k ≫ homologySectionsOverRingDerivedSheafHomAddEquiv Y hT φ RΓ α hα K L n x ≫
        (CategoryTheory.shiftFunctor _ n).map l := by
  have h1 := ConcreteCategory.congr_hom
    ((homologySectionsOverRingForgetIso Y hT φ RΓ α hα n).hom.naturality
      (((derivedSheafHomBifunctor Y).map k.op).app L ≫
            ((derivedSheafHomBifunctor Y).obj (op K')).map l)) x
  exact (congrArg (globalDerivedHomDegreeEquiv Y K' L' n) h1).trans
    (globalDerivedHomDegreeEquiv_naturality Y k l n _)

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry

open Stacks.SheafOfModules (ringedSite)
open scoped Stacks.Topology.SheafTensorAdditiveOnOpens

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (g : X ⟶ Spec (.of A))

/-- **The cohomology of the derived sheaf hom of a scheme over a ring computes morphisms in the
derived category, linearly over the ring.**  For a scheme $g : X \to \operatorname{Spec}(A)$ and
objects $E$, $F$ of $D(\mathcal O_X)$, the $A$-module $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is
$\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$ with the $A$-linear structure
`AlgebraicGeometry.Scheme.linearOver` ([Stacks, Tag 0B6A]). -/
def homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv
    (E F : DerivedCategory X.Modules) (n : ℤ) :
    letI := Scheme.linearOver g
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
        ((derivedGlobalSectionsOver g).obj
          (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) ≃ₗ[A]
      (E ⟶ F⟦n⟧) :=
  letI := Scheme.linearOver g
  AddEquiv.toLinearEquiv (M₂ := (E ⟶ F⟦n⟧))
    (RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv (ringedSite X.sheaf)
      (T := (⊤ : Opens X.toTopCat)) isTerminalTop
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom (derivedGlobalSectionsOver g)
      (derivedGlobalSectionsOverUnit g) (derivedGlobalSectionsOver_isRightDerivedFunctor g) E F n)
    fun a x ↦
      (RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_smul (ringedSite X.sheaf)
        (T := (⊤ : Opens X.toTopCat)) isTerminalTop
        ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom (derivedGlobalSectionsOver g)
        (derivedGlobalSectionsOverUnit g) (derivedGlobalSectionsOver_isRightDerivedFunctor g)
        E F n a x).trans
        (RingedSite.terminalSectionRingHom_map_smul_eq_smul (ringedSite X.sheaf) isTerminalTop _
          a _)

/-- The isomorphism `homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv` of
[Stacks, Tag 0B6A] is natural in $E$ and $F$. -/
theorem homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv_naturality
    {E E' F F' : DerivedCategory X.Modules} (a : E' ⟶ E) (b : F ⟶ F') (n : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj
      ((derivedGlobalSectionsOver g).obj
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) :
    homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv g E' F' n
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).map ((derivedGlobalSectionsOver g).map
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).map a.op).app F ≫
          ((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E')).map b)) x) =
      a ≫ homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv g E F n x ≫ b⟦n⟧' :=
  RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_naturality
      (ringedSite X.sheaf)
      (T := (⊤ : Opens X.toTopCat)) isTerminalTop
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom (derivedGlobalSectionsOver g)
      (derivedGlobalSectionsOverUnit g) (derivedGlobalSectionsOver_isRightDerivedFunctor g) a b n x

end AlgebraicGeometry
