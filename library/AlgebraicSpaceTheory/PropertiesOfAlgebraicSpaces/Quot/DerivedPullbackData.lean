/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/DerivedPullbackPseudofunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ToposPullbackData
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# The derived pullback of modules on algebraic spaces, with its comparison isomorphisms

Let functors $f^*$ be given with isomorphisms $\mathrm{id}^* \cong \mathrm{id}$ and
$(g f)^* \cong f^* g^*$, on which no coherence condition is imposed.  Their left derived functors
have such isomorphisms too, if they are computed by resolutions which the functors $f^*$ preserve.
This is applied to the pullback of modules along morphisms of algebraic spaces and K-flat complexes.

## Main definitions

* `CategoryTheory.PullbackData.mapHomotopyCategory`: the functors $f^*$ and their
  isomorphisms on homotopy categories.
* `CategoryTheory.PullbackData.LeftDerived`: left derived functors of the functors $f^*$, and
  `CategoryTheory.PullbackData.LeftDerived.toPullbackData`, these with their isomorphisms.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackData`: the derived pullback of modules on
  algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.hasDerivedModulePullbacks`: the derived pullback exists.

## References

* [Stacks, Tags 06YS, 06YY and 0D6D]
-/

@[expose] public noncomputable section

open CategoryTheory

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.PullbackData

variable {A : Type u₁} [Category.{v₁} A]

/-! ### Homotopy categories -/

section HomotopyCategory

variable {M : A → Type u₂} [∀ a, Category.{v₂} (M a)] [∀ a, Preadditive (M a)]
  (P : PullbackData A M) [hadd : ∀ {a b : A} (f : a ⟶ b), (P.pull f).Additive]

/-- The functors which additive functors $f^*$ induce on the homotopy categories of complexes, with
the induced isomorphisms for identities and composites. -/
def mapHomotopyCategory :
    PullbackData A (fun a ↦ HomotopyCategory (M a) (ComplexShape.up ℤ)) where
  pull f := (P.pull f).mapHomotopyCategory (ComplexShape.up ℤ)
  idIso a := DCAG.Homology.mapHomotopyCategoryIso (P.idIso a) (ComplexShape.up ℤ) ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.mapHomotopyCategoryIdIso (M a)
      (ComplexShape.up ℤ)
  compIso f g := DCAG.Homology.mapHomotopyCategoryIso (P.compIso f g) (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm

end HomotopyCategory

/-! ### Left derived functors -/

section LeftDerived

variable {K : A → Type u₂} [∀ a, Category.{v₂} (K a)]
  {D : A → Type u₃} [∀ a, Category.{v₃} (D a)]

/-- Left derived functors of the functors $f^*$, computed by resolutions: for each object `a` a
localization `Q a` of `K a` at a class `W a`, for each morphism `f` a functor `L f` with a
comparison $\alpha_f \colon L f \circ Q \to Q \circ f^*$, and for each `a` a class `R a` of objects,
which contains a resolution of every object, is preserved by the functors $f^*$, and on which these
preserve `W` and $\alpha_f$ is an isomorphism. -/
structure LeftDerived (P : PullbackData A K) (D : A → Type u₃) [∀ a, Category.{v₃} (D a)] where
  /-- The localization functors. -/
  Q : ∀ a, K a ⥤ D a
  /-- The classes of weak equivalences. -/
  W : ∀ a, MorphismProperty (K a)
  /-- Each `Q a` is a localization at `W a`. -/
  isLocalization : ∀ a, (Q a).IsLocalization (W a)
  /-- Each `W a` admits a right calculus of fractions. -/
  hasRightCalculusOfFractions : ∀ a, (W a).HasRightCalculusOfFractions
  /-- The derived functors. -/
  L : ∀ {a b : A}, (a ⟶ b) → (D b ⥤ D a)
  /-- The comparisons with the functors $f^*$. -/
  α : ∀ {a b : A} (f : a ⟶ b), Q b ⋙ L f ⟶ P.pull f ⋙ Q a
  /-- The resolving classes. -/
  R : ∀ a, ObjectProperty (K a)
  /-- Every object receives a weak equivalence from an object of the resolving class. -/
  resolves : ∀ a (M : K a), ∃ (N : K a) (_ : R a N) (s : N ⟶ M), W a s
  /-- The functors $f^*$ followed by the localization invert the weak equivalences between objects
  of the resolving classes. -/
  inverts : ∀ {a b : A} (f : a ⟶ b) {M N : K b} (s : M ⟶ N), W b s → R b M → R b N →
    IsIso ((P.pull f ⋙ Q a).map s)
  /-- The functors $f^*$ preserve the resolving classes. -/
  preserves : ∀ {a b : A} (f : a ⟶ b) (M : K b), R b M → R a ((P.pull f).obj M)
  /-- The comparisons are isomorphisms on the resolving classes. -/
  isIso_α : ∀ {a b : A} (f : a ⟶ b) (M : K b), R b M → IsIso ((α f).app M)

namespace LeftDerived

variable {P : PullbackData A K} (E : P.LeftDerived D)

attribute [instance] isLocalization hasRightCalculusOfFractions

/-- The functor `L f` is a left derived functor of $f^*$. -/
instance isLeftDerivedFunctor {a b : A} (f : a ⟶ b) :
    (E.L f).IsLeftDerivedFunctor (E.α f) (E.W b) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions (E.W b) (E.R b)
    (E.resolves b) (P.pull f ⋙ E.Q a) (E.inverts f) (E.Q b) (E.L f) (E.α f) (E.isIso_α f)

/-- The comparison of the composite of two derived functors with the functor of the composite. -/
def compCounit {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    E.Q c ⋙ (E.L g ⋙ E.L f) ⟶ P.pull (f ≫ g) ⋙ E.Q a :=
  Functor.whiskerRight (E.α g) (E.L f) ≫ Functor.whiskerLeft (P.pull g) (E.α f) ≫
    Functor.whiskerRight (P.compIso f g).inv (E.Q a)

/-- The components of `compCounit`. -/
theorem compCounit_app {a b c : A} (f : a ⟶ b) (g : b ⟶ c) (M : K c) :
    (E.compCounit f g).app M = (E.L f).map ((E.α g).app M) ≫ (E.α f).app ((P.pull g).obj M) ≫
      (E.Q a).map ((P.compIso f g).inv.app M) :=
  rfl

/-- The composite of two derived functors is a left derived functor of the functor of the
composite. -/
instance isLeftDerivedFunctor_comp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (E.L g ⋙ E.L f).IsLeftDerivedFunctor (E.compCounit f g) (E.W c) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions (E.W c) (E.R c)
    (E.resolves c) (P.pull (f ≫ g) ⋙ E.Q a) (E.inverts (f ≫ g)) (E.Q c) (E.L g ⋙ E.L f)
    (E.compCounit f g) fun M hM ↦ by
      have := E.isIso_α g M hM
      have := E.isIso_α f _ (E.preserves g M hM)
      rw [compCounit_app]
      infer_instance

/-- The morphism from the composite of two derived functors to the derived functor of the
composite. -/
def compHom {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : E.L g ⋙ E.L f ⟶ E.L (f ≫ g) :=
  (E.L (f ≫ g)).leftDerivedLift (E.α (f ≫ g)) (E.W c) _ (E.compCounit f g)

/-- The composite of two derived functors is the derived functor of the composite. -/
instance isIso_compHom {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : IsIso (E.compHom f g) :=
  ((E.L (f ≫ g)).isLeftDerivedFunctor_iff_isIso_leftDerivedLift (E.α (f ≫ g)) (E.W c) _
    (E.compCounit f g)).1 inferInstance

/-- The comparison of the identity functor with the functor of an identity. -/
def idCounit (a : A) : E.Q a ⋙ 𝟭 (D a) ⟶ P.pull (𝟙 a) ⋙ E.Q a :=
  (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (P.idIso a).inv (E.Q a)

/-- The components of `idCounit`. -/
theorem idCounit_app (a : A) (M : K a) :
    (E.idCounit a).app M = (E.Q a).map ((P.idIso a).inv.app M) := by
  simp [idCounit]

/-- The identity functor is a left derived functor of the functor of an identity. -/
instance isLeftDerivedFunctor_id (a : A) :
    (𝟭 (D a)).IsLeftDerivedFunctor (E.idCounit a) (E.W a) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions (E.W a) (E.R a)
    (E.resolves a) (P.pull (𝟙 a) ⋙ E.Q a) (E.inverts (𝟙 a)) (E.Q a) (𝟭 (D a))
    (E.idCounit a) fun M _ ↦ by
      rw [idCounit_app]
      infer_instance

/-- The morphism from the identity functor to the derived functor of an identity. -/
def idHom (a : A) : 𝟭 (D a) ⟶ E.L (𝟙 a) :=
  (E.L (𝟙 a)).leftDerivedLift (E.α (𝟙 a)) (E.W a) _ (E.idCounit a)

/-- The derived functor of an identity is the identity functor. -/
instance isIso_idHom (a : A) : IsIso (E.idHom a) :=
  ((E.L (𝟙 a)).isLeftDerivedFunctor_iff_isIso_leftDerivedLift (E.α (𝟙 a)) (E.W a) _
    (E.idCounit a)).1 inferInstance

/-- The left derived functors, with their isomorphisms for identities and composites. -/
abbrev toPullbackData : PullbackData A D where
  pull f := E.L f
  idIso a := (asIso (E.idHom a)).symm
  compIso f g := (asIso (E.compHom f g)).symm

end LeftDerived

end LeftDerived

end CategoryTheory.PullbackData

/-! ### Algebraic spaces -/

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The derived pullback exists along every morphism of algebraic spaces
([Stacks, Tag 06YY]). -/
theorem hasDerivedModulePullbacks : BottomRankStratum.HasDerivedModulePullbacks B S hS :=
  fun f ↦ DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy
    (smallEtaleRingedToposHom B S hS f)

/-- The pullback of modules along morphisms of algebraic spaces, on the modules on the small étale
sites. -/
abbrev modulePullbackDataTopos :
    PullbackData (AlgebraicSpaces B S hS) (fun X ↦ Modules.{u, u} B S hS X.1 X.2) where
  pull f := (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules
  idIso X := (toposPullbackData B S hS).idIso X
  compIso f g := (toposPullbackData B S hS).compIso f g

/-- The pullback of modules along a morphism of algebraic spaces is additive. -/
instance modulePullbackDataTopos_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((modulePullbackDataTopos B S hS).pull f).Additive :=
  toposPullbackModules_additive f

/-- The pullback of complexes along a morphism of algebraic spaces preserves K-flat complexes with
flat terms. -/
theorem isKFlat_mapHomotopyCategory_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (M : HomotopyCategory (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))
    (hM : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS Y) M) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS X)
      (((modulePullbackDataTopos B S hS).mapHomotopyCategory.pull f).obj M) :=
  DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.isKFlat_pullbackMapHomotopy
    (smallEtaleRingedToposHom B S hS f) M hM

/-- The derived pullback of modules along morphisms of algebraic spaces, as the left derived
functors of the pullback of complexes, computed by K-flat complexes. -/
def derivedModulePullbackLeftDerived :
    (modulePullbackDataTopos B S hS).mapHomotopyCategory.LeftDerived
      (fun X ↦ derivedModules B S hS X) where
  Q X := DerivedCategory.Qh
  W X := HomotopyCategory.quasiIso _ _
  isLocalization X := inferInstance
  hasRightCalculusOfFractions X := inferInstance
  L f := derivedPull B S hS f
  α f := haveI := hasDerivedModulePullbacks B S hS f
    DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackComparison
      (smallEtaleRingedToposHom B S hS f)
  R X := DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
    (Y := smallEtaleRingedTopos B S hS X)
  resolves X M := DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat
    (Y := smallEtaleRingedTopos B S hS X) M
  inverts f := DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackInvertsQuasiIso_isKFlat
    (smallEtaleRingedToposHom B S hS f)
  preserves f M hM := isKFlat_mapHomotopyCategory_pull B S hS f M hM
  isIso_α f M hM := by
    open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom in
    exact isIso_derivedPullbackComparison_app_isKFlat (smallEtaleRingedToposHom B S hS f) M hM

/-- The derived pullback of modules along morphisms of algebraic spaces, with the isomorphisms
$L(gf)^* \cong Lf^* Lg^*$ ([Stacks, Tag 0D6D]). -/
def smallEtaleDerivedPullbackData :
    PullbackData (AlgebraicSpaces B S hS) (derivedModules B S hS) :=
  (derivedModulePullbackLeftDerived B S hS).toPullbackData

end AlgebraicGeometry.Space
