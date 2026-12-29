/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/AlgebraHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackUnital
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraicSpace
public import SchemeTheory.ConstructionsOfSchemes.Morphism.BaseChange

/-!
# A homomorphism of graded algebras on an algebraic space, restricted to the scheme points

In Situation 0849 let `ψ : 𝒜 ⟶ ℬ` be a map of quasi-coherent graded `𝒪_X`-algebras. For every
scheme point `f : T ⟶ X` it restricts to a homomorphism `f^*ψ : f^*𝒜 ⟶ f^*ℬ` of the restrictions
of Situation 01NN on the scheme of `T`, and these restrictions commute with the identifications
`(f ∘ τ)^*𝒜 ≅ τ^*(f^*𝒜)` of the restriction datum of Stacks 084A.

The restriction is the pullback of sheaves of graded algebras of Stacks 0FQX along the morphism of
small étale ringed topoi of `f`, read on the Zariski opens of `T`, exactly as the restricted
algebras themselves are built (`AlgebraicGeometry.Space.RelativeProjSituation.pointAlgebra`). For
the shrunk situation it is first transported to the re-presentations of the algebras with
sections in the universe of the schemes.

## Main definitions

* `AlgebraicGeometry.Space.pointAlgebraHom`: the restriction of a unital homomorphism to a
  scheme point.
* `SheafOfModules.GradedAlgebra.smallPresentationMap`: a unital homomorphism transported to the
  small presentations.
* `AlgebraicGeometry.Space.RelativeProjSituation.shrinkMap`: a map `𝒜₁ ⟶ 𝒜₂` of graded algebras
  on `X`, carried to the algebras of the two shrunk situations.
* `AlgebraicGeometry.Space.RelativeProjSituation.restrictHom`: the restrictions of `ψ` to the
  scheme points, as homomorphisms of the restricted algebras of the two situations.

## Main results

The compatibility of `restrictHom` with the restriction data of the two situations, and the map of
graded algebras over the scheme points of the base it defines, are in
`AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.HomPoints`.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull gradedPush gradedAdj)

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom baseAlgebra baseAlgebraMapHom)

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The restriction maps are natural in the algebra -/

section Naturality

variable {X P P' : AlgebraicSpaces B S hS}

/-- The pullback of a homomorphism of sheaves of graded algebras along the morphism of small étale
ringed topoi of a morphism of algebraic spaces. -/
abbrev etalePullHom (f : P ⟶ X)
    {A A' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X)} (g : A ⟶ A') :=
  (gradedPull (X := smallEtaleRingedTopos B S hS P) (Y := smallEtaleRingedTopos B S hS X)
    (smallEtaleRingedToposHom B S hS f)).map g

/-- The pullback of a unital homomorphism of sheaves of graded algebras along the morphism of small
étale ringed topoi of a morphism of algebraic spaces, as a unital homomorphism. -/
def etaleUnitalPull (f : P ⟶ X)
    {A A' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X)}
    (g : SheafOfModules.GradedAlgebra.UnitalHom A A') :
    SheafOfModules.GradedAlgebra.UnitalHom
      ((gradedPull (X := smallEtaleRingedTopos B S hS P) (Y := smallEtaleRingedTopos B S hS X)
        (smallEtaleRingedToposHom B S hS f)).obj A)
      ((gradedPull (X := smallEtaleRingedTopos B S hS P) (Y := smallEtaleRingedTopos B S hS X)
        (smallEtaleRingedToposHom B S hS f)).obj A') where
  app n := (etalePullHom f g.toHom).app n
  map_mul := (etalePullHom f g.toHom).map_mul
  map_one := DCAG.Sheaves.GradedAlgebraEssentiallySmall.gradedPull_map_one
    (X := smallEtaleRingedTopos B S hS P) (Y := smallEtaleRingedTopos B S hS X)
    (smallEtaleRingedToposHom B S hS f) g.toHom g.map_one

end Naturality

/-! ### The restriction of a unital homomorphism to a scheme point -/

section Point

variable {X : AlgebraicSpaces B S hS}
  {A₁ A₂ : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X)}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom A₁ A₂)

/-- The Zariski reading of a unital homomorphism of sheaves of graded algebras on a represented
algebraic space. -/
def zariskiReadingHom (T : BigFppfOver B S hS)
    {E₁ E₂ : SheafOfModules.GradedAlgebra.{u, u}
      (structureRingSheaf B S hS (yonedaSpace B S hS T))}
    (g : SheafOfModules.GradedAlgebra.UnitalHom E₁ E₂) :
    SheafOfModules.GradedAlgebra.UnitalHom (zariskiReading T E₁) (zariskiReading T E₂) :=
  haveI := isContinuous_selfOpensFunctor B S hS T
  { app := (g.toHom.pushforward (selfOpensStructureMap B S hS T)).app
    map_mul := (g.toHom.pushforward (selfOpensStructureMap B S hS T)).map_mul
    map_one := fun _ => g.map_one _ }

/-- **The restriction `f^*Φ : f^*A₁ ⟶ f^*A₂` of a unital homomorphism to a scheme point**: the
pullback of `Φ` along the morphism of small étale ringed topoi of `f`, read on the Zariski opens
of the scheme of `T`. -/
def pointAlgebraHom (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1) :
    SheafOfModules.GradedAlgebra.UnitalHom (zariskiReading T (etalePointAlgebra A₁ T f))
      (zariskiReading T (etalePointAlgebra A₂ T f)) :=
  zariskiReadingHom T (etaleUnitalPull (pointHom f) Φ)

end Point

end AlgebraicGeometry.Space

namespace SheafOfModules.GradedAlgebra

universe t a w v₀ u₀

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A B : GradedAlgebra.{t, a} R}
  [∀ (n : ℤ) (U : Cᵒᵖ), Small.{w} ((A.piece n).val.obj U)]
  [∀ (n : ℤ) (U : Cᵒᵖ), Small.{w} ((B.piece n).val.obj U)]

/-- **A unital homomorphism carried to the small presentations**: on sections it is the given
homomorphism conjugated by the identifications of the small presentations with the algebras. -/
noncomputable def smallPresentationMap (g : UnitalHom A B) :
    UnitalHom (smallPresentation.{t, a, w} A) (smallPresentation.{t, a, w} B) where
  app n := ⟨{
    app := fun U => ModuleCat.ofHom
      ((smallPieceEquiv B n U).symm.toLinearMap ∘ₗ ((g.app n).val.app U).hom ∘ₗ
        (smallPieceEquiv A n U).toLinearMap)
    naturality := fun {U V} f => by
      ext x
      change (smallPieceEquiv B n V).symm ((g.app n).val.app V (smallPieceEquiv A n V
          ((smallPiece A n).val.map f x))) =
        (smallPiece B n).val.map f ((smallPieceEquiv B n U).symm
          ((g.app n).val.app U (smallPieceEquiv A n U x)))
      refine ((congrArg (fun z => (smallPieceEquiv B n V).symm ((g.app n).val.app V z))
        (smallPieceEquiv_naturality A n f x)).trans ?_).trans
          ((smallPresentationEquiv B).map_symm n f _).symm
      exact congrArg (smallPieceEquiv B n V).symm
        (PresheafOfModules.naturality_apply (g.app n).val f _) }⟩
  map_mul i j U x y := by
    apply (smallPieceEquiv B (i + j) U).injective
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    refine (congrArg (fun z => (g.app (i + j)).val.app U z)
      (smallPresentation_equiv_mul_app A i j U x y)).trans ?_
    refine (g.map_mul i j U _ _).trans ?_
    refine Eq.trans ?_ (smallPresentation_equiv_mul_app B i j U _ _).symm
    exact congrArg₂ (fun a b => (B.mul i j).app U a b)
      (LinearEquiv.apply_symm_apply _ _).symm (LinearEquiv.apply_symm_apply _ _).symm
  map_one U := by
    change (smallPieceEquiv B 0 U).symm ((g.app 0).val.app U
        (smallPieceEquiv A 0 U ((smallPresentation A).one.eval U))) =
      (smallPresentation B).one.eval U
    rw [smallPresentation_equiv_one_eval A U, g.map_one]
    apply (smallPieceEquiv B 0 U).injective
    rw [LinearEquiv.apply_symm_apply, smallPresentation_equiv_one_eval B U]

end SheafOfModules.GradedAlgebra

namespace AlgebraicGeometry.Space.RelativeProjSituation

open DCAG.AlgebraicGeometry.RelativeProjMapDomain

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- A unital homomorphism of commutative sheaves of graded algebras on a scheme, read as a
homomorphism of the graded algebra data of Situation 01NN they define. -/
noncomputable def toSheafGradedAlgebraHom {Z : Scheme.{u}}
    {E₁ E₂ : SheafOfModules.GradedAlgebra.{u, u} Z.ringCatSheaf}
    {h₁ : DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.IsCommutative E₁}
    {h₂ : DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.VanishesInNegativeDegrees E₁}
    {h₃ : ∀ n : ℤ, ((E₁.piece n : Z.Modules)).IsQuasicoherent}
    {h₁' : DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.IsCommutative E₂}
    {h₂' : DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.VanishesInNegativeDegrees E₂}
    {h₃' : ∀ n : ℤ, ((E₂.piece n : Z.Modules)).IsQuasicoherent}
    (g : SheafOfModules.GradedAlgebra.UnitalHom E₁ E₂) :
    SheafGradedAlgebraHom
      (DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra E₁ h₁ h₂ h₃)
      (DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra E₂ h₁' h₂' h₃') where
  app := g.app
  app_mul i j U a b := g.map_mul i j (op U) a b
  app_one U := g.map_one (op U)

section Map

variable {𝒜₁ 𝒜₂ : SheafOfModules.GradedAlgebra.{u, m, u, u + 1} (structureRingSheaf B S hS X)}
  (h₁c : ∀ (i j : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (𝒜₁.piece i).val.obj U)
    (b : (𝒜₁.piece j).val.obj U), HEq ((𝒜₁.mul i j).app U a b) ((𝒜₁.mul j i).app U b a))
  (h₁n : ∀ n : ℤ, n < 0 → Limits.IsZero (𝒜₁.piece n))
  (h₁q : ∀ n : ℤ, (𝒜₁.piece n).IsQuasicoherentOnSite)
  (h₁k : ∀ (n : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ),
    HasCardinalLT ↥((𝒜₁.piece n).val.obj U) B.cutoff)
  (h₂c : ∀ (i j : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (𝒜₂.piece i).val.obj U)
    (b : (𝒜₂.piece j).val.obj U), HEq ((𝒜₂.mul i j).app U a b) ((𝒜₂.mul j i).app U b a))
  (h₂n : ∀ n : ℤ, n < 0 → Limits.IsZero (𝒜₂.piece n))
  (h₂q : ∀ n : ℤ, (𝒜₂.piece n).IsQuasicoherentOnSite)
  (h₂k : ∀ (n : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ),
    HasCardinalLT ↥((𝒜₂.piece n).val.obj U) B.cutoff)

local notation "𝔰₁" => RelativeProjSituation.mk B S hS X 𝒜₁ h₁c h₁n h₁q h₁k
local notation "𝔰₂" => RelativeProjSituation.mk B S hS X 𝒜₂ h₂c h₂n h₂q h₂k

/-- **A map of graded algebras, carried to the re-presentations of the algebras with sections in
the universe of the schemes**: for `ψ : 𝒜₁ ⟶ 𝒜₂` the map of the algebras of the two shrunk
situations of Situation 0849. -/
noncomputable def shrinkMap (ψ : SheafOfModules.GradedAlgebra.UnitalHom 𝒜₁ 𝒜₂) :
    @SheafOfModules.GradedAlgebra.UnitalHom _ _ _ (structureRingSheaf B S hS X)
      (𝔰₁).shrink.algebra (𝔰₂).shrink.algebra :=
  @SheafOfModules.GradedAlgebra.smallPresentationMap _ _ _ _ (𝔰₁).algebra (𝔰₂).algebra
    (𝔰₁).small_sections (𝔰₂).small_sections ψ

/-- **The restriction of a map of graded algebras to a scheme point of the base**, as a
homomorphism of the restricted algebras of the two situations in the sense of Situation 01NN: for
`ψ : 𝒜₁ ⟶ 𝒜₂` and a scheme point `f : T ⟶ X`, the homomorphism `f^*ψ : f^*𝒜₁ ⟶ f^*𝒜₂`,
transported to the re-presentations of the algebras with sections in the universe of the
schemes. -/
noncomputable def restrictHom (ψ : SheafOfModules.GradedAlgebra.UnitalHom 𝒜₁ 𝒜₂)
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1) :
    SheafGradedAlgebraHom ((𝔰₁).shrink.pointAlgebra T f) ((𝔰₂).shrink.pointAlgebra T f) :=
  toSheafGradedAlgebraHom
    (@pointAlgebraHom B S hS X _ _ (shrinkMap h₁c h₁n h₁q h₁k h₂c h₂n h₂q h₂k ψ) T f)

end Map

end AlgebraicGeometry.Space.RelativeProjSituation

end
