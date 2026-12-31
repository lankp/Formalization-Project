/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtalePushforwardSplitCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import Preliminaries.Categories.Adjunction.CounitSplitEpi

/-!
# Splitting the counit along the diagonal of an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`, let `p`, `q` be the projections
of `X ×_Y X` and `Δ` its diagonal, and let `ℱ` be an `𝒪_X`-module. Then `f^* f_* ℱ ≅ q_* p^* ℱ`, and
the counit `f^* f_* ℱ ⟶ ℱ` is a split epimorphism if the unit `p^* ℱ ⟶ Δ_* Δ^* p^* ℱ` is.

## Main definitions

* `AlgebraicGeometry.Space.selfFibreSquare`, `AlgebraicGeometry.Space.selfFibreFst`,
  `AlgebraicGeometry.Space.selfFibreSnd`, `AlgebraicGeometry.Space.selfFibreDiagonal`: the fibre
  product `X ×_Y X`, its projections and its diagonal.
* `AlgebraicGeometry.Space.counitSourceIso`: the isomorphism `f^* f_* ℱ ≅ q_* p^* ℱ`.
* `AlgebraicGeometry.Space.counitSplitEpiOfSplitEpiDiagonalUnit`: the splitting of the counit.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03FV](https://stacks.math.columbia.edu/tag/03FV)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### The fibre square of a morphism with itself -/

/-- The fibre product `X ×_Y X` of a morphism `f : X ⟶ Y` of algebraic spaces with itself. -/
noncomputable abbrev selfFibreSquare (f : X ⟶ Y) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS f f

/-- The first projection `p : X ×_Y X ⟶ X`. -/
noncomputable abbrev selfFibreFst (f : X ⟶ Y) : selfFibreSquare B S hS f ⟶ X :=
  ObjectProperty.homMk (pullback.fst f.hom f.hom)

/-- The second projection `q : X ×_Y X ⟶ X`. -/
noncomputable abbrev selfFibreSnd (f : X ⟶ Y) : selfFibreSquare B S hS f ⟶ X :=
  ObjectProperty.homMk (pullback.snd f.hom f.hom)

/-- The relative diagonal `Δ : X ⟶ X ×_Y X`. -/
noncomputable abbrev selfFibreDiagonal (f : X ⟶ Y) : X ⟶ selfFibreSquare B S hS f :=
  ObjectProperty.homMk (pullback.diagonal f.hom)

/-- The space `X ×_Y X` with its projections is a fibre product in the category of algebraic
spaces. -/
theorem isPullback_selfFibreSquare (f : X ⟶ Y) :
    IsPullback (selfFibreFst B S hS f) (selfFibreSnd B S hS f) f f :=
  AlgebraicSpaces.isPullback_fiberProduct B S hS f f

/-- If `f` is étale, then so is the first projection of `X ×_Y X`. -/
theorem isEtale_selfFibreFst (f : X ⟶ Y) (het : IsEtale B S hS f.hom) :
    IsEtale B S hS (selfFibreFst B S hS f).hom :=
  isEtale_of_isPullback B S hS (selfFibreSnd B S hS f) (selfFibreFst B S hS f) f f
    (isPullback_selfFibreSquare B S hS f).flip het

/-- If `f` is étale, then so is the second projection of `X ×_Y X`. -/
theorem isEtale_selfFibreSnd (f : X ⟶ Y) (het : IsEtale B S hS f.hom) :
    IsEtale B S hS (selfFibreSnd B S hS f).hom :=
  isEtale_of_isPullback B S hS (selfFibreFst B S hS f) (selfFibreSnd B S hS f) f f
    (isPullback_selfFibreSquare B S hS f) het

/-- The diagonal is a section of the first projection. -/
theorem selfFibreDiagonal_comp_fst (f : X ⟶ Y) :
    selfFibreDiagonal B S hS f ≫ selfFibreFst B S hS f = 𝟙 X :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst f.hom)

/-- The diagonal is a section of the second projection. -/
theorem selfFibreDiagonal_comp_snd (f : X ⟶ Y) :
    selfFibreDiagonal B S hS f ≫ selfFibreSnd B S hS f = 𝟙 X :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd f.hom)

/-- The diagonal of an étale morphism of algebraic spaces is étale. -/
theorem isEtale_selfFibreDiagonal (f : X ⟶ Y) (het : IsEtale B S hS f.hom) :
    IsEtale B S hS (selfFibreDiagonal B S hS f).hom :=
  isEtale_of_isEtale_over B S hS X.property (selfFibreSquare B S hS f).property X.property
    (pullback.diagonal f.hom) (𝟙 X.1) (pullback.fst f.hom f.hom)
    (isEtale_id B S hS X.1) (isEtale_selfFibreFst B S hS f het)
    (pullback.diagonal_fst f.hom)

/-- The composite of the diagonal with the first projection is étale. -/
theorem isEtale_selfFibreDiagonal_comp_fst (f : X ⟶ Y) :
    IsEtale B S hS (selfFibreDiagonal B S hS f ≫ selfFibreFst B S hS f).hom := by
  rw [selfFibreDiagonal_comp_fst]
  exact isEtale_id B S hS X.1

/-! ### The two consequences of the diagonal being a section -/

/-- The étale restriction along `p` followed by that along `Δ` is the identity. -/
noncomputable def diagonalEtalePullbackFstIso (f : X ⟶ Y) (het : IsEtale B S hS f.hom) :
    etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
          (isEtale_selfFibreFst B S hS f het) ⋙
        etaleModulePullback.{u, u} B S hS (selfFibreDiagonal B S hS f)
          (isEtale_selfFibreDiagonal B S hS f het) ≅
      𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  etaleModulePullbackCompIso B S hS (selfFibreDiagonal B S hS f) (selfFibreFst B S hS f)
      (isEtale_selfFibreDiagonal B S hS f het) (isEtale_selfFibreFst B S hS f het)
      (isEtale_selfFibreDiagonal_comp_fst B S hS f) ≪≫
    eqToIso (etaleModulePullback_congr B S hS (isEtale_selfFibreDiagonal_comp_fst B S hS f)
      (isEtale_id B S hS X.1) (selfFibreDiagonal_comp_fst B S hS f)) ≪≫
    etaleModulePullbackIdIso.{u, u} B S hS (isEtale_id B S hS X.1)

/-- The direct image along `Δ` followed by that along `q` is the identity. -/
noncomputable def diagonalPushforwardSndIso (f : X ⟶ Y) :
    modulePushforward B S hS (selfFibreDiagonal B S hS f) ⋙
        modulePushforward B S hS (selfFibreSnd B S hS f) ≅
      𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  modulePushforwardCompIso B S hS (selfFibreDiagonal B S hS f) (selfFibreSnd B S hS f) ≪≫
    eqToIso (congrArg (modulePushforward B S hS) (selfFibreDiagonal_comp_snd B S hS f)) ≪≫
    modulePushforwardIdIso B S hS X

/-! ### The two identifications, and the reduction -/

/-- The isomorphism `f^* f_* ℱ ≅ q_* p^* ℱ` for an étale morphism `f`: étale base change for `X ×_Y
X`. -/
noncomputable def counitSourceIso (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS f).obj ((modulePushforward B S hS f).obj F) ≅
      (modulePushforward B S hS (selfFibreSnd B S hS f)).obj
        ((etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
          (isEtale_selfFibreFst B S hS f het)).obj F) :=
  (modulePullbackIsoEtaleModulePullback B S hS f het).app _ ≪≫
    ((modulePushforwardEtaleBaseChangeIso B S hS (selfFibreFst B S hS f)
      (selfFibreSnd B S hS f) f f (isPullback_selfFibreSquare B S hS f) het).app F).symm

/-- The isomorphism `q_* Δ_* Δ^* p^* ℱ ≅ ℱ`. -/
noncomputable def diagonalRetractIso (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS (selfFibreSnd B S hS f)).obj
        ((modulePushforward B S hS (selfFibreDiagonal B S hS f)).obj
          ((modulePullback B S hS (selfFibreDiagonal B S hS f)).obj
            ((etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
              (isEtale_selfFibreFst B S hS f het)).obj F))) ≅ F :=
  (diagonalPushforwardSndIso B S hS f).app _ ≪≫
    (modulePullbackIsoEtaleModulePullback B S hS (selfFibreDiagonal B S hS f)
      (isEtale_selfFibreDiagonal B S hS f het)).app _ ≪≫
    (diagonalEtalePullbackFstIso B S hS f het).app F

/-- The unit `p^* ℱ ⟶ Δ_* Δ^* p^* ℱ` of the diagonal. -/
noncomputable def diagonalUnit (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
        (isEtale_selfFibreFst B S hS f het)).obj F ⟶
      (modulePushforward B S hS (selfFibreDiagonal B S hS f)).obj
        ((modulePullback B S hS (selfFibreDiagonal B S hS f)).obj
          ((etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
            (isEtale_selfFibreFst B S hS f het)).obj F)) :=
  (modulePullbackAdjunction B S hS (selfFibreDiagonal B S hS f)).unit.app
    ((etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
      (isEtale_selfFibreFst B S hS f het)).obj F)

/-- Let `f : X ⟶ Y` be étale and let `ℱ` be an `𝒪_X`-module.  A splitting of the unit
`p^* ℱ ⟶ Δ_* Δ^* p^* ℱ` gives a splitting of the counit `f^* f_* ℱ ⟶ ℱ`. -/
noncomputable def counitSplitEpiOfSplitEpiDiagonalUnit (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hsplit : SplitEpi (diagonalUnit B S hS f het F)) :
    SplitEpi ((modulePullbackAdjunction B S hS f).counit.app F) :=
  DCAG.Adjunction.splitEpiCounitOfIsoRetract (modulePullbackAdjunction B S hS f)
    (counitSourceIso B S hS f het F) (diagonalRetractIso B S hS f het F)
    ((modulePushforward B S hS (selfFibreSnd B S hS f)).map hsplit.section_)
    ((modulePushforward B S hS (selfFibreSnd B S hS f)).map (diagonalUnit B S hS f het F))
    (by rw [← Functor.map_comp, hsplit.id]; exact CategoryTheory.Functor.map_id _ _)

end AlgebraicGeometry.Space
